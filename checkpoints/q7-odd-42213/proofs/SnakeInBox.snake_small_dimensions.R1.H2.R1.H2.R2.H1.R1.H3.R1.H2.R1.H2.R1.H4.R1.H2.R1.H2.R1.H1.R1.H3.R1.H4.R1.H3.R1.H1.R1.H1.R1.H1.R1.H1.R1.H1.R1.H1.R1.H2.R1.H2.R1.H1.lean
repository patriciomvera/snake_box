import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2753084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214255646) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 14027432081) (lf 16712130743)) (node (node (lf 110512261243017) (lf 17047289982) (lf 110512261243017) (lf 110512261243017)) (lf 12282405043) (lf 136903762026649) (lf 3227907)) (node (lf 99516071190661) (lf 1135011022429913244) (lf 69825498701903) (lf 3522875)) (node (lf 10404369013426366930962) (lf 13490512069) (lf 1876137) (lf 3178861))) (node (node (node (lf 2483101701) (lf 1638435) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 14698602707) (lf 8255135803)) (node (node (lf 96216999387271) (lf 126459138850916) (lf 96216999387271) (lf 96216999387271)) (lf 103915996881045) (lf 16846151899) (lf 3326221)) (node (lf 47830836387863) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3162443)) (node (lf 121508719763613) (lf 5436448837) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 990909030104334484) (lf 1153060609606910140)) (node (lf 12013707411) (lf 9076626847213796245654) (lf 68725718556749) (lf 3391773)) (node (lf 100615582834823) (lf 1614019) (lf 8302034753247350751392) (lf 3490133)) (node (lf 123156108116112) (lf 8707854109071898083468) (lf 17114718439) (lf 16644177936))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (lf 29139004465157) (lf 1116994424494424216) (lf 139103322218701) (lf 3260715)) (node (lf 88520954929301) (lf 8412670170696942895236) (lf 1062975421309026468) (lf 3408225)) (node (lf 6641602578041397330052) (lf 14966972559) (lf 1007667) (lf 139648178307096)))) (node (node (node (node (lf 1204357) (lf 14227767326) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 15101206673) (lf 16577781975)) (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 12282388627) (lf 136903761928345) (lf 3318163)) (node (lf 117108525670533) (lf 4228341815) (lf 52232909938719) (lf 3408193)) (node (lf 120409073885339) (lf 7969930299079227113608) (lf 1646761) (lf 3285391))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 1744981) (lf 17114816731)) (node (node (lf 44533509398537) (lf 139653278580836) (lf 44533509398537) (lf 44533509398537)) (lf 846776247694688404) (lf 53332555817045) (lf 3277079)) (node (lf 30238650327059) (lf 1144019321196298414) (lf 1144037465621479630) (lf 3293515)) (node (lf 34636696870935) (lf 6241755205) (lf 16980484325) (lf 3539325))) (node (node (node (lf 4764917767) (lf 13423263798) (lf 4764917767) (lf 4764917767)) (lf 7449468943) (lf 1540282755446358038) (lf 2089087)) (node (lf 15944596496403) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3359007)) (node (lf 118209782145159) (lf 1613893) (lf 9445746396616225063072) (lf 3424599)) (node (lf 1466531) (lf 7449747535) (lf 16040714415) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 2031683) (lf 22541666230281) (lf 22541666230281)) (lf 11879702697) (lf 136903762043093) (lf 17249067261)) (node (lf 83417800140907063963435012) (lf 12819341499) (lf 121510330736797) (lf 3375413)) (node (lf 101715094462601) (lf 56630687883271) (lf 1612349146651181094) (lf 3375461)) (node (lf 30239724216359) (lf 53331750395921) (lf 1666398938913718322) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 15435874334) (lf 1335431) (lf 1335431)) (lf 11342749833) (lf 5704933395) (lf 16711884985)) (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (lf 169328347856932) (lf 6376087635) (lf 3449251)) (node (lf 7822122132367603810436) (lf 4228309023) (lf 69825364418591) (lf 3522881)) (node (lf 1286173) (lf 1695949) (lf 909419) (lf 3391859))) (node (node (node (lf 11074084997) (lf 2031779) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 1531270608053633044) (lf 68727732019293)) (node (node (lf 7674638256168252833928) (lf 2031723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711958) (lf 51133398294557) (lf 3424537)) (node (lf 47830836371463) (lf 2621502) (lf 1585320401457348688) (lf 3244369)) (node (lf 10551960982613777399830) (lf 7315496973) (lf 15906480301) (lf 3441023))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 122610110882003) (lf 14093884496544365527102)) (node (lf 46731190509587) (lf 136901614297241) (lf 139103322218715) (lf 3375401)) (node (lf 1253401) (lf 11953940561512599404548) (lf 59930162274341) (lf 3391835)) (node (lf 55528357437477) (lf 7449862223) (lf 1958065) (lf 13423018008))) (node (node (node (lf 92919001325703) (lf 14362935382) (lf 92919001325703) (lf 92919001325703)) (lf 797232803100295312) (lf 123709622509721) (lf 17249067233)) (node (lf 99516071190675) (lf 103916399665309) (lf 9298154428528259072156) (lf 3506485)) (node (lf 7969822190145161576596) (lf 113812943986823) (lf 15503777959) (lf 3506533)) (node (lf 56627600613383) (lf 15101206735) (lf 2056403) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 17046683678) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 102157552558725185994768402) (lf 8389615707)) (node (node (lf 112711552868493) (lf 125359358771296) (lf 112711552868493) (lf 112711552868493)) (lf 169328347742228) (lf 14967087323) (lf 3383707)) (node (lf 30238247673875) (lf 8523341855) (lf 123710025195735) (lf 3293509)) (node (lf 1279072873654419468) (lf 1794255) (lf 1958123) (lf 3187075))) (node (node (node (lf 11074183301) (lf 13423149096) (lf 11074183301) (lf 11074183301)) (lf 12684992653) (lf 121510330671253) (lf 208915598770268)) (node (node (lf 1812127763) (lf 17047576702) (lf 1812127763) (lf 1812127763)) (lf 105015777091735) (lf 53332555767837) (lf 3244315)) (node (lf 84023517438318590189256710) (lf 565315) (lf 123710025212065) (lf 3375445)) (node (lf 123705863938201) (lf 15906480325) (lf 69826438291535) (lf 13422952464))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 135804653068439) (lf 140203773386943)) (node (lf 46731190542357) (lf 136901614182553) (lf 139103053766813) (lf 3522857)) (node (lf 153933305790484) (lf 117111478853765) (lf 1603340847750348836) (lf 3211615)) (node (lf 55528894341157) (lf 14966972615) (lf 2105521) (lf 125354526933016))) (node (node (node (lf 110510650499205) (lf 1638507) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 136904298930389) (lf 17249018081)) (node (lf 117110136283283) (lf 139100905971885) (lf 53332690034719) (lf 3424567)) (node (lf 1269787) (lf 118211393151111) (lf 1892521) (lf 3424615)) (node (lf 8486322024707362447522) (lf 14027432137) (lf 1126035161941164210) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 548894) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 15101206729) (lf 17114783975)) (node (node (lf 7379454317793297612932) (lf 117661971955796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550840499) (lf 136904298930377) (lf 3252619)) (node (lf 117108257235077) (lf 1135011022429847708) (lf 53332689936415) (lf 3277119)) (node (lf 10404369013426501148690) (lf 14027399367) (lf 16711983305) (lf 3309933))) (node (node (node (lf 4630585349) (lf 1638563) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 14430134419) (lf 17114833147)) (node (node (lf 113809185431687) (lf 15772450916) (lf 113809185431687) (lf 113809185431687)) (lf 846777897163571364) (lf 14967070875) (lf 3178773)) (node (lf 30238247673863) (lf 140200551866551) (lf 140202699612375) (lf 3195211)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 4764803079) (lf 13423247412) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 990910679573102740) (lf 1153060609606779068)) (node (lf 14161191059) (lf 9076653869361651826838) (lf 51132995575837) (lf 3440925)) (node (lf 118207768879239) (lf 1630403) (lf 9445746397716005191840) (lf 3539285)) (node (lf 417827) (lf 1695823) (lf 16040911055) (lf 139647641436176))) (node (node (node (lf 22541129293831) (lf 15033983072) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (lf 46731190509573) (lf 4228341811) (lf 123709890863261) (lf 3309867)) (node (lf 119307280507029) (lf 8412670172895966150788) (lf 1892455) (lf 3490145)) (node (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 811091) (lf 10469228572)))) (node (node (node (node (lf 1335429) (lf 14362001438) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 1728595) (lf 16577650871)) (node (node (lf 42333143965709) (lf 14227955796) (lf 42333143965709) (lf 42333143965709)) (lf 12550824083) (lf 8265118743802991411352) (lf 3326211)) (node (lf 117110136348821) (lf 4228341791) (lf 69825364451359) (lf 3440961)) (node (lf 102265051635858) (lf 745549) (lf 16711753897) (lf 3309935))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 51132995510293) (lf 17114816699)) (node (node (lf 7674566190327676371080) (lf 16644882534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 68725987057755) (lf 3293463)) (node (lf 47830836371475) (lf 139650796044462) (lf 1843297) (lf 3342667)) (node (lf 52231030431771) (lf 7315497029) (lf 15906676941) (lf 3359103))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 1540278906820018198) (lf 1720444884832075870)) (node (lf 29138736029715) (lf 136901614297269) (lf 105181121531399715726917660) (lf 3408159)) (node (lf 819738705199775878) (lf 55531042086981) (lf 6913040483) (lf 3473751)) (node (lf 1859747) (lf 5436465167) (lf 9372022478413690945710) (lf 92369177608216))) (node (node (node (lf 9739988966106397196292) (lf 2031811) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702673) (lf 119311441764505) (lf 141304359002337)) (node (lf 83418980732527781374738436) (lf 12685107355) (lf 139103053717661) (lf 3391797)) (node (lf 119307280507017) (lf 12027664488512300269574) (lf 1612345298024710182) (lf 3391845)) (node (lf 56628003282983) (lf 1513254010252525584) (lf 2056439) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 876574) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 6107619411) (lf 1153058410315055288)) (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 169328347856916) (lf 8255168603) (lf 3457285)) (node (lf 7822230220957683957892) (lf 8523341879) (lf 69825364353055) (lf 3547567)) (node (lf 51129237069845) (lf 1679555) (lf 876643) (lf 3539315))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 1543675923) (lf 2031851) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 68725718605853) (lf 3473689)) (node (lf 47832447049751) (lf 21475344432) (lf 193520556818512) (lf 3293521)) (node (lf 10551960982613777399822) (lf 14832771277) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 10134610055) (lf 12214689846) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 122610110881943) (lf 1720444884026638398)) (node (lf 46732801122323) (lf 101716973658265) (lf 123709890977949) (lf 3408169)) (node (lf 13745439023113) (lf 117111747322053) (lf 1603340847750594628) (lf 3178845)) (node (lf 29139809902597) (lf 7449731087) (lf 2105581) (lf 116558433779736))) (node (node (node (lf 110511187370119) (lf 15034024032) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 119311441666201) (lf 17249050873)) (node (lf 117108257235091) (lf 139100906021045) (lf 1826911) (lf 3522869)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 1892581) (lf 3539301)) (node (lf 56628540203047) (lf 123709085573265) (lf 2056371) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 14430150867) (lf 8389615675)) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (lf 101716973740181) (lf 16846135515) (lf 3178761)) (node (lf 47830433718291) (lf 69823216705567) (lf 140202833862875) (lf 3342661)) (node (lf 88521223397525) (lf 1794243) (lf 1925347) (lf 3219847))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 990910679573217476) (lf 141304224522429)) (node (node (lf 5570224147) (lf 16913465468) (lf 5570224147) (lf 5570224147)) (lf 7010591510958326464662) (lf 68725987057741) (lf 3277083)) (node (lf 84023517546408279781031942) (lf 581699) (lf 123710025113761) (lf 3391829)) (node (lf 123705863938193) (lf 13758931085) (lf 69826438291503) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 1638467) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 29138736029701) (lf 833265998702641304) (lf 123709890928845) (lf 3162411)) (node (lf 1261021641035644936) (lf 125908377247941) (lf 15906676933) (lf 3293535)) (node (lf 55528894275589) (lf 16040714439) (lf 1153052362329948336) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 1925320) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 123709622493337) (lf 3162371)) (node (lf 86321931657349) (lf 139100905971869) (lf 53332690001999) (lf 3473719)) (node (lf 17044376608787) (lf 127008023044231) (lf 16711999689) (lf 3457383)) (node (lf 8486285992611741450374) (lf 114912724066449) (lf 17114800375) (lf 139648446742556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597470) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 123709085524113) (lf 17114783959)) (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 123709622395033) (lf 3260675)) (node (lf 117110136316053) (lf 1135011022027194524) (lf 69825498701855) (lf 3350935)) (node (lf 102814874558611) (lf 14564270277) (lf 2040009) (lf 3342701))) (node (node (node (lf 4630618117) (lf 14228414548) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 14698569875) (lf 16980599003)) (node (node (lf 113811198713999) (lf 16644866148) (lf 113811198713999) (lf 113811198713999)) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3277077)) (node (lf 47830433718279) (lf 140200551833775) (lf 140202699579599) (lf 3244363)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 13429720636300764741676) (lf 3473789))) (node (node (node (lf 1543626759) (lf 16644472884) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 1761367) (lf 1139548160517701820)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 68725718556701) (lf 3490077)) (node (lf 118209782161559) (lf 1728707) (lf 9445746397716005126304) (lf 3359063)) (node (lf 1351843) (lf 5436465223) (lf 17114718415) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 15301640259) (lf 22541666164743) (lf 22541666164743)) (lf 3288702993) (lf 123709622509781) (lf 9408965512754617893054)) (node (lf 46732801187861) (lf 4228341787) (lf 139103322218653) (lf 3326251)) (node (lf 88520954929289) (lf 1630279) (lf 61029808136231) (lf 3514795)) (node (lf 8412526037914533249156) (lf 1712209) (lf 811059) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 15033171998) (lf 1597573) (lf 1597573)) (lf 12416524455) (lf 5839167571) (lf 16712130745)) (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 9150593986187843141784) (lf 3350935)) (node (lf 117110136283269) (lf 8523341883) (lf 69825364418639) (lf 3473729)) (node (lf 119859250954395) (lf 745551) (lf 1117019166727536808) (lf 3482023))) (node (node (node (lf 78582687194285503361908741) (lf 1925283) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315234829) (lf 1531274456545771588) (lf 9372081034554964132026)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 53332555816989) (lf 3375385)) (node (lf 47832446984211) (lf 21475344432) (lf 1585320401457348688) (lf 3178833)) (node (lf 52231030431767) (lf 5167947789) (lf 16980484301) (lf 3383707))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 1540282755446259734) (lf 1720444884832075838)) (node (lf 46730922074131) (lf 101717107875993) (lf 105181121517887267174711324) (lf 3490079)) (node (lf 963853893275631750) (lf 55531042021381) (lf 8634112179769926238370) (lf 3490135)) (node (lf 1351717) (lf 6375989319) (lf 1958125) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 17047249022) (lf 84122371432583) (lf 84122371432583)) (lf 11879686313) (lf 123709622509769) (lf 17249067257)) (node (lf 83418980840616371454885892) (lf 16845873339) (lf 139103053652125) (lf 3424565)) (node (lf 101715631349909) (lf 12027736546106338197510) (lf 1612349146650951718) (lf 3424613)) (node (lf 30239321546759) (lf 123709085573321) (lf 2023635) (lf 13423050780)))) (node (node (node (node (lf 1335443) (lf 2031646) (lf 1335443) (lf 1335443)) (lf 385069) (lf 5839151123) (lf 2056315)) (node (node (lf 95118293082253) (lf 16644751446) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 6376087579) (lf 3514795)) (node (lf 1237015) (lf 4228243487) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 1279072873654468628) (lf 1794253) (lf 1007723) (lf 3252619))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 1531274456545656852) (lf 208915598884972)) (node (node (lf 1812111379) (lf 16912449643) (lf 1812111379) (lf 1812111379)) (lf 1396149973036613654) (lf 53332555767885) (lf 3490073)) (node (lf 47832446984199) (lf 21475344432) (lf 193520556802128) (lf 3342673)) (node (lf 10551960982613777367054) (lf 14027432077) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 11208351879) (lf 16644489270) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 122609976631495) (lf 14093884496544365527102)) (node (lf 15944596496389) (lf 136901614280873) (lf 139103053766869) (lf 3424553)) (node (lf 1261021641035644936) (lf 112713432342661) (lf 1603340847750594596) (lf 3277149)) (node (lf 55528894308389) (lf 14027448519) (lf 1941713) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 15302459492) (lf 84122371432581) (lf 84122371432581)) (lf 3691421747) (lf 136903762043033) (lf 141304224751841)) (node (lf 99516339626131) (lf 139100906021021) (lf 53332690034775) (lf 3359031)) (node (lf 7969822190145161576584) (lf 118210990497927) (lf 2040039) (lf 3359079)) (node (lf 56628540137479) (lf 14027448465) (lf 1859795) (lf 10469859356)))) (node (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 14698586323) (lf 8523833435)) (node (node (lf 918828892453707908) (lf 16644833376) (lf 918828892453707908) (lf 918828892453707908)) (lf 103916265447573) (lf 14832853147) (lf 3244301)) (node (lf 17044108140551) (lf 34638307647519) (lf 123710025162959) (lf 3162439)) (node (lf 103914654638229) (lf 1053962173398220994) (lf 2056427) (lf 3375485))) (node (node (node (lf 13221798021) (lf 16644374568) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 990910679573217428) (lf 139104127525053)) (node (node (lf 10134659219) (lf 17047683198) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651925158) (lf 53332555702301) (lf 3293467)) (node (lf 100615582834835) (lf 680003) (lf 123709890896033) (lf 3424597)) (node (lf 123705863905425) (lf 15906611405) (lf 13503516619794991923246) (lf 125353990062096))) (node (node (node (lf 13356032135) (lf 1638595) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (lf 46730922074117) (lf 1116994424628740264) (lf 139103322218709) (lf 3195179)) (node (lf 153933305790472) (lf 125908377182341) (lf 15369543845) (lf 3318163)) (node (lf 99517413531813) (lf 13893165199) (lf 1007715) (lf 16644243480))) (node (node (node (lf 110511187370117) (lf 2031816) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 136903762026697) (lf 3187075)) (node (lf 99516339658901) (lf 139100905906333) (lf 69825498701911) (lf 3506487)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 2040037) (lf 3506535)) (node (lf 1384489) (lf 15101206733) (lf 16712130791) (lf 1335326))))) (node (node (node (node (node (lf 1106053) (lf 1638430) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 14027399313) (lf 17114783927)) (node (node (lf 15944059559941) (lf 125358553464916) (lf 15944059559941) (lf 15944059559941)) (lf 12550856883) (lf 136904298930329) (lf 3293443)) (node (lf 99516339626117) (lf 1564735) (lf 69825364451415) (lf 3375425)) (node (lf 120407060603027) (lf 14564270217) (lf 2039977) (lf 3211631))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 113261375774854) (lf 138553766936676) (lf 113261375774854) (lf 113261375774854)) (lf 828761849185206420) (lf 1810525) (lf 3211543)) (node (lf 47832447000599) (lf 105015844192430) (lf 1008928926708973774) (lf 3260747)) (node (lf 8117414157133615890572) (lf 5436448781) (lf 13429788191944845393964) (lf 3506557))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 1540282755446358086) (lf 1153060608667254972)) (node (lf 1220629) (lf 101717107974313) (lf 68725718491165) (lf 3522845)) (node (lf 118209782145171) (lf 1859779) (lf 9445746397715736690848) (lf 3408215)) (node (lf 1368227) (lf 6376005711) (lf 17114718383) (lf 10200793112))) (node (node (node (lf 22541666164741) (lf 15302418532) (lf 22541666164741) (lf 22541666164741)) (lf 3288670225) (lf 119311441764553) (lf 141304359002361)) (node (lf 46732801122309) (lf 11585104751532957909018) (lf 139103053717709) (lf 3277107)) (node (lf 101715631349911) (lf 56630687948871) (lf 1612349146651181126) (lf 3539297)) (node (lf 1368103) (lf 53331750412305) (lf 679987) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 15301640222) (lf 1204359) (lf 1204359)) (lf 12416524453) (lf 6107603027) (lf 17249018041)) (node (node (lf 86321394720901) (lf 16644735060) (lf 86321394720901) (lf 86321394720901)) (lf 1387137825643986964) (lf 6376104027) (lf 3416479)) (node (lf 6641530511650192507012) (lf 4228309039) (lf 52232641437727) (lf 3506497)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 893035) (lf 3359091))) (node (node (node (lf 10000343173) (lf 2031651) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711974) (lf 68725718605909) (lf 3408153)) (node (lf 30238650327047) (lf 21475344432) (lf 193520556818524) (lf 3211601)) (node (lf 10551960965571011592206) (lf 7315628109) (lf 16980484269) (lf 3408255))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 12617996332616565440534) (lf 1720444884831944766)) (node (lf 29139004465171) (lf 136901614297257) (lf 123709890978005) (lf 3522847)) (node (lf 963870385950048390) (lf 11953868503918561476612) (lf 1876069) (lf 3539287)) (node (lf 29140078370853) (lf 7449731143) (lf 2105583) (lf 100065759117336))) (node (node (node (lf 110510650499207) (lf 14228717652) (lf 110510650499207) (lf 110510650499207)) (lf 11879686289) (lf 136904298930391) (lf 141304358969569)) (node (lf 86321931657363) (lf 12819325083) (lf 9298167940976811278492) (lf 3473717)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 16040911047) (lf 3457381)) (node (lf 56628540153895) (lf 14027448521) (lf 2023603) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 16912449566) (lf 1597587) (lf 1597587)) (lf 876591) (lf 6107586579) (lf 8523849851)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 17044108140563) (lf 8523341871) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 1279072873654468620) (lf 1695939) (lf 1941739) (lf 3449251))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 119311307530389) (lf 208915598884956)) (node (node (lf 5570207763) (lf 17046683755) (lf 5570207763) (lf 5570207763)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3522841)) (node (lf 84022336846697872777953286) (lf 2621488) (lf 123710025212121) (lf 3277139)) (node (lf 88521223381137) (lf 14832738501) (lf 1957999) (lf 9663922192))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 122609976533143) (lf 141304358756543)) (node (lf 29139004497941) (lf 136901614280857) (lf 121510733455517) (lf 3457321)) (node (lf 1261021641035644936) (lf 125908377215173) (lf 1603336999258325028) (lf 3342685)) (node (lf 55528088969221) (lf 14966989007) (lf 1941681) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 15436677222) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 123709622493385) (lf 17249050849)) (node (lf 117108525670547) (lf 103915996946589) (lf 69825498701915) (lf 3408183)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 1892553) (lf 3408231)) (node (lf 100616656707719) (lf 123709085556937) (lf 1728691) (lf 16644276252)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 14295916691) (lf 8523833403)) (node (node (lf 43432789794823) (lf 139653010145376) (lf 43432789794823) (lf 43432789794823)) (lf 101716973625493) (lf 14967070931) (lf 3293453)) (node (lf 30238650343447) (lf 69823216672799) (lf 140202833862871) (lf 3342663)) (node (lf 103914654638221) (lf 1679437) (lf 1941613) (lf 3391869))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 972894631594852500) (lf 1153060609606910172)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 9076653869361651925142) (lf 68725987057693) (lf 3326235)) (node (lf 118207768879251) (lf 811075) (lf 9445746397716005191888) (lf 3473749)) (node (lf 88521156264080) (lf 14832738445) (lf 13503584176538449985582) (lf 9664552976))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (lf 46732801155093) (lf 1116994424628641944) (lf 123709890928797) (lf 3244331)) (node (lf 153933305774088) (lf 8412634141899923931268) (lf 130307497435301) (lf 3375457)) (node (lf 99517145063557) (lf 16040845519) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 110511187435657) (lf 16913072252) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 119311307448473) (lf 3195139)) (node (lf 117108525703317) (lf 851282596235411612) (lf 53332690001951) (lf 3522871)) (node (lf 50029859676187) (lf 8486466157489704943750) (lf 1876169) (lf 3539303)) (node (lf 26940786663461) (lf 123709085556881) (lf 16712130775) (lf 11274616862))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a460c3110661 0xb0a461c36709f6 0xafa15dc2bb0bde 0x185c32742c38502) (w 0x1122463c31f118b 0x177c21648c9881a 0x177c32748cb8c66 0x233e3d0876a919b)) (q (w 0x1ab434c87450899 0x13fc22648d182ba 0x1814292845a91a7 0x235e3d6874491ab) (w 0x1ab446cc7ad0de9 0x9d40ac82b111b7 0x1e843cf48dd81be 0x18cc470c76111bf))) (q (q (w 0x238e2d084bb0a5e 0x2b2472c12702b1 0x28e1ce809d0146 0x196c3308607064d) (w 0x17b42f8865a91cf 0x16a401d835e91d3 0x189431f843b087a 0xbac0c748eb883a)) (q (w 0x1ab20d1c1a3034e 0x23be22488ed91ae 0x23c632785e10561 0x1a4434a87b10dfa) (w 0x1122479c7490e9a 0x17c421e48f58bce 0xac247cc63f11ef 0x18fa47dc13304ea)))) (q (q (q (w 0xa2419448fd8c46 0x181422f428b8516 0x23fe3d687aa8653 0x23cc22449018f3a) (w 0x240e20681330a22 0x117622e85ed08c5 0x552231c51d06de 0xd6421f490581b2)) (q (w 0x17c4484c10d120f 0x179c06b82929217 0x234e09088d2921b 0x18fa487c66711f9) (w 0x152c2b349118bd6 0x1204244886e9227 0x21f423f888e922b 0x11f43e94915922a))) (q (q (w 0x245e48a87dd0fa2 0x2466244848710e5 0x246444e848510f9 0x1f4424187d69233) (w 0x1b023ebc9190fba 0x41421e46c18f42 0x1d143d687389237 0x1bb43cb86c2923b)) (q (w 0x1c22147c28f0332 0x1614440491f8f42 0x248e30985fb1243 0x14fa492c79b0e45) (w 0x188c32149278806 0x24ae3d6875e9253 0x24be299892d8f56 0x1e3e34c878f0bd1))))) (q (q (q (q (w 0xb4e16982d71079 0x24c6439847f1109 0x24c4242847b10dd 0x24ce3cb86ec9263) (w 0x1d2a02fc37500bd 0x1ba249ac77b0f1a 0x1e8439d493791b2 0x1d1249dc7611273)) (q (w 0x1d943b1492b9256 0x1baa49ec70f0ec7 0x2506196893f923e 0x1cf21b9c37308c1) (w 0x10cc36189438f2e 0xd4c21d46c38332 0x20d416c8844928b 0x188c32042d385a6))) (q (q (w 0x251e189864e85b3 0x24a24a4c7ad0e0d 0x1a9c09b49298cd6 0x252e46c87068d4f) (w 0xcb438589330531 0x253e1a98442929b 0x152237ac6f5055d 0x41444749518806)) (q (w 0x1a243554953908a 0x1aae34a86c48d13 0xe3c371875d0e51 0x17fc30946c58432) (w 0x255e43e887112ab 0xa924acc6010c25 0xdd400c495b850a 0x86434686e492bb)))) (q (q (q (w 0x257e20d843c8dcb 0x155a4b0c607057d 0xbec32149638bca 0x259e275843c92cb) (w 0x624b4c7a10dd5 0x191a435c83110d6 0x25b6276896b8b5a 0x1d044b7c7650de1)) (q (w 0x10c44b9c29512e3 0x11cc244889492eb 0x21f423a887092ef 0x1e3439f497792ee) (w 0x155c21889798ede 0x13a407b844292f7 0xbec152497d86a6 0x88a4c0c10b12ff))) (q (q (w 0x25243d549838646 0x1d024c2c3350f57 0xd0c4ae49878eca 0x26260dc880c92bb) (w 0x1dd24c5c59f0c8d 0x187432747758f5a 0x17b42fb82c0931b 0x264631284a4931f)) (q (w 0xb024c9c4e10a7d 0x179c21849958c0e 0x1b8e3718218932f 0x150a4ccc5fb0c25) (w 0x13944b2499b893a 0x10940c384a4933b 0x267e4668448830f 0x1ff63fe88050031)))))) (q (q (q (q (q (w 0xb02402c4bf0331 0xa044bf49a18c16 0x268e4a5833092ff 0x1e8a499c9330f45) (w 0x24cc31b49a58f2e 0x17e24d3c2991267 0x13a44a749a98936 0x26b603f816e9357)) (q (w 0x26be3e682cb0f9d 0x26bc16882d71081 0x1f4c168884a9083 0x26c618982ae935f) (w 0xaba4d9c7070661 0x26de18989b59346 0xcc448fc91f0f3d 0x1bac3d086d29373))) (q (q (w 0x26f607d81769377 0x26fe36a87970e15 0xa4a4e0c9330521 0x2f400c49c38bce) (w 0x10ec21e845f0076 0x126e20d849b0942 0x16f41c789250f0d 0x1d263cb87488b7b)) (q (w 0x271e22389c58f62 0x196a4e4c3190669 0x1e5c37c49cb8c46 0x1be632782af0f62) (w 0x1b7c4e6c7950d01 0xbe411149cf800a 0x1b563cb86d493a3 0x1c924e8c2f313a1)))) (q (q (q (w 0x27361c78005139a 0xa42470c8e10c6d 0x1e5439249d384ea 0x275e2ee855493ab) (w 0x111a4ecc281054d 0x1a6437a49db89fa 0x27762f282ae8deb 0x88a4efc275055d)) (q (w 0x29a4f0c2f505fa 0x7542ab425384a6 0x1a2e346868a93c7 0x1dac21685e30aa5) (w 0x17e2346c68f0e76 0x1d943a64287850e 0x14ba4f2c6fd0ed7 0x3d44ad49e78ebe))) (q (q (w 0x256e0ea820481eb 0x279a083c10712fd 0x10c234cc7450d32 0x18942fc49e78bc6) (w 0x12e4072842e93d3 0x24f649e833093d7 0x26e431b49ed8a5e 0x24fe49f833093df)) (q (w 0x27ce13a89f18526 0x88a470c8e10a5d 0x247c31a49f58c56 0x27e613a89b693ef) (w 0x1ada4fdc9e50565 0x3643f446b78d2e 0x250e4a187a28fd3 0x1d0431b85df085d))))) (q (q (q (q (w 0x1bc434886950f46 0x1a0400246958dda 0x1cf421746818d06 0xa4c3d185e70d22) (w 0x57a341c6950c6e 0x1a644ed46918d5e 0x1a40ae469989fa 0x1cf606f86828ddb)) (q (w 0x1b623a0c2810545 0x1a5c37f46d98d2e 0x1a5e34b86f28dff 0x2762379c9cf0431) (w 0x1a5414949cf8596 0x37c4ecc5e10d2b 0x27f625b873d8e7a 0x154a36fc6df0431))) (q (q (w 0x1c941c749ff8bba 0xbdc17882228e4b 0x280e48f86389403 0x1e7c21685df0c6d) (w 0x22fa39dc68f0e76 0xc9a45fc66d0ce6 0x1e843574a05843a 0x3643f64a078dd6)) (q (w 0x282e01c82a49413 0x26c2506c2330549 0x37c3f44a0f926e 0x284616587408fd3) (w 0xb0a509c70b0669 0x47c15a4a158596 0x28662f0864e942f 0x24e43574a1b9362)))) (q (q (q (w 0x19f433d8004943b 0x19f618f8a168cf7 0x1acc50fc78d0dad 0x288e476844a9443) (w 0x2896206812711ca 0x112a513c4b90a5d 0x16744fa49fb93f6 0x287650e815893eb)) (q (w 0x48c0ae4a29885e 0x1ac63cb86b09457 0x31c0ac4a2d8e16 0xc4415a4a2f822a) (w 0x80e0e682029463 0x276a519c6230cb9 0xc1c15a4a35881a 0x28e60908800946f))) (q (q (w 0x27ba3a2c9490e89 0x20224a4c6170626 0x1e7c3194a3b823e 0x36c0af4a3d8d1e) (w 0x29064d189de947f 0xa4c521c5e10c6d 0x1a3c375879f148b 0x1ad44b782928d1f)) (q (w 0x24ac299479f82b2 0x484403496f889a 0x1e9c3788a44948f 0x6160c2832a9493) (w 0x2062525c31f1205 0x1a52526c9df0622 0xc444ef469581ca 0x24fe49f8290949f))))))) (q (q (q (q (q (q (w 0x117a528c3190c9d 0xc644624a538836 0x9d418889b494ab 0xe3c4928758936b) (w 0xcda492c5170eb3 0x27942254a5784ce 0xad252dc2b714b3 0x8cc1814a5d9346)) (q (w 0xc0410e83048467 0xc1630b89468603 0x252c15a4a5f89fa 0x236c0ac4a61866a) (w 0x1e8437b8a4c91b7 0xd2422146eb8dd6 0x1e34359815c949b 0x106c21f46b38dae))) (q (q (w 0x1a5626286948daf 0x1552528c51114a1 0x1952531c2950bca 0x532532c5670bba) (w 0x1faa533c0150022 0x2f40884a6981b2 0x2556237895494d7 0xe22536c4c5085d)) (q (w 0x5fc3624a6f880a 0x11e43094a7182fa 0x86c10e832a94e7 0x24003814c94eb) (w 0x18d44d2876c829b 0x29de28e845a934b 0x282e1408a0b1421 0x29e6210851908b5)))) (q (q (q (w 0x182c0a3842308c1 0x29f60a3886a94f7 0x2476464891d085d 0x55a53fc0690f71) (w 0x78c15141578d6e 0xb02540c21d0506 0x1b12541c05b00ba 0xa9a542c5b90b76)) (q (w 0x2a1e08081770062 0x1bec32a85e1056d 0x1dec3cb878d0f62 0x1df42b542b78ef2) (w 0x296c3a685e50eca 0xfdc2a4474d8896 0x1db252dc4e10efb 0x161443d476d8f2e))) (q (q (w 0x2a2e4bc85529513 0x1902546c0250119 0x1e343bd4a8f8b3e 0x2a461f885468ef7) (w 0x2a4e1f8851d0a8d 0x26f254ac58510dd 0x1e343b749bd80fa 0x5d401781708edf)) (q (w 0xa941748232952f 0x17cc1524233854e 0x10c425380c70c86 0x2a3c2ac4a99885a) (w 0xaac15281cd0be6 0x2a6e2328a52951f 0x10fa54ec5a90c81 0x1a2c0024a9f820a))))) (q (q (q (q (w 0x6640448a708d17 0x7bc4554aa1832a 0x2a9628c845c9547 0xcaa553c51f08b9) (w 0xc944c14aa985d2 0x2aae26286369307 0xaf2556c21f0605 0xc9432e8aaf84aa)) (q (w 0xb02558c6070c46 0x94614082c304a2 0x15a2559c7ab0ca5 0x9445544ab58a96) (w 0x28341534ab78586 0xca628f8328941b 0x53e0048007029d 0xccc388c7130e21))) (q (q (w 0x2ae64c182c28667 0x112255dc4090161 0x27162888a51138a 0x2adc1524abd8c2e) (w 0x181c55c4abf8502 0x2b0630b86369573 0x2b0e1408ab113a1 0xa9c21f835703c5)) (q (w 0x2b1e02c82bc958b 0x10f23bcc7970ef1 0x103448e479789ba 0x2b26019843e923b) (w 0x1932367c7130d9d 0x185c5284acb8c2e 0x197c2e389f494a3 0xc1c32f4acd8cc6)))) (q (q (q (w 0x2b3e2f086150562 0xd441c789d50e2d 0x19842f5866293ab 0xd411a81e28cc3) (w 0x94e02a82528cc7 0x7e2331c1c50cc5 0x167431641f9838e 0x172e2cc85ca8b3b)) (q (w 0xdf21bfc34306fd 0xd1c2a6437d8686 0x109e1a28426868f 0xd7a1b1c34106c5) (w 0xd041b0435f8682 0x118e236846286c3 0x16d20fdc1c703f5 0x7140f1454d8b2e))) (q (q (w 0x7860e281e083c7 0x28520f2c1c503c9 0x163c2d345b58c02 0x16962c785a48b4f) (w 0x10620e1c1c304fd 0xce41a8427f867a 0xdae19d836a86a3 0x16fa1b6c33b06d9)) (q (w 0xce41a744198b22 0x16fe1658a0a869f 0x2a02316c1331461 0xe6c4754a0b8442) (w 0x126e1cd849a91d7 0x28a50ac5911509 0x1a1c00240a38026 0x19fe33f80048d0f)))))) (q (q (q (q (q (w 0xb2002c6850009 0x1b6c10c402d8d26 0x1a4e36e82188d0b 0x70a10cc6e10431) (w 0x1c0417341c38dce 0x1b6e390838e85cf 0xe3a36ec723071d 0x1ca41c746e18e4e)) (q (w 0xe3e395838e8dcf 0x125a13fc73704fd 0x1e442f444978ea2 0x17a63c985e88e03) (w 0x125a364c7ad0d91 0x1e8438044978f42 0xb63c6802c8e03 0x1b3235ac7650d69))) (q (q (w 0x1c4c36346cd8eca 0xb9e38982e68d8f 0x1a12389c7990e39 0x1e6436d46858f32) (w 0x19fe3cd867e8db7 0x1b72349c79b0d25 0x1e5438b46dd8f36 0x163c480048e2f)) (q (w 0x1b8210cc7890431 0x1d7434f46e18f12 0x1af63ae86bc8d3f 0x1cca38cc75d0e31) (w 0x1d743ad471d8eba 0x1a1e3ae86868e43 0x1afa373c75d0dcd 0x1c1435046bf8e0a)))) (q (q (q (w 0xe5e1cb80188d43 0x621a2c3450031 0xd0c00c43418682 0xe4e1c980188687) (w 0x621cdc39b0031 0x217400c470590ce 0x1c9e43080188e47 0x62394c86d0031)) (q (w 0x218c00c472b908e 0x5e00b839c8033 0xe72399c81f0739 0x4c1ce400d801a) (w 0xe7641687328027 0x1c120e5c1cb068d 0x208c39143479052 0x1c8e41287268e0b))) (q (q (w 0x1caa393c8330e51 0x209c00c4729903a 0x1cae1ca88ea8033 0x28a24dc5eb0935) (w 0x75453140a3800e 0x4c00683448e67 0x107c47485c50e6f 0x23ec4a5832c8ea3)) (q (w 0x258c148475b8622 0x148439b475d83aa 0x10742cb85ad0ea2 0x137421e88f9083e) (w 0x107c1ac83448b2f 0x1cde26e843d0886 0x1d4613c82770de5 0xa9c506803103c5))))) (q (q (q (q (w 0x25a4467875c8ecb 0x4c00b886a8ebb 0xd023c4c8b3001a 0x21aa3c6c141027a) (w 0xac209ec141027a 0xac23c8c3110266 0x1e563da87938dfe 0x18ac50683030549)) (q (w 0x260c4b043038be6 0x8a41d586c48f33 0x1e6e2aa85570b1e 0x272c32f8257064d) (w 0xc4442c43278c46 0x9d43c847a18632 0x207e1f8853e8f5b 0xc4442448258a42))) (q (q (w 0x21c3614827900e 0x1dbc2aa4087869a 0x47c40a482d8dde 0xe415148338562) (w 0x21765058283108f 0x2732430c715069d 0x1bca431c411081e 0x16d4424830f0232)) (q (w 0xcd40ac8307022a 0x208442d87110d6e 0x1c2c19b486790f2 0x218a436c15f0d62) (w 0x265c14948eb80ca 0x1a0a47dc9691272 0x11a4309468393b2 0x7c437949638bfe)))) (q (q (q (w 0x188c32f499783d6 0xa0c42e82a4939b 0x263627b898c90bb 0x57a4ecc5f108c1) (w 0x7bc55a4a0b81aa 0x2a0627c852e94c7 0x4ee09d80050d51 0x23ae217806711d5)) (q (w 0x37406681230d15 0x562091c15f02ba 0x1a2a542c119019a 0x48c568c06700ca) (w 0x24b42974123950a 0x12a427b898d125b 0x9ec08c82b0950b 0x7b40f486e50d16))) (q (q (w 0x82c10481d703a2 0x2b5613e82b095a7 0x2b445694ad78232 0x13dc2974ad195ae) (w 0x273256cc4a915a7 0x129c4c54adb8c0a 0x2b762548a809317 0x45e066811702b1)) (q (w 0x24e447f88cd085d 0x233629787610ebe 0x148c3c44adf894e 0x28cc56d83df15c3) (w 0x179c1584ae38c0a 0x1ab449c88d9085e 0x2b9608f81590d5e 0x190a573c3111029)))))))) (q (q (q (q (q (q (q (w 0xc6440a4ae98c4e 0x2bb6282881495d7 0x12e406c88eb10d9 0x1a9600286a490db) (w 0x272475c4ad15a5 0x3240ac4ad38776 0x1c4419b41198232 0x2bc60f7856a95df)) (q (w 0x14143294af38a96 0xdc41c44af5863e 0x13cc08a88f086e3 0x1e2257bc45b08c2) (w 0x42c21e4af9876e 0x190a57ec4eb15f7 0x188c16c8ae3077a 0x2bfe1b788d495c7))) (q (q (w 0xcd2580c4e71289 0x43421e4b0395d6 0x2c1e0648686960b 0x22e400680130e4d) (w 0x23c03c80b08e4f 0x2c26253842e811f 0x57218dc31b0c9d 0x117a08ec065023a)) (q (w 0x129c279843d145e 0x28be20d85350a66 0x14d2478c8ff11e1 0x18d445a4b0b896e) (w 0x18ca45ac58f0b2a 0x119c21e4b0d8b2a 0x186c31b4b0f8216 0x2c4e30286649623)))) (q (q (q (w 0x1e2258ac0c7087d 0x10f457f84d709d2 0x2c5e085841b08ce 0x193253ec14914f9) (w 0x10b258cc243048a 0xb7a58dc33d0672 0x2c7615582a90502 0x163c36d87810b4d)) (q (w 0x1562590c229163f 0x1b6c3964b238052 0x8a42d34b2587d6 0xd3c345871a964f) (w 0x117a594c3390052 0x272a595c41b08ce 0x164c2aa4b2d8cd2 0x2b6e3348ada8b27))) (q (q (w 0x71c2cc825513a1 0x2c362c78b0c8b33 0x1a362d0834b0d19 0x16841d089ff0c65) (w 0x3b635280ec93ff 0x2ad2352c0490ad5 0x57a122c2450482 0x218a597c06701ba)) (q (w 0x2c6c21784350696 0xf341e885669663 0x1a9602386a4879b 0x154a599c307055d) (w 0x75c5914b358a96 0xe341c583ea9647 0xea41d78558871b 0x33406484cc966f))))) (q (q (q (q (w 0x1c9437086810eaa 0xaa42f986429673 0x2c861d78b209677 0x2cf62ca85910c95) (w 0x2cfe186861f0c9d 0x6c22a9c3af0aa5 0xc2c1984b418302 0x47434086df1687)) (q (w 0x14cc1e4864a968b 0x163c2c94b478a02 0x2d2618683308b27 0xd02587c41b161d) (w 0x1945154b4b807a 0x2d3601382069457 0x2ee06680bb085d 0x3400b8013068d))) (q (q (w 0x2d3e1148638868f 0x2d4631186690c85 0x82a5a9c6b502b1 0x193a510c15f1442) (w 0x7145a54b55860e 0x15660e685589697 0xfac06686810e61 0x2c6c03280691662)) (q (w 0x124c2a886328e63 0x1a044318725085a 0x82c10480bb008e 0x2cbc586873102ba) (w 0xcd2249c3c71636 0x1a8439a4731862a 0x1cd61d3808d07d6 0x13ba58dc11f0565)))) (q (q (q (w 0x272a5abc43f076e 0x16bc16c4b598b8a 0x88a5aec2f916b7 0x5c1a14b5f90ba) (w 0xe841d288ca96c3 0x1b9c3c185a49197 0x47408b86f296c7 0x1c4435b8b43165e)) (q (w 0x2d9e130825b16cb 0x2c4446583c70d89 0x1ea429a852f15ba 0x96c5b387430ece) (w 0x1d9a56ec4b704c2 0x2da62978b6795de 0x171c4e84b6b896e 0x96c13086e296db))) (q (q (w 0x2dc63348b5c96df 0x2dce38388ff0c9d 0x42c21e846710f9 0x12fc44787f70836) (w 0x22545bac4a7096e 0x223c56e881496ef 0x21a4458882f162e 0x1b125bdc87d16f3)) (q (w 0x168430c83210a06 0x1c0c31c86370662 0x1c4446f8b110432 0x20bc29a87670ec2) (w 0x98412d88691162 0x2c4448f8b4296fb 0x2e06362892516ff 0x2e0e5c084f91029)))))) (q (q (q (q (q (w 0x2e1645e8b7b1129 0x21a4458882f1705 0x145c3908b6e9707 0xcc40cb81ab05ca) (w 0x18e43d487110d8e 0xf1c1c585a1074e 0x2e143fb8b830357 0x96c1308b7d078e)) (q (w 0x14d2172c8b1105e 0x242453e438b96ce 0x223c20d84671656 0x1ac436a89ff0926) (w 0x1c2c49c88cf11be 0x20bc43e83370e12 0xe2c27988950c16 0xb9645282e510aa))) (q (q (w 0x72c1c5c57710f9 0x2b74447841b0bf2 0x238419886150642 0xa0430588691166) (w 0x1c0c3b3871110aa 0x237c588825b0432 0x20bc458852f0ec2 0xcdc172889504c2)) (q (w 0xb9429787670e22 0x2c4448f8b488433 0xcd44df820885cb 0x185c57688e08643) (w 0x8665bb82190927 0x223c3fb8b1710f9 0x65228bc4b7097e 0x1af4343818301aa)))) (q (q (q (w 0x2c4431b8b6f0c32 0x237c4608a2b0232 0x1d8438886b70d8e 0x9ec17341198ece) (w 0x18dc34987a90612 0xfac30c84950e5e 0x14d41e381ab1702 0x21f45bc87f70232)) (q (w 0x225443488b1105e 0x98412d8267117a 0x2dec08c87f68357 0x22f428b81aa8233) (w 0x6ae45288950432 0x2e0449281e91635 0x18e42f086190b46 0x233c46f89ff0c6e))) (q (q (w 0xcdc383870911b2 0x20bc5b38535078e 0x22f428b88691162 0x86445281ab112a) (w 0x22c441781188357 0x2d9c28b852f10d2 0x22f40d585170a5e 0xb208cc219112a)) (q (w 0xe9c0eb80671646 0x28ac29a86810742 0x1adc3b6876315ae 0x1e8c3d287a70dfe) (w 0x1b142d086330f52 0xb612d82610dbe 0x18cc56885a1071d 0x1c2c46c88df0daa))))) (q (q (q (q (w 0xb419a87070e12 0xc4c30b850109ee 0x24b44a3402d85ca 0x46430b8b75005a) (w 0x21a4458882f0432 0x117a016c895114a 0x2b1208cc60b14fa 0x242414280f9141a)) (q (w 0xdd40a484608357 0xdbc57c42198c16 0x29ec21e843f0946 0x21ac0a380f9018a) (w 0x242414081190432 0xd4c1c442e58836 0x148c026878907f2 0x181457f845b08c2))) (q (q (w 0x197a173c3750836 0x188c3348b5d1306 0x125638883308743 0x260c5198b6d15c5) (w 0x22cc418866916ba 0xcc227bc60b1176 0x1a4e30f851796e6 0xcc2381c6c5061a)) (q (w 0x2cfc36247218e16 0x1db64e88b5e8e5f 0x16b42ed83b30c7d 0x148c292824d0f12) (w 0x1db42e389cb0cba 0x1814311866916ba 0x1e8e45d88b31062 0x1c0a390c6b10e41)))) (q (q (q (w 0x20ca381c26104b6 0x1ed44c086ff04e6 0x12b44c6888f0fee 0x22c441787030952) (w 0x22f418988bb10d2 0x1e8a381c1fd0f46 0x80a27bc4f705be 0x31c59c82a9008e)) (q (w 0x1b540ae815f165e 0x28b40af42038d62 0xb9623382e48f47 0x1adc38881171689) (w 0x2054130825b0ece 0x1e9643488b1105e 0x223c3b387111606 0x2d123d3c06705ca))) (q (q (w 0x187c32887b50e22 0x19c08b86810dbe 0xc64130825b00ca 0x1ab447f86528ca3) (w 0x20bc40a83190ca2 0xcd2328c8691162 0xf2432888339566 0x223c57587a70a66)) (q (w 0x984397465185ca 0x1c4447f833504b6 0x2c9429987670ebe 0x12a425a8aeb0ca2) (w 0x223c43488b1105e 0x4ea328c06905ca 0x10bc0ac83190822 0x24e43b386b7119a))))))) (q (q (q (q (q (q (w 0x205209dc52f0ec2 0x1e9e12d8261168a 0x2c0c41788691162 0x1c4435b813b019a) (w 0x194328852f0ece 0x2bb4434882f00ce 0x5440fe84f7117a 0x2154172888f005a)) (q (w 0x2cba09dc89510fa 0x19463b387a50d6e 0xc643298b650f69 0x194429983c9102a) (w 0x22c4417825b04c2 0x2bac419465190d2 0x2bbc3b385330792 0x1e96172888f0ca2))) (q (q (w 0x984592892f0e5d 0x2c0a492c26704b6 0xbec49282030e16 0x12a425a84b90fee) (w 0x22ec43488b1105e 0x1e9c57742038502 0x24e40ae8b2f0176 0x1d9c3b087110d6e)) (q (w 0x4ec3d282030a5e 0x215457682e5111e 0x22f443488b1105e 0x7f444a802d09ee) (w 0x56209dc87d02a2 0x31c40a811f0e42 0x119c20d84a7087a 0x182455189b08407)))) (q (q (q (w 0x23fc4a38af70bc2 0x14bc3b3875f0dfe 0x242443583750406 0x7f420d84670356) (w 0x1c0a0d5c3131062 0x6ac44784b50ca2 0x14cc1e4838e8407 0x1c3c35887630246)) (q (w 0x80c19a88330e16 0x21a4458882f096a 0xc4c0d5888f150a 0xc4c16f8aed13da) (w 0x22f443e813b055a 0x7f444a802d09ee 0x2364478402d82a2 0x298c1e7856a8247))) (q (q (w 0x1bca09dc1ef0a96 0xad413d827d063a 0x15520d5c11f1636 0x6ac0e882050452) (w 0x1ddc37f86d9119e 0xd9422e41ab8efe 0xfe43c44203822a 0x2b745b542e587de)) (q (w 0x16fa27bc505063b 0x126c1a1859d05da 0x116c2fc8149028e 0x11a4339866d08be) (w 0xa042ff89630836 0x2d0c433449b8596 0x89459887430e22 0x16fc15281e3018e))))) (q (q (q (q (w 0xa0443c88210e82 0x2b32328c8750596 0x1bce50082f7064a 0x1fb449c868d10d9) (w 0x194419b86f30e12 0x2dac44085030cda 0x7f425b8add09ee 0x21e4410806500ce)) (q (w 0x21d442d887b1046 0x31c56f86468ca3 0x16fc15281e3046e 0x1bce16582810e82) (w 0x1c2c06c86b102b1 0x2adc19887ed022a 0x141418c86f305f6 0x21fc33983a11102))) (q (q (w 0x208c0fe88070ca2 0x126c43782cb10f6 0x208c2ff85750396 0xbb442e465190f6) (w 0x72c2fc84a10b3a 0x106c339866d0aea 0x29d2176c5ff12c6 0x16d4128876d16ba)) (q (w 0x21fc339861308a6 0x20842ff8807063a 0x13cc42d882310f2 0xb2c32882ed10de) (w 0x19460fe887b0502 0x10f421f83b706bd 0x1db600480f90e07 0x52a3d2c9b91581)))) (q (q (q (w 0x117c22d805b0eda 0x1e9e2ff841b08d2 0x1c9456785a10c65 0x19b434088d911be) (w 0x220406687070e12 0x2b9419a84f90a06 0x12dc56e831d09ee 0x47c42d88791042)) (q (w 0x7bc0d58a628a07 0x16dc2e088770a96 0x216c43c88211396 0x219e00b87049067) (w 0x1bfc19a82010cf9 0xf24592486d8e22 0x14bc2998af5096a 0x2a1443687670f6a))) (q (q (w 0x19cc41988810a0a 0x201c413850310fe 0x21e4034806500ce 0x14ba281c84910b6) (w 0x140c4374833878e 0xb42ff81510f4e 0xe8c1f5450390ea 0x1c4c517852f0e5a)) (q (w 0x1bf41b586b50ec6 0x6ac15a856b0276 0x15d443b854b03de 0x216c43c88210bfe) (w 0x1940338469023e 0x25943f641ab80d2 0x219a1b5c4a70972 0x2594276800d0026)))))) (q (q (q (q (q (w 0xdac57280d90fda 0x21ec31185230a4a 0x251c30a836a8e27 0x21b43b387b50a5e) (w 0x21fc33987131102 0x209c0d5886f063a 0x216c43c8821100e 0x194428184f31092)) (q (w 0x126a0d5c875005a 0xb2c17685750396 0x5240fd42ed8502 0x198416182bd0b8e) (w 0x1ac40af449b8502 0xcd4506870b018e 0x2b7424d83071306 0x19b41d0887f0aea))) (q (q (w 0x21e441085ff03fa 0xa0442d887b1046 0x1ac448243a18596 0xcc43f681150e16) (w 0x19cc37982fb156e 0x141418c84f710fe 0x17fc40383a11102 0xb2c42d88791042)) (q (w 0x208c43d82ed10de 0x189c19543a183fa 0x17e42da82510c46 0x15d422884530396) (w 0xc7443f86730c26 0x21bc40383a109e6 0x212414082cb05da 0x21e4411887b10b6)))) (q (q (q (w 0xbb62ff81fd1042 0x57218ec72102bd 0x16fc0f1432b8e42 0xcd21d0c2cb0e82) (w 0x16bc32044518f46 0x52a229c22313a2 0x126e22f845b00b6 0x47408b8b2f0d01)) (q (w 0x13de30b88e0823b 0x12fc47045038a0a 0xedc006835e8b7f 0xb2328c43d087e) (w 0x2222176c1ab05da 0x1bfc3bf46f38aea 0x1c8625f89ee8e27 0x23323d1c9f70661))) (q (q (w 0x20423d3c4b901b2 0x1bd436848678aea 0x22e400b872690db 0x236447f8a1a8e4f) (w 0x106c234843c90f7 0x21ee43d89b29113 0xcaa45cc57510ed 0x185c390432b823e)) (q (w 0x201c188832a91e3 0x19cc17d896c8657 0x6ac19582ec920b 0xbb633382d88357) (w 0x14d2195c4b70a5d 0x12fc29743e987d2 0x24b625b8856924b 0x24be1b7837516c1))))) (q (q (q (q (w 0x251e30b83130e41 0x260638388d90561 0x1c844d8c3310bc2 0x26fe20d89089373) (w 0xcda4f7ca03066d 0xc4c091491f923e 0x27de3588a128247 0x29820e5c59b0395)) (q (w 0x7bc190459b83de 0x24ee49d842e93ff 0x211c1524a038a5e 0xb62c2802c908f) (w 0xfec1c441ab8356 0x1172509c07906aa 0xd1250dc3750292 0x185c3254a2b8846))) (q (q (w 0x16b427388fc945b 0xb2c56183a0945f 0x6ae0d588709547 0x2a8c32082371421) (w 0xb2c33386231586 0xb601681aa9547 0xd7a0d5c25f0e61 0xf3429947318772)) (q (w 0x1dc44c3842c879b 0x20ce41985349567 0x159e1e483c50acd 0x99419b43cd879a) (w 0x2b162a587f2956f 0x14ba567c52308b5 0x47c51841ad835a 0xd3406e84349463)))) (q (q (q (w 0x2b461ed837c886b 0x11d4309456f8ade 0xc4c1984ad78bfe 0x2b7e1f6854695bb) (w 0x2662571c6750c25 0x4040bb49998cde 0x181c5194ae580fa 0x2bd633b863e95df)) (q (w 0x18045714af78b52 0x13742214af9890e 0x15be2b7865a9607 0x266258bc05106f9) (w 0x13c0b94b1b890e 0x177c2244b238582 0x14bc49584489657 0x2ce60a2845e9257))) (q (q (w 0x5da1d6c3ad0331 0x19cc3094b3f80ea 0x5144c78460968b 0x2d7e27f892a96bb) (w 0x117c5b0c3d906f9 0x17fc211846116cb 0x18408a817296cf 0x2db6253892a96d7)) (q (w 0x2dd601e855d03c5 0x2dde0b8804d02ed 0x2de647085df1255 0x1c5633d871506a1) (w 0x2dee1538a0d03c5 0x2aba5bec4ff0a65 0x106c2304aaf84ae 0x180456385b49703))))))))) (q (q (q (q (q (q (q (q (w 0x1640fd4ac78502 0x2e160f382ba9707 0x10ea5c3c9350ad5 0x2abc4fa4b898836) (w 0x27d64c186610cbe 0x257a557ca0d16e9 0x13743234b7588ca 0x2e360a48b809717)) (q (w 0x24aa5c7c54b0aa9 0x2e4625584f50826 0x151a5a7cb4f066d 0x2e562368b938806) (w 0xa4a5cbc1270895 0x2d4c3784b9984ea 0x10ec01d843c96a7 0x2e7626289489737))) (q (q (w 0xaac15282851695 0x2e8606b8158973f 0x14fa5d1c3110669 0xc4c4794ba58cf2) (w 0x13f45134ba789fa 0x2ea60998b5e944f 0x14fa48dc47b1235 0x110a5d5c40308da)) (q (w 0x15125d6c10906b2 0x13143d24baf8812 0x180c2e0865a9763 0x26e04d81a29767) (w 0x2ed62e285210cc1 0x11825dbc0e50525 0xce44f14bb98c12 0x18241b9433f867e)))) (q (q (q (w 0x157e2af844086e7 0x19125ddc357087d 0x1e4c3a74bbd89d6 0x2efe33a899c8f27) (w 0x11821f9c3f30a8d 0x117a5e0c45f07b2 0xa4a5e1c5ff08d2 0x14a25e2c78f0dd2)) (q (w 0x10fa5e3c46107b2 0x10f25e4c43d076e 0x1dbc2ab4b5796ae 0x14945e14bcb8dde) (w 0x26064c08330979b 0x2f4613a8bcf8622 0x110a5e9c2670669 0x16c22f4bd589b6))) (q (q (w 0xde422e4bd788b6 0x106c2348bd686f3 0xc444d14bd98bfe 0x2f7636686fc97b7) (w 0xac25efc05908c1 0xd7a5f0c2750626 0xa925f1c5a90b5a 0x2a7c22185f70c76)) (q (w 0x2c025f2c47f020a 0x259a5f3c41b08ce 0x17143304be981fe 0x17ac2f88bd697d7) (w 0x6c45ee82b097db 0x128e251899a97bb 0x3c414284230189 0x147c29f499b827e))))) (q (q (q (q (w 0x2fc620f843c97df 0xde2126c24d0bb5 0x2fce28e83798286 0x2fd628d86290949) (w 0x18fa5fbc42117ad 0x108c1b945d58baa 0x2fe6040876486e7 0x2c25fdc0ff1111)) (q (w 0x2a725fec401012e 0x216a54ec62305f6 0x30064348bff8b0a 0x5ba2c6c1fd0b19) (w 0x13fc2974c0380e6 0x301e1be845a980b 0x257e082846b12bd 0xb121abc3571711))) (q (q (w 0x108422f4b89860e 0x302e03981749813 0x5c2591c1411645 0x182c1624c0d8372) (w 0x16a4334863e981f 0x199c30945a98c46 0x304e26e843a9823 0x2d7260ac105054d)) (q (w 0x2d76305804f00a2 0x294a60bc3950a51 0x2fe40b94a538c16 0x2d662908b5897f3) (w 0x1c8a60cc0790711 0x2234009800d002e 0x117c1bd8a2a8e47 0xd8a446c60908ba)))) (q (q (q (w 0xe3a515c03b0872 0xa9a60dc3af091e 0x307614082cb0216 0x307e06980e70d15) (w 0x2bba39dc4b70e75 0xba41114aef9306 0x3086321863f0476 0x2b3a3a8c7510525)) (q (w 0x1172567c6050842 0x2512611c14508e2 0x8ac31c494589b6 0x309646f89690522) (w 0x309e37e876b1191 0x2944614c4950f69 0x12dc4954c2b8632 0x19e44aa4c2d881a))) (q (q (w 0x20862c28820985f 0x1146034826708a1 0x26fa410c821105d 0x147c611482f88ce) (w 0x242623f8908937f 0xb62466c5051199 0x17dc1534c318b5a 0x30d60fe82de9867)) (q (w 0x2eee20d84671775 0x17062e086031465 0x2b5a13fc6e104fd 0x11bc4cc460385ae) (w 0x2546242895095af 0x2be261bc6970521 0x17c42204af985a2 0x29360638a4c9873)))))) (q (q (q (q (q (w 0xcc261dc3d70a91 0xe8c2664c3d8632 0x100c23b8548987f 0xf142ef89da9883) (w 0x25c42174b47968e 0x185c3d486369887 0x2c561a48b14988b 0x191a1b9c13f06e5)) (q (w 0x10242a34c478b5e 0x11943cb4c49837a 0xedc51547978836 0x2b1e1658ac69457) (w 0x17025e1c41b1785 0x17ec60845c18cd2 0xd5e23383569823 0x20921b9c47306e5))) (q (q (w 0x106c5e648258ce2 0x2e363058b8c979b 0x306a54ec6691539 0x13543954c1b8b1e) (w 0x1cde23b87368e57 0x1a32181c6230605 0x3c5b3468d8982 0x165e338859696cf)) (q (w 0x21a173c46705cd 0x181c4fa408781c6 0x1db620f876c93eb 0xe3a465c4c11195) (w 0x278a625c4a9096a 0x35458349e38a96 0x17c42af40d59042 0x13ac32186471676)))) (q (q (q (w 0x78a2afc10b05f6 0x1104152803d041e 0x191c2f885f3046e 0x42c17d89651676) (w 0x29fc3e8420f89d6 0x2c1e13a8c368883 0x914123886d0409 0x1a1a122ca6303de)) (q (w 0xacc01486a50166 0x233c46c82950aae 0x9d436986d112d2 0x7bc0ea854b1802) (w 0x10442f442479042 0x2c9c343834f0c32 0x15543cd80230756 0x10c58387730aae))) (q (q (w 0x1e041238207040a 0x300437186850e32 0x152c0f7856b0276 0x16440ea8275048a) (w 0x17a2122c82114c6 0x17a2123c621082e 0x1c5c30d834f10c6 0x20841d58725163e)) (q (w 0x19ec2078860882f 0x105c31082470bd2 0x15541d58229048a 0x300458387730aae) (w 0x81453185910276 0x7bc2b582070086 0xa52123c8210a96 0x194103441783b6))))) (q (q (q (q (w 0x208438a45e983e2 0x1b463388bae8c43 0x10bc38ac9710531 0x1e6e31f8717894e) (w 0x78c0d28009031d 0x13644b2418f8cc6 0xee432341a58c4a 0x218e165895890c3)) (q (w 0x17bc54f8aaf1829 0xb5c08286130bda 0x10142a4486d8902 0x2abe5e5829492b3) (w 0x564476c8ed1191 0x18dc4a18a6c963f 0x15a2593c5e10bce 0x15741af49dd93ba))) (q (q (w 0x228c1a3455d807a 0x16bc17c8646868f 0x1344270834685f3 0x8ec6108acc975f) (w 0xd1c28d89cb0b8e 0x2ebc494863f0b5a 0x188c41488a316b2 0x100c23b853e868f)) (q (w 0x147c2388c489053 0x24a608d84489147 0x2ebe00780070225 0x2f2e096827d0565) (w 0x208433d86a301d1 0x2cfe0808b3e81d3 0x30de09f80f102e1 0x225e28284ff112d)))) (q (q (q (w 0x225c40584fd1031 0x206611585a69017 0x272a44bcc3b0a85 0x4d40744c3b8cce) (w 0x304a626c127025a 0x11c09c4c4f88ca 0x117209cc2b1055e 0x117202cc05900ba)) (q (w 0xad2628c04d00a2 0x3062629c31f0266 0x14242244c1986b2 0x1c7c1b64c558242) (w 0x14cc1d1852e86db 0x1c7e4108a708747 0x2852538c8211541 0x20844cb4a159042))) (q (q (w 0x19ee410867a932f 0x19fa002c8210009 0x2084345467f9042 0x1a0641086808d17) (w 0x1b8a343c8210d0d 0x208437246e39042 0x1b7e41086de8dcb 0x2cc2342c8210d09)) (q (w 0x20843974aa19042 0x1b1641086c48e5f 0x472598c82116dd 0x2084076411d9042) (w 0x2ca64108b2881db 0x307a3a8c8210ea1 0x17fc5a248219042 0x1f74235889496df))))))) (q (q (q (q (q (q (w 0x11a424087d4983f 0x11d43e947d5983e 0x3ec43548839106 0x28644f84c1f81de) (w 0x1d5262bc3190a0a 0x11434546e18dc2 0x64c06781b10366 0x1140d9475581c2)) (q (w 0x20840c080458362 0x1d4c3aa8c3f01a6 0xf241c786db0d7e 0x164429785330746) (w 0x1c3c3b187070d92 0xf2624c85288363 0x1b12294c6870dc5 0x1122132cb2504ca))) (q (q (w 0x1f5444145918262 0xcc460081b08d7f 0x2634327861f18ae 0x141418c8653118a) (w 0x169a0d8c3191852 0x152c4f185550756 0x19ec34d475583aa 0x220e2fd8c3a8d37)) (q (w 0x2c7a614c46f15c5 0x1a2c1c74c3b824e 0x2cc02483c5187f 0x232429680290696) (w 0x1d8c217842d088e 0x1ec43d989390e92 0x14b627e840d0f5e 0x1dd415985e50ad1)))) (q (q (q (w 0x182c0a3845e98af 0xedc4304c598846 0x316e0ea829490c3 0x18fa62ec5a10d89) (w 0x35c3f74c5f8be6 0xb241284c6181be 0x50c628816e98c7 0x294e0a28a5298cb)) (q (w 0x132636d87530991 0x1b6e446837d08b9 0x2c7a33fc67f0d4d 0x87c17f46a78242) (w 0x11cc4d647538436 0x3a605980e8911b 0x26b627d84f50e49 0x25a426280e51489))) (q (q (w 0x18045a24a4591be 0x40c23f8442968b 0x49c158435986b2 0x7541054c6784ea) (w 0x31ae0f789de98d3 0x285250bc1ef142d 0x31b632688c50a16 0x17fc5ec841b180d)) (q (w 0xaf45c182be98df 0xdb6345836c9707 0x2fe01d80bf0685 0x31c627e8ba70899) (w 0x2e6a627c41b189d 0x117a639c4dd0836 0x4ac345498f931e 0x20864108c1a98eb))))) (q (q (q (q (w 0x31de13b8279132d 0x22ca035c69b00d5 0xccc3a7469b9512 0x118458b816e9167) (w 0x2c5e02e8bde9513 0x319a5efc05d06f9 0x41415249a39346 0x23d43ca865298cf)) (q (w 0x13f40938313174e 0x23d42b286f898f3 0x31e427e8ba718e2 0x28522b2c1270626) (w 0xd7c21d4c718956 0x31ee206842c98f3 0x16263ec0df11f5 0x23d43ca405989e6))) (q (q (w 0x49c18288f30f2b 0x24f42994c7f8626 0x24dc148493d89e6 0x32060ea827518d6) (w 0x27fa641c1d50521 0x15c1be49ff8626 0x321613d82ae80af 0x140628085b90c95)) (q (w 0x15aa643c6850f01 0x9841054c89932e 0xd342ab4c8b83a2 0x10142a041d783ae) (w 0x1b7c0f68680880b 0x46c092868a991b 0xc5c18686e2991f 0x324e2ee85689923)))) (q (q (q (w 0x13fc09988f50f21 0xfa625d83e8992b 0x325e19781ff13bd 0x1aa264cc10302e5) (w 0x1b1209cc139000a 0x2c1a0d5c1ab07ce 0x179c4f546a983aa 0x2c1e34b8939176e)) (q (w 0x56a64dc0e70d01 0x112a64ec065024a 0x327e647868b06d2 0x10b24cec6771339) (w 0x5722a9c34b0aa6 0x18d2650c12500ca 0x323c6254ca38b46 0x12e0258206994b))) (q (q (w 0xa62653c2610dbd 0xf142994ca983aa 0x32b60ec82989957 0x2542645cc8b1921) (w 0x2cc41964caf8cee 0x32ce13d86e29963 0x25fe07e82c912fd 0x1b1265ac2c91329)) (q (w 0xafa65bc36703d6 0x2d562f5861516aa 0x191c59d859f0ab1 0x2d3600f8b4c8ab3) (w 0x1b7a65ac2811969 0x73c14c425d84ba 0xc6e30f831a9973 0x193c1e7861d071d)))))) (q (q (q (q (q (w 0x6e44a843cf8ca6 0x32f630382c49977 0x32fe26084af0e49 0x81a12ec26304b9) (w 0x1b7c12e824100d6 0x1b7a035cc010d02 0x812120c30b062a 0x976600899700d6)) (q (w 0x10bc21883a90c41 0x18862f0863284c7 0x32ea660c4851725 0x10c0254cc389ca) (w 0x11c02082068097 0x312025c04b0896 0x265c2b44185830a 0x2cdc24784ca8ad3))) (q (q (w 0x2cde0f7856c8997 0x88a096c12d15a9 0x1a6c05142238d36 0x278634d89e08147) (w 0x260a500c69b1401 0x1a6c4e849838d36 0x2b0e34d8ac293a3 0x1e6255cc69b1571)) (q (w 0x1a6c00647998d36 0x4e34d8012801b 0x114a00bc69b002d 0x1a6c32844538d36) (w 0x2a8e34d8aa28ca3 0x27d2497c69b125d 0x1a6c61049f58d36 0x1a6e34d8aee95ab)))) (q (q (q (w 0x2ce60080b30cfd 0x249a187c30f0dc5 0x5c39449278cd6 0x7141534729801a) (w 0xa0c1934aef8392 0x10c2254c218bde 0x18dc2f082908087 0x331e2e389d0998b)) (q (w 0x4c00680170ff9 0x33262a585568ffb 0x1fa43e280e50f99 0x1fa606f87d88f9b) (w 0xb024c4c9890fc5 0x2b52533c1c714ce 0x4840ac4ccb864a 0x2e860908ba0999b))) (q (q (w 0xdfc1ec83db0cb5 0x28cc1ef852687b3 0x16bc47e4527939a 0x1f9c4bf883491fb) (w 0x19a447e4835906e 0x29a653487ce999f 0x7240e389951039 0x125e30c8496903b)) (q (w 0xa42131c02b04c5 0x89c19b499583b2 0x1ca60098728844f 0xe8c64783c5071d) (w 0x13f406e853315b2 0x12146014cd18676 0x33406e868a9807 0x24e42a5855299a7))))) (q (q (q (q (w 0xfc42a24cd5919e 0x2c6658c832e99af 0x20c266cc2370445 0x7160e2881b139e) (w 0x206e3fb80d90fb9 0x336e0dc848702e1 0x1f8266ec4ff1029 0x1f8a66fc7fb01b2)) (q (w 0x111a3f1c7c701b2 0x1dac3b188c919a2 0xd541c44cd1881a 0x48455e435587ee) (w 0x3386288881487ef 0x103451384b91275 0x161c2c4887c9277 0xb3c163884499c7))) (q (q (w 0x33962698788858f 0x148428d84e30f11 0x2e1e5c38b9699cf 0x20525cbcb5f1029) (w 0x28745364ce99752 0x29b62048548943b 0x17242ed4ceb8cee 0x233c2a983ce99db)) (q (w 0x1d842ee868b1272 0x14b434c864f01c6 0x24ec5138a8509fa 0x14b625c840d0626) (w 0x154e27e8ba71191 0x129c25c89650fed 0x33c6099881499df 0x33c425b840d172d)))) (q (q (q (w 0x33ce27f8806972f 0x14ba296c1350a59 0x2a62679c76119e6 0x155a4bcca8f12f2) (w 0x34429645579566 0x55c3a7452d9256 0x25e617d897882af 0x13f420684b90a59)) (q (w 0x2a3e18b88c48a5b 0x2a6618989031019 0x2ace26984e3002d 0x2052216ca8b0859) (w 0x2154481c3131206 0x27de4fb815c9517 0x1dac3bd87b314c9 0x14342dc84470e96))) (q (q (w 0x48440a474b86ce 0x33962718ce494cb 0x33d628d85210f11 0x2c624bcc0fd12f1) (w 0x45455e4b19862e 0x33de47a8292957b 0x33e647d86af02b5 0xd0a67dc3f7100d)) (q (w 0x13fc3534cfd9506 0x130425786c499ff 0x321e64385a49a03 0x2406560890114bd) (w 0x1e22681c3fd0a91 0x25a45db4d058a36 0x237618888dc9a0f 0x30fe1b48367187d)))))))) (q (q (q (q (q (q (q (w 0x1bda481c9031179 0x23c3e04d079a0e 0x13fc61387909a13 0x342e3c88814984f) (w 0x2322613c133184d 0x10c0ad47938f26 0x10e09286af0e8e 0x10c4217834d1949)) (q (w 0x179414b415b881a 0x13843c4429792f6 0x25c414b4ca589a2 0xda44fd42978862) (w 0x1f5c52d497183ea 0x205252dc89d10fa 0x343e45e8d0d8362 0x1a9a187c309061d))) (q (q (w 0x98c14c4d118a22 0x98e4b4893911f6 0x25c2689c775048d 0x25cc2174971826a) (w 0x1bc44c389ea92e7 0x345e2be884e9a2b 0x1dcc3b486d91a25 0x9d42a581d50aaa)) (q (w 0x19741ef89cc9a27 0x25a465443df8c46 0x346e2f2897a9a33 0x1cca0abc1571191) (w 0x1d0c39f86970ede 0x27ac56285549a3b 0x167c3778d1d0ede 0x27ae0ea879b0532)))) (q (q (q (w 0x1d3c562c6970531 0x34860ea8d1f9192 0x212268acd150531 0x20e2691c84d0906) (w 0x210a692c7cb0912 0x310c20b4d278b0a 0x12643c4441781ce 0xd3468d84168933)) (q (w 0x1cc435441781ce 0x1dec0eb82469887 0x1bdc37d88cf143e 0x346e13a81d50a96) (w 0x22e0cc808b14e1 0x233c217898b0e65 0x1c12399c9691272 0x29c600b800d0026))) (q (q (w 0x2052694ca070531 0x15d41c54d2b9a22 0x3004655815a9a5b 0x261c3b189db167a) (w 0x1ba437888d711fe 0x75406f8299163e 0x20520adc4fd081a 0x1f46214b3d999a)) (q (w 0x105c68988489887 0x16bc2e684a70d36 0x188c17686430b3e 0x21d443b888103aa) (w 0x105e33985851046 0x32ae4408483113d 0x105a697c4831135 0x105e6938d2d081a))))) (q (q (q (q (w 0x2ca698c0df1405 0x12c464842f0362 0x1dc436c88d7130e 0x13f469887730ed2) (w 0x1a5c65448c9881a 0x10342178d318e86 0x9dc2944d3381be 0x1a5c3c78cb904f2)) (q (w 0x88c3b98769047e 0x16bc30a86270aaa 0x190c021834d0b3e 0x1c5c399897b0c8e) (w 0x1e3e0d888068e2f 0x2be43e880df0e2d 0x7542a5878f10e6 0x208c42d887510ee))) (q (q (w 0x34b4206858510f2 0x31aa38bc4170ce6 0x212465cc3131a36 0x1c5c2c2887510ee) (w 0xf3a20bc4171a5a 0x1a1c36c88ff1916 0x3340928c8f02a6 0xd341a587670ebe)) (q (w 0x14bc501892b0d32 0x190c2cf84a7085a 0x54e27e840d0c82 0x141e782e30385) (w 0x323c66a870111fe 0x1d7c06680dd024a 0x280c49586990ec2 0x13f42a5840d0a5e)))) (q (q (q (w 0xb8e20b8d268387 0x278417e85c70d35 0x1fb407289ea85fb 0x21d4440862305fa) (w 0x19cc20685851046 0x105e6978876879f 0x1bbc2cf876f171d 0x19060ea82990f36)) (q (w 0x105c32083471131 0x32ac3eb862301be 0x188c32043478ce6 0x21d443b888101be) (w 0x248c16885850fa2 0x34b420683cf068e 0xd1e30082e30ce6 0x12d42548c3f13b5))) (q (q (w 0x10343b488c911ae 0x201a1e7c0d301ce 0x21d2254c1b10b0a 0xc1c4a647178b0a) (w 0x132c6908115058a 0x8940f382ff0322 0x1e145988755040a 0x327c2c986870eae)) (q (w 0x10c13c82771a66 0x2f1446b8a1f0ede 0x1bbc4b48339069a 0x17cc30a86270dd2) (w 0x152c320829912f6 0x37c317840d03aa 0x21d424188988087 0x18043eb84170086)))))) (q (q (q (q (q (w 0x21dc02187d083cf 0x184c2c282d110ea 0x18041a384a903ce 0x10e17186731a5a) (w 0x9d468d8791100d 0x161443a88771092 0x8160d8881083cf 0x10e696804303cd)) (q (w 0xcc40f3c7ab1431 0xb8e189887a844b 0x197a021c0431a4d 0x1a6c4c185c50932) (w 0xb6432185af0b5a 0x181c33486231062 0x2e3c4c5842e868f 0x1bbc378876f130e))) (q (q (w 0x19a40ea840d0532 0x12662e6869a882f 0x3452254c043068d 0x12a417e87f701ca) (w 0x22940ea8831081a 0x12a63348043108a 0x37c66687330d5d 0x39420b44cb881a)) (q (w 0x132c3ee8cc30fee 0x227440a887d0cd2 0x3943204417917a 0x12a420b82fd0fee) (w 0x103445e86230cd2 0x34b445588451062 0x276a20bc043114a 0x2cc02486a5126a)))) (q (q (q (w 0x12a656287728167 0x3943ee8cc30fed 0x34643a344cb81be 0x187459083368c83) (w 0x1c245e28973171e 0x1bbc4b482790ede 0x1240d882990cfe 0x18bc32089db1186)) (q (w 0x10340ea897b069a 0x75468f815b0a96 0x10ac495415b89fa 0xf3c0d889e30166) (w 0x13f40ad80df01ce 0x22c42068677113a 0x2ce2a581d510d2 0xc643e082671299))) (q (q (w 0x1f746578815037a 0x261c21784a71a56 0x21f420682990de2 0x105c686889d03aa) (w 0x132c0218845114a 0x105c0598d0d113a 0x229443e8845055a 0x2ce69680431156)) (q (w 0x215413a8d1b1a15 0x211445288ab0166 0x15f4021cd2d0086 0x56e2bf887c8167) (w 0x1912021c0430166 0x1ffa059c62509b2 0x161441c43cf99fe 0x132e68887fe882f))))) (q (q (q (q (w 0x10c20bc4171079 0x12662d784988087 0x193c325830d1429 0x180416886128c83) (w 0x1a960348a208c9f 0x12e36987470095 0x55a399c40d1405 0x11220abc12500ca)) (q (w 0x9dc362475593ca 0x121c0dc85488eaf 0xba617482fe8f37 0x150a17fc275176d) (w 0x79c4f848239a0a 0x21ee4a0829283cf 0x30a201bc03715a5 0x11ac52948c98bfe))) (q (q (w 0x25ce2328c72926b 0x228a4c5c66b16b1 0x104c62a48a38ce2 0x27ae2348c6e93cb) (w 0x19fa4c7c60b131d 0x3004074467f9802 0xdb619d836c81d3 0xbf20e4c1c914cd)) (q (w 0x174c24c42fd8cd2 0x28862628b268933 0x30824eac33913a9 0xcec61f4a538502) (w 0x237608f88dc94cf 0x91a562c5f316a9 0xcec65b424783aa 0x3d617d80f495a7)))) (q (q (q (w 0x156c5cd858506bd 0x11e42f6843b0772 0x29cc2f584dd0c7e 0x157c107455b8cea) (w 0x157e0908b5e841f 0x2c6a590c4a71451 0x2c8456a4b2785ae 0x2d662418ae296ab)) (q (w 0x71440e81630391 0x16cc1764163855a 0x58c5518ac31306 0x199c6088ab11706) (w 0xa0430082cb051a 0x15d402184451242 0x7162798c3a82c7 0x28a20e4ccff1001))) (q (q (w 0x20022d9c40d1472 0x129c49384f30d4e 0x7244268d230b66 0x16ce14688411092) (w 0x220c4e6825716a9 0x10344158c3b09e6 0x49c33386230bf6 0x273446c8a36903b)) (q (w 0x30ec0ac84f30d5a 0x16dc441482b824e 0x7bc415488389e6 0x207640e85fb0cce) (w 0x71624181c5124d 0x1f1a241c81d0b65 0x1ce437f88d7192a 0x25943e245b38e86))))))) (q (q (q (q (q (q (w 0x10ba3e2c4a70972 0x199c3e2840d0b66 0x16143e845b38c46 0x348a241c4830f8b) (w 0x1f5a0e4c7cf0392 0x30440e4881d0b66 0x2c840e241c98906 0x1f2c09383cf1076)) (q (w 0x10340e48839106e 0x10c2ba81631242 0x1bfc3168806838b 0x103421781ef0e86) (w 0x3494424836b10ee 0xb5c60889190912 0x199c31181c502a2 0x10c2ba81631242))) (q (q (w 0x1f64593889882c7 0x14cc1e2836c838b 0x1d243b18b2f146a 0x1ed43d887b30d6e) (w 0x2b43df41c989fa 0xe8c2998a6707ca 0x1d243b18b2f146a 0x1ec43d981c90d6e)) (q (w 0x109c2fc8ac50f6a 0x198c11782370166 0x13f422281cb0742 0xc1c5428055009e) (w 0x71c4e887410b6a 0x10a40a8800f0222 0x7ec0038649157e 0xb2c12882810582)))) (q (q (q (w 0xc1c228857d0c02 0x2c7c08a811b0b6a 0x1fb202ac4fd02ae 0x1f144bf85851276) (w 0x2d64406405580aa 0x15440386010596 0x1f5c5a240b39a22 0xb2c2ba80550166)) (q (w 0x212202ac1630086 0x292c40340b38b0a 0x16140b180550166 0x2be449d883a80ab) (w 0x1ffa088c837106a 0x132c3e581111496 0x58c021828d00aa 0x4461658b4480ab))) (q (q (w 0x91a02acce300a9 0x15aa0abc775143e 0x34ac45e416394ce 0x10a0e3c0550fba) (w 0x24ec3fb41c999c6 0x15445e81c912fe 0x15442a889d038e 0x155c1cf8818845f)) (q (w 0xe241a48363085a 0xd9433d80730f02 0x40422381d710d6 0x2fe446b876f01e2) (w 0x4ac09887390e7e 0x10a448e842f022a 0xd8e2a78869081a 0x164422481d718e9))))) (q (q (q (q (w 0x1c1c38488d7119e 0x6f43e08267065a 0x130c2588caf071e 0x152c3a58363094e) (w 0x162441e85771156 0x1fdc40a85110632 0x71c164897f090a 0x21a4458840d0c5e)) (q (w 0x15442a8281117a 0x71e11784030392 0x71c117c57f1149 0x71e02a887d00aa) (w 0x71e0e380551205 0x1a6a1b1c7130ad5 0x19a44188347198e 0x33bc48e434796e2))) (q (q (w 0x215409986690c46 0x1540e481c7068e 0x1aa1b5c055102a 0x7b413d826103fe) (w 0x18b43c8832d025a 0xd3440a86a70622 0x10c42538af7114a 0x227431188b1123a)) (q (w 0x1d3c36c86ff0e22 0x33c422487471272 0x7240e3834710aa 0x1ae1b5840d00aa) (w 0x14fa096c05519b9 0x1ad447287d71612 0x18b437b86fd1272 0x4b444e8403102a)))) (q (q (q (w 0x13cc5d988ab03de 0x188c206887d00d6 0x71c1a388550cd2 0x20f2035c0550392) (w 0x154035812d99c6 0xb6442e8cd880ab 0xb245588ac30546 0x20541398c2680d7)) (q (w 0xcb43a2844e838f 0x1f041c4826706ca 0x2a1c15381bd007a 0xa0441e807d0202) (w 0xf8465241c98592 0x6f46248ceb015e 0x96413387c100fe 0x208a0ffc4030cee))) (q (q (w 0x148456f436b912e 0x21f452d836b194a 0x1aa1b5c89d0cd6 0x79c198406b8502) (w 0xe86626855283cf 0x37460087270e52 0x18540a943cf81b2 0x2144625854b0386)) (q (w 0x21644298837109e 0x3746008c4d191e 0x10ac2ac415381b2 0x33444958771094e) (w 0x2164429884f09fa 0x1fea0e1c0c7081a 0x37460087eb0742 0x141c22443a181b2)))))) (q (q (q (q (q (w 0x1bf466a876b14ce 0x7bc3a682b50dee 0x2e1c2f289fa8857 0x1a44fb442d824e) (w 0x227c54c884c88a3 0x70c2a988808907 0xf3c1e1857502a6 0x19cc482857d034a)) (q (w 0x1f4414683a105f6 0x1114214848b0222 0x10c24581110906 0x15421484450b0a) (w 0x1d7c51387ec8223 0x1034440844911ae 0x202c3008abf022a 0xb44063897f088a))) (q (q (w 0x161402a804310e6 0xd344bc41538222 0x10340c880e910ea 0x15f4339828d02a2) (w 0x21d20e1c13505ae 0x70c43c87ed0a5a 0x70e2be8c011092 0x22040e185531091)) (q (w 0x161402181530906 0xcc2088c0550222 0x1f74668870f15d6 0x54e27e88b100aa) (w 0x1a1c18c831b1961 0x1c4447f80490cfe 0x1d9c3af86991256 0x38c0688a270972)))) (q (q (q (w 0x1034156897f0fee 0x13f443488b100aa 0x54c0218a8b02a2 0x44441e889d117a) (w 0x122c43188488223 0x16143338429088a 0x272c2e287fc82a7 0x13cc27f86670bf6)) (q (w 0xc6e00484268387 0x9cc15485f903c6 0x149c18381c30f26 0x111417d81a5120a) (w 0x199c2fd86230852 0x3643f241c396e2 0x49c3e843a18f92 0x70e2ba81cb0386))) (q (q (w 0x70c1e7ca090fa1 0x15f406381530b0a 0x54e088804300aa 0x201a0e1c2f310b9) (w 0x127c18d44278266 0x9cc15385f903c6 0x13cc18384270f26 0x114c2e383270cba)) (q (w 0x2dc42ba88490396 0x17ec3118429088a 0x2bbc0358c110912 0xb5c0e18667018e) (w 0x10c02a81530afa 0x71c42341538222 0xd1c0f1885505be 0x206c17d8b1d16e2))))) (q (q (q (q (w 0x44402a80c70086 0x15440d8a9d02a6 0x70e0a981110086 0x12e455c811516bd) (w 0xa0440a87f7141a 0x31c20682c912fe 0x71e418804300aa 0x233c2bb8b8f1155)) (q (w 0xaa43a3887d039a 0x13fc099827311ea 0xb642cf8815184e 0x229402a80c70cd2) (w 0x71c02182fb10aa 0xb660a981110386 0xb643fb84b919d1 0x44420681c710aa))) (q (q (w 0x5ba088c1c302a6 0x56c088407580ea 0x1614439411182a6 0x4440e1c89d02a7) (w 0x28340a681e28223 0xb2c14089cf157e 0x15406384450c02 0x8dc0c741c78086)) (q (w 0x6943238b3b0c4e 0x13945df82fb031f 0x71c53441a58cea 0x31c0888043034a) (w 0x53c0f141c780aa 0x1d941538a0d02e6 0x121c57c8ae30bde 0x3643f342d985ae)))) (q (q (q (w 0x10ac3f9431b8f96 0x33409387f50fe2 0x109e20680dd01b2 0x1444099875518a5) (w 0x109c3ed81ef0fc6 0x337c189831b0aea 0x11140d282d9038e 0x44402a80c7081a)) (q (w 0x11220d2c57d0086 0x1dec3b58a631106 0x1f8a0e3c6fb0dfa 0x1fcc0f781c70c5a) (w 0x103406c81270fe2 0x4cc0e3862c884f 0x7143ed81ef0fc6 0x14ac206857b084e))) (q (q (w 0x29a41e78623177e 0xb641d0831b1546 0x188c5df80c7088a 0x188c5df83ce838b) (w 0x69459381c50b06 0x69608880550086 0x7163f680e51085 0xbec272818f12c9)) (q (w 0x44402a80c70cee 0x143c1b6418f8086 0x112422581ed03de 0x1c1c46c88d70c5a) (w 0x7fc40a8311065a 0x103443e891919e2 0x38c41e81110a56 0x1ac42a87f701a2)))))))))) (q (q (q (q (q (w 0x63c40d88310086 0x2462035c1a500aa 0x63c40d81110a56 0x722068c1a500aa) (w 0x28345fc81e3022a 0x38e1648281054e 0x215409988b30891 0x2054288831901c6)) (q (w 0x103443e840303fe 0x10c41e8111018e 0x22f402a818f1036 0x10e06881a500d6) (w 0x10a02ac5771155 0x2712021c1110cee 0x56c021406b8242 0x88a021cce3034a))) (q (q (w 0x79a068c9d115d2 0x48447740e395d6 0x34a40af4111999a 0x34643578b3c831f) (w 0x23bc0ac41a5914a 0x46c5a98294838f 0x46c0e341c984f2 0x107c4b341c7882a)) (q (w 0xe422141ed81ee 0x7fe23b89588073 0xa5626a84e70f11 0x2bd216cc31903cd) (w 0xc6e2d68b010be2 0xa621b6c0f710d5 0xc444d14227844e 0x4c00b83408743)))) (q (q (q (w 0x109e1ae835b073a 0xcee19d833d13b5 0xcdc198830d1661 0x10ae17e896c867b) (w 0x300433d86a301d5 0xd141a08c1281d7 0x4c0068017073a 0x152444b872b07fa)) (q (w 0x19dc23d84dd12a2 0x1d7452682988897 0x120e1af8c1288a7 0x320a244c9bb0531) (w 0x9d4641449f9282 0xa6413c8b288963 0x1abc4b4890c8987 0x44606b8ba10222))) (q (q (w 0x33da265c0d70f3d 0x1abc356896911ae 0x235c64a452782b2 0x8c42ed452d91b2) (w 0x153e1eb82318b5e 0x316a2a9c21b1409 0x1dcc36c8697169a 0x9d40ea8d13171e)) (q (w 0x35c293455783de 0x132e13a84ca8ab3 0x27ec15985e306c5 0x15ae2c288b886c7) (w 0xd8e21685e706c5 0x10ea216c71314c5 0x153c4e5457b8be2 0x153e2e286070d36))))) (q (q (q (q (w 0x5522c8c51b1765 0x285c45545b380d2 0x28405645b591b2 0x19ae135806f0cc7) (w 0x120e26e8b9b0905 0xd8e0f7812706c5 0x43a1f6c3ed0a7d 0x1204327467f817a)) (q (w 0x1a8e2f884828d33 0x1dfa353c39d0689 0xbe406846a98d52 0x1c9e12d833481a3) (w 0x4cc4798795133d 0x152c1e64729863e 0x1c9e18b8726879b 0xe2239cc26b0445))) (q (q (w 0x15ec321473f80fe 0x133637084cc8af7 0x75464184c30eb9 0x1b860338c8e8987) (w 0x28fa3a1c0671415 0xd9c489474580ce 0x235c5a385328e97 0x98419b474d91fe)) (q (w 0x1d9611c82228eab 0x1dc606d80cb0d15 0x1e4646b88ff133d 0xc6e23b84dd0635) (w 0x1e4e28881330245 0x323cac0cb038d 0x11323dfc3ef07f2 0x24a2226c12506d2)))) (q (q (q (w 0x6ec20247c9882a 0x88410f80d0880b 0x1f3e1898c808f97 0x23423ecc4a713d9) (w 0x1f6e092806506d2 0x49c2b28ba71655 0x1e4c383456589fa 0x1ca628887288f27)) (q (w 0x15123adc75b10a9 0x26942c947e38376 0x164e2ca858f03aa 0xbb22cac07d1931) (w 0x21e2176cac30932 0x1f9645884998b0a 0x1f9e20d846508b5 0x10ba3f5c3190f45))) (q (w 0x6c440047f39386 0x1ff60f48c8c8feb 0x1c9465f84b301d5 0x232075cc010d02) (w 0x3b18762 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1008886589873487968),(22,8412530502476195242009),(27,108313439338637),(28,8117540287062857785477),(33,16979255381),(34,10551960982613777399815),(37,15348082927576656674823),(42,16644644966),(43,1035941177416278159),(44,972895728220299359),(47,64987179143083960426365063),(53,4686022481711024300057),(58,65287897906426778783719557),(67,30528771529029999468355589),(69,47189744013587044282319945255830585361),(71,62871559003799854209179781),(77,544759511306622050728527675525),(81,4422080338314117699579800034803847),(89,16711598134),(93,12544200348019135275027),(95,7342691439533838475398),(104,9445872497403442348194),(106,14942159953224739758086),(113,1116962532884914196),(116,15717068780757343856017412),(117,20771337599837721755763337266649415684),(118,207993875794555023565875363844),(122,1139511872942481555),(131,9334881264245931221125),(136,3468379728164115685401),(139,1261054626988498963),(140,74961592143371466979074180),(142,119996218156275477900419097),(145,1860056471401062422),(150,2031656),(156,421964425521710937570674693505602948218884),(157,13208332683068297371689),(158,1116993323170717828),(166,117657945956485),(167,117659959222405),(169,16711942240),(171,8621046651157975999391358970568708),(173,2031845),(177,59485103001838242485684987619474292740),(194,5152252031876799858599500044206227),(195,9224371956933029240979),(199,238710573137821704),(209,66498963579883003948712076),(210,74961812923246927778357268),(213,435579043897361968613270922093486078681105),(214,12986944727637142265879),(216,69825498357791),(225,1835104),(226,900818891990278165),(227,423386195406520339),(228,3209972179398599802899),(229,15436906723),(235,13134536697925339521029),(240,810742502202318980),(241,1026915284316102788),(242,1026919682362613892),(243,572008833883742228),(246,1139529467276009619),(252,1035927981531660455),(253,1035923583082487942),(255,77379554481078465979482257),(257,999917878961037335),(258,1035897740129476661),(263,1153060607123431581),(268,7969961829224622252167),(273,102266259734690),(274,69825297104947),(275,1441321209106374676),(279,16644644964),(280,9445872507300859060397),(281,76169374120719644240347284),(288,1783483730783207455),(290,886396201694690895436865437737),(291,7261835529744121302002566739337220),(294,9445804952206936891567),(296,9076626847213997645974),(297,13825794191),(302,402911936794567094396327479338964495679492),(305,8458012418423302872946655746998278),(306,2150158271677774314969489413120046),(319,2150158273189152981948456065581074),(323,9224480046622017282231),(325,1144019320726470803),(327,27807249431208058754859020),(330,1139547059999383758),(331,30528513261094473681895444),(347,888879335660382870523494055958),(349,855785096552431766),(353,9076653869361651949718),(355,101717107875892),(361,101715093651496),(364,572008833279582228),(369,69825297047590),(370,136354073288905),(371,9408956488511255027847),(372,860291444757594268),(374,633902378470289132129839653026),(380,1153060607593193645),(382,9408978992213727133853),(383,1387155418165714973),(384,138551150149788),(385,9408969982265559056532),(386,1720444885033271351),(391,1819512527802261548),(397,1139534415078727881),(398,34086538346504),(400,279249567927812104),(403,77380661434359819607163062),(404,9408852906269715611798),(405,1585335794821480533),(409,29058646064),(413,1540300898059345987),(414,1819630179841818665),(415,1603336997177827369),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,1148557009844887733),(423,1459212463857246212),(424,1459221259950268420),(426,68010047270111171421732997),(427,1031445275377049801),(428,990909029500002437),(431,1026932878649892996),(432,1026937276696404100),(433,3800421130838347161625),(437,77078356169945372502523928),(438,9150544413602230616196),(440,65289669037080275546341511),(441,1040449724912705683),(444,8191327264457945718919),(446,1035941177416278150),(447,1035945575865442438),(453,2031847),(454,184724061036560),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,119860593524899),(464,391843407708020761),(465,193520556818509),(470,10478165007368571822100),(472,9887945740058032709636),(484,1144037465621504206),(486,13209454080476500992079),(487,900805697582309397),(492,633902378359595182179548192902),(495,9445881522749001294014),(500,1585335794821341201),(502,77379554490089514531938505),(505,77379554490087314904318097),(507,4686035992509906411545),(514,68010268698602296885616785),(523,1376296),(524,1648386740299874350),(531,1031444175731146949),(533,77380661434337277001351325),(534,11474370266437979136041),(538,12544240884268098854917),(544,900803498021822473),(549,1139534415078359193),(550,12618036868861837647879),(552,2287612460463764455441),(553,8458527442285836392602038306152484),(558,999917878962077846),(561,1013428127551529110),(577,626466576952128180762808254664),(580,163281033789460),(585,1116962534965649500),(586,3547198),(587,126035128804232467466305562),(588,2039915),(589,609133602681357536392912240786),(591,3726521555206640369705),(593,9445746396066468855963),(596,196266382622740),(600,1387164214258737193),(609,1032535083778738122755349487622),(612,2150173130585465956269840052797468),(613,247727118509875222),(614,2515281262251981731506388558430236),(635,572025878663118940),(640,14093884496543895789647),(641,572025878663102495),(651,69827176415294),(659,3468379728163712974868),(660,262463237744553761983627837444),(662,1860039978256883743),(678,1135037413527748780),(679,77380661434338376915804322),(681,12819284141),(683,3984960646211910934569),(684,3468379728163981434902),(685,1139547610023633080),(686,112163609419941),(687,3579082729299630088217),(690,4685936918815998140441),(691,1612345298024800335),(692,487302628465916385529092530473523625476100),(693,2039910),(695,633902378359595177780562157702),(701,77380587498748243787415740),(710,1117019166727536681),(712,9445881521098727366875),(713,563008784071827497),(714,65289853477490066143232133),(715,77078356066362584630313108),(716,1139542110049312935),(717,3800308532600855928854),(718,1144052860663316666),(722,1639370194458083372),(723,1639378441399271468),(724,140204712960220),(729,10330361342607443001361),(730,1022613434336321741398120587289),(734,274854729019115366590001463342),(735,563017030140936221),(736,140204712976574),(741,1144045712428351662),(746,1153060609606779089),(756,10920936384940078211079),(769,1153058408234393753),(784,1711436585126035507),(790,1396163716931960863),(800,7748194942240954539450896461873196),(807,1153058408301519001),(808,564566552341255224669725327508),(816,1153061708313116862),(817,62870636662084321626095751),(821,7674750854405274304647),(829,1751936540138848260),(830,11437553313091718209561),(831,6641530511650326749316),(832,1787965337157812228),(833,563000536660877332),(834,1751958533056086060),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(838,1878069770868924493),(839,1878069770264682516),(840,228700096462856),(841,69825297104955),(842,562996686222671901),(843,3547445),(844,1153058408100192409),(845,77380661434355418943291554),(847,3318029),(848,3350797),(849,626473528386311963368935227592),(850,1771072098453726330897),(851,65894242622850078675615876),(852,1616847795254632489),(853,3514653),(856,3449113),(857,163279154626568),(858,3514649),(859,3547417),(862,3318043),(863,1121515609998917656),(864,3416349),(865,27808430166961556428062732),(866,262470492037476332793191841836),(867,3547421),(868,3383583),(870,3514655),(871,3547423),(872,9408852909568585629841),(874,3449129),(875,972895731307806868),(876,3547433),(877,4503229787095005882048728666259588),(878,14499618272979467206722),(879,1783483730447679532),(880,123615875086324775648419849),(881,1819512527466643500),(882,1842030525603495980),(883,14942340130748496445506),(885,11401231821130778976294),(886,1261030437330010129),(889,136903425572948),(890,1860020734655873062),(892,38387896201690914952200230),(895,3547447),(896,1878068121400131634),(897,68916741670855888258367620),(898,109960961769604),(904,3547457),(905,2941239),(906,187470289600532),(907,16711975012),(908,3318085),(910,3318097),(911,2150128559605231334346751075393563),(912,563017030140674077),(913,981901280825409620),(914,14610298737421724516418),(915,175930383654953),(916,69824827285535),(917,9445872496856035664072),(919,63473212927221098099327446318045315116),(920,1067478469435760772),(921,3579091739247999885332),(922,2988723844902211919876),(923,76472860084835697019748486),(924,837766849014022289),(925,1878069770600489028),(926,563000536660877337),(927,65289669010057028514816145),(928,846777897297813668),(929,1261030437598470149),(930,1261037035473543173),(932,3449175),(933,13208364209366677250127),(934,124834577955048839111696463),(936,6247244621162274576897000062631940),(937,103915929854108),(938,21475205161),(939,2150158270771006118239079124811820),(940,12950091770787864870978),(941,9150404763524432003103),(942,1878056574514536489),(945,3514721),(946,851282595832676493),(949,3514711),(950,8412688192242479177875),(951,3481957),(952,15089733919008555704326),(954,3383655),(956,3449191),(957,3481959),(958,77379554481080115515695264),(964,136354073264332),(966,7268841412844082880644),(967,109959686398005),(968,15237582613719651172374),(969,1445725305213214751),(970,423386197285609491),(971,1139534415213011092),(972,77075810226508334890238102),(973,77380439947315850935247001),(975,238718269719232532),(976,139650191056927),(977,68727664902206),(978,69827377725502),(979,38386973864499874327928857),(981,3137857),(982,1396163716932083743),(991,119860794826885),(994,16711352344),(996,1540282755445891091),(997,1153060607593242805),(998,810733705034899477),(999,4685936921012873895977),(1002,119311306506264),(1003,14563409944),(1004,121502545199166),(1005,3800452665380647936007),(1009,77379554490089513994657937),(1010,107),(1011,9076811516241478590662),(1012,8412399899736201928725),(1013,572025880340955167),(1017,12545173129390964776980),(1018,819724957679796277),(1022,2150098843603716459575852614696964),(1026,10478313637148706897932),(1037,1116978479696093205),(1039,9445746397716005191887),(1040,2211017883516157902312198535028742),(1042,1148541614803321039),(1043,13423263807),(1044,9445746397716005167305),(1046,1391671665264181284),(1047,968391031363379333),(1049,193520556802127),(1056,1121498015665127448),(1059,846777897163571333),(1072,1153060606586691772),(1073,1153058408301519029),(1075,16710942750),(1077,136349240836228),(1078,9445854479156642119833),(1085,279252317310943252),(1092,1121517267924459668),(1094,64987179116064012466552977),(1099,9445746396616225054880),(1105,1148541614467260561),(1114,25503432811),(1116,16711745638),(1119,141303955308668),(1120,21475287071),(1121,12618036870511105556559),(1122,1720444885033271358),(1123,14093884498192558907423),(1124,1139547610023649464),(1125,14021056788617746849869),(1126,38386973855492675073204244),(1127,3416421),(1129,12618009843414641926169),(1130,9408812373322977894598),(1131,3383639),(1132,3383607),(1133,170975736021012),(1134,382836208453279769),(1135,3416445),(1136,563017030140936284),(1137,4612235513113774637133),(1139,77380661420844622678540462),(1140,1153061708313116883),(1141,1585336894333083677),(1142,1265563178176782358),(1144,572025878662856733),(1146,1540282755446104086),(1147,1130524467246309524),(1148,77380587570808037050065044),(1149,1878047778421514260),(1150,1153061709319733421),(1151,3383679),(1152,4686035998008136097847),(1154,1139547608681193629),(1155,7969952822025367224453),(1156,7859258841835083341957),(1157,9261238419633185661061),(1159,1148557009912430812),(1160,1153060609405583580),(1161,1612349146651205702),(1162,14563876948),(1163,14563311640),(1165,8302025742199402438809),(1167,3121200),(1168,17047691390),(1169,1153058408301527166),(1170,1585335794821480477),(1173,3579091739247999860758),(1174,9297978721614351212598),(1175,65894390187793823386845316),(1176,119307280056404),(1177,169882936098908),(1178,999917329071923353),(1179,2548021),(1180,3416405),(1182,122602056712254),(1183,34088417640484),(1185,3121493),(1186,8302007727800893153481),(1187,572025878662799389),(1188,69827377725495),(1189,2629943),(1190,279252317176627220),(1191,8117540287063462060180),(1192,9445746396615218036889),(1193,1116976830227316788),(1194,1153058408905760952),(1195,1153040265285926998),(1197,10920927384338698674214),(1198,7933005284632488460420),(1199,990910129817165977),(1200,9408695262688423854230),(1201,1153058408234655928),(1204,3416373),(1205,1153060607593390268),(1206,1153060606586618013),(1207,3579091736498750930966),(1208,3800421137435417001991),(1209,1139534415213011077),(1210,25692699239112873404039188),(1211,14563876950),(1213,30528992889958886600376340),(1214,7969952819276588228755),(1216,34088551858198),(1217,1148522920622260386),(1218,25703202864),(1219,3514709),(1220,725163659088871452),(1221,1148557009711014095),(1222,1720444883154198590),(1223,67103352950426848959185046),(1224,9335052421375286984858),(1225,77380587521269540660576461),(1226,1387164214124494893),(1227,2150190453584585897409895756611588),(1228,1148554809278398648),(1229,968373436022988947),(1230,1139548159779184797),(1232,7932928714643804045462),(1233,391847256133115929),(1234,196271215165548),(1235,4612235508163019046932),(1236,9076816019291618558130),(1237,7969952819276588228756),(1238,119687567288493311217205314),(1239,9187433413538822406168),(1240,67624126308374),(1241,3375166),(1242,30240126844959),(1243,69822679760934),(1244,4612122901679794528278),(1246,65289410679057909577621637),(1247,9408852905718818726041),(1248,4612235508163019161636),(1251,1724930340168548422),(1252,175930383663135),(1253,9445881522749001547998),(1255,1121496924677243028),(1256,1139514621721690274),(1257,169328482099236),(1258,32040223973969267557703684),(1259,1603349094557589540),(1260,9261373529272213880982),(1261,12618144956902162448454),(1262,108210298332287599078989862),(1263,1396149973036736550),(1264,1139514621251829917),(1265,13134545706772720951337),(1266,1540281106178498585),(1267,1531278304836354068),(1268,9335160511064878760114),(1269,75264118773201901591314632),(1270,53332622934078),(1271,68726725247024),(1272,34088417640468),(1273,34088551882772),(1274,633902377326298265033976938658),(1276,69822679785510),(1278,563003285439946777),(1279,4685936895723636596744),(1280,851279847053607069),(1281,3579091739247865643028),(1283,2531609),(1286,828761849185280148),(1287,1391682107537244198),(1288,1121499673590669476),(1289,7969916788280344584325),(1290,314470321470415540720478142508),(1291,93695551328666361425813529),(1292,1720444882952634419),(1293,8191327264457543311495),(1294,37782068178760806374227988),(1295,3481897),(1296,562996686088282132),(1297,1265559329550417942),(1298,3210116313280386637844),(1300,3394583760612538630164),(1301,125359158239381),(1302,1720444885033402462),(1303,1153061709319676109),(1304,1396146123605008409),(1305,9445881522749001547966),(1309,954809304182104087),(1310,1878069772278399068),(1312,34088551882790),(1313,208915598639155),(1314,1878069769794920477),(1315,109957001453591),(1316,1927609366165757972),(1319,1396146124611698719),(1320,1720444885033213983),(1321,9445881522747390468275),(1322,1720444885033271327),(1323,21475172369),(1324,1400667318371532822),(1326,34088551759894),(1327,14093884498192760496183),(1328,279253416688271382),(1329,13208364209366676987945),(1330,136345280520215),(1331,262474421489161483201370275844),(1333,7822122132367738052740),(1334,9445746396616224669841),(1335,68010047252095123510665352),(1336,119860593524936),(1337,9445854497301537136824),(1338,17047216301),(1339,74357239914028594649227462),(1340,9076811514592278274246),(1341,972895730301067411),(1342,1117010917370028164),(1343,900799093062967305),(1344,1585320401323122719),(1345,9076694401758298259591),(1347,65288783476258500376731781),(1348,334876068736615116461166612390952561721492),(1350,9887797135016103903245),(1351,1720444885033271343),(1352,9445746397715736682656),(1353,9445746394417134690464),(1354,16711843924),(1355,7969822190145161576581),(1357,9076811516241478590614),(1359,7969952822025031950489),(1360,6896281739058667973788143892611076),(1362,8302021240249378193558),(1363,9408852906269715513494),(1364,139650796069038),(1365,1711436586065502237),(1366,1135011021691650204),(1367,30528992813381748808515604),(1369,1013431426018943123),(1370,1612349146651205670),(1371,21475205137),(1372,77075810226509984157679766),(1373,8301827554674377588872),(1374,5571488736138276519967),(1375,76775866172376166591283348),(1376,208915733127260),(1379,1121500773102297223),(1380,7969952822021810364549),(1381,1720444885033402430),(1382,77380661402821425928437922),(1383,1148538315999994054),(1384,1076486768202145926),(1385,17614360255194815450199064448174727207),(1386,77380587633858430155210914),(1387,1148554809278390456),(1388,1585336894333083733),(1389,1148557008100319422),(1390,21475876919),(1391,77379554490087314904653984),(1392,9408956492909435797708),(1394,65289410679069454651039877),(1395,16643514423),(1397,16644038719),(1398,136347965464671),(1399,101167217795220),(1400,13208332681418425950249),(1401,13208332683067693391913),(1402,1139548160517742812),(1404,1139547610023387289),(1405,8117540287063797440669),(1406,9335025395928627847325),(1407,9408812373322977894601),(1409,9335065929974743072916),(1410,8117540287063797440645),(1411,15976758422209103831069),(1413,1585335794821406800),(1414,208915598762076),(1415,8117535783463566090397),(1416,208915598639163),(1417,9408965508355497582782),(1418,972894631593811989),(1419,9076770979996205637767),(1420,1720550988039798831),(1421,1148554809278136473),(1423,3468379745755899019284),(1425,609131788111892360949530787975),(1426,32039854998555396720312336),(1428,3099395315889445421062),(1430,1148557009711120606),(1432,1819512527466668073),(1433,1396220891536703526),(1434,1603340847884836932),(1435,13208364209364596613161),(1436,74357129233564152391721113),(1439,65288783476248604302254213),(1440,47525620721578902731620967330032566290),(1441,21475319839),(1444,21475876923),(1445,108312969494662),(1447,1711543788650594349),(1448,140204712886460),(1451,623989487689483388551901184148),(1453,1153061709319471277),(1454,65289927187904617560219783),(1455,3579082729299630088214),(1456,1035950523265114246),(1457,269902968788186869195566759980),(1458,4990042280206309504225034221305990),(1459,75264118746180302954217619),(1460,53332622934064),(1461,7969822186296534294537),(1462,8153897781426362400790),(1463,1139547609419669688),(1465,1445725307562344510),(1466,1013430876867567764),(1467,7969822190145161560199),(1468,4612122919274464075798),(1469,68915560935102388437680260),(1470,1585320400987488287),(1471,68725651234847),(1472,9076770979996407218326),(1474,855785096552300583),(1476,9076622340864584368191),(1477,9445872506202488479932),(1478,7969961830873688367239),(1479,1603340847884836900),(1480,563003285842878486),(1481,9445746397715736633504),(1482,9445746397715669524640),(1483,9150148063845512028215),(1484,169328482099220),(1485,990910679573217413),(1486,572025877857493021),(1487,7268863942938726662278),(1488,10330568523584068886553),(1489,175925551824927),(1490,9187491980684071469264),(1492,3579082729299630284831),(1493,9445746397716005183689),(1494,8117540287063193264261),(1495,954862087519248519),(1496,572025877857550365),(1497,1153061709118496990),(1498,1153061707440578750),(1499,1387155418031472669),(1500,8523368657784919343254),(1501,1031442526463664276),(1502,9335178530960543547549),(1504,9076770979996205965462),(1505,1121518367436087446),(1506,4501446951832146821140),(1507,5152341173534926822957440892027030),(1508,972894631594926228),(1509,1396163716931960851),(1510,9408960992110882447510),(1511,30239925461014),(1512,30240126787606),(1513,175926021529617),(1514,8302007727800557535380),(1515,9076798002144061571207),(1516,1121518367436087431),(1517,20871307295),(1518,28412044404934394966654998),(1519,1035941177416278183),(1520,1396185707164639254),(1521,1139541011276013700),(1522,636377652609994393283309510809),(1523,1139528917520589001),(1524,9335025395928627650713),(1525,1153061707239252158),(1526,1130525566757953671),(1527,77380661308244735987212496),(1528,990910679572709523),(1529,8302007728900203028615),(1530,9408852908469007302810),(1531,9076798003793396162695),(1533,9187469458837173674137),(1534,7563957791726800871560),(1535,2039875),(1536,67),(1537,68009493665100585403318407),(1538,1585320401323089951),(1539,4990042282019735149658621567631494),(1540,9076798003793396162710),(1541,65289410679057909309161607),(1542,68010047175511386971357332),(1543,7932955736241568268438),(1546,7859141737249454194841),(1547,1144037465621381325),(1548,65289853509024612403519621),(1549,15053034108739421585474),(1550,9187437916045448609949),(1551,1116979029519540358),(1553,8302034750497363517593),(1554,15385147558008279416877),(1557,69827377684511),(1558,4612122919274128515094),(1559,136904298913976),(1560,1153061709319610556),(1561,950360688592978068),(1562,1116994424628510761),(1563,65289927187903518518485139),(1564,1130524467044843668),(1566,21475876895),(1568,9445746396616023679136),(1569,1117003218775326857),(1570,237503035449436),(1571,1153060607593250989),(1572,9445746397715736240273),(1575,1139534415213011140),(1576,999917878961578119),(1577,11437553330685045162015),(1579,124833028351988749761298454),(1580,999917878961954963),(1581,11363649242107862130708),(1582,20771398479259925572409333558976823340),(1583,1153060608667254963),(1584,954848886466486293),(1585,9076622342514455814294),(1586,67103352950413652806238343),(1587,7859159753297432559769),(1588,10920927384338698674184),(1589,11437445230550093045801),(1590,519972560685230346670207241320874834755615),(1592,21104030009139818081447655068085469228),(1595,2150190453584401461496005454520324),(1596,564567156804165031984178462852),(1597,1531274456680013892),(1598,1878047778421514265),(1599,4686035996358532849689),(1600,3800484176835083935785),(1601,1387164214124494889),(1602,1396149973305188390),(1603,32947139744644019507281964),(1604,487301963791058876397327476192998517260292),(1607,15089828501747556081668),(1608,1819524075560099884),(1609,1612356293946564646),(1611,96725502829749450922336293),(1613,119989023840511190087385094),(1614,10330568516986596392967),(1616,1261055727171215367),(1617,1711436586065633325),(1618,1139547060267884750),(1619,14610298719827592069161),(1620,1387164214124421140),(1622,1387164214124453908),(1624,14906410421716353761321),(1625,14905446623357811671084),(1626,9408663735840623763606),(1628,38387195256953955764576297),(1629,9445746396615218012313),(1630,9408695262138332397718),(1632,9445746397714729664665),(1634,14020912673430140526628),(1636,1603338098971279396),(1637,633902378470293655521213210786),(1638,1261055726500126740),(1639,140204712886445),(1641,15089819494548301324294),(1642,15385048483766427336781),(1643,9445746397716005118112),(1645,75263934134592488791523476),(1646,136345952182359),(1648,136347965448279),(1650,1117016417478754461),(1651,9408956494009484419229),(1654,9445795929614452129967),(1656,136345280765975),(1657,1873607402659217495),(1658,1148554259522642124),(1660,25692182662709420084068360),(1661,7379269655361812578329),(1662,609126650177158998776142250116),(1664,2535563671855448907461402672087084),(1665,9445746396616225038496),(1667,1400666216913584157),(1668,614081131044552416204174696464),(1670,136347965464629),(1671,139654620520501),(1675,136901412290614),(1676,1878056573507805204),(1678,12581165902558564524052),(1683,16711581748),(1684,154484940767252),(1688,1535783001827647508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753084,get4 s2753084 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753084 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c1e385e3088d 0x1ffe27f8808888f 0x175631284d10ba9 0x14fa0c5c2210315) (w 0x2f82110c4d10baa 0x175642a82751a0e 0x98e2f3827904c5 0xb120c5c0150315)) (q (w 0xdbc22d42c580ba 0xfb628e83ec8c4b 0x316a405c3db0bb5 0x11b43124819905a) (w 0x147456f46258a3a 0x14741f9481d88da 0x208e28c822087e7 0x18fc415c5eb13b1))) (q (q (w 0x57400f8158905b 0x101c13780b0803f 0x57c0208aa0906b 0x2c92020c43502b2) (w 0x42c5ba425f84be 0xa240a380c4886b 0x17dc22d48378846 0x6c4404483b8bde)) (q (w 0x21760ea893e90a7 0x2c382c5850e09 0x2e41880150022 0x1452441c3af0991) (w 0x2d8423045158eb2 0x106c3058145126a 0x39c09c475988d6 0x326a459c27501a6)))) (q (q (q (w 0xf541be48d181a6 0x1df626d877c91cb 0x9d437481570ddd 0x23be28f8a9a82af) (w 0x23ce28c84cf0a85 0x260221ac4df0869 0x374343490384ea 0x119421d40cd819a)) (q (w 0x11f623e843a81bb 0x2f5a486c4791331 0x14645eb49198a3a 0x2f242ae843e923b) (w 0x3312493c2ab0abb 0x1d8434b892991be 0x290c641493b8ece 0x24a24a0c96911be))) (q (q (w 0x1acc105492992d2 0xe601e80388d67 0x324acc54b155d 0x29da4b2c4e909ae) (w 0x340a4b3c60906ee 0x35c14c497989b6 0x14bc1e383ea92ff 0x8d401b43eb8a6a)) (q (w 0x25660ea89589333 0x2e924cfc5191811 0x135c21e49bb87e2 0x107c07c843c9387) (w 0x1d9c5838760938b 0x9d406b89f0939b 0xc141e8864c93b3 0x33c02388ff01d6))))) (q (q (q (q (w 0x26042638707004e 0x2524198893f13e2 0x276430b8275136e 0xc4c4f9493f8626) (w 0x27de2c2887e93b3 0x13ba4fdc13f08c1 0x13da277c3910732 0xdbc0064a0589fa)) (q (w 0xd6c5ea492f925e 0xe54271809a86b7 0x20740b384628137 0x207618c87a4872b) (w 0x26c43d14a09898a 0x282e0de8a6c9363 0x1c0a513c007021d 0x1de44ee4a358cfe))) (q (q (w 0x99c10449dd8dfe 0x28de0dd85488413 0x2e32216c42d142d 0x12dc3994a3986f6) (w 0x1ff613d87fc8e67 0x19343da89dd0f61 0x28fe4c288c493bb 0x30422f84a10bf1)) (q (w 0x2fdc1be40c1817a 0x11ac22d44a1959e 0x182c59c4a438836 0x290a526c4731497) (w 0x23a446a4a5b8c12 0x11a420d845a91ab 0x230c3624a698bfe 0x29de497845c9187)))) (q (q (q (w 0x2cb2542c391182d 0x2a2e2e285250c0a 0x9fa11cc2390139 0x2ee205bc491016e) (w 0x51c160427f86f6 0x26ca160c60b0512 0x2b22091c31f0246 0x2f41a1437b8206)) (q (w 0xd0e5348bd91786 0x1292248c00f144d 0x28ba05fc43b017e 0x95c4e54a278cd2) (w 0x95e311865f15aa 0x11a45cd83431111 0x19a412b43438836 0x1f563ea843c9397))) (q (q (w 0x2b405781b70139 0x111e1e28446815f 0x1a123a6c4fd0e99 0x7fa517c3150616) (w 0x26a20ffc1bb09be 0x10844f44425884a 0x201c52888809353 0x19324f4c87f10e2)) (q (w 0x1e6455f4985930a 0x28823ccc281141a 0x225234ac69501ca 0x218a510c88f0086) (w 0x12bc24b4a518cde 0x11fc2ca440f881e 0x90c1d286c48b2b 0x2c4419b83310c72)))))) (q (q (q (q (q (w 0x328434043a5969e 0x10243f14a698e86 0x2a660dd86d08fc7 0x10c2477c60511dd) (w 0x136c3c444318e2a 0x296415a4715899e 0xec252cc40d024e 0x11dc4a243b1845a)) (q (w 0x2a6e3348b5a928b 0x24721f6c46d07d9 0x108c4fd491d8842 0x153e334854e93f7) (w 0x26a176c66705d9 0x149446a40098012 0x91e13a82468137 0x1e621b5c7d706d5))) (q (q (w 0x99c352479995de 0x114613384508d4b 0x97a0e4c0cb0391 0x2f045444217842e) (w 0x130e4b484c284bf 0x22ca10bc21704c9 0x2c341d242659802 0x2ac12780a6874b)) (q (w 0x18a42c840ab8162 0x260c56640b18ce2 0xfc41f145918c0e 0x235610d8aac9167) (w 0x2a2630c848f0c6d 0x62536c67914d9 0x27a200cc13f0286 0x201c62986ff0f6a)))) (q (q (q (w 0x255c0f7886f0086 0x19e441c886d0c06 0x2c6c44084870b0e 0xc4c4ee483985ae) (w 0x17f441c887690db 0x19e443186131092 0x17f6421848705ae 0x20e6302851f17ad)) (q (w 0x255e26784db14e1 0x2fc24eec6771715 0x279439249e981ee 0x1a3435a876b023a) (w 0x26ea54ec6f70dfa 0x2dcc61e4aa18a3a 0x147440f4aa38632 0x349c16b8612903f))) (q (q (w 0x2ac61688ad6955b 0x2b0e2a183b30a8d 0x25a462d80db048d 0x1bec3bd8a1f0dee) (w 0x2eb2564c2b3158b 0x1c4464b4acd89be 0x1d9c3a64ad58dfe 0x20d256fc6ad0d6e)) (q (w 0x27dc45d4095812a 0x2b8e1a68156906b 0xdfa574c57d114d 0x17dc543437f8aee) (w 0x133c48d4aef86f6 0x15d44f54af7883a 0xdec0188c3293d7 0x3c467e4031820a))))) (q (q (q (q (w 0x302a1bdc2810202 0x2682580c14308e6 0x161442249a18502 0x1b840af48439086) (w 0x168c4f746e182b2 0x19c4414484584c2 0x2c2608e8240960f 0x2602586c4fd18fd)) (q (w 0x9bc39c498184f6 0x33606686e28e73 0x15ba58dc1790189 0x247c651456f8c1e) (w 0x1eac393460f84c2 0x1c3c3b1874c923f 0x12dc63d474d8e0e 0x2c8628e8c22963b))) (q (q (w 0x1b7a593c4bf0a69 0x3ec03a4b2b84b6 0x3ee4658b2480eb 0x24ba02bc3dd00ad) (w 0x148454843dd873a 0x2cb62908cd69523 0x21ee072827510f5 0x4a597c9390865)) (q (w 0x23ca48cc91d1232 0x19dc4c948f388ca 0x17b416487989327 0x27ce18889f29673) (w 0x2b5634b8ad513a5 0x9fa570c52515c1 0xc0c421427f8286 0x5ac0b28aee8607)))) (q (q (q (w 0x9f613e87fc82d7 0x1ff614082c91829 0x9d462d8ae312b1 0x2b260f78ac895c7) (w 0x2b1613a8ac518d5 0x2b22399c4fd0e65 0x61c4ae4ac984ea 0x30220c3c6290a46)) (q (w 0x24ca577c6050a46 0x136c4a74933898a 0x2cee2428105129f 0x1b5a020c8330081) (w 0x13c1c44833973e 0x147c2c8404f80ba 0xef61de854c80bb 0x14741f687e709e1))) (q (q (w 0xfb61c8839906de 0x121403e837f06a9 0x24ba59ec391000e 0x11b40a38a7b133e) (w 0x14645d54a7b8c16 0x253e23b894e968b 0x13325a3c02f072d 0x12ec63844cd8746)) (q (w 0x24ee49d852e969b 0x2d3e33a846f1045 0x1faa352c0df0d49 0x10341fb47eb8c2e) (w 0x1f263e48a6896a7 0xb6a1ffc3ff0a91 0x25a422942db851a 0x129c4a0445383aa))))))) (q (q (q (q (q (q (w 0x13ac4444b5588a6 0xb6016884296b3 0x1c8a5adcd291999 0x2312391c4d909da) (w 0x28da3d5c3310f56 0x3e41544a3789ca 0x1b41a24b61850a 0x10ea036c16f00ea)) (q (w 0x260203ac41b08d2 0x9c34343098612 0xa4c4ca830f026a 0x277c1598bcb0522) (w 0x9d460086ff0d2e 0x4d60238264804f 0xaba132c4b71201 0x4d613a82b1026a))) (q (q (w 0xad2159c8ff118d 0x9f660082b104fa 0x85412d849f0b49 0xf4437385bd0f06) (w 0xc14326848f075e 0x2edc3f842158c6a 0x22d410a4305910e 0x2b543d487b51582)) (q (w 0x85613a8c010c2e 0x270a1a2c8331085 0xc4c10a448f883a 0x140e25b8502842b) (w 0x8522d2c9d70c69 0x199c12b42158c5e 0x199e00686a68b7b 0x2c1408680391865)))) (q (q (q (w 0xffe0dd83fe8d4f 0x132a333c0130ccd 0x132e39187ef1476 0x1a5c3b787a90b49) (w 0x240a148c2910dde 0x154c1de45a58626 0xb5616a8842877b 0x14fc2a381b909e1)) (q (w 0x29e23c1c3990722 0x6ec53648338bfe 0xffe27183fe916b 0x1892463c4eb1759) (w 0x2aba480c5ff0836 0x26aa0edc34d03b6 0x211c421490381fe 0x10fe2f8843e908f))) (q (q (w 0x3360f981f50199 0x210a4c0ca890749 0x42c4214435886a 0x264e1fe89928217) (w 0x9362e3824d0cb9 0x188c32e823105d1 0x9dc12188c28cbb 0x12ac19883370bce)) (q (w 0x235c3878293044e 0x1ab435a89690d1e 0x3f442148c38d5e 0x230c25d868e81fb) (w 0x148c25048c38d5e 0xa1442144a18732 0x26561688b22850b 0x90c11387570525))))) (q (q (q (q (w 0x2382113c331066e 0x27c2149c6190956 0x210a3abc7210bc2 0x77442142f785ee) (w 0xb5e16b884283bb 0x210a151c2a31085 0xb0c42142a7854e 0xa9615288428587)) (q (w 0x210a165c2cb1085 0xaa44214105820a 0xaae15588428553 0x44a087c28d021d) (w 0x3c44214113851a 0x3e607c884281e3 0x210a080c1011085 0x434421429d853a))) (q (q (w 0xa7e14f8842821b 0x210a0efc1df1085 0xa0442142c98592 0xa6e14d88428503) (w 0x210a141c2831085 0xbcc42142f185e2 0x2386485884285e7 0xb72170c28d05c1)) (q (w 0xa340f042dd851a 0x79614681e483c3 0x210a180c28d0601 0xbec42142a18542) (w 0x1d063a0884285f7 0x210a485ca111085 0x28044214107820e 0x273e4e788429387)))) (q (q (q (w 0x210a4ebca9f1085 0x8cc42149df941a 0x27464e888428467 0x210a500cabf1085) (w 0x9444214a0d9572 0x2846543884284a3 0x210a51dcafd1085 0x1db44214905920a)) (q (w 0x16662cc88428edb 0x210a536cac71085 0x2c3c4214a7995ca 0x2a265f28842950f) (w 0x210a48dc91b1085 0x180c421499b9336 0x20be41788428c07 0x210a484c9091085))) (q (q (w 0x3074421495f92be 0xbe617c8842953f 0x210a557cc371085 0x83c4214ab9967e) (w 0x2afe1468bae841f 0x1d4a563cc631085 0x26744214753851a 0x2b9665a8842933b)) (q (w 0x1f32529ca531085 0xd1c42147cd851a 0x3d607a8842868f 0xba20e2c28d0389) (w 0x1f2c42142e9851a 0x34606888428f97 0x210a176c2ed1085 0xa3433f486390c6)))))) (q (q (q (q (q (w 0x2bf663388428cff 0x210a4e2c9c51085 0x2dec4214927924e 0x28d61468a34960b) (w 0x210a528ca511085 0xa3424847998f32 0x2bde57b88428923 0x210a4d0c9a11085)) (q (w 0xc4421437b86f6 0x1ff63fe88428063 0x210a587cb391085 0x5ac4214b3996c2) (w 0x2cee59d884282d7 0x210a353c6a71085 0xa3432e484395f6 0x1976379888e851b))) (q (q (w 0x2f42379c4710941 0xf4428a4afb8266 0xf4630b864d118a 0xa0e14182f10551) (w 0x2e52178c49d0319 0x2eb41b6449d8a3e 0x146c2698a9886db 0x106c2338afe8a2b)) (q (w 0x2a6616482c28c9b 0x1c2c46b86b10f91 0x1c9419e87c98e0e 0x12f425684fd0dce) (w 0x1a0406a81c6897b 0xc3464886df1942 0xcc43aa87270e86 0x13f425e874d15be)))) (q (q (q (w 0x23ac1d1872e897b 0x1adc56f88ff0ece 0x1d0e39387550d5a 0x22aa064c0c9038d) (w 0x2c9418383cd0b82 0x16a44528a570662 0x129c25688691162 0x22ec29785330746)) (q (w 0x1dd43b388bd124a 0x29a435686b70e86 0x32443488b10f92 0x38e07188bc838f) (w 0xd4c4a7847d018e 0x316453d84f30a3e 0x106c2368015138a 0x11f620d8944879b))) (q (q (w 0x12b620d846d1735 0x12b43a1c58510d5 0xf34236841b0432 0xd3e1d4834e8433) (w 0x11b448089671155 0x2fc00b43a98836 0x43c231845d002a 0x11b42f58b9b0cfe)) (q (w 0xa8a05fc47d0836 0x176405682391332 0x11742c4805305be 0x24641ba8c510bde) (w 0x118211cc40308da 0x24640a5899f07ba 0x12921e6c46d0c4a 0x118c0c5839d0a32))))) (q (q (q (q (w 0xf342f5814b0682 0x118c55280128317 0x6fa1cec37508da 0x100c41485410472) (w 0x10ec5cd847d0432 0xe7422c846d0836 0x2e6c21d810f0316 0x106c23683cd0bfe)) (q (w 0x30220c5c47d0432 0x118c00b8519017e 0x11b400789c5017a 0xe7205fc18b08fa) (w 0x2c21d83410286 0x106c236835901e6 0x22cc009418b88fa 0x15040cd85cf094a))) (q (q (w 0x116402984031052 0x106c2368375073a 0x17ac0c580bf08fa 0x11b45d685ff10d6) (w 0xf340c580bf01ee 0x106c0c580bf01ee 0x11b421e847d0432 0x92438f40bf8836)) (q (w 0x2dc5ee81b50caa 0xc7c30b85a30b42 0x31b205bc6170e02 0x2dc13d80f78c2e) (w 0x1bfc36687b511b6 0x4541e184450dfa 0xc7c2a588b108c6 0x125a05bc5a10b46)))) (q (q (q (w 0x7cc38f86c50a16 0xac433e85e704f6 0x28f42d185a1016e 0x4541e18c010852) (w 0x4fc3ee88b1094e 0x2eec45284df0fee 0x137445d8617017a 0x22f42318815063e)) (q (w 0x5c48088550c9a 0x2fc26d8a7b099e 0x162441e40b7802a 0x1f7405b86f7142e) (w 0x118c40a831f027e 0x240442a864d117a 0x136c53d84cf002e 0x22b205bc015017e))) (q (q (w 0x2dc45788511292 0x193453d84dd094e 0x5c236801512ce 0x106c05f84db099e) (w 0xe246288b46802b 0xb7c58240b78872 0x2164454883f1592 0x20f418f842c817b)) (q (w 0x2f442a88a5102a 0x1c05b85890fba 0x5405f814b0022 0x15fc32685850806) (w 0xdbc28e8463022a 0x189430585ef08da 0xe5a008c3a90836 0xdbc20d80b7120e)))))))) (q (q (q (q (q (q (q (w 0x22cc029814a816f 0x118c00a80110b6e 0x1894305836f0a3a 0x2c05b40118836) (w 0x11b428e801106f2 0x1c542018015017e 0x24ba008c0bf0b0a 0x2bc200ac4d109c2)) (q (w 0x14e3ba82af0bca 0x181431485230cb5 0x17dc14283cc816f 0x2f8c62740bd8bde) (w 0x2fe00889dd12e6 0x180a021c0431069 0x514587418b8cf2 0x17bc153419b9496))) (q (q (w 0x25a449c87f2836b 0xe6427888968433 0x32942a442398722 0x50c0b742499526) (w 0x125213dc07308e6 0x7bc4fc42df8626 0xb5c0da8aac863f 0xd062c28870836b)) (q (w 0x81e103802313c5 0x21b21b7c3411129 0x17b42ae437583de 0x7bc17141b5836a) (w 0x278c014824685c7 0x2ab2014c27518b6 0xa1415242478cda 0xea607e8176873b)))) (q (q (q (w 0x5521e1c4bf0d1d 0x107433343cd8352 0x16c16243dd883e 0x10b666e8894858b) (w 0x298221cca650a4d 0x1dc222cc1ef15ce 0x332a23ec6e11942 0xbb224ac6230cae)) (q (w 0x144c26442ed8596 0x19c45da44a58a16 0x132618c87aa895b 0x292a26dc5fb0b79) (w 0x37c09a44f188e2 0x20cc48e837c826b 0x2eaa293c5ff08de 0xf0449745bd8cee))) (q (q (w 0x85c19b43838706 0x15d41cc8526842f 0x99613280428a4f 0x24a22e7c3c71301) (w 0x12dc31c873b0aa2 0x9344f045d991be 0xfe61fc85ad12da 0x6242e38ccf0445)) (q (w 0x108429180b71322 0x171404d418989b2 0xbec323409b925e 0x2a419b45eb8cee) (w 0x177c4998bb68153 0x29244c384330bce 0x1896270896a8bdb 0x2882101c2030ad9))))) (q (q (q (q (w 0x14643c4444b8896 0x31843e687d28adb 0x195639488148c8f 0x1a8a1d0c3a11029) (w 0x13742bd864310c2 0x110c3c68b0e8af7 0x1ff4082891b0072 0x1d14343833c8073)) (q (w 0xbe01786d68ccf 0x212a202c46d0809 0x11c41f9467d925a 0x1a4610c869087e7) (w 0x1a8e06d8067031d 0x1adc36c85e90ccd 0x2ad41a846cd8e22 0x1c6425a8975142a))) (q (q (w 0x104418682610402 0xcf456c82790176 0x1a8c3338331066e 0x1ba43ba818f00ca) (w 0x25a43848763130e 0xa6437886b502b2 0x2ee2c3841680cb 0x17b2100c0df0f3d)) (q (w 0x6f44a8433d81ca 0x10463df838886a3 0xa9a25ac5f70549 0x1fb22c3c0f1050a) (w 0x2bc22f6c86f0972 0x2abc43546d98e26 0xe72370c4731602 0x514563439d81e2)))) (q (q (q (w 0x4fc0a1886a8e03 0x14425a84608e27 0x332225ac14302e6 0x2c740214719919e) (w 0x1ca63ff88848e3f 0x105a3c6ca95111d 0x4fc5b3407180e2 0x31a23cfc4750aea)) (q (w 0x12fc31c44898912 0x5141648a0c8f57 0xc3413086e48f7f 0x1f263938331066e) (w 0x24323e6c4771599 0x16bc2f547f38596 0x19dc31245eb89ca 0x1c8e27587228c4b))) (q (q (w 0x2fba39fc4070e7d 0x162c20b47ff8ce2 0x20a63058b888b17 0xe4c1cd874314e1) (w 0x105a1c9c00b072e 0x19c459643978b12 0x162639980428737 0x1df20b4c16902d5)) (q (w 0x1814250416b88ee 0xcae19580428943 0x1721bdc2c906f5 0x1814379405d8ce2) (w 0x1cce30089948de7 0x3023a1c58f190d 0x163c5b140c18186 0x76e07381da8187)))))) (q (q (q (q (q (w 0x28a22b7c60d0add 0x185c58c458f81be 0x1b60db806c8c1b 0xe0a0c2c28b0309) (w 0x19a4146428b8702 0x9b61368416851b 0x105a0eec1dd082d 0x15e420b43838b02)) (q (w 0xb3e16784168af3 0x105a134c269082d 0x1ec20b40818102 0x1de03b841680f7) (w 0x105a0efc1df082d 0xb1c20b42cd859a 0x8361068416858f 0x105a108c211082d))) (q (q (w 0xb5420b41f783ee 0x84e109841685ab 0x7ea0fcc1fd03f1 0x7f40f141fb83fa) (w 0x7860fe81e083c7 0x9c20f2c1fd03c9 0x7f4041427183fa 0xb860fe82e08107)) (q (w 0xb7216dc1fd05b5 0x12ac54041fd83fa 0xa041648afc85bb 0x91e2fd8246882f) (w 0x1c243578ca10ccd 0x1df633c8a728b03 0x29ba419c1bb1575 0x179c361483d88ee)))) (q (q (q (w 0x84011801d051e 0x179c2f18818803b 0xa3e0ea8d1d085e 0x9b613682690445) (w 0x20c443e897714ed 0xe461cc8391088a 0x15b21ccc4b70c71 0x19a4215456d8a3a)) (q (w 0x4c00683928857 0x11bc550400d802e 0x37620d80dc802f 0xf0411a803503c1) (w 0xd61fe85ab0ac2 0xe4a0f0ca470fa1 0x5d40b88b5d01de 0xc4c56240ef828a))) (q (q (w 0x8d64b28bac82eb 0x8d456784d7030d 0xc940fd41878c9a 0xdcc14482c112c2) (w 0x1f404080730726 0x184a040c14502e6 0x11845ef82bb0cae 0x15d40a28a4b05a2)) (q (w 0x1dec01442bb8bf6 0x1bec4b488cf143e 0x1ccc1c942c18dee 0xaf2192c5f7083e) (w 0x2c8c11988d503f6 0x181c1648281082e 0x2ccc5894373820a 0x2cdc57885b70bca))))) (q (q (q (q (w 0x15860f788d90eea 0x2b222d5cb651701 0xd7436b45e3824e 0x179636c8c6a86bb) (w 0x6d655681050369 0x195e08081df0555 0x4143fe83250ab9 0x2dbc16d80ba864b)) (q (w 0x5245e38bd88abb 0x19cc395841b0bfe 0x7b408483928d87 0x106c2d5410996b2) (w 0x1460288b8083db 0x142017c033005d 0xb24500404d809a 0x16ae2be889880a3))) (q (q (w 0x1ec10885870725 0xc3c642407180e2 0x2b2a108c2611662 0x1d42187c3170b76) (w 0x58a001c0030196 0x18c45e2827918ee 0x2e3c21785a3095e 0x1bc43ba876f130e)) (q (w 0xd2c1a686e90dde 0x152c0ea897b0532 0x32720b1c043081a 0x49609283691446) (w 0x1552217c7090ccd 0x168c4d285a303b2 0x155627e844c83b3 0x9321eac3d51015)))) (q (q (q (w 0x30c431f89d10766 0x176a2c3c6230b5a 0xed62d8823d076a 0x134627084d10019) (w 0x176a0cdc37b0335 0x8c62e5823104e2 0x9b2270cc470b21 0x1e0a318c5db0b1a)) (q (w 0x20e460346d787e2 0xe0a3a8c6050a3e 0x10ec08285f5006a 0xd623d842706b6) (w 0x1a5c3ae8b150531 0xd6e0ea877f0eee 0x282a127c24f04e1 0xf6c3a8427188f6))) (q (q (w 0x106c23287e70cc2 0x146c2a243db8a3e 0xfc4006443b899e 0xff42d885da899f) (w 0x16c64bc800c8a8b 0x16c22faca930019 0x16c62328a9311e6 0x323aec4771725)) (q (w 0x5ac3ae85210a36 0x7dc0a489a082d7 0x2b4422d41f7858e 0x197c33085f117da) (w 0xc0411e465f8c0a 0xc0627c840e847b 0x1342207c9930019 0x3212bc2571316))))))) (q (q (q (q (q (q (w 0x138c00644f98b5a 0x6e4561800c8ebb 0x19c423886f30dae 0x19c412b46d78a3e) (w 0x3212bc6050a3e 0x19a4545818907f2 0x13821fcc6050c46 0xbf4006852309b2)) (q (w 0x10ae3348a8b0856 0x147c302819b137d 0x26c006419b8016 0x11b400584e309a6) (w 0x26e28f86711756 0x321d4c1b90751 0xff400644d98a46 0x161c05b800c89c3))) (q (q (w 0x158205bca8b0cd2 0x117c22e85f106ca 0x115c50945618c0a 0x32f412a81fa88af) (w 0x158212ac2c50cca 0xc444084561822a 0x20e04180aa8ccb 0x17c431489670019)) (q (w 0x2a9c2f882548c53 0x95628f86050652 0x2a620cdc4710335 0x161c26c46f3828a) (w 0x18143348adb1516 0xeae1d5874289b3 0x19c44c58221081d 0xeaa110c51f0c0a)))) (q (q (q (w 0x12dc1cc873b1622 0x10ac3f843ab91be 0x134c3ae440f914e 0x18ec25a834489a7) (w 0x12d6235895f020a 0x272c39dc4d50019 0x1d0e3028a271516 0x61c4ae897d125d)) (q (w 0x2c3268467046a 0xf541c183bc846b 0x209432d862b04da 0x106c3a883db0b8a) (w 0x1f9c23280110e86 0xef600586710c0a 0x28d404880770159 0x24d41368383037e))) (q (q (w 0x23bc1de83231306 0x15c33883db0b62 0x18143f3883911ca 0x15e43a8882509be) (w 0x2c23280110836 0x1de10487b880af 0x2ff2104ca270019 0x4145e4426d836e)) (q (w 0x28621c1c41b08d6 0x1f72139c2731052 0x27c2166c2cf059a 0xac4ea43bd84ee) (w 0x25a438782268057 0x4d2113c6af0d6a 0xc4c0d883311296 0xf56222813593b2))))) (q (q (q (q (w 0xc9c1f283111279 0x278417a824d102a 0x6243c485ad12da 0x181431186691516) (w 0x2ec42a83d5117a 0x10ac68741898016 0x62600580bb0312 0x23ec14c8cad0055)) (q (w 0x289c570402b92d2 0x93600586051396 0x62417ac88f1a1e 0xe4a0c4c0bb094e) (w 0x3ce20d80f304fe 0x129c3fb84b905e9 0x148c27c41898312 0x2c545890f09b6))) (q (q (w 0x62605d818885eb 0x30600681cb0181 0x7b45e08be706ae 0x106c33f8491021e) (w 0xf5607f87d4864f 0x83615f820d181d 0x61c1b689ab0f11 0x106c23382e715fe)) (q (w 0x22f443e82bf8016 0x1fdc25b888f094e 0x6260c488bb097e 0x622106c60b0419) (w 0x27cc42a41899a1a 0x2e044d58a7d018e 0x2bfc11a81870f12 0x106c0d888bd0c0a)))) (q (q (q (w 0x2eb440a800b08ce 0x2ec0c4423588ce 0x1fdc11a887c8313 0x12a44f14235911e) (w 0x109c43a836d83aa 0x21dc44084a10a4a 0xd2423485750362 0x1d444480c7100e)) (q (w 0xf6e437800b0686 0x8d21f2c57d110d 0x62425b84bf07b6 0x12fc11a8585094e) (w 0x22f211ac4a7096e 0x8d445d824d0362 0x22921edc815094e 0xd241b644a98ae6))) (q (q (w 0xfe600583f889b7 0x343a27cc38b1155 0x21f425c87f707f2 0x8d445d83db111e) (w 0x12e60db888c87b7 0xbd4102c205115d 0x8d44568575094e 0x7e2291c3db0aea)) (q (w 0x754032424b8496 0x224417a889280cb 0xdb420788a88ae7 0x31c07f857d05b6) (w 0x1d444489630692 0x2c0c888bf0ae6 0x15ce3e789ae881f 0x31c4448853081d)))))) (q (q (q (q (q (w 0x23fc139462b894e 0x278c0a48b170ed2 0xd24382885712b2 0x2e6c4f4817509e6) (w 0x106c1a1807508d2 0x2c2ff88910fbe 0x424361855c8293 0x9e41a7895882eb)) (q (w 0x1f2438d86670e8a 0x1abc38481d50bd2 0x18ac68c87e50da6 0x8d41ed8523081e) (w 0x422139c4a70312 0x5d43e941098d86 0x5d62c284450d7e 0x16140ba885b04e5))) (q (q (w 0x103c324852b0292 0x8d41ed862b094e 0x2a520a4c5230312 0xf6c253814917f6) (w 0x5d60d888168293 0x4262c284690211 0x9ce2ae846907c9 0x5d4139810907c9)) (q (w 0x148c20786490a56 0x129c0c4823507b6 0x2fec1f241098292 0xf6c25381490212) (w 0x22245cd83268213 0x17fc2ba841b08d2 0x7b20bac3e50293 0x2e6c2bf84910cfe)))) (q (q (q (w 0x229c20d84691112 0x17fc2ba81751122 0x345c18f88a882eb 0xbd4339864f0afa) (w 0x9ce0ba8ae908ea 0x129c2c281490bd9 0x1d406b84da864f 0xc9c44887f90fbe)) (q (w 0xdb2193c4a704e6 0x1d44448349018e 0xd3c2b98892869f 0x11d40a882f516de) (w 0xf941a7889087cb 0x129c0848273064e 0x148c1ed82350312 0x16142be88748213))) (q (q (w 0x1f4442d806484e7 0x19406f87d080cb 0x161417a88810fca 0x179c14b4065894e) (w 0x27da14bc1d512b2 0x213a032c27300ca 0x1fd209ac8a9026a 0x15f409a88811972)) (q (w 0x19cc2c282f50c9e 0x19423a84a7088a 0xf6c291810913ee 0x203a032c189046a) (w 0x13cc2be810985b2 0x15f428f88a8826b 0x21da09ac1350b56 0x31c09a836d0b0a))))) (q (q (q (q (w 0xd0c03a88890692 0x149a09ac00b0aea 0x27220c4c679168a 0x82c4498a1f0e1a) (w 0x1eec13387ff00d2 0x341fe83ff1012 0x19e444381d50312 0x1f4c2be846f002e)) (q (w 0x138209ac135110a 0x19e43cd82358312 0x2fec44282d9802e 0xc9c09a80ba864f) (w 0xc9e1b688a8826b 0x4d2084c4f30211 0x33e209ac065094e 0x20ac08a87d101be))) (q (q (w 0xd241b0800706fa 0x1524220819f0782 0xff41ff863f0f36 0x2ec00685ad12da) (w 0x15f42378017169e 0x10a4339858502a6 0x4d403284a70aea 0xd860328152869f)) (q (w 0x1eda084c7e90211 0x75455187c70d4a 0x42627986170212 0x1f0c3f081d50d49) (w 0x1ffc29f81091152 0x62400683fd07fe 0x129c2be80170cf2 0x4d41a789f708de)))) (q (q (q (w 0xd8425382d906c2 0x189c3b241098176 0xd2457a87530782 0xdb42d683fd0c4a) (w 0x2d3c00b8175001a 0x2c0a487d318c2 0xb3c4ec884a826b 0x1f4c4648c61026a)) (q (w 0x524449865d110a 0x3020a4c9f705ea 0x7b45e0835706a6 0x2e6c248867f021e) (w 0x106c03a84691112 0x2022060c5ff0aea 0x23fc44984f314aa 0xff437487ff0a7e))) (q (q (w 0x624443800d1952 0x11bc2be80170cf2 0x22143e98c610176 0x1512060c0c10292) (w 0x189c11185cb0e72 0x189457a87530462 0x5c00685ad07fa 0x2d3c33a82f50aea)) (q (w 0x129c4fb810f8016 0x16143f6414982a6 0x26ec11a4175898a 0x11bc337851f0a7e) (w 0x2ec0ba814883db 0x42403284a70182 0x226c1b685aa8183 0x31c05d83490aea))))))))) (q (q (q (q (q (q (q (q (w 0x52644280751112 0xc6440486991001 0x14fc27985170626 0x19e40c4800d07fa) (w 0x27dc30b8475002e 0xc9a0bac149021e 0x14641a480c7084e 0xd0c03a88890a3a)) (q (w 0x15d40ba8893115e 0x2ec005814903da 0x13cc551898880eb 0x131430b853f0a92) (w 0x43c00689f707fa 0x129c00b86790312 0xbfa087c15308ea 0x2be442c81ef0dd6))) (q (q (w 0x1fec45784c513ee 0x54c0f68575021e 0x30403a80bb094e 0x1d603284a70212) (w 0x2fc33b819d0b61 0xebc25240c18f2e 0x205418c87eb0a2e 0x22ec30b88691162)) (q (w 0x227444781910182 0x2eca084c07500ca 0x19c43a883fd0c52 0x22f428f88250ffe) (w 0x4420d84a70212 0x1d444e888f08ca 0x31f4384410980ca 0x99c1e0832d0692)))) (q (q (q (w 0xffc12487c1033e 0xc644b685ad07fa 0x208c40f88150f12 0x21f2087c6770fba) (w 0x4b4087814988da 0x19444e84a7021f 0x13e20bac0750212 0x2b2c14c822b142a)) (q (w 0x1c1c38488ff12d2 0xc643f58c3d077a 0x1f7406f8869102a 0x22ec08484c1095e) (w 0x21f2084c07502ea 0x227408488bd0136 0xf52084c07500ca 0x5d60a884450836))) (q (q (w 0x9242a183fd0ad9 0x132445e41898cee 0x67640a84f30a3e 0x11c40dc81891176) (w 0x23646358214833f 0x2f4c278870710aa 0x1e243e083190842 0xfc41fe8409117a)) (q (w 0x67c2a185410ce2 0x6e40c488bb102a 0x144c410419f88e2 0x16943d18517008e) (w 0x215413a89d9136e 0x185c18c842109e2 0xfc41fe88bd0f12 0x6742a185410ce2))))) (q (q (q (q (w 0x5d444781891176 0x20540dc847110d2 0x129c032889d0212 0xb34077404780ea) (w 0xb340a28a9702a2 0x29d417440ef82a2 0x13cc28f80e28213 0x38e3fb87dd01ae)) (q (w 0x1d403281491139 0x208c40f800c8293 0x21f20bac6771326 0x22ec262888f0022) (w 0x38c3fb814902ea 0x1d4032889d008e 0x172c31840e3894e 0xd457a80f30c4e))) (q (q (w 0x223c008879712e6 0x14ec28c851d0cee 0x5d42b685ad0312 0x12a201ac00b08e2) (w 0x99c118894d03aa 0x96443d40f38f82 0x8342e588550bb6 0x5262d68c5f0af2)) (q (w 0x83608a81450ba9 0x8340a480e501e5 0xc643a98109006a 0x14ec40a85ad0c4a) (w 0x19dc28e856d037a 0x11c43fb81750312 0x11c25380358c92 0x19403a889d01c6)))) (q (q (q (w 0x194c1e980ea81e7 0x1b2447f81b3008a 0x33c07081930e0e 0x205418c81e70662) (w 0x38c0a888b109e6 0x1fdc07988bb098e 0x2152022c075008e 0x22c40228935127e)) (q (w 0x22ec262888f01c6 0x1d402387f701e6 0x3405884a0808b 0x1ffc412840307fa) (w 0x38c2388045117a 0x129c0328075113a 0x11e03d8712808b 0x32007c00f0345))) (q (q (w 0x32032c4e909ae 0xafc326818709d2 0x233203ac00b08ce 0xa54126407b8632) (w 0x173c29a40b19516 0x237c38787670a5e 0x38e35786b50d6e 0xfe445e807b1029)) (q (w 0x22740588d0e80f7 0x19c1e6818281e7 0x1a7c35e83b10002 0x1d5c52b83371662) (w 0x2c443d586370c32 0x1aac3d481950332 0x292438486af0d2e 0x3cc45d83c312fe)))))) (q (q (q (q (q (w 0x21f42bf88a503aa 0x22c402287f701ae 0x6096889d0fba 0x227443e80751a1d) (w 0x34c402040018002 0x8642bf86af114a 0x22c4022887d139a 0x223c06f889d025a)) (q (w 0x21f2020c7dd0002 0x1fdc4fe88bb00f6 0x444780df0082 0x644e87dd008a) (w 0x32020c52517d5 0x19e2368463133e 0x270a03dc00b0445 0x2c4c140f38016))) (q (q (w 0x52600589d08213 0x1cda0c1c00b0b2d 0x2c49741878016 0x68e00589f48327) (w 0x1b6a0d9c00b0d35 0x2c17e41e78016 0x8ae005854e8447 0xbb2068c00b01a1)) (q (w 0x2c4e542318016 0x9360058590846b 0xdea15fc00b0e71 0x2c03642cd8016) (w 0x176005805c80db 0xa2a00ac00b0029 0x2c24a428b8016 0xba6005895c859f)))) (q (q (q (w 0x1efa01cc00b0071 0x2c2c342ed8016 0xc9e005842a85fb 0x18c212bc00b04ad) (w 0x2c05b43438016 0x2e00584d8816f 0x152c50a80250ad1 0x207440a402593c6)) (q (w 0x22ea1abc045069f 0x16cc046434f869e 0x1e1433d86a10172 0xd3411685a70f02) (w 0x278c2f48b8f0696 0x37c43485771156 0x1aac0ca819903aa 0x1bc450f876f0d6a))) (q (q (w 0x56c4528ca90dde 0x223c06f80450c5e 0x1f74000887d0022 0x22ea046c7f7025a) (w 0x2b205cc08d06ae 0x29c030835784de 0x263c08a8155037e 0x66410d81fb010a)) (q (w 0x1ad4355805d1436 0x32a457186f110aa 0x56c2bb88a51156 0x147c338849d07da) (w 0x23405c88bd0c0a 0x11b402287f70806 0x21f4008888f01be 0x4b417087dd0002))))) (q (q (q (q (w 0x223c272810e810b 0x21404d88bd0022 0x22f41a7800110fa 0x443e80850136) (w 0x40c1ae4001808a 0x2362928390810b 0x9d406780e10271 0x1c1c0fa88d913b2)) (q (w 0x6c41898add136e 0x21a422280b1117a 0x1fdc13a800102a2 0x186c61285288173) (w 0x4a40f9870901c2 0x23044f98721025e 0x20541888bcf136a 0x9d443488b1008a))) (q (q (w 0x40c05c88ba8207 0x343c44e40b98fee 0xd665280348207 0x5fc0be817b0049) (w 0x2e3c0ca8199045a 0xd2c3ba876f0d56 0xdb437486ef0de2 0x960ea80e50532)) (q (w 0x1ba446c8a4f1029 0x7bc05c888f05fe 0x75449d40b98fee 0x2c445284f31176) (w 0x4022857f126a 0x96c4ad410f90fa 0x5ec3c089970d0a 0x66411685a702fa)))) (q (q (q (w 0x1dbc3558b8f032a 0x1bbc378834d143e 0x22940ea8ca906da 0x22c4434862f0afe) (w 0x2a3209cc0e5073e 0x1d5437181990d3e 0xc2c18a86ab14ae 0x29143ab8a490e12)) (q (w 0x39409c88bb067a 0x1e241cf810f111e 0x5140468aef102a 0x343c09680b910aa) (w 0x1fdc45880451156 0x2274000887d08e6 0xd205cc87d0aee 0x1fdc000820d08c6))) (q (q (w 0x21f405c8011111e 0x4b4654822e806b 0x22ec56087a90d2e 0x39402288bd006a) (w 0x2e4008888f0fee 0x17dc12a403590fa 0x25340a28a4d060e 0x99c57181d510aa)) (q (w 0xe5c2bf87c1114a 0x22ac01a851f1146 0x223c072800108e6 0x1fdc43e80b90022) (w 0x1b201ac87d0aee 0x1b6305825f0846 0x7cc61285d90755 0xc441988a410e12))))))) (q (q (q (q (q (q (w 0x4a434040b984ea 0x7bc4da410f825e 0x1f0412c826c825f 0x25043848a57066e) (w 0x30a09cc57f114a 0xc0431c81cf07ce 0x250449487630a62 0x1c3c279817911be)) (q (w 0x295c62c88370e12 0x1cc3e0886b183e 0xe7c09c807f00fa 0x11cc01a8869008a) (w 0x2bbc3c4407d8002 0x1f40a280c3811a 0x223c40a812f10aa 0x40c1fc80751176))) (q (q (w 0x227443e8473072e 0x1d645580350002 0x62203ec47117e5 0x1144a4410389ca) (w 0x40c45d80ef10aa 0xd400084710372 0x22f402b86d681df 0x40c45d819d01de)) (q (w 0xd403a81b908e2 0x51403640578002 0x2f4c63587c110aa 0x1c4437f88150632) (w 0x22f460f8ac10f52 0x22ec36b851d06f2 0x67c08184df19ca 0x11c4455804500ae)))) (q (q (q (w 0x401a80750372 0x26c07788bc80af 0x1b601a807500ae 0x51438981fd1379) (w 0x1b40cf8ce508c6 0x1d423881b900ae 0x61c580350002 0x57a01ac9fd10fd)) (q (w 0x37c348405781c6 0x5145e682ba80db 0x311203ac41b08ea 0x2262071c31315aa) (w 0x912077c84f1562 0x168c3bb81038c36 0x82209cc9411382 0xae45e641559516))) (q (q (w 0x10633689630082 0x220201ac03510dd 0x137409a41798f1e 0x306214862f0182) (w 0x201c060881d13ed 0x2ec2ba887710e6 0x22040bc80450002 0x1fb401288068183)) (q (w 0x216c3398409146e 0x21d42ba887710f2 0x99c244402588de 0x37c01284410f72) (w 0x21cc43a886f03aa 0x2022012c0bb0afa 0x1ea43888c3d0e7a 0x220401289f71582))))) (q (q (q (q (w 0x11400081790182 0x3065e08650804b 0xe92012c0250fa1 0x186429887a90ace) (w 0x269c38487610d2e 0x152c4a0835b0532 0x21dc43a887f03aa 0x13cc063887310b6)) (q (w 0x1044f587510ca2 0x128405d82db02aa 0x106c23489630afa 0x212a020c66d0aea) (w 0x237440341358996 0x6761d8819882fb 0x417a8a8b0269 0x4d40be8848826b))) (q (q (w 0x402280250082 0x1a74355819c826b 0xa3c654811d0de2 0x1abc42d8875100e) (w 0x1b400e821900d2 0xc9c323886f0fda 0x15f405d8041026a 0xd40228001004a)) (q (w 0x11400080250082 0x138c1df823c803b 0x1744003801303ca 0x23a42b785cd0b8a) (w 0xae41948aa70be2 0x184c11082db00ba 0x149c0f6851f0cbe 0x15f405d887308de)))) (q (q (q (w 0x19b42ff8575003a 0x16143e88001004a 0xf2463c40138002 0x24d45e08007150a) (w 0x17fc2ba841b0eb2 0x1be200ec14508ea 0x13cc1b285e50bba 0x7bc13a845f08c2)) (q (w 0xd610a88ac804b 0x30200ec57d0039 0x16c43be816702da 0x17fc293857d0cf2) (w 0x92020c41b08ea 0x12c444c80850032 0x213463586f712d2 0x226c406801d0632))) (q (q (w 0x15d420d8041113e 0xb6200cc4750bfe 0xa444c830509ca 0x25a44678a1f0ef6) (w 0xc4c63586f70df6 0x134200ec57d04ea 0x9650581bd07e6 0x193c45c801d1091)) (q (w 0x201a00ec4750ce6 0x6400e89f7103a 0x6644080bb02f2 0x228413a831110b9) (w 0x293a00ec8511022 0x7bc40b88a70582 0x27042d181028053 0x203c0ea855706b6)))))) (q (q (q (q (q (w 0x212413a8029025e 0x1d40aa80bb003a 0x64250857d0836 0x298a00ec57508ea) (w 0xa342db88750d52 0x341d984ed1862 0x19b42ff8a8b05ea 0x1b62ba84a10afa)) (q (w 0x221c45380b9101d 0x155c09c802880eb 0x9d4036807503aa 0x6405d857d003a) (w 0x7642488b908ea 0x3202014c4750c9d 0x226c2d5884d0622 0x2ec2ba8041101a))) (q (q (w 0x21ca020c66d0052 0xc1c43d406d84ae 0x1ef432f87f104ce 0x3bc451851f0dae) (w 0x19b402088871132 0x15d423a857d0176 0x76c437406d80da 0x152c13a84b102ae)) (q (w 0x10445c806d1092 0x19b405d8029003a 0x400985850032 0x30ac40a4001808a) (w 0x6657d88148027 0x10b200ec8c302b1 0x88c5a840298002 0x35c25f80568083)))) (q (q (q (w 0x306c11486e4808b 0x18d41878b49066e 0x237c47f870f1582 0x185c35786ad0d6a) (w 0x2b04441863480af 0x4c44a406d8c2e 0x4670889480eb 0x2a41d38b24810b)) (q (w 0x1d8c3848805164e 0x114524868f0d56 0x35c27a84fb097e 0xe5c2bf81a4808b) (w 0x35c43e8001112a 0x3242054c7f70fba 0x57c18e86af0056 0x8c218402b81be))) (q (q (w 0x89c0ac8c8f0042 0x1b9c20680df0056 0x8639e84c1071e 0x63c1cb81d5045d) (w 0x2c1a011c87d0fba 0x129c368402b89be 0x4843e0858f0376 0x8c1cb881500d2)) (q (w 0x223c20687dd01be 0x22f4014889d0056 0x21f427980a9010a 0x2252011c001112a) (w 0x8c3ee80010872 0xcc455b8c908053 0xe8c59489e2810b 0x1d3c3b387730aaa))))) (q (q (q (q (w 0x32c06f81d50d9a 0x187430f8b408173 0xc6438385170d92 0x1f0435c80850242) (w 0x7fc3408687102a 0x21a40c38677007e 0x223c0c888951162 0x30661588ba810b)) (q (w 0x343c44e8815010a 0x21f40008895117a 0x36c06380a90046 0x1f7401480df0196) (w 0x88c1d08854810b 0x444a84eb16a2 0xa406f888f0152 0x320a065c0850fba))) (q (q (w 0x1ab44b488d711ea 0x130c3b040db8d5e 0x40e261874681df 0x14cc08183c511a5) (w 0x328423e838f01de 0x75449d84bb01b6 0xa4c40a8121025a 0x444a88b110d2)) (q (w 0x37c2bf88a50046 0x22ec43e87dd0052 0x33d401540238196 0x214011889d129e) (w 0xa406380df111e 0x8e3ee887d0152 0xa52014c9c70c95 0x188c11a865b0b8a)))) (q (q (q (w 0xa1c03d402b8cd2 0x171c2d488fd0396 0xf7c519829507ba 0x19a431186070b82) (w 0x6444a4085944e 0x10200cc8550002 0x7541d5404189d6 0x24ec3b0824304c2)) (q (w 0x12dc19589ed16d2 0x10a054ccdd0086 0x8ac14a40cb972e 0x21408482cf1536) (w 0x113a015c6070056 0x6541d281a9078a 0x1a5c35585df0f52 0x1c246548a49134e))) (q (q (w 0x36e0ea89290e8e 0xd6460c84ef06fd 0x65a077c40708fe 0xe9439a87a90d8e) (w 0x2c6a04fc1af013e 0x107c144809f027a 0xfc09880ef0726 0x31c06780e10d02)) (q (w 0x14c4396838d01b6 0x205427f8241145e 0x1d8452b83310f82 0x211449487090d96) (w 0x22c443487f7097e 0x8c00088950a56 0x15fc452812d03aa 0x6401588bb10fa)))))))) (q (q (q (q (q (q (q (w 0x2d54452403f9a1e 0xac45d812d0afe 0x8c23f8d0f0032 0x4f40b7409f90fa) (w 0x6dc03f8407011e 0x295c19b87c104b2 0xfc07f809f0e12 0x21f4011847f025a)) (q (w 0x2a409640198032 0x444a8019111e 0x14240bf84968033 0x27e26e8a20807f) (w 0x3122015c02b1441 0x19c423d897919ea 0x89424f40a9837a 0x15fc45282670632))) (q (q (w 0x22f4288887d025a 0x1f0440a8001112a 0x112c03a88ba819f 0x6444e80cf037a) (w 0x1d645e80010046 0x33e000875b1129 0xc1c50f8b8512b5 0x754654894d0dde)) (q (w 0x5840b6857f114a 0x8c43e812d018e 0x1c241a4871881b7 0x15dc196843f1156) (w 0x12b42e283070cb6 0x100c338853f0e2a 0x16dc3a540e1914a 0x15dc330808b1156)))) (q (q (q (w 0xc1c18a87750d56 0x32a44a686e90de2 0x754070888f01ca 0x21a406d815b114a) (w 0x33c30388951162 0x1fdc40a812d04ce 0x19c429f84a70002 0x21f4242840300ea)) (q (w 0x36e00c889d0046 0x17dc14489450225 0x5b44a6830712c2 0x152c64440e1818e) (w 0x22ac044836702f6 0x15dc0cc808b032a 0xc2c18a87750d56 0x32a44a686e90de2))) (q (q (w 0x103407284c5010e 0x754070894f111e 0x22ec44a88b110d2 0x33d459e813d0056) (w 0x99c067800101b6 0x21f403a8815025a 0x8c3fb8019113a 0x82a015c87d045e)) (q (w 0xcb4120868100c6 0x654044817b04ce 0x287c35587090332 0xa6437786f112d2) (w 0x15fc45281d5010e 0x129c447840d01ca 0x21a4015895102d6 0x4b400088951162))))) (q (q (q (q (w 0x21f403a88150ce2 0x1fdc00c889d0046 0x2afc02d8c028057 0xefc1db80ab0e7e) (w 0x31241b5823919ea 0x1fc0de80a906a2 0x12140a8802b0f82 0x19c4011887d0806)) (q (w 0xae00c889d00ea 0x6e465d8ce71981 0x1d4338802b00b7 0x8c00c889d10fa) (w 0x8e34c8a948033 0x14ba015c1d30d45 0x219c00c4063899a 0x7bc5078b9880eb))) (q (q (w 0x2ec00c408784ea 0x6400083408113 0x15d433289a28117 0x54a054c08b0032) (w 0x2a442840ab8ab6 0x22a2054c0190aea 0x2ca067c8810afe 0x6404582730bc6)) (q (w 0x62054c0a90112 0x15f400c40db8ad6 0x396200800c81c3 0x642c280e110e9) (w 0x72468c858081c3 0x36c07081d50172 0x2e6045808909fa 0x1d1c43288cf067d)))) (q (q (q (w 0x3fe42d833b0afe 0x22407f84990171 0x201a05cc0190116 0x21d42298709187a) (w 0x21cc2be861109ba 0x6404480ab0b0a 0x1a3c21740ab8172 0x35c0ac84c70236)) (q (w 0x98400140ff9942 0x1a5c39383370cce 0x3fc03687a90e22 0x15c650847d071e) (w 0xe01585070a1a 0x32443a7844d0d0d 0xc0e485170d9a 0x22c21486170056))) (q (q (w 0x152c04481d903aa 0x27dc30b80db04e6 0x164c00c80b90156 0x2ac4fb827317fe) (w 0x1d2001c0190112 0x10c30b840d00d6 0xc54a801880af 0x15e04580570007)) (q (w 0x14342dc83670051 0x1a0c25780208053 0x185c02b802901be 0x22c001840d0086) (w 0x103403588131006 0x22c00180430c2e 0x2492001c0191242 0x35c02283c30ec2)))))) (q (q (q (q (q (w 0x11627a82928043 0x1b3c0d78b430301 0x25bc3a783cb0e22 0x299c1c786bb11a6) (w 0x1dc4002c4bb000a 0x745bc802b008a 0x1e543f6804110fe 0x78427f85590fb6)) (q (w 0x161443c885b100e 0x2a42b5808902a2 0x7600c80030116 0x2a6c39185c50365) (w 0x4443f7822316a2 0x22c05488090e52 0x64001866d0a56 0x1a2c0024003803a))) (q (q (w 0x4843ed879516f2 0xac01088090e52 0x217c0018835008a 0x224295801d1116) (w 0xe04580190ad6 0x35c5d08a071951 0x1bb445a87b8800b 0x1fb426f84530d5e)) (q (w 0x11e440381e1000a 0x544139858510e6 0xc00c80890116 0x1aba001c019152a) (w 0x16666820104c6 0x201c0f0812502c6 0x54443b887910b6 0x228200ec0df081a)))) (q (q (q (w 0x20442c18b5b03aa 0x48400240218aea 0x37c2c18865101e 0xce44098162800b) (w 0x140ea829716b6 0x37c00e8021024a 0x22c2ba8003081a 0x1cba001c0190112)) (q (w 0x168437484ab11fe 0x30041488c831382 0x185c000836f09fa 0x25043a3400583aa) (w 0x179c13b89db169a 0x30042a581d9000a 0x16ec30b800106de 0x8c3fa401d8b72))) (q (q (w 0x1f12010c0190ce6 0x812015c0190006 0x33a020c0190aea 0x2240f78275136e) (w 0x1143e78920808b 0x10604480190082 0x19cc011802110b1 0x27dc00c80410056)) (q (w 0xd445740218032 0x81a01ac0190aea 0x2d540ab87730da6 0x33c0ea84b1004e) (w 0xd40f7831f116e 0xc48b800106de 0x4dc47a40278c5e 0x141b4868904f2))))) (q (q (q (q (w 0x2314280801d1922 0x185c0ec860d145a 0xc1b784fd0362 0x24842c9854b0002) (w 0x2d5438487470f5e 0x84013856b04e6 0x22400189170032 0x21244138c80800b)) (q (w 0x15ac3e8887505a2 0x19b42be85851246 0x245c00c80050c92 0x6454a80890006) (w 0x7649b87ac800b 0x201a010c4a317e9 0x2ec0ea89d3003a 0x41b7858504e6))) (q (q (w 0x8c059401d8032 0x70c33c801d0f8a 0x1600c8003000a 0x19e43cd889709c1) (w 0x19e42a1851b090e 0x2a4426981b9090e 0x26b4297401d8372 0x1c7c4a183988047)) (q (w 0x9e021834b0b42 0x12c46885930045 0x12dc2ec8cf28047 0x1407081c30086) (w 0x41b780190b16 0x1a0c3b08022806b 0x9c01a81d50bb2 0x30040e184b701c2)))) (q (q (q (w 0xdbc002840d0086 0x130407540238002 0x38c4b880d301ce 0x6405d8275010e) (w 0x10c30b840d0052 0x4001836f000a 0x336c55e88068007 0x15f443a8163018e)) (q (w 0x1fb4001884905a2 0x300443c88810d2a 0x6401580bb081a 0xdbc00280430046) (w 0x642c280db0002 0x121c33c801c8007 0x21d40e28162803b 0x1405d8c0110f2))) (q (q (w 0x36c2be800106de 0xac0118003003a 0x600c85850032 0x25c004800f0105) (w 0x161fe84ce8007 0x21ba004c4e70e75 0x14ca007c8710086 0x6636284fb088e)) (q (w 0x3200ec4c70759 0x19c454889790876 0x11ec0de84090047 0xddc4fd8392804f) (w 0x142014c60904fe 0x19cc301402b828a 0x17fc25a40358002 0x106000860305ae))))))) (q (q (q (q (q (q (w 0x11600082fb1779 0x245443e86730369 0x6d2025c0010852 0x14600086730902) (w 0xbec51d85f70551 0x11202bc0010216 0x56a035c4eb11ee 0x42c035406d8afa)) (q (w 0x1594424406b8002 0x14a03ac87710e6 0x7a4659405391b2 0xfa041c2b50562) (w 0x28c201fc4130966 0xaa043c81517b6 0xae000860b020a 0x22652f82df0f69))) (q (q (w 0x22e00084df1085 0x2a609381ef14b9 0x30a055c8d918ad 0x178437a40b388e6) (w 0xc4446087210e0e 0xba40a184608173 0x2ae41c940c38726 0x407e81b716ee)) (q (w 0x34e0218340819f 0x35e03780790725 0xa8a06dc00105ed 0x415340df8002) (w 0x38e00082c281c3 0xaa2073c0010549 0x415540eb8002 0x40e000810a81ff)))) (q (q (q (w 0x3e2078c00101e1 0x408040f98002 0x42e000829c8203 0xa7a086c0010219) (w 0x414241118002 0x46e00082808227 0xbca092c0010535 0x4470412f8002)) (q (w 0x4de00082a0826b 0x254a09cc00105f5 0x43a041558002 0x56e000890a82af) (w 0x41a0afc0011081 0x407941078002 0x58e00089ce81e7 0x277a0b3c00113ad))) (q (q (w 0x4119416d8002 0x526000814882f3 0x28420bdc00104a1 0x4181417d8002) (w 0x606000890482ff 0x3b20c7c0010ed9 0x42cc40ed8002 0xb6000802c832b)) (q (w 0x29e20cbc00114d9 0x442341998002 0x67e0008a86833b 0x266a0d2c0011511) (w 0x430141a98002 0x6ce000882e8363 0x257a0dac0011211 0x454f41bd8002))))) (q (q (q (q (w 0x72600082f8838b 0x2b1a0e7c001041d 0x407441d38002 0x756000899c81d3) (w 0x28020ecc00115c9 0x452941db8002 0x7a6000834683cb 0x1f2a07ac00101e9)) (q (w 0x406841ed8002 0x7d6000823081a3 0x218a0fec0010869 0x44e241ff8002) (w 0x81600089268403 0x1e62103c00114a1 0x42fe42098002 0x83600089a08417))) (q (q (w 0xc2107c0010599 0x43fe40318002 0x8660008344842b 0x2ce2110c001161d) (w 0x40b442238002 0x8960008b3a82d3 0x2bda113c0011085 0x416442298002)) (q (w 0x8b600082ca8457 0x3f2117c00105ad 0x408240fd8002 0x8c600086a6820b) (w 0xa0a05ec0010179 0x40c542338002 0x8d600082d48317 0xe7211cc00105a5)))) (q (q (q (w 0x4370423d8002 0x90e00085ea8483 0x1fca0efc00103bd 0x401c42458002) (w 0x94600082ec8073 0x77212ac001058d 0x419241dd8002 0x91e000824684af)) (q (w 0x1c212fc0010e01 0x417e40718002 0x9b6000841684c7 0xea2139c0010cad) (w 0x41b942758002 0x7de00081f684ef 0x2da005c0010015 0x425a40b78002))) (q (q (w 0xa06000838284f3 0x1bca0cdc0010335 0x19dc01240018002 0x8bc464402588e2) (w 0x13cc15987068507 0x20543e0854117a6 0x11c40dc84b91566 0xc4c09f846301e2)) (q (w 0x16e338805a827f 0x9f2029c1ef00a5 0x252c50b410f821e 0xcba142c313187a) (w 0x1ed438886ff0422 0x16e4373828507a2 0x1304257831303de 0x3346808a288423)))))) (q (q (w 0x8d446441f383e6 0x82e105887c846b 0x80c05542858fa2 0x34c51040ab8eea) (w 0x237c5554203906a 0x2892143c7090bc2 0x10c06681f306ce 0x5c2066c127081a)) (w 0x3f40dc8275008e 0x2f3a023c23908e2 0x5c609988c1050e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1108003718585311385),(1,20554820153698448717417629062386637177348890435625),(2,15101280465),(4,139103053717710),(5,140204712845502),(6,14631420108),(7,117661972889724),(8,123709488275657),(9,136347965694039),(10,9335065932723656401095),(11,1121520017039089871),(12,32705024531957786492596703319439691634372833034284),(14,10478313626156275048468),(15,153933305790469),(16,633902377437140878856579334304),(17,9408852906269581377696),(18,1139534415212519569),(19,1148541614333042833),(20,69823436044574059863941252),(21,1144032517147779225),(22,1026874047126118425),(23,972895731307323525),(24,7969952807728494747781),(26,139104932782233),(27,108313439338637),(28,8302025743848871223449),(31,15385147557460805148701),(32,1139547609352544409),(33,8322211925),(34,1139548160517644445),(35,9150598488684133294120),(37,139102516740249),(38,9076770979996406718599),(39,7969930299079092658311),(40,1139547609218220185),(41,15237474514132776968233),(42,16644644966),(43,1139529467276066973),(44,972895728220299359),(45,9408956494008007499929),(46,1148541614467506348),(47,64987179143083960426365063),(49,58488547095799759462919609156178034716),(50,121510330744989),(51,9076811512392449597590),(53,1139540462594072733),(54,229),(56,101165338533928),(58,69521499670006188980494361),(59,10921373290729117630472),(61,12483674284),(62,1013428127551135879),(64,631414709962808406561548083348),(65,1000349247404596392922376904726),(66,9408979024651333648567),(67,136343133143065),(68,572025878663061559),(69,1013428677710069917),(70,9408956488510851981462),(71,62871559003799854209179781),(74,7416370328338242347144),(77,1148541614467653789),(79,1139547060267884758),(81,4422080338314117699579800034803847),(84,3800421126440300650521),(85,1022605575802674493228335947814),(87,4219246330294658315468693994274948),(88,1148557009845149909),(89,77078171553879253385945238),(91,1148557009711120599),(92,4612122897830362996765),(93,2039848),(94,68010010372119423301869720),(95,1139534415213011132),(96,1135043454062747679),(97,609131789255712103353845694596),(100,423386195674996755),(101,1116946039740997687),(102,17614360247766570382583545565578321945),(103,7969822188495894102161),(104,140754468700334),(105,136903559970901),(106,14942159953224739758086),(107,110510717673609),(109,12684992669),(110,1013430876867567812),(111,103366442500260),(112,101167016476820),(113,1107989974287310998),(114,119860794867857),(115,103366442500244),(116,1033125767164584837124),(117,103366039732372),(118,25389877308237277976117252),(119,41875225656878787500975886538978148485),(120,10268876947),(121,12685000861),(122,139100570230931),(123,63473212974265539158703144723340951583),(124,14295408787),(125,63145226128565795207236617598166122512),(126,10537345173),(127,103366442385556),(128,10268876933),(129,14295474325),(130,14295441557),(131,1139511873076699269),(132,140200551833772),(133,12685090965),(134,14295408773),(135,65969227100266820102851095985805058052),(136,12416491669),(137,1466515),(139,1261054626988498963),(140,74961592143371466979074180),(141,1499315),(142,119996218156275477900419097),(145,572008833413799958),(146,12416606357),(150,2031656),(151,16980091067),(154,1130522268021629061),(155,12684927125),(156,16980091037),(157,13208332683068297371689),(158,1116993323170717828),(159,2765598694475247739784071511201611423712469033),(164,16980091054),(166,117657945956485),(167,117659959222405),(169,16711942240),(170,136349710721108),(171,103366442541220),(173,136901815623844),(175,136901613240344),(177,136901479923860),(179,972894631594852505),(180,959350843404001413),(181,9445881507353623863456),(182,101167016550548),(184,4612077878327904559133),(186,9335065933273747882199),(188,9298019301845458190484),(189,1107986675685253270),(190,7969822200041236013189),(191,1148555906038071444),(192,139104932700317),(193,9408979012007151444116),(194,628937015609942896494368686227),(195,9335065928324669931654),(196,76473708689116732172460192),(197,136904298913945),(199,1026939476592099475),(201,981902929958609095),(202,139104261480615),(203,136901949841543),(204,7969898764533436194949),(205,1148541614467506329),(206,103366442500229),(207,990910129817329821),(209,77380661294714143680905388),(210,77682818922118456211341465),(212,118207836004499),(213,435579043897361968613270922093486078681105),(214,12986944727637142265879),(216,140754200223897),(217,118211795820677),(218,959382182840967301),(222,120960709206169),(225,1835104),(226,1121513417485877405),(227,982999348172499781774869766169),(228,140754468700333),(229,15436906723),(231,140754468642973),(233,1107986125392388246),(234,139104999973021),(235,13134536697925339521029),(236,1148518521434742934),(237,9372053976120137269396),(238,11611185192),(239,11074052136),(240,109961364037655),(241,1026915284114505769),(242,1153061709319749811),(243,549710667369995835210221011076),(244,140204713115831),(246,140754468700347),(250,140204713124023),(251,118209782013992),(252,1035927981531652137),(253,1035923583015108649),(254,123709488275613),(255,140754200232119),(256,120960776315027),(257,117661972267093),(258,65289853518031261231677588),(259,1148554809278398647),(260,1107986675685048468),(261,15101132953),(262,968375087236694166),(263,1107994922022281365),(264,11602063193991935350354824029495213676776659427353),(265,6789194543930004275240),(266,117110270623897),(267,792313664997641931332159815738),(268,65289927318511757613498502),(272,950360136958001300),(273,117110606168211),(274,1013427027905683609),(275,990910679573217437),(276,123709756711065),(277,12416639129),(278,16711622839),(279,16711622809),(280,990910679573004421),(281,102815344337044),(282,1139547610023649320),(284,12416393256),(286,103366442295443),(288,74961333821383394848874628),(289,139103321825437),(290,1148554809278374071),(291,140204444418201),(292,633901773822803815281433641120),(293,1035927981732978729),(294,1153061707239055532),(295,797231701709414441),(296,1148536114761793689),(297,13825794191),(298,12416639016),(299,75263602223827192726626436),(302,402911936794567094396327479338964495679492),(303,1108003718115483801),(305,1153061709319946445),(306,572010484829167671),(308,11879702568),(310,117110606323865),(312,9445746396616023285905),(313,846777895284154408),(315,5172638440232180370413454722539561),(316,77682819070744941636812953),(317,7933005263191407755399),(318,767554863178799545422083964932),(319,8523368657784918974599),(320,118211795853465),(321,1139547610023649433),(322,15101132824),(325,71334740906558483267641484),(347,888879335660382870523494055958),(351,12483698833),(354,9076694405056833142919),(366,1585335794821455903),(369,572013783833567273),(370,136354073288905),(371,9408956488511255027847),(372,968384434159108228),(376,121508518396059),(388,3959873558),(397,1139534415078727881),(398,34086538346504),(400,279249567927812104),(409,29058646064),(417,5192910948734107343373345679278266),(426,68010047270111171421732997),(427,7674624737122832187528),(428,990909029500002437),(431,1026932878649892996),(433,3800421130838347161625),(439,1753174),(440,65289669037080275546341511),(442,4686022494356817502249),(444,8191327264457945718919),(455,15053020595190753755202),(456,9150584977888606625942),(457,9798992004),(458,77379554458557169307951257),(459,1646632),(461,1148541614803247264),(465,193520556818509),(474,77380034028856642444304548),(487,900805697582309397),(492,633902378359595182179548192902),(494,117112150016204),(500,1585335794821341201),(501,12988021090698809409552),(502,633901471517561934779009015964),(507,4686035992509906411545),(511,9445746394416463192209),(514,68010268698601747129802897),(520,65894427067769522454855813),(524,1648386740299874350),(530,9076816019291618295955),(544,900803498021822473),(552,279245718563242001),(555,552186547448562092710214901893),(556,9150048961561348087830),(558,999917878962077846),(561,1013428127551529110),(577,626466576952128180762808254664),(583,986407079945412756),(585,1116962534965649500),(589,609133602681357536392912240786),(590,9445881507353758081184),(598,140202833731774),(604,64987179102553213584441489),(606,2576128492271973256361501207535641),(616,139103322218702),(635,572025878663118940),(636,2031718),(641,572025878663045151),(650,1148541614735728785),(651,69827176415294),(659,1121520016971981000),(662,1860039978256883743),(678,1135037413527748780),(681,12819284141),(685,1139547610023633080),(687,3579082729299630088217),(688,8377266582831528379412723481780247),(693,2039910),(694,1117016417613045964),(701,633901773084934052332917293244),(708,572010484829167636),(710,1117019166727536681),(714,7859218300090709098629),(717,3800308532600855928854),(718,1144052860663316666),(728,1153045214095122592),(730,1022613434336321741398120587289),(734,9335065933273747873993),(735,563017030140936221),(741,1144045712428351662),(762,77379554472072916932067488),(775,563017030408970281),(784,1711436585126035507),(786,139103322087612),(790,1396163716931960863),(800,7748194942240954539450896461873196),(806,1148536116775346377),(808,564566552341255224669725327508),(810,136347965382711),(814,14227914836),(815,633902377621617325143594959038),(816,1153061708313116862),(817,62870636662084321626095751),(821,7674750854405274304647),(830,9298113876332685008950),(835,1823994134176776196),(838,1878069770868924493),(841,69825297104955),(856,3449113),(857,1771072098453726347272),(858,3514649),(859,3547417),(864,3416349),(866,262470492037476332793191841836),(871,3547423),(874,3449129),(876,11474338738489728098345),(878,14499618272979467206722),(879,1783483730447679532),(883,14942340130748496445506),(886,1261030437330010129),(895,3547447),(897,68916741670855888258367620),(904,3547457),(905,1117010915356762244),(906,1117016417478811854),(907,16711975012),(910,3318097),(911,1531277205459083332),(914,14610298737421724516418),(915,175930383654953),(917,9445872496856035664072),(920,1067478469435760772),(921,75263602088707107264299143),(932,3449175),(934,1445725305884565583),(945,3514721),(949,3514711),(954,3383655),(956,3449191),(957,3481959),(958,1121531562246709432),(966,1736788),(968,15237582613719651172374),(969,1445725305213214751),(971,1139534415213011092),(975,1121514518138265747),(976,139650191056927),(977,68727664902206),(978,69827377725502),(979,38386973864499874327928857),(998,1013427027636887685),(1003,14563409944),(1004,121502545199166),(1009,9445746397716004708497),(1010,107),(1037,1116978479696093205),(1038,69827377725471),(1041,9445872500154771898583),(1042,1148541614803321039),(1043,13423263807),(1046,633901773380059439514267467926),(1049,8301827553025110147208),(1050,2064508),(1052,9408852906269715611783),(1053,999917878962077875),(1054,68009936571630681253355656),(1058,563005484932898857),(1105,1148541614467260561),(1116,16711745638),(1122,1720444885033271358),(1123,9335025395928023670917),(1125,14021056788617746849869),(1127,3416421),(1129,12618009843414641926169),(1131,3383639),(1132,3383607),(1135,3416445),(1137,4612235513113774637133),(1139,77380661420844622678540462),(1140,1153061708313116883),(1142,1265563178176782358),(1143,1148541614467752086),(1144,572025878662856733),(1147,1130524467246309524),(1148,77380587570808037050065044),(1151,3383679),(1153,7969952819276588228761),(1160,1153060609405583580),(1161,1612349146651205702),(1163,14563311640),(1167,210564999929897),(1173,3579091739247999860758),(1176,119307280056404),(1180,3416405),(1187,572025878662799389),(1188,69827377725495),(1191,1013427027905683604),(1194,1153058408905760952),(1195,1013431426489106632),(1206,1153060606586618013),(1209,1139534415213011077),(1211,14563876950),(1212,9445746394417000456352),(1218,572024230267830320),(1222,1720444883154198590),(1225,1139534415682797773),(1236,9335160511064878801074),(1240,563009331210412054),(1241,3375166),(1244,4612122901679794528278),(1246,65289410679057909577621637),(1266,1540281106178498585),(1267,1531278304836354068),(1270,53332622934078),(1271,68726725247024),(1275,16913473660),(1279,4685936895723636596744),(1281,3579091739247865643028),(1282,572025878663102551),(1284,572025877857296413),(1291,93695551328666361425813529),(1293,8191327264457543311495),(1294,37782068178760806374227988),(1295,3481897),(1296,139104865665236),(1300,3394583760612538630164),(1301,125359158239381),(1308,8523368657785120546951),(1311,572025878461530160),(1313,9076798001594171441305),(1323,21475172369),(1324,26297272838396777641328665),(1325,8523395679382884892825),(1329,13208364209366676987945),(1331,262474421489161483201370275844),(1332,983009019209995691254937231378),(1333,7822122132367738052740),(1338,17047216301),(1342,1117010917370028164),(1343,900799093062967305),(1345,9076694401758298259591),(1349,140204712845519),(1351,1720444885033271343),(1352,9445881507353825239200),(1358,423332035787267096031237719812147538812953),(1364,139650796069038),(1370,1612349146651205670),(1371,21475205137),(1385,17614360255194815450199064448174727207),(1387,1148554809278390456),(1397,16644038719),(1398,136347965464671),(1401,13208332683067693391913),(1409,9335065929974743072916),(1411,9408852909568586064073),(1412,5679337158002905140103077129609241),(1413,1585335794821406800),(1414,4686035998007800291353),(1416,208915598639163),(1423,3468379745755899019284),(1424,8302003220901925413017),(1425,609131788111892360949530787975),(1426,32039854998555396720312336),(1429,14610298719827592052777),(1431,15384998935374231797780),(1432,1819512527466668073),(1434,1603340847884836932),(1438,8301998716202987495557),(1441,21475319839),(1444,21475876923),(1445,108312969494662),(1449,4686035992510107738137),(1451,623989487689483388551901184148),(1455,3579082729299630088214),(1460,53332622934064),(1461,7969822186296534294537),(1462,8153897781426362400790),(1468,4612122919274464075798),(1470,1585320400987488287),(1471,68725651234847),(1480,563003285842878486),(1485,990910679573217413),(1486,572025877857493021),(1489,175925551824927),(1492,3579082729299630284831),(1496,572025877857550365),(1513,175926021529617),(1517,20871307295),(1524,9335025395928627650713),(1536,67),(1538,1585320401323089951),(1542,68010047175511386971357332),(1557,69827377684511),(1558,4612122919274128515094),(1559,136904298913976),(1562,1116994424628510761),(1564,1130524467044843668),(1568,9445746396616023679136),(1569,1117003218775326857),(1572,9445746397715736240273),(1575,1139534415213011140),(1580,999917878961954963),(1582,20771398479259925572409333558976823340),(1586,67103352950413652806238343),(1609,1612356293946564646),(1616,1261055727171215367),(1619,14610298719827592069161),(1624,14906410421716353761321),(1638,1261055726500126740),(1641,15089819494548301324294),(1642,15385048483766427336781),(1654,9445795929614452129967),(1656,136345280765975),(1658,1148554259522642124),(1661,7379269655361812578329),(1668,614081131044552416204174696464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753084 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5443fb881b1439 0x7ce44a840d0406 0xcd213ac5610e0d 0x2c2408e8b431656) (w 0xa265d887f6850f 0x2b605683f501c9 0x1d9c58588cb07d5 0x1abc35b893911be)) (q (w 0x2cc436f871d023a 0x99c130825b096e 0x6aa072c4b716fe 0x1d9c58582dd07d2) (w 0x47655b82870d6e 0x1ac43b181ad0dd9 0x12dc08e870b0e1e 0xf1c07d411d8616))) (q (q (w 0x1d8c585852f05ba 0x1c24387893911be 0x3ee25b811d066e 0x281208ec1cd02b5) (w 0x86c051415b896e 0x17c0e081f90496 0x88a02fc27b00e6 0xbc410e82eb03c6)) (q (w 0x1ce03681bd0352 0x50c1bc83e100bd 0x6cc1f780730726 0x242c68281020a) (w 0x17e03681bd09aa 0xd0a039c5630472 0x18f40e085c907ea 0x5dc0a4812f0c76)))) (q (q (q (w 0xe5c381803104e6 0x6f400481050836 0x20d202fc05f00da 0x129c27580a38926) (w 0x11ac0394143837a 0x19243d087d880e7 0xddc3048a4309e6 0x22ac40a81bd0012)) (q (w 0x129c0a180a300e6 0x124a039c7dd037a 0x28e41a81bd094e 0xf5c2ed82bf0381) (w 0x296c097863d02ee 0xddc13c82190062 0x182413f80290b86 0x28c5f4800900be))) (q (q (w 0x106c08281bd08d6 0x22741b780730fba 0x14140914009911e 0x2442a8815023e) (w 0x4341c94009913a 0x77c070402981f2 0x3e4104405f821a 0x7dc02f8a7d0726)) (q (w 0xac3ee802d04aa 0x2408d860b111e 0x2644a806d0c92 0xe4c07c81470411) (w 0x46c12a81f700be 0x2444e405f8c16 0x141417184f88013 0xe5c42a889d102a))))) (q (q (q (q (w 0x77403d407390fa 0x3c40d480ff05de 0x78a051c2730726 0x524080815714ea) (w 0x8ac000825f0412 0x3e641a806d0c16 0x3d607a81070725 0x8ac0fb8aa90145)) (q (w 0x182c3ee825f0002 0x25dc62181728147 0x3f4110818510fa 0x97c00081450456) (w 0x3e207fc60b0fba 0x1fdc47881450c92 0x418380a301fe 0x28e324860b0fba))) (q (q (w 0x3d440a85031175 0x1e9a07ac1f704aa 0x3d43fb8aeb15da 0x1cc44e80a3005a) (w 0x2644a806d0012 0x76a039c03d03c5 0x75a051c0c7022a 0x2207ac34d13ce)) (q (w 0x40c38140f98176 0x3fe036841b08d2 0x812083c5850011 0x1f4411781770342) (w 0x41c07f802d005e 0x106c07c8103044e 0xbe036800908d2 0xac41a89471091)))) (q (q (q (w 0x1fb401687d10082 0x24324802f020e 0xad2017c06d01f2 0x116c08a83650db2) (w 0x27fa020c1ef08be 0x3fe189859b16d6 0x2124086c14503b5 0x33c3dc826701fe)) (q (w 0x7ea067c64901fa 0x83418388c500b2 0x514000825f11fe 0x251c31b88490f3a) (w 0x185c25b80cf0fda 0x8bc01a879f10fe 0x21bc01687d108ea 0x3e42ba810710ee))) (q (q (w 0x1b401780090bfe 0xc72000c00902a6 0x1304257838f19a6 0x6000836e8013) (w 0x2122017c0bb0259 0x19f450240358c02 0x56c44340598c5e 0x28c49540cf80da)) (q (w 0x192420684b70b12 0x16bc0f140a389fa 0x1b4463806b00ae 0x110c2d7807281f3) (w 0x1b4275806b00ae 0x1ae32a800080af 0x1ce205811516d9 0x3fe0da859506b2)))))) (q (q (q (q (q (w 0x110c0b3807302e5 0x78c07f887c80e7 0x46c115821502da 0x1f740aa806b10aa) (w 0x4021802f09fa 0x29a4392406b80da 0x18e1d1804300c6 0x174c1c28c390089)) (q (w 0x1160e784eb01f2 0x27b45b4830d194d 0x13f40a484bd047e 0x30e41c288f681ff) (w 0x19142e98642820f 0x12f45b44107820e 0x41a091c4fd04c2 0x22c427e81c701fe))) (q (q (w 0x3fe27e87d910d2 0x41e18b830d0dbd 0x1fdc0e3812301fe 0x22c443484fd008a) (w 0x13f425e89ec808b 0x1fdc0e38123020e 0x21a427e80450206 0x263403140459162)) (q (w 0x1d3447f86b10ec6 0x1c9c383870b0e1e 0x13f406486930dbe 0x71c09181070246) (w 0x18e458886909fa 0x15a022c0450001 0x1fdc0818045091a 0x54422288bb00c6)))) (q (q (q (w 0x223c017806b0002 0x8c2022c0010086 0x145a02bc9bd0342 0x18e575861709fa) (w 0x2035c91f151d 0x78a022c04500c6 0x1443e8406382da 0x114028c8350b0a)) (q (w 0x415680748193 0x5b40a681e280eb 0x19240b180ff83b6 0x180408d8151088a) (w 0x145a083c06d045a 0x65c2fc83070c2a 0x41c0ff8029086e 0x19cc424811b0c02))) (q (q (w 0x1b42ba81cb09fa 0x3242c2807510fe 0x1142ba802f0002 0x3262c2804480eb) (w 0x1ca044c0890001 0x1ccc12b8b4b0062 0x63c424811b042a 0x1f440368481020a)) (q (w 0x13f4064808902be 0xc603a80450002 0x1fb2039cb0d1091 0x22630b84fd0b7e) (w 0x22408180ff0389 0x1cc08d8601045a 0x192401881510b0a 0x1140178001088a))))) (q (q (q (q (w 0x3a018c06d00ea 0x62007c4450b0a 0x1d243bc87631692 0x1ed43d887b30e22) (w 0x197427b84ab0c82 0x8b4051888b10be 0x238c307806b0c02 0x13f45868059019e)) (q (w 0x28a00cc6170002 0x99401a884902be 0x3c00c80c910de 0xc4022802f0002) (w 0x1c5c45240018386 0x2c84268400f80da 0x97c08680d1041e 0x433b86490456))) (q (q (w 0x1f41c940198c16 0x1894139823d001a 0x11c433b88230472 0x19dc41185f48063) (w 0x11c409c81b912da 0xfc467640358cee 0x52433b84d10c7a 0x4dc3898172808b)) (q (w 0x1c40ca821303be 0x15b429d85ad0bb6 0x9a4022818902ea 0x8e433b80310292) (w 0x382018c471046a 0x5840b28411007a 0xe441ca883b0e26 0x208c0ba84d1002a)))) (q (q (q (w 0x62c23884030492 0xd941aa40158cee 0x1c1c0618c4300a6 0x63419685f10352) (w 0x16b40f6863f1222 0x22ac00a856d0a72 0xd420185770492 0x99c23886771046)) (q (w 0x21f40c580250f82 0x215418980010316 0x20d401882830032 0x129c0de40158002) (w 0x2e7444780199292 0x30bc00080470fee 0x1e32012c0010472 0x21543fb805f1412))) (q (q (w 0x30bc0008047102a 0x540008239004a 0x9641338d08804b 0xe4c0b781150b36) (w 0x9ec09f88ab1886 0xc4c23884030aee 0x40dc80fd0316 0x45400d81e68063)) (q (w 0x1504041810f07e2 0x1b9c39288d918ca 0x130438384f30a26 0xcc428b84a7095e) (w 0x11c430780311292 0x22c4189800f0c2e 0x2e743fb81b901fa 0x40c58019111e))))))) (q (q (q (q (q (q (w 0x4600818b102a 0x303200cc025002a 0x2bac447828901fa 0x215401581450456) (w 0x62c00084710c92 0x5600080150032 0x13940c080170019 0x11200bc5850a4e)) (q (w 0xa1200cc14904d6 0xdbc00a87dd0b0a 0x63c24d40158002 0x61a00dc06d0836) (w 0x8d409640258052 0x15b42de402b906a 0x19dc272813912da 0x674535845c8063))) (q (q (w 0x15b405e819301ce 0x11b441180110c4a 0x20d42c280310cee 0x16dc15b8ab4806b) (w 0x16b445585db03de 0x16f4279856d0aee 0xd40a4801904d6 0x30d41248031037e)) (q (w 0x19dc2c2846d0806 0xd60008835055a 0x30d40ce81e301bd 0x90c0ea80170be6) (w 0x5e03682ad0272 0x134050826b0159 0xeec01481bf1222 0x16c424181490e62)))) (q (q (q (w 0x25cc627879709ba 0x19dc411841b017e 0xcb2022c46500da 0x3d443c827d04c2) (w 0x24e446788d90e1e 0x56435786ad0d6a 0x11443787ed01b2 0xac00b811f006a)) (q (w 0x40a888350626 0x201c2c28814802f 0x5e00a800f002e 0x314145809305d1) (w 0x5ec0c684550216 0x16b406881ed105a 0x19c26886251326 0x19dc236882308c6))) (q (q (w 0x3aa015c60b0236 0x64c1c4803d0076 0x11b441184030c4a 0x115c2b640358cee) (w 0x1e401a80190b7a 0xc40df802b14fa 0x161423684030492 0x215408d88350cee)) (q (w 0x7fc42440198b0a 0x19dc43e846f0057 0x40a88019106a 0x5e1b78015002e) (w 0x1ed431985a101ed 0x1bdc37f821111be 0x42958a1706ea 0x661898c010c2e))))) (q (q (q (q (w 0x47c307830909f2 0x223c4588617102a 0x21f41cb80010022 0xc60078015002e) (w 0x183c08f83090031 0x21bc403887910ee 0x15d430b8015001e 0x9641898a3e8033)) (q (w 0x167410f85cb0bb6 0x3741dc81250bf2 0x14ec29c800d0ca2 0x16c400d84f30a3a) (w 0x54432480190836 0xab400b862f002a 0x19e405d89550bfe 0x42c2852708de))) (q (q (w 0x1b401885750396 0x6e25387a48033 0x18ca004c0690011 0x142c0048b1118ba) (w 0x16e447f88df118a 0x1c1c38481eb03e2 0x99c5e98321130a 0x6c20287c100d2)) (q (w 0x40fe888f10d2 0x2618c86170c1e 0xc6400484f30a2d 0x262bb88ab0c2e) (w 0x21f2001c1bb0005 0x54007812d0012 0x2640a87e5002e 0x28e427986411155)))) (q (q (q (w 0x10f45cd80290232 0x223c47f841b08ca 0x12cc26285a30e0e 0x1e8c19884a7098e) (w 0x185c0008319103a 0x205400487f710d2 0x6400b800f10aa 0x11bc33c802a8013)) (q (w 0x6400080090b0a 0xe5c398400986de 0x27c58188f90462 0x41423d82390cee) (w 0x30ac41a401580da 0x11140008815002a 0x4c02140158fba 0x2400a888f0012))) (q (q (w 0xc643c889b28027 0x4c40a85110242 0x1e4c42a40138012 0x1f0401c831917a6) (w 0x2884138847b102a 0x11140008677013e 0x20546158008802b 0x243ee8015106a)) (q (w 0x27433540158026 0x946208231037e 0x21f420184770636 0x288406881c9039e) (w 0x198a00bc677013e 0x6fc135809d01ae 0x3440e48201000e 0x27c18d80250a92)))))) (q (q (q (q (q (w 0x1e06084030cee 0x22c45d840b07ed 0x1c000847701f2 0x1114000887d08ee) (w 0x10a003c81502a2 0x2054003888f16a6 0x1b403180e0800f 0x6e56989128033)) (q (w 0x5400980070011 0x4e476815c800f 0x1a00ac0bb000d 0x414280258b0a) (w 0xcc05681be8063 0xf741af803707c2 0x10f422185ad0bae 0x42c2a4853f11f2))) (q (q (w 0x1cac2bd81c9000a 0x19e42ad84dd039e 0x21da019c06d08f2 0x5400385750152) (w 0x9401883130012 0x1f5a00ac0251092 0x7fc67d80010a56 0x21bc20680430cf2)) (q (w 0x4116877d0b0a 0x2400a80070c02 0xdbc05888bc8003 0x29405740078002) (w 0x340f289a88013 0x19a454582630cb2 0x2e30280b70016 0x56188852d1365)))) (q (q (q (w 0x1940cf4025902a 0x2d5c08984248063 0xd60148393087a 0x3201bc5a31361) (w 0xe64a7848f104a 0x7c08b89e514cd 0x1bf434686b50ed6 0x3343168a590dee)) (q (w 0xc440938309006e 0xc63268030806f 0x11dc29e83710e29 0x22042c288bc8077) (w 0x111400340458002 0x20545ed862c800f 0x20d400381ef112a 0x1540254007805e))) (q (q (w 0x215441a80070fba 0xc443e400780a2 0x1162023c8950063 0x22025c02f04ce) (w 0x78c119807b057e 0x1fc04a816f029e 0x33c402587c1036e 0x123c48182e5001a)) (q (w 0xc4081891710fa 0x1b4017878d008e 0xd2004c7dd09f2 0x181417381b30396) (w 0x21f444a85770836 0x1143c6862f122e 0x4cc4dc403180da 0x22743fb88150622))))) (q (q (q (q (w 0x1e3400380090062 0x1f42003c855008a 0x2648b8585048e 0xf62003c045000e) (w 0x7042b880ef034a 0x4d420e81a10822 0x11fc0da819906b2 0x5a40848871057a)) (q (w 0x5b401e8141028a 0x9b410a82090032 0x181c08d81050456 0x15a018c7dd005e) (w 0x3bc0e0403588fe 0x21f4042817d006a 0x5b40a08109122e 0x8ac13682090032))) (q (q (w 0x1114303811b020a 0x1143c680070062 0x11400487dd005e 0x6e40028022800f) (w 0x93c1f140098452 0x59c2a683810bb6 0x12b42e288e90aa6 0x14842018671004e)) (q (w 0xbc1148225001a 0x9e082818300da 0x60c013857704ed 0x4144988009050a) (w 0xbc02280070a56 0x30d42fb8018800f 0x11dc081808b0f9a 0x16143ee4009805e)))) (q (q (q (w 0x1e3c680070fa2 0x9e017806d0059 0x1c01385850049 0x2272012c58510aa) (w 0x9601280278b0a 0xc62c281e91175 0x6bc5be83cb1649 0x235c25d86cf0ebe)) (q (w 0x2e44224855f0e9e 0xbc01684ff0242 0x3b420a80b500da 0x32843768ccd003e) (w 0x161443488b10062 0x1c0168121008a 0x85a00fc06d005e 0x2df416e83a3078a))) (q (q (w 0x1c3c3b388d31686 0x1ab435a86b711ae 0x1c01684ff003e 0x161443488b10062) (w 0x2054036802f008a 0x2de200fc5850322 0x205401ac12109fe 0x161400f87f7097e)) (q (w 0x1140188007005a 0x82200fc06d005e 0x660818019029a 0x7e013801f0049) (w 0xbc0168015100d 0x21cc003884900da 0x17ec00c4015803e 0x66017822d0236)))))))) (q (q (q (q (q (q (w 0x1fb425f8035100d 0x540fa887f0032 0x21cc43e802d088a 0x1140038151003e) (w 0x225200ac06d005e 0x17bc32d40198022 0x1c5425685c502f2 0x253c0bf8cf5160e)) (q (w 0x16d200fc5850ce2 0x31c66686ad0aee 0x5c40a8311003e 0x30d4004801910aa) (w 0x11400381510b0a 0x2601780150022 0x11dc08184df0071 0x8dc11d80ea8023))) (q (q (w 0x1c5413785c50bb6 0x253c67a8b07049a 0x100c33882450236 0x28ac67a8b06802f) (w 0xed200cc06d06a6 0x44467a8659057e 0x2c1c19181090216 0x20f401d82c51506)) (q (w 0x5c014806f0032 0x19c40b58011037e 0x181c08d800702a2 0x540228009048a) (w 0x23bc41c814a8013 0x1b423c818f0836 0x255c1ee80208023 0x8c5488979000a)))) (q (q (q (w 0x29fc03b40058ce2 0x35400e4017805e 0x1e1c3c58b350dba 0x96c2ed84190b3e) (w 0x1fb401f832d04b2 0x16dc00b84090376 0x2bcc531813b06d2 0x233c50f877b0e0e)) (q (w 0x1bdc37d88d90d82 0x21e440388270c5a 0x21d442481ef10b6 0x14036802f0002) (w 0x15ac4fb801110e2 0x54443e84790066 0x540228671000e 0x91443e40058012))) (q (q (w 0x11400a8009000a 0xb444e40058f1a 0x12003c02f00da 0x445e40098852) (w 0x101c04787128023 0x9643e084b9036e 0x3f41888ba317a6 0x15442194015805e)) (q (w 0x179c31080e904ba 0x75c58880490252 0x237c36a82b5055e 0x23640298939119e) (w 0x5438387090e16 0x22c418880b90fee 0x12dc42281ef0a96 0x14452887d0fba))))) (q (q (q (q (w 0x22ec40a806d005e 0x15dc0e588ab0016 0x1b4008887d10aa 0x32c44e8007112a) (w 0x2e0028855113a 0x70404c83fb06ad 0x3c412982411886 0x2cc04680fd0202)) (q (w 0x5141288081041a 0x1c3ee89770456 0x4443e800b112a 0x13fc6168042800f) (w 0xc1c6584015800a 0x4c409580e30d0e 0x2c441a68015022a 0x1c4449c88df0e3e))) (q (q (w 0x205460287670ec2 0x229443488b10456 0xbc02184b70c0e 0xcca00ac06d000a) (w 0x3014072876701f6 0xbc0028043096e 0x22c400a87dd102a 0x2274003800b10d2)) (q (w 0x9d42cd40078022 0x20541338a570622 0x15dc45588a30f82 0x2e017851f08da) (w 0x7bc00580870fb9 0x215401785771156 0x2e008887d000e 0x29c04880d706ad)))) (q (q (q (w 0xfb410d849d037e 0x7a404d805d0ce2 0xe4c0cd86050806 0x4428f8a1b18b2) (w 0x21f4005800708da 0x20540b887f68017 0x2154101889500b6 0x15200ac009000a)) (q (w 0x21a445288b1006e 0x2054036800510fa 0x225443e80150fba 0x1400488550406) (w 0xffc67a8546802b 0x335436240178376 0xc54287850903a2 0x4c35986af0616))) (q (q (w 0x1a413386ed08a2 0xbc0028121081a 0x9341c380948033 0x100c33880170376) (w 0x69c13580f2803b 0x25c03080c71066 0x33d429b8013163e 0x6ec00b801d09e6)) (q (w 0x229445880190f82 0x484338840310d2 0x16c3ee8895102a 0x324a00bc06d000a) (w 0x185447385b70036 0x237c01f8b110c6e 0x1c1c38485a10eea 0x8741338a5713de)))))) (q (q (q (q (q (w 0x312412687c10436 0x211444a86711162 0x22ac00b87f7098a 0x54101887d0aee) (w 0x1c00888a50016 0x140368009005e 0x31c59787088033 0xc1c59183490662)) (q (w 0x76407181fb009e 0x33d459e813d03a6 0x2254206822b0032 0x131420186070236) (w 0x15dc45580170fee 0x80c003887d002a 0xbc00280110016 0x4840f940198012))) (q (q (w 0x6e0048005112a 0x6c3ee87d70031 0x15dc45580170a56 0x1c43e800b002a) (w 0x2a72003c8150022 0x141b18a1706ce 0xb43e8400b805e 0x6c4036802f10e6)) (q (w 0x4622285850cda 0x1a00ac0db0239 0x102008c0450022 0xbc33088e9060e) (w 0x660368874802f 0x5c2db80ab1365 0xbc28f854b03de 0x17fc00c88b91092)))) (q (q (q (w 0x197c1838ad7045a 0x19bc28f85750b0a 0x1c022801108de 0x5e2c280068023) (w 0x103425b8ba9100d 0x44069836f0386 0x660028017000e 0x280c08a80c70411)) (q (w 0x212440384ff16be 0x70c0af840d096e 0x17ec00880d306de 0x6400b8007008a) (w 0x122c015401b800a 0x19b4008801b02a2 0x6400b8007008a 0x441b740098012))) (q (q (w 0x6e10580088033 0x21e440388270015 0x30040048017050a 0x34c00c800f055a) (w 0x2e00280070022 0x15d4005801710ed 0xa14004400b800e 0x4440400f802e)) (q (w 0x5c00d81e08003 0x31c001401d8032 0xe6c279800d163e 0x14540dd84090fc6) (w 0x5b2001c005005e 0x14dc51481a3018e 0x81c116811b094e 0x3600280070012))))) (q (q (w 0x13cc35980150345 0x11043dc801304ce 0x34116811b0006 0x19e400580171092) (w 0x642068009000e 0x2872001c005005e 0x7400187ed079e 0x5c00d800f0002)) (q (w 0x1034003801101a6 0x50032 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3965 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u120 Z2053 120),(R u121 Z3029 121)⟩,⟨⟨Z187,(R Z4113 u36 36),Z187,Z187⟩,(R u121 Z1265 121),Z2265,Z3321⟩,⟨Z499,(R Z1549 u96 96),Z2390,Z3596⟩,⟨(R Z643 u5 5),(R u116 Z1847 116),(R u120 (R u116 Z2686 116) 120),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3993 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨⟨Z332,Z4141,Z332,Z332⟩,Z1331,(R u101 Z2316 101),Z3380⟩,⟨Z519,Z1579,Z2416,Z3661⟩,⟨Z713,(R u37 Z1906 37),Z2770,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R Z2168 u122 122),(R Z3206 u122 122)⟩,⟨(R u65 Z440 65),Z1391,Z2346,Z3452⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2483,Z3713⟩,⟨(R (R Z827 u79 79) u96 96),Z1957,(R u120 Z2837 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u32 Z1193 32),Z2220,Z3261⟩,⟨Z476,(R Z1446 u96 96),Z2369,Z3522⟩,⟨Z592,Z1762,(R Z2592 u122 122),Z3759⟩,⟨Z930,(R u101 Z1999 101),(R u57 Z2925 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3970 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨⟨Z261,Z4117,Z261,Z261⟩,(R u121 Z1277 121),Z2269,Z3326⟩,⟨Z503,(R u32 Z1554 32),Z2395,Z3615⟩,⟨Z654,Z1866,(R u120 (R u116 Z2692 116) 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),Z2117,(R u121 Z3143 121)⟩,⟨⟨Z372,Z4147,Z372,Z372⟩,(R Z1339 u122 122),Z2330,Z3427⟩,⟨Z524,(R Z1601 u96 96),(R Z2432 u79 79),Z3668⟩,⟨Z736,(R u37 Z1910 37),(R u120 Z2790 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4053 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1145 21),(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨Z460,Z1423,Z2351,Z3460⟩,⟨Z558,Z1712,Z2487,Z3719⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),(R u120 Z2842 120),Z3921⟩⟩,⟨⟨⟨Z158,(R Z4097 u60 60),Z158,Z158⟩,(R u120 Z1215 120),Z2252,(R u120 Z3292 120)⟩,⟨Z480,(R u85 Z1475 85),Z2373,Z3563⟩,⟨Z599,Z1785,(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨Z941,Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 Z1031 116),(R u57 Z2074 57),(R u116 Z3098 116)⟩,⟨⟨Z285,Z4122,Z285,Z285⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u37 Z2287 37),Z3333⟩,⟨Z507,(R u32 Z1559 32),Z2401,Z3619⟩,⟨Z671,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),Z3166⟩,⟨⟨Z405,(R Z4156 u60 60),Z405,Z405⟩,(R (R Z1364 u28 28) u59 59),Z2336,Z3434⟩,⟨Z530,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3691⟩,⟨(R Z747 u16 16),(R u37 Z1915 37),(R u120 Z2795 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),Z2197,(R Z3235 u64 64)⟩,⟨Z466,Z1430,Z2358,Z3508⟩,⟨Z565,(R Z1735 u36 36),Z2560,Z3735⟩,⟨Z896,(R u37 Z1972 37),(R u120 (R u116 Z2892 116) 120),(R Z3928 u36 36)⟩⟩,⟨⟨⟨Z175,(R Z4104 u36 36),Z175,Z175⟩,(R Z1229 u96 96),Z2256,(R u120 Z3298 120)⟩,⟨Z488,Z1532,Z2380,Z3569⟩,⟨Z614,Z1798,(R u116 Z2630 116),Z3782⟩,⟨Z946,(R u120 Z2045 120),(R u121 Z2940 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3980 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2086,(R u57 Z3111 57)⟩,⟨⟨Z289,Z4133,Z289,Z289⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2304 101),Z3341⟩,⟨Z515,(R u32 Z1563 32),Z2409,Z3639⟩,⟨(R (R Z697 u16 16) u30 30),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1110 85),Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1373,Z2342,Z3445⟩,⟨Z534,(R u37 (R u1 Z1666 1) 37),Z2465,Z3707⟩,⟨Z816,(R u101 Z1937 101),Z2823,(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2215,Z3257⟩,⟨Z472,Z1440,Z2365,Z3515⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1753,(R (R Z2567 u52 52) u58 58),Z3752⟩,⟨Z901,(R u101 Z1995 101),(R u120 (R u116 Z2903 116) 120),Z3932⟩⟩,⟨⟨⟨Z180,(R Z4108 u36 36),Z180,Z180⟩,(R u57 Z1245 57),Z2261,(R u120 Z3307 120)⟩,⟨Z495,Z1544,Z2386,Z3575⟩,⟨Z618,Z1809,(R u120 (R u116 Z2680 116) 120),Z3787⟩,⟨Z984,(R u120 Z2049 120),(R (R u121 Z2945 121) u122 122),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3967 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),(R u120 Z2054 120),(R u121 Z3036 121)⟩,⟨⟨Z191,Z4114,Z191,Z191⟩,(R u121 Z1268 121),Z2266,Z3322⟩,⟨Z500,(R Z1550 u96 96),Z2391,Z3610⟩,⟨(R Z644 u5 5),(R u116 Z1850 116),(R u116 Z2687 116),Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3412⟩,⟨Z520,Z1592,Z2420,Z3663⟩,⟨Z719,(R u37 Z1907 37),Z2771,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R Z2169 u122 122),(R Z3207 u122 122)⟩,⟨(R u65 Z441 65),Z1392,Z2347,Z3454⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),Z2484,Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,(R u120 Z2838 120),Z3917⟩⟩,⟨⟨⟨Z147,Z4086,Z147,Z147⟩,Z1194,Z2221,Z3262⟩,⟨Z477,(R u21 Z1458 21),Z2370,Z3524⟩,⟨Z595,Z1763,Z2594,Z3762⟩,⟨Z932,Z2009,(R u57 Z2926 57),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3971 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z262,Z4118,Z262,Z262⟩,(R u121 Z1280 121),Z2271,Z3327⟩,⟨Z504,(R u32 Z1556 32),Z2398,Z3616⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1875 37),(R u116 Z2693 116),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z2135,(R u121 Z3144 121)⟩,⟨⟨Z401,(R Z4151 u60 60),Z401,Z401⟩,(R Z1340 u122 122),Z2332,Z3428⟩,⟨Z525,(R (R Z1603 u79 79) u96 96),Z2435,Z3670⟩,⟨Z740,(R u37 Z1911 37),(R u120 Z2791 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨Z462,Z1424,Z2353,Z3462⟩,⟨(R Z559 u79 79),Z1729,(R u57 Z2490 57),Z3721⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1962 37),Z2858,Z3922⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4098 u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u120 Z1218 120),Z2253,Z3293⟩,⟨Z481,(R u85 Z1481 85),Z2374,Z3564⟩,⟨Z600,(R Z1787 u36 36),(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨Z943,(R (R Z2034 u36 36) u56 56),(R u121 Z2935 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3975 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R u57 Z2076 57),(R Z3101 u122 122)⟩,⟨⟨Z286,Z4123,Z286,Z286⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2290 37),Z3334⟩,⟨Z510,(R u32 Z1560 32),Z2402,Z3620⟩,⟨Z678,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4157 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3436⟩,⟨Z531,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3694⟩,⟨(R Z748 u16 16),(R u101 Z1933 101),Z2797,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),Z2203,(R (R Z3236 u59 59) u64 64)⟩,⟨Z469,Z1434,Z2359,Z3509⟩,⟨Z567,Z1749,(R (R Z2562 u52 52) u58 58),Z3742⟩,⟨Z897,(R u37 Z1974 37),(R u120 (R u116 Z2896 116) 120),Z3929⟩⟩,⟨⟨⟨Z176,(R Z4105 u36 36),Z176,Z176⟩,Z1235,Z2258,(R u120 Z3301 120)⟩,⟨Z489,Z1533,Z2382,Z3570⟩,⟨Z615,Z1799,(R u120 (R u116 Z2674 116) 120),Z3783⟩,⟨Z954,Z2046,(R u121 Z2941 121),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,Z1317,(R u101 Z2310 101),Z3351⟩,⟨Z516,Z1569,Z2411,Z3641⟩,⟨Z698,(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),(R Z2164 u122 122),Z3200⟩,⟨⟨(R u1 Z421 1),(R Z4165 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1388,Z2343,Z3446⟩,⟨Z538,(R u37 (R u1 Z1672 1) 37),Z2470,Z3708⟩,⟨Z818,(R u101 Z1938 101),Z2824,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4079 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),Z2217,Z3258⟩,⟨Z473,(R Z1441 u96 96),Z2366,Z3517⟩,⟨(R (R Z589 u28 28) u44 44),Z1755,(R u116 Z2579 116),Z3755⟩,⟨Z903,(R u101 Z1996 101),(R u120 Z2909 120),Z3933⟩⟩,⟨⟨⟨Z181,(R Z4109 u36 36),Z181,Z181⟩,(R u57 Z1248 57),Z2262,Z3317⟩,⟨Z496,Z1545,Z2387,Z3577⟩,⟨Z619,Z1811,(R u116 Z2681 116),Z3789⟩,⟨Z985,Z2050,(R u121 Z3026 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3968 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u52 52),Z2055,(R u121 Z3037 121)⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,(R u121 Z1271 121),Z2267,Z3323⟩,⟨Z501,(R Z1552 u96 96),Z2392,Z3613⟩,⟨Z650,(R u116 Z1858 116),(R u120 (R u116 Z2690 116) 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z336,(R Z4145 u60 60),Z336,Z336⟩,(R Z1337 u122 122),Z2325,Z3417⟩,⟨Z521,Z1597,Z2425,Z3665⟩,⟨Z722,(R u37 Z1908 37),(R Z2776 u56 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4047 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),Z2170,(R Z3209 u122 122)⟩,⟨Z455,Z1393,Z2348,Z3456⟩,⟨Z548,(R u101 (R u65 Z1703 65) 101),Z2485,Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),(R u120 Z2840 120),Z3918⟩⟩,⟨⟨⟨Z149,Z4087,Z149,Z149⟩,(R u32 Z1196 32),Z2250,Z3263⟩,⟨Z478,(R u21 Z1461 21),Z2371,Z3525⟩,⟨Z596,Z1765,Z2613,Z3763⟩,⟨Z933,Z2011,(R u57 Z2927 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3972 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1024 116),(R u57 Z2067 57),(R u116 Z3087 116)⟩,⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2274,Z3328⟩,⟨Z505,(R u32 Z1557 32),Z2399,Z3617⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1879 37),(R u116 Z2697 116),Z3830⟩⟩,⟨⟨⟨Z61,Z4008,Z61,Z61⟩,(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z3155⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1341,Z2333,Z3432⟩,⟨Z528,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨Z743,(R u37 Z1912 37),(R u120 Z2793 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨Z463,Z1428,Z2354,Z3465⟩,⟨(R Z560 u79 79),Z1732,Z2537,Z3722⟩,⟨Z883,(R u37 Z1969 37),(R u120 (R u116 Z2886 116) 120),Z3923⟩⟩,⟨⟨⟨Z172,Z4102,Z172,Z172⟩,(R u120 Z1221 120),Z2254,(R u120 Z3295 120)⟩,⟨Z484,(R u85 Z1482 85),Z2375,Z3566⟩,⟨Z603,(R Z1788 u36 36),(R (R Z2619 u52 52) u59 59),Z3778⟩,⟨Z944,Z2042,(R u121 Z2937 121),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3978 u60 60) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u57 Z2080 57),Z3105⟩,⟨⟨Z287,(R Z4130 u60 60),Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3337⟩,⟨Z512,(R u32 Z1561 32),Z2404,Z3632⟩,⟨(R (R Z694 u16 16) u30 30),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1366 u28 28) u59 59),Z2340,Z3437⟩,⟨Z532,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3696⟩,⟨(R Z749 u16 16),(R u101 Z1935 101),Z2804,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2207,(R Z3237 u59 59)⟩,⟨Z470,Z1435,Z2361,Z3510⟩,⟨(R (R Z586 u16 16) u28 28),Z1751,(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨Z898,(R u101 Z1985 101),(R u120 (R u116 Z2897 116) 120),Z3930⟩⟩,⟨⟨⟨Z178,(R Z4106 u36 36),Z178,Z178⟩,(R u57 Z1239 57),Z2259,Z3302⟩,⟨Z491,Z1536,Z2383,Z3572⟩,⟨Z616,Z1800,(R u120 (R u116 Z2678 116) 120),Z3784⟩,⟨Z956,(R u120 Z2047 120),(R u121 Z2942 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨(R Z298 u69 69),(R Z4138 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1326,(R u101 Z2311 101),Z3375⟩,⟨Z517,Z1570,Z2413,Z3642⟩,⟨Z709,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4031 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R Z2166 u122 122),Z3204⟩,⟨⟨(R u65 Z434 65),(R Z4166 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1389,Z2344,Z3447⟩,⟨Z541,(R u37 (R u1 Z1677 1) 37),Z2476,Z3710⟩,⟨Z821,(R u101 Z1939 101),(R Z2829 u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2218,Z3259⟩,⟨Z474,(R Z1442 u96 96),Z2367,Z3519⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1758,(R u116 Z2583 116),Z3756⟩,⟨Z920,(R u101 Z1997 101),(R u57 Z2923 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z182,(R (R Z4111 u36 36) u60 60),Z182,Z182⟩,(R u57 Z1251 57),Z2263,Z3318⟩,⟨Z497,Z1546,Z2388,Z3578⟩,⟨Z621,Z1814,(R u120 (R u116 Z2684 116) 120),Z3791⟩,⟨Z989,(R u120 Z2051 120),(R u121 Z3027 121),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3969 u36 36) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R u120 Z2056 120),(R u121 Z3038 121)⟩,⟨⟨Z258,Z4116,Z258,Z258⟩,(R u121 Z1274 121),Z2268,Z3325⟩,⟨Z502,Z1553,Z2394,Z3614⟩,⟨Z651,(R u116 Z1864 116),(R u120 (R u116 Z2691 116) 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z2112,(R u121 Z3138 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4146,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1338 u122 122),Z2329,Z3424⟩,⟨Z522,(R (R Z1600 u79 79) u96 96),(R Z2430 u79 79),Z3666⟩,⟨Z723,(R u37 Z1909 37),(R Z2777 u56 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨Z459,Z1422,Z2349,Z3458⟩,⟨Z554,(R u101 (R u65 Z1704 65) 101),Z2486,Z3718⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),(R u120 Z2841 120),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,(R u32 Z1199 32),Z2251,Z3291⟩,⟨Z479,(R Z1470 u30 30),Z2372,Z3559⟩,⟨Z597,Z1782,(R (R Z2615 u52 52) u59 59),Z3764⟩,⟨Z936,Z2020,(R u57 Z2928 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3973 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 Z1030 116),(R u57 Z2070 57),(R u116 Z3096 116)⟩,⟨⟨Z284,(R Z4121 u60 60),Z284,Z284⟩,(R (R Z1309 u28 28) u30 30),(R u37 Z2278 37),Z3331⟩,⟨Z506,(R u32 Z1558 32),Z2400,Z3618⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3433⟩,⟨Z529,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3690⟩,⟨(R Z746 u16 16),(R u37 Z1913 37),(R u120 Z2794 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨Z465,Z1429,Z2356,Z3467⟩,⟨(R Z564 u79 79),(R Z1734 u36 36),Z2541,Z3724⟩,⟨Z894,(R u37 Z1970 37),(R u120 (R u116 Z2890 116) 120),Z3924⟩⟩,⟨⟨⟨Z174,(R Z4103 u36 36),Z174,Z174⟩,(R u120 Z1224 120),Z2255,Z3296⟩,⟨Z486,(R u85 Z1487 85),Z2379,Z3568⟩,⟨Z613,Z1796,(R u116 Z2626 116),Z3780⟩,⟨Z945,(R u120 Z2043 120),(R u121 Z2938 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3979 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1052 21),(R u57 Z2083 57),(R u57 Z3106 57)⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,(R (R Z1313 u30 30) u58 58),Z2299,Z3339⟩,⟨Z513,(R u32 Z1562 32),Z2408,Z3635⟩,⟨(R (R Z695 u16 16) u30 30),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),Z2147,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1367 u59 59),Z2341,Z3439⟩,⟨Z533,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2462,Z3703⟩,⟨Z814,(R u101 Z1936 101),Z2806,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2214,Z3247⟩,⟨Z471,Z1436,Z2362,Z3512⟩,⟨(R (R Z587 u16 16) u44 44),Z1752,(R (R Z2565 u52 52) u58 58),Z3749⟩,⟨Z899,(R u101 Z1986 101),(R u120 (R u116 Z2898 116) 120),Z3931⟩⟩,⟨⟨⟨Z179,(R Z4107 u36 36),Z179,Z179⟩,(R u57 Z1242 57),Z2260,(R u120 Z3304 120)⟩,⟨Z492,Z1543,Z2385,Z3574⟩,⟨Z617,Z1808,(R u120 (R u116 Z2679 116) 120),Z3786⟩,⟨Z970,Z2048,(R u121 Z2944 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨Z318,Z4140,Z318,Z318⟩,Z1328,(R u101 Z2313 101),Z3378⟩,⟨Z518,Z1572,Z2414,Z3651⟩,⟨Z711,Z1905,Z2753,Z3874⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1129,(R Z2167 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1390,Z2345,Z3449⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),Z2482,Z3712⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1940 101),(R Z2830 u56 56),Z3912⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u32 Z1190 32),Z2219,Z3260⟩,⟨Z475,(R Z1445 u96 96),Z2368,Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1761,Z2586,Z3758⟩,⟨Z923,(R u101 Z1998 101),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨Z185,(R Z4112 u36 36),Z185,Z185⟩,Z1256,Z2264,Z3319⟩,⟨Z498,(R Z1547 u96 96),Z2389,Z3579⟩,⟨Z622,Z1817,(R u120 (R u116 Z2685 116) 120),Z3792⟩,⟨Z990,Z2052,(R u121 Z3028 121),(R Z3963 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
