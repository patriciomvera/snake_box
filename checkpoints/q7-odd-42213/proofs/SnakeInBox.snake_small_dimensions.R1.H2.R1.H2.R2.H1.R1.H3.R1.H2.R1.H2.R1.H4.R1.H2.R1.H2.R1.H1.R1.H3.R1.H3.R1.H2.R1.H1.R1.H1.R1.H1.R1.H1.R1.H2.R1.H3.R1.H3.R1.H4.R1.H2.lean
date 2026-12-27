import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094042157) (lf 1810525) (lf 3178821)) (node (lf 84122371432581) (lf 12416524441) (lf 9445746397716005126304) (lf 9664659472)) (node (lf 14429642899) (lf 127008023109831) (lf 69826438094895) (lf 1597512)) (node (lf 319523) (lf 8781650092566125265038) (lf 1153061708313116862) (lf 1015915))) (node (node (lf 1409359877) (lf 7449468967) (lf 69825498701915) (lf 3293515)) (node (lf 11745222791) (lf 68723570810925) (lf 128108608413863) (lf 10201530392)) (node (lf 119309428007063) (lf 630851) (lf 62129856946257) (lf 1015875)) (node (lf 56628003282983) (lf 123709085573265) (lf 3350935) (lf 56628003282983))) (node (node (lf 4764803079) (lf 3288702993) (lf 140202833862863) (lf 3162467)) (node (lf 3422724115) (lf 4228259873) (lf 62129453998121) (lf 1335416)) (node (lf 14832279693) (lf 1679437) (lf 1007715) (lf 15435874388)) (node (lf 26940786647049) (lf 50583239802948) (lf 3293467) (lf 26940786647049))) (node (node (lf 40133315338247) (lf 3557187603) (lf 53332622934096) (lf 3187075)) (node (lf 1237015) (lf 11953832472922519257092) (lf 68727060930605) (lf 11275305000)) (node (lf 2214797329) (lf 6375989319) (lf 68727664902236) (lf 15033262176)) (node (lf 8560118009301034107016) (lf 123709622509721) (lf 3326247) (lf 8560118009301034107016)))) (node (node (node (lf 548883) (lf 7315365933) (lf 53332555767885) (lf 3293509)) (node (lf 756688309476966532) (lf 8254890043) (lf 129757942939812) (lf 92369177608216)) (node (lf 1761431) (lf 1035941177349128326) (lf 140203907735783) (lf 14362894422)) (node (lf 1368227) (lf 62128917192783) (lf 17249059040) (lf 16107110512))) (node (node (lf 4630683653) (lf 12819243183) (lf 69825364451415) (lf 3260753)) (node (lf 1187857) (lf 8523341883) (lf 127558852591782) (lf 426019)) (node (lf 6789122479188201341064) (lf 745539) (lf 62129722499121) (lf 688200)) (node (lf 10847144904496058220550) (lf 132505178579089) (lf 3326217) (lf 10847144904496058220550))) (node (node (lf 9597689991) (lf 62125695639569) (lf 14967070935) (lf 3178861)) (node (lf 1220629) (lf 4161142816) (lf 132506789404841) (lf 11274715176)) (node (lf 990895282853200012) (lf 6241755205) (lf 811059) (lf 983124)) (node (lf 468400752277356552) (lf 1761367) (lf 3293473) (lf 468400752277356552))) (node (node (lf 22541666164741) (lf 29140480991253) (lf 53332488618016) (lf 83572547584016)) (node (lf 1252047977019793414) (lf 1630279) (lf 16175177901) (lf 589876)) (node (lf 1297089471455625232) (lf 6375989263) (lf 68726725247036) (lf 15033401440)) (node (lf 483375) (lf 1794139) (lf 3260715) (lf 483375)))) (node (node (node (lf 1597573) (lf 12684992653) (lf 12839366271999406669900) (lf 3227975)) (node (lf 13758505101) (lf 12685107355) (lf 56631493189671) (lf 10201137176)) (node (lf 13745439023113) (lf 57729259986953) (lf 140203773452495) (lf 15436636262)) (node (lf 10773096719422698307588) (lf 53331750395921) (lf 3195139) (lf 17046683768))) (node (node (lf 11074084997) (lf 16040452239) (lf 12913288357932669026382) (lf 3293533)) (node (lf 114908697059469) (lf 17114325179) (lf 66528037642343) (lf 1335368)) (node (lf 7969822190145161560200) (lf 1679555) (lf 508966138500743216) (lf 876616)) (node (lf 15503532199) (lf 1080978823360118928) (lf 3326229) (lf 15503532199))) (node (node (lf 11208351879) (lf 132503030849681) (lf 17114587351) (lf 3342701)) (node (lf 29138736029701) (lf 581699) (lf 893035) (lf 11274977320)) (node (lf 14966546575) (lf 14832771277) (lf 8389615707) (lf 126458199326806)) (node (lf 97318121824393) (lf 47834259308566) (lf 3227941) (lf 97318121824393))) (node (node (lf 40134926016521) (lf 29140413874196) (lf 123709890961617) (lf 13087408144)) (node (lf 118207768879251) (lf 56630687899719) (lf 69826572574823) (lf 15435874356)) (node (lf 10805780625) (lf 14966989007) (lf 69826438225983) (lf 131956831289446)) (node (lf 1417379) (lf 6376087635) (lf 3211569) (lf 1417379)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 15101305037) (lf 3162443)) (node (lf 918828891648401540) (lf 68723570860085) (lf 468430992672604198) (lf 126454038577176)) (node (lf 13745371906056) (lf 468414498119122952) (lf 9372026984762365821102) (lf 16107044931)) (node (lf 11342749829) (lf 62128917192721) (lf 3260675) (lf 11342749829))) (node (node (lf 7231862348606289805445) (lf 3288719377) (lf 15101321435) (lf 3277151)) (node (lf 7674638256168252850316) (lf 2089151) (lf 66527500754985) (lf 15436374118)) (node (lf 1269907) (lf 1925327) (lf 8892402629997261095088) (lf 1015880)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 3293463) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 132503030800529) (lf 53332690051153) (lf 3285391)) (node (lf 10182836929063844724740) (lf 1630403) (lf 1941739) (lf 11275165736)) (node (lf 999903581619568790) (lf 1695823) (lf 8255135803) (lf 14362280022)) (node (lf 128105521225897) (lf 122060287959190) (lf 3162407) (lf 128105521225897))) (node (node (lf 79791760605864921497911300) (lf 12752191638) (lf 141302345441489) (lf 123154966773776)) (node (lf 10268893319) (lf 56630151012359) (lf 69826572574767) (lf 983092)) (node (lf 15100813465) (lf 16040714439) (lf 69826371108926) (lf 16107044971)) (node (lf 1925307) (lf 14967087323) (lf 3211583) (lf 1925307))))) (node (node (node (node (lf 155653) (lf 7315267629) (lf 53332555817045) (lf 3195205)) (node (lf 92918464454789) (lf 12416516248) (lf 9445746397715736690848) (lf 9664692240)) (node (lf 14429642899) (lf 118211393151111) (lf 110620845065368920025317422) (lf 688195)) (node (lf 417827) (lf 1712209) (lf 140203706269886) (lf 1925244))) (node (node (lf 2483101701) (lf 7449600047) (lf 53332690001999) (lf 3342667)) (node (lf 13892706439) (lf 11658900734477227950124) (lf 131407143297191) (lf 10201563160)) (node (lf 119307280490633) (lf 745549) (lf 62129856946225) (lf 1597564)) (node (lf 56627600613383) (lf 132505178595473) (lf 3178761) (lf 56627600613383))) (node (node (lf 2617434119) (lf 7583703085) (lf 15101321423) (lf 3228003)) (node (lf 3422740499) (lf 4094042145) (lf 66527500509225) (lf 1015843)) (node (lf 846764701211852940) (lf 5436448837) (lf 1007699) (lf 876628)) (node (lf 468400752277372964) (lf 50583239802900) (lf 3326235) (lf 468400752277372964))) (node (node (lf 22541666164743) (lf 11289668610479358230546) (lf 436900847076114464) (lf 3219847)) (node (lf 47830433718291) (lf 11953868503918561476612) (lf 13429734148749316948012) (lf 139649252048936)) (node (lf 53328528744465) (lf 7449731143) (lf 68727664902204) (lf 15772418144)) (node (lf 385069) (lf 15034163414) (lf 3162411) (lf 385069)))) (node (node (node (lf 9518817198302440767492) (lf 12685025453) (lf 68725987057749) (lf 3342661)) (node (lf 9731940485) (lf 4228341811) (lf 1892455) (lf 10200973336)) (node (lf 14429642887) (lf 44535120453701) (lf 132507192058063) (lf 15033172035)) (node (lf 1351717) (lf 53331750395977) (lf 17248944352) (lf 16107143280))) (node (node (lf 4630814725) (lf 11745419407) (lf 69825364418639) (lf 3293521)) (node (lf 26940249612297) (lf 8523341871) (lf 1071984270166769830) (lf 1335348)) (node (lf 7969714099905612644488) (lf 876635) (lf 508967238281003088) (lf 14362001480)) (node (lf 10847144907794593103878) (lf 132506252353681) (lf 3178773) (lf 10847144907794593103878))) (node (node (lf 10134560903) (lf 7583703057) (lf 17114587355) (lf 3195245)) (node (lf 29138736029715) (lf 4026925088) (lf 16175145129) (lf 11274838056)) (node (lf 990895282853150860) (lf 7315497029) (lf 679987) (lf 1015892)) (node (lf 97318121824421) (lf 52232641372183) (lf 3326241) (lf 97318121824421))) (node (node (lf 40133852209157) (lf 33538661720085) (lf 123710025179345) (lf 10939924496)) (node (lf 1252047976952643590) (lf 47834058006599) (lf 15906480301) (lf 688180)) (node (lf 1319065) (lf 7449731087) (lf 2089087) (lf 139653010145376)) (node (lf 876603) (lf 6376104027) (lf 3309867) (lf 876603)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 12839492374438441861196) (lf 3260743)) (node (lf 11610988677) (lf 1548349) (lf 61029808136231) (lf 10201235480)) (node (lf 18143619768329) (lf 44535120437257) (lf 140203773452463) (lf 1925187)) (node (lf 10773132750418740527108) (lf 62128917192777) (lf 3219847) (lf 17046683772))) (node (node (lf 13221568645) (lf 1450033) (lf 12913288357382577635406) (lf 3342685)) (node (lf 114910844559501) (lf 17114325179) (lf 62129454243913) (lf 1335380)) (node (lf 155035032051730) (lf 1925325) (lf 141303419314353) (lf 1925192)) (node (lf 127004935774343) (lf 5839167571) (lf 3211543) (lf 127004935774343))) (node (node (lf 13355835527) (lf 97318390276241) (lf 17114587343) (lf 3162479)) (node (lf 46730922074117) (lf 680003) (lf 909419) (lf 117659019165736)) (node (lf 14966841487) (lf 15906480325) (lf 8389615675) (lf 14362173526)) (node (lf 128104984289447) (lf 51682885550102) (lf 3260709) (lf 128104984289447))) (node (node (lf 40134926082057) (lf 32988905898004) (lf 141302345474265) (lf 9664266256)) (node (lf 10268893319) (lf 47833655336967) (lf 62129856897103) (lf 876596)) (node (lf 15100813465) (lf 16040730831) (lf 69827176546398) (lf 15436021862)) (node (lf 1925293) (lf 8255168603) (lf 3277107) (lf 1925293)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 123160135155916) (lf 3195211)) (node (lf 9731956871) (lf 4094074925) (lf 495453140528185382) (lf 10201423896)) (node (lf 17593863946248) (lf 468418346611163144) (lf 9372022478413690945710) (lf 16107724912)) (node (lf 11611185285) (lf 101553901283135817486237712) (lf 3293443) (lf 11611185285))) (node (node (lf 1105927) (lf 7583703087) (lf 123710025162959) (lf 3293535)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 57731273269289) (lf 1335403)) (node (lf 1532059) (lf 1794243) (lf 9445818464107209818288) (lf 17046683720)) (node (lf 1384489) (lf 5839151123) (lf 3326231) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 53332690051105) (lf 3309935)) (node (lf 10182981044251920580612) (lf 1613893) (lf 1958123) (lf 15771959336)) (node (lf 999903581619568782) (lf 5436465223) (lf 114248139091603012690067514) (lf 14362312790)) (node (lf 6789194545579406164104) (lf 118761685827734) (lf 3211559) (lf 6789194545579406164104))) (node (node (lf 84122371432583) (lf 12349390998) (lf 9445746397716005191888) (lf 126453501706256)) (node (lf 118207768879239) (lf 56630687883271) (lf 62129856700463) (lf 1015860)) (node (lf 15100813457) (lf 13893165199) (lf 140754603065566) (lf 16108052592)) (node (lf 1053944579064430754) (lf 14832853147) (lf 3277119) (lf 1053944579064430754))))) (node (node (node (node (lf 155655) (lf 4094009381) (lf 68725987057755) (lf 3227973)) (node (lf 92919001325701) (lf 4228358203) (lf 9445746396616225063072) (lf 139647641436176)) (node (lf 1237127) (lf 127008023044231) (lf 110621361578709332567638062) (lf 1597524)) (node (lf 811043) (lf 53331750412361) (lf 141304358904033) (lf 17046683755))) (node (node (lf 4630585349) (lf 4058562945784431820814) (lf 69825498701911) (lf 3178833)) (node (lf 13892968591) (lf 12685099180) (lf 130857454854342) (lf 139648178307096)) (node (lf 119309428007061) (lf 647235) (lf 62129856716849) (lf 17046683715)) (node (lf 56628003266567) (lf 132506252353741) (lf 3211529) (lf 56628003266567))) (node (node (lf 4764917767) (lf 3288670225) (lf 17114603743) (lf 3309923)) (node (lf 3025491222364862709779) (lf 4161241136) (lf 16175145191) (lf 1335420)) (node (lf 990879889287708812) (lf 6241787981) (lf 1007667) (lf 1925204)) (node (lf 468396903785332744) (lf 46734747664404) (lf 3178785) (lf 468396903785332744))) (node (node (lf 40133852209159) (lf 33538661834789) (lf 53332622934048) (lf 3277179)) (node (lf 47830433718279) (lf 13758931077) (lf 13429788191944845393964) (lf 548916)) (node (lf 6509830169) (lf 5302181903) (lf 68727664771132) (lf 131956428636256)) (node (lf 483373) (lf 14564376728) (lf 3195179) (lf 483373)))) (node (node (node (lf 1106053) (lf 11879686285) (lf 68725987057741) (lf 3162439)) (node (lf 95117487743109) (lf 4501284810151336230938) (lf 61029942616135) (lf 10201096216)) (node (lf 1253401) (lf 57729259987013) (lf 132507192058031) (lf 15033983072)) (node (lf 29140078370853) (lf 62127843418185) (lf 3162371) (lf 139654083887216))) (node (node (lf 9463472261) (lf 12819226767) (lf 105785658228184424664186958) (lf 3178845)) (node (lf 44532435656713) (lf 1432213954964701230) (lf 130857387475110) (lf 1335363)) (node (lf 7969822190145161576596) (lf 12175328519692063703106) (lf 508967238281003056) (lf 15033172040)) (node (lf 11745435815) (lf 1080987069898670284) (lf 3277077) (lf 11745435815))) (node (node (lf 11208302727) (lf 91882494582086001678942224) (lf 140202699579599) (lf 3244397)) (node (lf 46730922074131) (lf 1597507) (lf 131957033582760) (lf 13087604776)) (node (lf 10403111055) (lf 7315628109) (lf 67076786634802) (lf 17046683732)) (node (lf 101716168335525) (lf 51682885648454) (lf 3178789) (lf 101716168335525))) (node (node (lf 40134925950981) (lf 32988906012708) (lf 141302345490649) (lf 92368640737296)) (node (lf 10268893331) (lf 56630151028807) (lf 1080994218401956012) (lf 14362001460)) (node (lf 1319057) (lf 4058707078566841466894) (lf 69827243663423) (lf 15435915366)) (node (lf 10994736881380318609442) (lf 6241869907) (lf 3326251) (lf 10994736881380318609442)))) (node (node (node (lf 1335431) (lf 15906218125) (lf 12839492372788973043788) (lf 3293511)) (node (lf 13758472325) (lf 4094124085) (lf 495453140528414790) (lf 117657945423896)) (node (lf 18143619751945) (lf 57729259970569) (lf 9372026984762366017710) (lf 1597547)) (node (lf 95119098552453) (lf 53331750363153) (lf 3227907) (lf 95119098552453))) (node (node (lf 13221601413) (lf 3288719401) (lf 123710025195735) (lf 3211615)) (node (lf 6493974569610265067656) (lf 1564847) (lf 62129454243881) (lf 14362632278)) (node (lf 155037179535378) (lf 1695939) (lf 9445818464107210014928) (lf 16107044936)) (node (lf 15503581351) (lf 6107603027) (lf 3227927) (lf 15503581351))) (node (node (lf 11208417415) (lf 132503030833321) (lf 9371954918371161194702) (lf 3211631)) (node (lf 46732801155093) (lf 811075) (lf 876643) (lf 123156577386536)) (node (lf 855771900466610318) (lf 13758931085) (lf 8523833435) (lf 15772336214)) (node (lf 101716705222821) (lf 122610110881991) (lf 3309861) (lf 101716705222821))) (node (node (lf 79790579942186610048679940) (lf 12819308711) (lf 141302345474257) (lf 9664364560)) (node (lf 1253527) (lf 56629748359175) (lf 62129856897071) (lf 1925172)) (node (lf 15100813457) (lf 14027448463) (lf 69827176546366) (lf 15436054630)) (node (lf 1433763) (lf 6376087579) (lf 3309875) (lf 1433763)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 1826911) (lf 3244363)) (node (lf 11745239183) (lf 8389107765) (lf 131407277777095) (lf 15771828248)) (node (lf 17593863929864) (lf 468418346611146760) (lf 1974385) (lf 983107)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 3318163) (lf 1368103))) (node (node (lf 1543577607) (lf 3288703017) (lf 140202833862871) (lf 3318163)) (node (lf 7674638256168252833928) (lf 4228358193) (lf 66528037642313) (lf 1925283)) (node (lf 1794203) (lf 1925339) (lf 9445818464106941382832) (lf 14362001492)) (node (lf 22542605918217) (lf 51132995625029) (lf 3195163) (lf 22542605918217))) (node (node (lf 1122313) (lf 1080961229026328744) (lf 53332689952801) (lf 3342703)) (node (lf 10268876947) (lf 46734412161093) (lf 1941613) (lf 131952670539816)) (node (lf 999903581619536014) (lf 6376005711) (lf 68727731888189) (lf 139652339056726)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3227943) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 104465954029718) (lf 8302034753247350751392) (lf 15771762704)) (node (lf 14429659287) (lf 98531217785703672605851654) (lf 69826438291535) (lf 17046683700)) (node (lf 123705863905425) (lf 14966972559) (lf 140754603065534) (lf 983147)) (node (lf 1417261) (lf 14967070875) (lf 3309887) (lf 1417261))))) (node (node (node (node (lf 548871) (lf 7315234853) (lf 68725718605909) (lf 3260741)) (node (lf 92919001391241) (lf 4094124083) (lf 13060772241828601151522) (lf 10939990040)) (node (lf 14429642887) (lf 963883583311200390) (lf 110621361574202983892762670) (lf 14362001475)) (node (lf 1351843) (lf 62127843434569) (lf 17249059056) (lf 17047576702))) (node (node (lf 2483200005) (lf 11879702695) (lf 69825498701903) (lf 3211601)) (node (lf 927837190414786694) (lf 1564735) (lf 130857454854310) (lf 11275624488)) (node (lf 119309428007049) (lf 745551) (lf 62129722695729) (lf 17047249022)) (node (lf 10846892702916925472774) (lf 123709085556881) (lf 3293449) (lf 10846892702916925472774))) (node (node (lf 4765048839) (lf 7583703081) (lf 140202699612375) (lf 3342691)) (node (lf 84672462880915) (lf 4161241120) (lf 15638257833) (lf 17046986878)) (node (lf 990895282853200020) (lf 7315529805) (lf 811091) (lf 16107044948)) (node (lf 468400752277372936) (lf 50583239688212) (lf 3211553) (lf 468400752277372936))) (node (node (lf 40134925950983) (lf 33538661834773) (lf 53332622835744) (lf 3309947)) (node (lf 1252013892092182534) (lf 112163408068740) (lf 16175177933) (lf 1597492)) (node (lf 6509830161) (lf 7449862223) (lf 563017030879117372) (lf 15033368672)) (node (lf 876589) (lf 15034163352) (lf 3244331) (lf 876589)))) (node (node (node (lf 1335429) (lf 15906250925) (lf 68725718556749) (lf 3211591)) (node (lf 11611021453) (lf 12819341499) (lf 61029808365639) (lf 13087473688)) (node (lf 18143619768341) (lf 40136939708425) (lf 140203907735759) (lf 15435874371)) (node (lf 29139809902597) (lf 62128917192781) (lf 3187075) (lf 1015928))) (node (node (lf 10000343173) (lf 16040583343) (lf 12913153249393756520526) (lf 3277149)) (node (lf 44533509529617) (lf 1564859) (lf 1908841) (lf 1597603)) (node (lf 7969822190145161576584) (lf 1695949) (lf 508967238012370992) (lf 15435874376)) (node (lf 11342766215) (lf 1008921229322190992) (lf 3293461) (lf 11342766215))) (node (node (lf 13355786375) (lf 132503030849705) (lf 14967038159) (lf 3309933)) (node (lf 46732801122323) (lf 565315) (lf 1925227) (lf 11274879016)) (node (lf 12819062927) (lf 14027432133) (lf 8523849851) (lf 123159664394326)) (node (lf 101716705222823) (lf 51682885648406) (lf 3195173) (lf 101716705222823))) (node (node (lf 40133852274697) (lf 32988906012692) (lf 141302345490641) (lf 9664102416)) (node (lf 10268893331) (lf 43435608825863) (lf 1957999) (lf 15033172020)) (node (lf 1843361) (lf 14027448519) (lf 69827243532351) (lf 15772467302)) (node (lf 1433773) (lf 8255152219) (lf 3178801) (lf 1433773)))) (node (node (node (lf 1597575) (lf 8707709976289488437388) (lf 15101305051) (lf 3342663)) (node (lf 13758734477) (lf 8389107771) (lf 495453140528414758) (lf 123155503644696)) (node (lf 17593863946260) (lf 468418346611163204) (lf 8855513644349823500462) (lf 1925315)) (node (lf 11611218085) (lf 62127843385361) (lf 3252619) (lf 11611218085))) (node (node (lf 13221666949) (lf 62125695688745) (lf 140202833862875) (lf 3244383)) (node (lf 7674566190327676371080) (lf 17114325167) (lf 66527500755017) (lf 15033720928)) (node (lf 155037179789339) (lf 1794255) (lf 9445818464107210014896) (lf 983112)) (node (lf 15503515783) (lf 5704933395) (lf 3277079) (lf 15503515783))) (node (node (lf 13355901063) (lf 132503030833297) (lf 1843297) (lf 3244399)) (node (lf 46732801122309) (lf 1614019) (lf 1007723) (lf 126455112319016)) (node (lf 999887088542466190) (lf 8707854109071898083468) (lf 8523833403) (lf 131955757547606)) (node (lf 101716168319113) (lf 122060287959238) (lf 3326245) (lf 101716168319113))) (node (node (lf 79791760533807327459983364) (lf 12752191654) (lf 123709890896033) (lf 117657408552976)) (node (lf 14429659287) (lf 56630687948871) (lf 69826572574799) (lf 16107044916)) (node (lf 10805780625) (lf 14966972615) (lf 69827176415294) (lf 139653412798566)) (node (lf 1925295) (lf 4501428942933745877018) (lf 3244349) (lf 1925295)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 53332690034775) (lf 3260747)) (node (lf 13892722831) (lf 8389107757) (lf 131407277777063) (lf 131951596797976)) (node (lf 119307280507017) (lf 647245) (lf 62129856946281) (lf 1597560)) (node (lf 25841275035655) (lf 132506252353743) (lf 3326211) (lf 25841275035655))) (node (node (lf 2617319431) (lf 62125695672361) (lf 15101321431) (lf 3342687)) (node (lf 1543675923) (lf 4228358177) (lf 66528037642281) (lf 16107462768)) (node (lf 10403094669) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 15033172052)) (node (lf 26940786663433) (lf 51132995510293) (lf 3244315) (lf 26940786663433))) (node (node (lf 22541129293831) (lf 3959857203) (lf 53332555735073) (lf 3252619)) (node (lf 10268876933) (lf 46734143692805) (lf 68727060930637) (lf 11275272232)) (node (lf 1318945) (lf 7449747535) (lf 68726792364093) (lf 126458870415456)) (node (lf 8560118005452542083208) (lf 122060220711062) (lf 3309863) (lf 8560118005452542083208))) (node (node (lf 92919001325703) (lf 12752044182) (lf 9445746397716005191840) (lf 131951059927056)) (node (lf 1237139) (lf 98531217821735768159698950) (lf 69826438291503) (lf 589891)) (node (lf 303139) (lf 16040714383) (lf 140754602934462) (lf 1925240)) (node (lf 3288703013) (lf 122060556427418) (lf 3350935) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf322adc4d70ab5 0x108c1e6479585e2 0x35408b479785ee 0x1e6e2a785768f33) (w 0xf023cec3b3079d 0x15da3cfc5610a86 0xd5404c47a18a86 0x1e9606a826e8f47)) (q (w 0xf4a226c44d07ad 0x13c42ba47a785e2 0x1eae037811a8f53 0x1eb62218439067d) (w 0xf0a3d7c54b079d 0x3dc1ec47b18766 0x3b4079801c8f67 0x1ed6331861a81e7))) (q (q (w 0x1caa3dbc3b30799 0x9f23dcc72d07c2 0xae413c47bb8572 0x1efe21f83d88f7b) (w 0xf343e0c5430ae5 0x16f633185bc8f87 0x16cc07347c58c6a 0x1f260b581548f8f)) (q (w 0x16e23e5c16b02ad 0x18f4310459d8b3a 0x16e60f6832d0bd6 0x1f0a3e6c1af04f5) (w 0x17b21b2c36506d6 0x9f21b5c1ed0b42 0xa0436445ed835e 0x16d432f86368f87)))) (q (q (q (w 0x16ee2d085ba8b6b 0x1c7c00e463781ce 0xecc1e2471f8d82 0x6b60d6827c8f9f) (w 0xf72158c2b103f5 0x15542bb47d1887e 0x1f562a583c48fa7 0x15e22f5c5eb03d9)) (q (w 0xde428d47d789e2 0x1ad438480f28fb3 0x62413d40f381ee 0x1f762a785648fb7) (w 0x37c09847df853a 0xddc1fe84548fc3 0x9ba0aac15d02aa 0xa742b243fd8a96))) (q (q (w 0xcb43da865488ab 0xf323f2c5030fc7 0x197c2ca47e7884a 0x1fae00585e70fd3) (w 0xcb400587e90c39 0x1fb626e85628fd3 0x1f1a3f7c40d08c1 0x164e00585910b26)) (q (w 0x1f9a3f8c29d0ac5 0x4f41ff47f38766 0x167e2d0859e8feb 0x16862c7860105c1) (w 0x15823fbc32d0c32 0xe4c23047f98a9e 0x1ff60c582708ff7 0xb2a3ffc39308cd))))) (q (q (q (q (w 0x5942324801848e 0xc1e16c83069007 0x14d2402c39308d1 0xb1a107c53d041e) (w 0x201e14e853d82ca 0xc6a404c29d0595 0x1cc405c4c10726 0x203e2708562901b)) (q (w 0x119a408c4c1038d 0x165400548138732 0x62c24445958b2e 0x9c42a583c28b2f) (w 0x205e0b2811c902b 0x197240cc13b02b1 0xd2c2b0481b86d6 0x72e0e58488903b))) (q (q (w 0x18642c7864909c5 0x1fac0f6481f865a 0x2086039831a8fd7 0x9ba411c39508d1) (w 0xa7406a88258a8a 0x20a6364882788aa 0xc5a415c40b104d 0x179c0f6482d8726)) (q (w 0x20be0d886ce8bcf 0x472418c0730631 0x1874196483382be 0x20d62a185648c3b) (w 0x112c3fa48378782 0x20e606a811c8feb 0x9c241dc24b0591 0xe64339483d81aa)))) (q (q (q (w 0x22c0a5483f8726 0x210e2a285769083 0x2a422c4090781 0x16322c7c58f0b1a) (w 0xf4a2c6c00b0b42 0x3543d845a181c2 0x102c23248478816 0x212e09e833e9093)) (q (w 0x88c28182a91035 0x47240dc5730aee 0x5943ff484d81a2 0x214615c8582909f) (w 0xa743f64853883a 0x215612582ca8fdb 0x159242bc08f0171 0x2e242cc26f0a8a))) (q (q (w 0xe54233485b84ae 0x217e09c80c690bb 0x2da430c0f50251 0x5ac0ae48638102) (w 0x1384150856290cb 0xcb43da863490cf 0x1caa219c4330f6b 0x22c43148698726)) (q (w 0xa4614882a490c7 0xb2a435c22b014d 0x102c234486d848a 0x5641bd884a90df) (w 0x1eb616c87ad02ba 0x71a408c0731021 0xe5c298484b80e6 0xf442a3849490e3)))))) (q (q (q (q (q (w 0x21d6278857290e7 0xf5a43bc43b07ad 0x11142bf4879886a 0x180e331860290f7) (w 0x16e243ec3790a31 0x126243fc4fd09fe 0x100423d48818a8e 0x220e2a0849488f7)) (q (w 0x120a442c54f0ae5 0x12b2443c39f0876 0xa9c3cd488985d2 0x4bc017812c9117) (w 0x223e1cb831c911b 0x224626184b90e5d 0x224e3a384f10e81 0x221244ac0a102b9))) (q (q (w 0x12b4266489789e2 0x167e2cf800a9133 0x9ea44dc43d07b9 0xbc41e8489d836e) (w 0x2286178849a913f 0xac2451c09d02b9 0x13c429742b1856e 0x10f41ec42b7872e)) (q (w 0x674153827c914b 0x22a6278852c914f 0x572455c4ef0b05 0x22b615a827d0456) (w 0x15d2457c3ab0179 0x137c3fb48b18a9e 0x130c25f87349167 0x1e8e01a87a2916b)))) (q (q (q (w 0x146a435c05110d5 0x136c28b451b89b6 0x145626d85148a2f 0xb9a184c2d90611) (w 0x6240dc42d785ae 0xb9e26d85188373 0x1f62276c4d909d9 0x136c43e451989b6)) (q (w 0x139626884e48fb3 0x6a2271c4d109c5 0x6040d341a98302 0x6060c081aa834f) (w 0xb8a0d5c18304c5 0xb3c1704263859e 0xb8e16882fe85c3 0x141217ec2d105f9))) (q (q (w 0x134c28342ff89a6 0x140e26985028a0b 0x642243c4d5090d 0x5fc0c9419182fe) (w 0x141e0bb88628327 0xd923d6c16f0f59 0x134445943658856 0x21f6269887e90c7)) (q (w 0x2a15bc4b3056d 0x1644005459b8b36 0x2e2cc800a8b23 0x7b22ccc5e303d9) (w 0x17a40f645e38bca 0x17962f981aa83db 0xcb20d5c5f50355 0x186c19645e98c32))))) (q (q (q (q (w 0x17d630f832c8be7 0xcb230cc6210659 0x190c243432d8c46 0x187e32384868c37) (w 0x121a310c645090d 0x19942ad44878c82 0x156e333855a8c47 0x18322ecc6610bb1)) (q (w 0x1984329460d8cc2 0x166633085988c83 0x121a2f4c6610bd1 0x198c2e744878cc2) (w 0x190e331864a8b9f 0x178a2c8c6630b21 0x198c2f945e38cc6 0x174632f85d08be7))) (q (q (w 0x18122eec65f0bb9 0x197c30846058cbe 0x186e32f861a8c23 0x181a2e9c6590ba5) (w 0x196430946078cb2 0x18a632c86288c27 0x7b2005c6590015 0x19642fa41ed8cb2)) (q (w 0x169e31e85a68beb 0x17022d7c63d0b5d 0x18f42e445c18c7a 0x182631e86088b93) (w 0x18aa30ac63d0c29 0x18f4318462b8c7a 0x18ee31e863a8c63 0x18622cdc63d0b35)))) (q (q (q (w 0x17fc2eb46198c7a 0x170e2ff85c28baf 0x16a22f0c5ff0bc1 0x17fc2d845a98bfe) (w 0x172e2ff85ca8b63 0x722ffc7170039 0x1c5400e4335866a 0xb36166801c8c7b)) (q (w 0x7216cc2d90039 0xcec00e43318662 0x1916366801c8677 0x72323c7010039) (w 0x1c8c00e464b8e0a 0x1966393801c8ca7 0x7232fc71b0039 0x1c4400e46618e12))) (q (q (w 0x1996347801c8cc7 0x72333c70d0039 0x19c400e468f8dce 0x6e00d833e803b) (w 0xcfa338c6af067d 0x5c19f40118022 0xcfe35e8670802f 0x18f22ffc6bd0bfd)) (q (w 0x1ab4166463d8d76 0x187e0c2861e859b 0x121a310c1850c41 0x61430d4487830a) (w 0x186e3538644830b 0x192a322c6b10c8d 0x1b14329464b8d66 0x196636386588ca7))))))) (q (q (q (q (q (q (w 0x198232fc6bf0cbd 0x1ae433146618d6a 0x199634386648cc7 0x1a3a333c6b70ccd) (w 0x19ac00e46718d56 0x19ae1678862803b 0x1faa347c54904e1 0x63c357c26104be)) (q (w 0x1c7a35ec27304de 0x1dfc00880170036 0x3e4077871e8d9b 0x1c060d884a88dcf) (w 0x1c1627383a50a69 0x1bc2384c2b104f1 0x1652386c6e905e2 0xf3c1e983bb05e6))) (q (q (w 0x1bdc27886f08e23 0x3e407786708e2b 0x1c6e25e88708e2f 0x1424391c1b1094d) (w 0x59440247278996 0xedc1da87e890c7 0x21fe1c9831c90e3 0x1faa3eac7d504dd)) (q (w 0x1f4a459c1a10346 0xe3c19647d38842 0x134c29648b78712 0x40406348b989a2) (w 0x22f6201832c9177 0x22fe075800b0b6d 0x230630c864f09c9 0xf02461c3b50785)))) (q (q (q (w 0x108423248c58806 0x26c0ae48c78806 0x232e04580bc9193 0x1e1c00880170cb1) (w 0x233e2788494919b 0x11a2468c08f0169 0x1cc08d438f871e 0x135c2b1878091a7)) (q (w 0x135c2b048d589a2 0x23662a9856491af 0x236e10d821d0ae9 0x237616982cf0781) (w 0x237e10d821d0af1 0x1892470c2e90635 0x238e1cd86258bd2 0x239608581030ca5))) (q (q (w 0x235a473c2870a99 0x8042b448d789a2 0x23ae14b88d891d3 0x472476c0450931) (w 0x1252477c06901a6 0x10c47648f186ce 0x23ce228879291db 0x165431780cd0829)) (q (w 0x15ca20ac61d0bea 0x15da47ac4d709a6 0x15ca47bc2a90aae 0x23e6213846706be) (w 0x47247dc2a9058d 0x80c47448fd80e6 0x160c284858a91d3 0x42413f48ff8afe))))) (q (q (q (q (w 0x240e2ab85749203 0x241604f83a30171 0x1e7a483c19d04fd 0x207a484c343068e) (w 0x1974281490b8412 0x1fae14f87ea921b 0x129a487c5510ac9 0xa5c47d49118a12)) (q (w 0x8d411e85ea91f7 0x245615582c89227 0x143628681b5094d 0x6c00880170cc1) (w 0x17ec15649178eaa 0x246e47b85b89233 0xf7248ec3b50781 0xb6c18c491f85d2))) (q (q (w 0x248e0cf81c69243 0x249621384210c31 0x249e21384210c39 0x2332462c3b51189) (w 0x1d32466c7870036 0x4243de492988a2 0xe461c884689257 0x384496c2e907bd)) (q (w 0x24c614f82ca925f 0x2e2499c0910295 0x2d249ac251013a 0xdcc17349378136) (w 0x23c617688f086e7 0xb8a49cc4510b05 0x24ee18e831700ca 0x138c17086090c9d)))) (q (q (q (w 0xf0c1048029127b 0xd7c1ad8494927f 0xb3c18b86fe9283 0x904165494385a2) (w 0x251622383d68483 0x15042c184ef092d 0xde418449478aca 0x1924271449d893a)) (q (w 0x58c42e49498b32 0x5060a080b690bb 0x1efe1f080f70f7d 0xc224a5c4dd0911) (w 0xdde1ed83d906ee 0x12524a6c0810c35 0x1b5a4a7c4f305da 0x4c24a8c6cf096e))) (q (q (w 0x1e524a9c12d0096 0x9f40ce88819102 0x1e6c3d382a701c2 0x1b724aac2f1096e) (w 0x37c30d4957897a 0xecc3ca495981ba 0x37c040812892b7 0x257e0ce827c92bb)) (q (w 0x15ca4b0c0d50785 0x3942cf496389ee 0x1874196871101c6 0xd961b2836c8e23) (w 0x18721b6c4f705d6 0xbc418d49658ba2 0x89e11381b892cf 0x25a6202841f08c9)))))) (q (q (q (q (q (w 0x25ae14f88e90595 0x25b61f583f10785 0xb3c16980d50789 0x25c62a7854c92df) (w 0x11fa4b9c40b11b9 0x12f4416497582e6 0x11f2416c2cf05a2 0xeac240497782ea)) (q (w 0x25ee052815c92f3 0x1f9a4bec5090af5 0xf424bfc2d305a2 0x16024c0c2d305a2) (w 0x261628789838882 0x261e381840111b9 0xc621bac37502b9 0xb3c16889898986))) (q (q (w 0x4ac02e86ff1317 0x3dc1e88706931b 0x263e16982d101c2 0x25ea4c5c0731315) (w 0x11142c0497b8886 0x264e2e881909323 0x37c0a5802d0255 0x5c40438128805b)) (q (w 0x265e4b9870a932b 0x12524ccc2450591 0x15c1ec499b89de 0x5bc23f499d87ae) (w 0x268627888b0933f 0x268e16782d10631 0x25c24d2c43707fd 0x203a4d3c2d505a6)))) (q (q (q (w 0x5bc23e480f853e 0xe5c29749a98832 0x105c1ff49ab8496 0x26b6123852e87ff) (w 0x9b24bfc97f0e15 0x24405e49af853a 0x102c1e049b18752 0x26d622483d89367)) (q (w 0x9ea4dbc19d038d 0x1b2c4dcc1b10502 0x26ee25b84c30e1e 0x1ff24dec1b104f5) (w 0x5e409647fd8192 0x25cc064870b137f 0x3d416782d3078a 0x9fa4e0c7030e42))) (q (q (w 0x5ac4c649c38572 0xb4c38183c50192 0x1c7414086cb059e 0x39a4c6c98f1382) (w 0x1c19284310b6a 0xf441e683290012 0x15ac08682d305a2 0x263438583e10e0e)) (q (w 0x1c0c4b987208b6b 0xf844cb45b58b6a 0x26363908703131a 0x1b2c28e80710739) (w 0x4a424082810b0e 0x268c4a1805d0706 0x39c2db86291376 0xf441e680c9083a))))) (q (q (q (q (w 0x1bfc0bc83c5130e 0x263438387f30e16 0xb4c19282d10e06 0xc841678009000e) (w 0x16d4392898f021a 0xb4446740098e3a 0xa9c13f432185aa 0x18a61f088a48b6b)) (q (w 0x1252467c5dd0301 0x5bc0ae4943896e 0x177a4c6c053130f 0x1b924c7c39d0c56) (w 0x1c0c004868d12de 0x244c5868c932f 0x4400d864a9317 0x192a4ddc745002e))) (q (q (w 0x5124e0c0dd01be 0xf424e2c4190122 0xfac19649c78766 0x8840d349c9869a) (w 0x119a4e5c4950932 0x253a089c31b0226 0x35c2cf494f8966 0x102c41b49cd819e)) (q (w 0x5c00d8664939f 0x13924e8c69d0022 0x12f43b849d3853a 0xa3c0fd49d5896e) (w 0x276607a827c93af 0x1592357c6af04dd 0xf8c09649db8542 0x984015859293bb)))) (q (q (q (w 0x164e1df826f04e6 0x20c0ca825303b9 0x3f41f083dc832b 0x2786263870093bf) (w 0x158c1a682071291 0x81c2b449498aca 0x8c41bf851693c7 0xa844f1826c8a2f)) (q (w 0x2796178849893c7 0x1aa40bf8183135d 0x60e16d848882ff 0x1f32354c4010fb9) (w 0x5f405d47cd8216 0x1f041e749af8756 0x279e1a583168f83 0x27a62a784250ae5))) (q (q (w 0x1ec24f5c16b0251 0x138c2b149ed8816 0x27c6185846093df 0x27ce2538379060d) (w 0x27d607c807f0251 0x4aa4fbc9f30e01 0x10241c749f987c6 0x1e42d488b6871f)) (q (w 0x200e212880293f7 0x23e41ad85430fcd 0x5fe0bf86c293fb 0x1882004c0090d19) (w 0xb540c2462185aa 0x187e16a861e830b 0x22243c2d5090d 0x5ec4e2468d92de)))))))) (q (q (q (q (q (q (q (w 0x25be26889c88d87 0x23024e2c28113e9 0x8144e948c189a2 0xdb6215836c9393) (w 0xdb2484c40f1211 0x22f41e0436d870e 0xe140338871139a 0x35c18b83190716)) (q (w 0x102419648bd82fe 0x22444a849d38806 0x68c03181c492a3 0x16360bf858c93eb) (w 0xf424bcc58512f1 0x27fe17883bb01c6 0x1252500c3e508fd 0x10c24d4a0385e2))) (q (q (w 0x188417984f107a2 0xdb419686190b3e 0xf0a502c17f0a8e 0xfc0d34a078a8e) (w 0x1fc0d781de9413 0x38c17b87e89417 0x1fa60bf879d079a 0x28362f986350861)) (q (w 0x283e19684070781 0x28460bf859f0b1a 0x284e207881d0781 0xf042b280290fd5) (w 0x3623f5c17f0786 0x28560bf858f0b56 0x160a50bc1ff0325 0xe5439a45138a26)))) (q (q (q (w 0xb7c4384a198732 0x157c26f83c3078e 0x10642404a1b82fe 0xfc42304a1d874a) (w 0x88429743f187da 0x150c4b14a1f8432 0x14bc10188c092c7 0xa7c2b24a218a56)) (q (w 0x9060b082409447 0x51c116821113ad 0x8460ac87cb028a 0x8b6025804f07b9) (w 0x1f2e2aa84290ae5 0x16e24ebc61705f9 0x28960bf84290856 0x423d2c25f0f49))) (q (q (w 0x1192513c3a70742 0x206a514c467068a 0x5fc43e481b82fe 0x1af60bf86bc90fb) (w 0x163a459c17f1165 0x5fc005458f82fe 0x16460bf85908017 0x167a438c17f10e1)) (q (w 0x5fc2ca459f82fe 0x166e0bf859a8b2b 0xdaa2f5c17f0bd5 0x5fc2f3436b82fe) (w 0x16660bf85988bcf 0x7b22f1c17f0bc5 0x5fc45f41ed82fe 0x246e0bf891a917f))))) (q (q (q (q (w 0x244a2dcc17f0b71 0x5fc20a491382fe 0x1c460bf8710882b 0x1aba2c9c17f0b25) (w 0x5fc4a446af82fe 0x5fe0bf89cc9293 0x273634c80870cf5 0x28ae06e80df0e3d)) (q (w 0x17aa516c2810d45 0xbd424c4a2f8b36 0x6c426384a69463 0x1ce41ca86829467) (w 0x146e28d8538946b 0x28de0c8859b0ba9 0x69e2f385dd034d 0x14ba51cc42b0af1))) (q (q (w 0x10942bc4a3b8726 0x188e2a68623147b 0x6c00880170ccd 0x167c1964a3f8ec6) (w 0xaa44a4826c9483 0x290e2a08549053a 0x52a522c10307b1 0x104210ac2150426)) (q (w 0x28da523c5e90c5a 0x28de136826f004e 0x14aa524c19b0911 0x292e27b857306ba) (w 0xbcc0d284ff0935 0xcb430e817f030a 0xbac1e64a4d8b72 0x1f1a528c42b149f)))) (q (q (q (w 0x7b448c47c78b22 0x294e05f8a149233 0x2956211841f0c39 0x290252bc21d0a05) (w 0x6744444a5985ba 0x296e0d884ac9113 0x204252ec19d0959 0x297e26d88211112)) (q (w 0x1e6a530c40b0f05 0x13142534a63884a 0x129c02c84a494cb 0x1cc3994a6789b6) (w 0x187430882fc94d3 0x29b60c2861c94d7 0x9ea256c3070959 0x3e42ff4a6f81fa))) (q (q (w 0x21f42ba4a7181de 0x153c2b082090532 0xf0416e87830fba 0x106c0a54a738e26) (w 0x29de06a811894eb 0x1fda53cc4db1321 0xf040d080291142 0xecc3d887cb144a)) (q (w 0x15cc25a8713099e 0x286a450c4f10a9e 0x7240d186f504d6 0x1ccc4e880731022) (w 0xa14450891707c2 0x120c24084010aca 0x13841c1841d06ba 0x22a4297857309be)))))) (q (q (q (q (q (w 0x1e1c278854f1342 0xcf419c833314f2 0x1dec25a8713099e 0x16e225ac7450db6) (w 0xa642f5481189c2 0x286e26d89389143 0x6740d8884b0db5 0x60a53cc4db094e)) (q (w 0x29ee0e483190316 0x29a40e34a7d80e6 0x167c4eb4a698db6 0x29fe262876e93af) (w 0x168613f82e90b41 0x1d12540c03705ad 0xeec2a64a83819e 0x2a1e0c2854c950b))) (q (q (w 0x9e2544c0df0251 0x3e41834a7194e2 0x15c02988649517 0x1540288864951b) (w 0x11f421f8306951f 0xa740be85650802 0xeac19c86f50506 0x7dc0f9825d04b6)) (q (w 0xf241834a918a9e 0x130c53c4a938672 0x1e0a54ac69d0e66 0x14d42c287871522) (w 0x96c12e84d90756 0x136c0fb8a6703e6 0x2a5e07e812e9523 0x29e402e869d02fa)))) (q (q (q (w 0xc1c39984c3038e 0x129c533819d1522 0x136c36d82330672 0x7dc0f9825b0efe) (w 0x2a4626d84a494f3 0x2a4c3aa83e11529 0x8cc5488a7914ce 0x60a53cc77f0db6)) (q (w 0x2a560c58a9389b2 0x14d41c181c3062e 0x136439985890986 0x1dfc53c86db0466) (w 0x67417481f304ba 0x29e626d84a703ee 0x136c18383d510a1 0x136c42943d58672))) (q (q (w 0x299c1ea8a7890a7 0x4ac540848887ab 0x62c34e80fd02e2 0x71c0e1805d00e6) (w 0x136419987330986 0x96c3bf86db0466 0x2a441ea81f703e6 0xc1c26d84a7033a)) (q (w 0x1314548833914ce 0xf560fb81f304ba 0x28ca391c4db0e45 0x296a1eac3d509b6) (w 0xa044ec4a5b89b6 0x29e614e878293b3 0xb5a0eac1d504ed 0x10040a587a30116))))) (q (q (q (q (w 0xa943e788370192 0x122416d87450f06 0xb2c153815f03aa 0x7e40f98a79058a) (w 0x2a4611984d90666 0x96454cc43d0b0d 0x1e8c059847d090a 0x1d8c34e814b07c2)) (q (w 0x273c06a84010192 0x1e0c15288370faa 0x75424482db0e8a 0xb1416582a702be) (w 0x8cc26c81f903e6 0x2ce548875514f2 0x160a0eac9390f0d 0x4a2548c4db087a))) (q (q (w 0x2cc37a4a9b81ee 0x2a7625b87328167 0xa9c54fc29d0589 0x2a8e1c987329543) (w 0xdaa552c2b913b1 0x9ea553c2950536 0xbc43994aa981ea 0x2ab60b282c89557)) (q (w 0xbc411984d914f9 0x1bd253ec3d50ede 0x62c05f80c304e2 0x19c0368a930b2a) (w 0x189c1ce831b062e 0x284c214861d0be6 0xecc4e38a51079a 0x1c4c26782f10e8a)))) (q (q (q (w 0xf543b784b90a9e 0x17cc2038a22955f 0x22c431382a90bc6 0xbb42498909073a) (w 0x62c5498319063a 0x1cc0e381c90342 0x1d541f0869d0e8a 0x8cc38984cf155e)) (q (w 0x1dbc25c854f0ec6 0x4241ee4aaf87aa 0x2a4c18c4ab185d2 0x1cc0e4818b1562) (w 0x1dbc25c8233087e 0x29ea558c73307aa 0x13642cb4a7b89b2 0x1bd414e82728b2f))) (q (q (w 0x2acc54085969567 0x29ec02e812b0192 0x1dbc25c82330666 0x1f422cbc73307aa) (w 0x3dc0be859705d2 0x165e3bf8ab10d3a 0xa743e8c18f04d9 0xeec47687c70dea)) (q (w 0xf4c1e6854b0a8e 0xf543b784b90e26 0x2ac614e86f494f7 0x107423e84010fba) (w 0x5c412e83ab14f6 0x7cc12d869d0db6 0x1d541788a7d03ee 0xf543b784b90b2e))))))) (q (q (q (q (q (q (w 0x1d8c3c18733155e 0x2a412e851d0efe 0x1b6c0fb81f304b6 0x167c30b45978166) (w 0x29f614f85b894f7 0x68c05f8027117d 0x71c0e4811b023a 0x2abe25c816500e6)) (q (w 0x2ace1628a790de9 0x2abc34e80f70b6a 0x1ccc38982330792 0x1dfc05986db0b2e) (w 0x7222dac3d50ede 0x1b437a8aaf831e 0x1c4255ac7130f8e 0x28a408e81c9004e))) (q (q (w 0x13f455a816500e6 0xee41dd88ed0ae6 0x1e541e985430a8e 0x16d43aa842505e2) (w 0x1dfc25c85970e66 0x1dbc1198713099e 0x165e05986db07aa 0x16d615380e104fd)) (q (w 0x59403982c90236 0x2ad605986db0466 0x1a7415c80f504fd 0x2ad62cb8787156a) (w 0x136c1d585850a69 0xbc4440453589b2 0x14d455a87629103 0x96c12e85970f0e)))) (q (q (q (w 0x2ce0fb81f30166 0x1cca29ac2050595 0x136c2be40b38166 0x17fa55ac2b90b2f) (w 0x3b44ca4ab781ba 0x17442f34ab981ba 0x154420385609577 0x2afe2228582957b)) (q (w 0x21ea560c2a709b6 0x8cc5594ac38572 0x136c15389909567 0x2b1608483de9323) (w 0x722563c4cb0db5 0xa9c4804ac980e6 0x7660ec82829597 0x2b361538a790589))) (q (q (w 0x1bd411981d904ee 0x8cc56640b38166 0x2cc07a827f0dea 0x76606787c68167) (w 0x74602681d10371 0x72a566c0590611 0x14cc24241cb83a6 0x5f409581410912)) (q (w 0xeac039818b0d3a 0x1b6c12d81c70386 0x15402882d70396 0x136419981f3001a) (w 0x2cc0e8819d0466 0x15639981f707aa 0x15940af84010295 0x1e0c14e854f0596))))) (q (q (q (q (w 0x1bd415282d7006e 0x6e412c81cb0f46 0x7e40fb81f300aa 0x2cc11984d90666) (w 0x11ec1e0403787aa 0x21d416d841d0b0e 0x15042a383830396 0x97427884970a5e)) (q (w 0x7dc0f980370ef6 0x2cc0ce823309b2 0x15ac3a283d50ede 0xde1ea876f153a) (w 0xf5402aca9d0edd 0x9e407a869c8283 0xb143ea82a701aa 0x1bd416d8783053a))) (q (q (w 0x1d1411984d90396 0x1d5212dc0b3039e 0x29a223dc3e11556 0x96c11980b3033a) (w 0x15c4559425b8282 0x1d5424d83b3079a 0x96c34e83e108f6 0x2cc0ce80370282)) (q (w 0xde3a283d50ede 0x9742c289911565 0x1e1c0fb81f30376 0x11b42c14141806e) (w 0x57c15389910262 0xf1416582c50192 0x8cc26d83b314f2 0xdc3c381f703a2)))) (q (q (q (w 0xb6c0e7874507aa 0x2cc0a086db0396 0xa9c548414189b2 0x50414e8755058a) (w 0x1e1c11986f50f06 0x2a543ea4141806e 0x1e0c06a829d04e6 0x50434e87450dea)) (q (w 0x161456141418ec6 0x5040e9825d0397 0x7cc3b180370f0e 0x1e1a01bc0b303ee) (w 0x165c205829d0fba 0x2acc15386f50f06 0x7cc0e9825d0a66 0x1d1401b80b303ee))) (q (q (w 0x5060c5826c8167 0x15944e785451526 0x1bd43c1840b053a 0xde01b87450166) (w 0xb2a059c4f50b71 0xdc3bf41d184d6 0x74e2a78562806f 0xbc4259811307a5)) (q (w 0x166c2ef41138726 0x151c501425b9396 0x1094230425d8f2a 0x11ee06a87d487ab) (w 0xb2a299c84f0e65 0x14c184459782ca 0x29a61ee87548f47 0x2382549c40508c1)))))) (q (q (q (q (q (w 0x10944aa48e180e6 0x2a5604d85fe92ab 0x15ca555c0cb1481 0x153c22c840510fa) (w 0x2b0e12f826c9567 0x2b3e21384fd0ae5 0xb1c568c2a70b05 0x1d12569c4db053a)) (q (w 0x1a740b284690816 0x136426d85390706 0x1dea56ac77b006e 0x10745694ad78996) (w 0x2b4e34e816508ce 0x98a56cc2a71435 0x39418c859f0c16 0xe2c56c875505e2))) (q (q (w 0x46c08e80bf15a6 0x2b5c36d8073109a 0x1c4c14e882b058e 0x1dfc34e84b702ca) (w 0x115c2c48ad50dea 0x2b56264872295a7 0x14e4252838311c1 0x130c01b84d909b6)) (q (w 0x2b5436d84c50efe 0x1a743bd8ad30ede 0xba41788a6891c3 0x29a63bf84b70636) (w 0x29a4569c7230edd 0x1bc0b0811b01c2 0x11bc23c83ab0cfa 0x136426d85390706)))) (q (q (q (w 0x1dec3b184cb006e 0x9c05f8a2e88df 0x47414f80470556 0xb240e488fb0236) (w 0x9140b082cb1096 0xe0c1d588210cfa 0x1dfc2618713099e 0x1664324447980e6)) (q (w 0x80c27188db14d3 0x1f742b182cb069a 0x2b5647d854f099e 0x9bc56bc261117d) (w 0x1d1406a82df0232 0x208418e82f505e2 0x1cc3bf84c30e26 0x984459849895b3))) (q (q (w 0xc2c16f818d0a92 0x11ec3d2827304de 0x130c38984cf01aa 0xa7456c87450efe) (w 0x2b6634e86f50db6 0xb2a56dc59b1225 0x18941ce4add9226 0x14e456c8a7e8c4b)) (q (w 0x1e1c23786db08f2 0x136c47087630b0a 0x1a743bd803709b2 0xeac33e446f8e66) (w 0x23860b281610ec6 0x1e1c12289910591 0x23841d584790cfa 0xdc26c84db0a76))))) (q (q (q (q (w 0xd8430e44798e66 0x11a42338405081a 0xa42ca84790ec6 0x46c08e8045017e) (w 0x1ccc4108073063a 0x14dc2578713099e 0x136c29d88e10706 0x14dc563803709b2)) (q (w 0xdc26c84db08de 0x11be3c1869d0ef6 0x1ac03285910be1 0xaa44814479849a) (w 0x238652f87328a77 0x15cc15f85630a42 0x1a74123854f0f36 0x2646237877f097e))) (q (q (w 0x12fc34e824711c1 0x22c252fc77f08de 0x1f742b082bf0a42 0x297c1c184810802) (w 0x57c2a78991083a 0xa9c25a499188de 0x57c4c8876f1342 0x11bc36d82470a3a)) (q (w 0x12d455882ca896b 0x147412387830b0e 0x11bc36d87630ad6 0x2646039831c896b) (w 0x1dba52fc21f038d 0x1a7429784f111c2 0x2a8c3bf846f097e 0x1b6c25a824708de)))) (q (q (q (w 0xae455f44b588de 0x12d4470c78709b6 0x2a8e560878694ff 0x2b4253fca7f0ec5) (w 0x107425a878709b6 0x15441f585609563 0x1e7408787b0957f 0x2b0449c87549583)) (q (w 0x1d1426d840b1092 0x1e1c53f82a70f06 0x22da25ac69d096a 0x2b1e2328467080a) (w 0x2b4607180e50b3d 0x29fc34e84b51559 0x29fc34e8aad1562 0x154c14c8562896b))) (q (q (w 0x12d2558c5b914ff 0x12d623786db048e 0x2b4a56cca330edd 0x11bc3bf84af0962) (w 0x69c24b4adf896a 0x21d43e0854101ca 0x136c1548ad909e2 0x12d40dd846f099e)) (q (w 0x16e23e0cadf0d3a 0x203c3e04adf8402 0x2a8c237854f0556 0x16523e0c7630f06) (w 0x1e6c4704aa38042 0x1e0c3b187c115c3 0x2b8e02b83068f83 0xce40d88a5b04fa))))))))) (q (q (q (q (q (q (q (q (w 0x136c43a8ad894b7 0x1e1c2a7846f096a 0x1d543b182a71522 0x1d8a3e0c7830f82) (w 0x1f063e0878315c2 0xb12548c4bd0e65 0x14cc34e4ad98486 0x1e1a299c7c108de)) (q (w 0x18bc20947c1956a 0x2ad61a485f58bea 0x214e21288530f0d 0x14c2570c40908d1) (w 0xd142954ae5868a 0xc5a573c4df0ac2 0x2592574c35d06c2 0x15240c8876f11e2))) (q (q (w 0xb7c13782731466 0x1d1439980d508f6 0x1f742b183eb09be 0x133c26d829d101e) (w 0x12d40dd869d0e26 0x1e0c2a786f50a66 0x12d63b188e108de 0x1e1c4b2c58b0b01)) (q (w 0xaac15485ea95d7 0x219c573892515db 0x1c4c267854f0ae2 0x2bac23787830a66) (w 0x107428e84db054e 0x11bc25a84570a66 0x12d437a88070dea 0x11bc54887830d3a)))) (q (q (q (w 0x21ac0ae446f8efe 0x13c444187a8896b 0x1a761d98a128a67 0x4bc446822d0bfd) (w 0x374237422d88de 0x22362ab87a89107 0xa9c21f8a8d13bd 0x2640a54a8d88de)) (q (w 0xcb420387449523 0x28941b5857309ee 0x133c16282ab0552 0x2892575c54f0e26) (w 0x148c2b985750552 0x133c4078aeb0476 0x158c3ee834d0e26 0x6345764aeb8a9e))) (q (q (w 0x91403882c50392 0x26bc0458a9495df 0x186409c8aef0cfa 0x101c52881470296) (w 0x49439987450766 0xdc38984cf024e 0x158c3ee834d0802 0x1bd40b9829d0a9e)) (q (w 0x241c0e3414788de 0x2b524d7c2c5054e 0x11f420e879b0582 0x26bc122867d0756) (w 0x17fc441812b00ba 0x3d414e87dd0802 0x1dec23786f502e6 0x63435e48838db6))))) (q (q (q (q (w 0x2a5638984cf04e6 0x324095807b1521 0x7cc16282ab152a 0xec200846f0666) (w 0x32403d812a9523 0x236c12286bd0cfa 0x220c01d8a91047a 0x1f742a78713099e)) (q (w 0x1bd40b980f5053a 0x11bc14086db028e 0x1b6c0a3802d0ef6 0xa743ee84010502) (w 0x11bc37a817301ea 0x23ec56e41478ef6 0x18642e58aef02d2 0xecc2038a51065a))) (q (q (w 0x1c4c26787330e8a 0x1f741a6846f021a 0x1e0c14e854f0ac6 0x2792441c6db0dea) (w 0x296c4ec876f033a 0x133c15382ab1486 0x259a4f2c3c908de 0x140c0b480af0156)) (q (w 0x15d416382c5043a 0x18642e5865b13ca 0xecc2038a51065a 0x1c4c26787330e8a) (w 0x158c3ee834d021a 0x11bc57581470a9e 0x7e415286f5053a 0x220c3b1878303e6)))) (q (q (q (w 0x1b6c12282c4815f 0xeac1408a8d0cfa 0x11f411685ff0b0e 0xb421f8a4508fe) (w 0x1d541f080fd02f2 0xa942b5846f015e 0x1f7420081f303f2 0x1e0c3b186f5053a)) (q (w 0x2be1b1832c805b 0x51e13e819d0935 0xb63b1802d11c1 0x1dfc116c4c30e65) (w 0x2a743bf4763805a 0x1d8c36d8ad3005a 0x1d12016c02d095e 0x1e0c14e87dd14c2))) (q (q (w 0x1d8e37a802d0f0e 0x125a441c16b08dd 0x13c443a88e18a82 0x2796038831a92cf) (w 0x15ac3e0851d0b15 0x290e01684570ec6 0x152c1dd87d10f8d 0x1e543d388810346)) (q (w 0x214c237810d0e26 0x299c18347d1805a 0x1f443b784c5094a 0x1dec3c1829d0e66) (w 0x136c37a86db1486 0x2a923e8c3c90672 0x1dbc3998881033a 0x11bc3e8858b0e4e)))))) (q (q (q (q (q (w 0x1d8c2b587c110a6 0x2a223b1c02d08ae 0x10341c847c1810a 0x1f464c985e68723) (w 0x214e10f8223092d 0x187c2a683f10659 0x13c427b856d069a 0xe4c51d84610a62)) (q (w 0xb438984cf0e66 0x1654033873287e3 0x26bc0ce81c3031e 0x179c1f8826104fe) (w 0x3f438984cf06d6 0xa9c3b1875508de 0xaac37a88f7048e 0x15b648381c287e3))) (q (q (w 0x15b40c683f103a9 0x11bc07e84db048e 0x1bd415387630eaa 0xfc6140827883ab) (w 0x11bc07e81d50db6 0x1dec15387630eaa 0x136c2c4853683ab 0xb422b803709b2)) (q (w 0x11bc07e890689b3 0x19c54185948a6f 0x2b543c145898e26 0x14dc2c481c70582) (w 0x147415387630eaa 0x1bd447b85e703aa 0x14de39984cf0556 0x15242c4c1a31461)))) (q (q (q (w 0x1ccc29b826f0d7a 0x63426c84c50ede 0x75438984cf031e 0x1e1c15586db0dea) (w 0x206c559878289b3 0x23e423284671452 0x15b42a282c1047a 0x1e1c47b84d904da)) (q (w 0x11bc07e8713099e 0x147415387630eaa 0x1b6c37a802d03aa 0x1d8c3aa84db1272) (w 0x11bc07e83f1054e 0x75615387630eaa 0xfc63c3879b0f05 0x7543b187551436))) (q (q (w 0x136415c83f089b3 0x1f342ff41d583aa 0x19f44ca8ab901be 0x3f401682c702ce) (w 0x11bc14087630eaa 0x1366205856487e3 0x75637a8a7903a9 0x17fc23782810f99)) (q (w 0x136e23780df01ba 0x29d229bc2090a61 0x29c06f856d8116 0xce419981f70bfe) (w 0x4e422b846f067a 0xa9c441815d02b2 0x7de01681d5083a 0x10742378a8f04fd))))) (q (q (q (q (w 0xa940fb433983aa 0x7e40f982a70672 0x11bc06f8ab683ef 0x1e0e0b389988ef7) (w 0x1dec42f856d0bfd 0xb422b833d0666 0x29ca19ec46f02d6 0x1b416e887114c2)) (q (w 0xc1418d83170ede 0x109c13a805b05d2 0x4fc3c381290842 0x2ec05a82b90706) (w 0xec04d833902ae 0x1c4c267833d00f6 0x1ccc0ea841d006e 0x11bc3b1875502d6))) (q (q (w 0x1bd40fb87830cfa 0x7cc152802d0db6 0x11a201bc74503f2 0x52c0b383950802) (w 0x21404380990cfa 0x11bc19981f30252 0xa9c538402d805a 0xb4042829307e2)) (q (w 0x136c39988830252 0x1d8c3aa846f0502 0x132c29c402d806e 0x1d5407b802c806f) (w 0x1b6a016c46f0ec6 0x1b63bf802d045a 0xb4257872300a9 0x1652016c06d0efe)))) (q (q (q (w 0x39408c405581ae 0x11c0e3406d80c6 0x4fe17e80410133 0x7561b3835d0a5d) (w 0xf340f9c04514a5 0x7de00483b30f3a 0xf420fcc02b0391 0xa963ce822d86c2)) (q (w 0x87c14282050bd5 0xb2c0e381c90b36 0x43c08880e50592 0x45429a81928667) (w 0xf4219cc1c70386 0xcf6568859f05f6 0xfc648484df0a61 0xcb417083eb1239))) (q (q (w 0xf44e3446f8c16 0x133e0d182fb038e 0x574028822b0371 0x1460b789c30572) (w 0x1fdc3048aed1471 0xb1226dc2cf05c2 0x14d60d5828b050e 0x135c0f585e50a99)) (q (w 0xb1c08782a483d7 0x1534203828b0c3a 0x17ac2a988eb052e 0x34c1d9859b0b2a) (w 0xb84507428b819a 0xfbc2a642a58c16 0x14622280508adb 0xf342ffc3631109))))))) (q (q (q (q (q (q (w 0x18cc209467d8856 0xf441e68ad112da 0xf0c1e28349059e 0xc9c20946db8766) (w 0x1c4e22289788deb 0x167c1e880630131 0x16142c0409995a2 0x160628484450572)) (q (w 0x295c48147238f26 0x179c576842b0e67 0x7ae26a81ea8e8b 0x1cce32b87330bcd) (w 0x6023aac407121d 0x1d8e0e281c90432 0x1b6c31683610bd1 0xf141a4896d0826))) (q (q (w 0x274a36dc3b30786 0x116c211811715a2 0x4623b7c3b30786 0x1dee568859f00c6) (w 0xf443bfc0470389 0x104a3c1c0e500c6 0x7940d547878c5a 0xfbc3b1854d0326)) (q (w 0xbac38885db0baa 0x16442cd861f00e6 0x3940718ad10b1a 0x7ac1a483cd05a2) (w 0xb4407280e30016 0x154c4f747cd879a 0x16e4441c6491103 0x158a483c4070bd2)))) (q (q (q (w 0x78c0c049398aa6 0x1d8c50b8193038e 0x23dc48983329333 0x26be07180e50b36) (w 0x38c3e682f10b19 0xd241e682d101ca 0x20841ae832c8f9b 0x2b44005858d03d6)) (q (w 0x27be1e580e3059e 0x1e1e2f489070f0d 0x2202507c52b0ef1 0xd0c2344881852e) (w 0x1e0a50dc9d30782 0x175c04c859f142e 0x2c0c987828133 0x79e0f381eb0ba6))) (q (q (w 0x7142ab84930ae9 0x175450b89130582 0x8142b782c483d7 0x14d424881930a9a) (w 0x17540f581c70392 0x7ae1b0859b13ae 0xb0412385d10e65 0x4fc0ff8235142e)) (q (w 0x46c0f582fb0f06 0x26430b83d106c2 0x123c47341eb83ce 0x2bb42ab8903058e) (w 0x153230bc23d1226 0xce429a856f0922 0x275c2ea86170592 0x7ac03181150b36))))) (q (q (q (q (w 0xce62ad854c83d7 0x166c2ed85d51331 0xbc417985358b22 0x10c4191846f00e6) (w 0xcb416e81ea8ab7 0x2641e883610852 0x34c066898103ce 0xd840f3855b0766)) (q (w 0x260404c863f07a2 0x79e1d980d3019a 0x71a0f5c47d0ec1 0x16322adc1c5142e) (w 0x1fda2b7c025061e 0x4641b08025061e 0x9408e461787a2 0xf0c3b7845b0e67))) (q (q (w 0x185a3b7c3b3078a 0xf141a4879d12da 0xcb23c1c3b30786 0x1ef437e4a1b9436) (w 0x212c10f82c49473 0x97c13285eb1226 0x104c19583ef0a9a 0x166c310877b0c66)) (q (w 0x16341788763031a 0x38c2b785910bb6 0xd241e682d101ca 0x1e741e283c30f9a) (w 0x135c3f8432b8766 0x101c388863389a2 0x1f342c682eb0656 0xb443ce80e501c6)))) (q (q (q (w 0xf0c1e28349079a 0x9cc37d432b8766 0x1c4c37b477b8586 0x9cc37e86ef0cde) (w 0x91c16082c30f36 0x7240af877b02c2 0xcac012802b11de 0xecc1e183c50802)) (q (w 0x1bcc4d78a388657 0xa0c19580d501a6 0xf34168879d01c2 0x16e2195c10d0766) (w 0xb4444288f506c6 0x1bcc4f786168e27 0x153230bc2cf00da 0x15bc26b84d504c2))) (q (q (w 0x1dee1e881190f06 0xd740af81eb0659 0x20841f2811d0706 0xf2c568858d00e6) (w 0x107408683c901c6 0x185c3bd82cf00da 0xb3c200896d00da 0xecc1e183c50692)) (q (w 0x166c0d5406d8656 0x7ae06a86fa8357 0x10ac2a7869d0659 0x91c19946178852) (w 0xf0451184e303ce 0xc8c1f583f3157e 0x33406a80990ca2 0x208437441e78766)))))) (q (q (q (q (q (w 0x79c218836106ba 0x2640f586170c7e 0x1b9437983b3019a 0x1b603680d50656) (w 0x34c1e282df0dd1 0x9ca0f3c06d0766 0xac0e481e70586 0x34c03488ef078a)) (q (w 0x1e72036c3b300da 0xecc1e183c50f9a 0x79c0b288ee83cf 0x118c1a1858c83cf) (w 0xbc417b89d30782 0x166c2ed85d51332 0x43c0888ad10b22 0x38c37981e701a6))) (q (q (w 0xf34168879d01ca 0xbac19641e78766 0x3940718ad10b1a 0x15bc40b432b85a2) (w 0xf0c1e284090667 0x39416881e701aa 0xecc3ce83cd01c6 0x118e0b2846883cf)) (q (w 0xcb44e983c10686 0x1dbc06980cd0132 0x108c1d986e50de6 0x26603681e7083e) (w 0x45c07082830f79 0xf0c3b7845b0f0a 0x109404c868d01aa 0x4341d9806d03ce)))) (q (q (q (w 0x15e41f780ae80db 0x9ba04ccaed0aee 0x166c04c40af853a 0x79e15382788133) (w 0x1b6419583ef0aee 0x210a195c0e10692 0xac41e8273057e 0x1b8c2b7811d0656)) (q (w 0xd2436582830f7a 0x1b2406a83c3078a 0x38c07083b3079a 0x1b4086879d01ca) (w 0x1e6c11187128657 0xa742094713910a 0x2b44316802b04e6 0x1b8c215832d0bd2))) (q (q (w 0xa0c3c180e10f7a 0xf141a486d90d96 0xcac4b683b30786 0x43403686c901aa) (w 0x38c07283328657 0xcac3b7879d079a 0x3541e183c50692 0x1b436486cb0db2)) (q (w 0x1614500432b8766 0xbf4247854c8667 0x1dee19383ef0f96 0x26623e6c5d70c3d) (w 0x17a430e85cd0bba 0x26be2848582902f 0x187c2e685e11331 0xfbc40b49ef890e))))) (q (q (q (q (w 0x14d406189ef0a9a 0x28e62ce80e6902f 0x101c2dc82970f0d 0x290e14b89388f0f) (w 0x190e32188810bc5 0x1e1c17b87630bb6 0x71410c823d048e 0xd24012802b0392)) (q (w 0xb7c1758a409103 0x298612388b894b7 0x179a04cc59f0131 0xa242a648cf919e) (w 0x16ec00180e68513 0x205a533c9d30fee 0x1e5416f82eb061e 0x205e02283490766))) (q (q (w 0x100c1a4800914cd 0x7e601281f894cf 0xcac00488170dd1 0x1bcc3ce83b3079a) (w 0x205e1d983c3078a 0x29c64b388a70fad 0x722539c1b70951 0x244a53ac021004e)) (q (w 0x2fc53a8a399472 0x23d447b87c7008a 0x205c05f832b0012 0x1e741d983cd008a) (w 0x135c26a854c94f3 0xf3402287c69507 0x2a26004879d0766 0xf041e6802903e5)))) (q (q (q (w 0xcac00483b30f3a 0xa6c13941f3902e 0xaf44214a8d831a 0xac13882730392) (w 0x35c0ec4a8f804a 0x262548c00903b3 0xf145468349151e 0xd8c2aa832c951f)) (q (w 0x72254ac5790aee 0x243e34a9d8406 0x2a52559c045154b 0x2ade11a82bd06d6) (w 0x15e42aa83630be9 0x6040e34ab98aee 0x1774170830f05e2 0xaac57685e70c12))) (q (q (w 0x177647b8ab71572 0x15e229ac0290a69 0xbc43b14ab789f2 0x35c3e34ad3861e) (w 0x35c5444ad5808a 0x1744fc4add819e 0xf3402285dc93f3 0xf0c1e283490f3a)) (q (w 0x177613788f50766 0x177420382990e25 0x634544826104de 0xd241e68009031e) (w 0x17761d983c3078a 0x1c4e1388261151d 0x11400488f50bba 0xecc1e1879d079a)))))))) (q (q (q (q (q (q (q (w 0xf34022800903b2 0xcac53c879d0766 0x2a3e04d805a8bbb 0x2bae3cb87950fed) (w 0x2bc62ab82850aed 0x71c57682210af1 0x18642dc830f11be 0x102420188f514d6)) (q (w 0xbac26d4af395e2 0x9bc5758af306c6 0x63c0c68a8904c2 0x1e741e680450012) (w 0xf0c2048403078a 0xf0c38988f50766 0xf3402288f50012 0x240ec879d0766))) (q (q (w 0x1e741d983cd008a 0x7662ee832b14f2 0x129226dc35b08cd 0x1f1a2eec4c50a12) (w 0x1c4e0228009031e 0x2acc0128a390391 0x114389827104be 0xecc1e683c50e27)) (q (w 0x1c8c3c54a398f3a 0xc2c3ba81c7143e 0x1da439c82f1061e 0xb82391c235053a) (w 0x18bc2f4860705d6 0x18be1a484130c5a 0x61430282f105c1 0xfbc391854d0bce)))) (q (q (q (w 0xecc14a829d0c5e 0xfbe0c683490012 0x1c8e17582f114d9 0xbac39186190671) (w 0x9c41f7826e8673 0xf1451c800304c2 0xfbe1d983cd0786 0x28e646a829d0f01)) (q (w 0x764195881707de 0x8fc11b85e687df 0x103c203861c902f 0x2a2614c8ac294f3) (w 0x14d6178830f0a69 0x2b5237ac31f0de9 0xf340048ab3817e 0xfbc1958adc9587))) (q (q (w 0x91c1a2898e95ab 0x29d418e8763048a 0xf040fb8021004e 0xecc17582f10a6a) (w 0x2fc55241f78012 0xcac0fb86e8931f 0xf3402283ef017e 0x7de56a879d0766)) (q (w 0x16320dec1bd0639 0xfbe1e183c50692 0xce2552c34b0ad1 0x164c13282951506) (w 0xb740e484610806 0x114004830f0616 0x274a132c3b3079a 0x2b561e2817f0f02))))) (q (q (q (q (w 0x11400482650782 0xecc1e682eb0f3a 0x119c161859284cb 0x2b5402280090616) (w 0xbac02280090766 0x27c64f883c095ab 0x9ba56ac3b315aa 0x296c13083390512)) (q (w 0xf14144c3b30e46 0x100c20489d302fe 0x992175c2eb0766 0xecc3ce83cd15aa) (w 0x99420589f084cb 0x188a132c3b3079a 0x181c14a82bf090e 0xb8413784670c02))) (q (q (w 0x9843cb835b06c6 0x1143898a670006 0x100c3ce83b3079a 0x9943c083bf0812) (w 0x16342b78aae8673 0xce456e83c48c0f 0xd0c23043398766 0xf0405f80d70b1a)) (q (w 0x11400483390786 0x9943ce83b3079a 0xce619581d903ee 0x5fc1ad83430549) (w 0xf0446b846101ae 0x99419c840b0786 0xecc3ce83cd008a 0x7dc0ec832b0012)))) (q (q (q (w 0x99620586fa83b3 0x7ca0fbc1d903ee 0x27920ecc1f703b2 0x120434187390706) (w 0x1e2c0b9858512f2 0x10741e587690d46 0x97c48941f38802 0xa26179828883ef)) (q (w 0x7cc1e887810e72 0xf0c1a4896d0012 0x1a0a0f9c3b3078a 0xec04d8a6713ca) (w 0x27e418d43398f02 0x194c00f80df05c2 0x5640ae81390672 0x187415c816b0c0a))) (q (q (w 0x3841e587810d46 0xd2420e80090792 0xce622c842308ae 0x63c30381f704e1) (w 0xa243fb80030002 0xce41e887810c32 0x25b400481f30846 0xecc1e283c30692)) (q (w 0x7de18d82e083e7 0x296a0f9c1f30f25 0x160a144c2dd05e6 0x15fa19cc15d06fe) (w 0x188e2c286078572 0x20451a4713883a 0x174024831b0ca6 0xf2414483e30256)))))) (q (q (q (q (q (w 0x194a3cbc7690f02 0x1a0c04f809b0022 0xd041a1846902ce 0x3241df87970fee) (w 0x1e5e01687690f02 0x5fc39c82f31179 0x4e43cb83c113a6 0x5ac0ac815d027a)) (q (w 0x108c20f80f50572 0x1a8c3c587130ed2 0x107400483b30f02 0x7640f980cf01ae) (w 0x1dfa0f9c7930656 0xf40e247138082 0x1c4e38983d10086 0xf141a487810be9))) (q (q (w 0x2bbc1ce477f8786 0x19c389831b04d6 0x1fdc0bf86270512 0xecc19686190be6) (w 0x5a2313c0cf01ae 0x2bb416282c7048a 0x1ce23cbc18d04d6 0x189e3c0862705ba)) (q (w 0x70c11a823d0e89 0x13142548797033a 0x166c3ba85c50cba 0xbc42c7859f0b2a) (w 0xc7418b806705d2 0x1e2c3c084250012 0xf042fa83450e72 0x35c06787810c4e)))) (q (q (q (w 0xcac00483b30efe 0x7642158429084a 0x11642fa41f383e6 0x2a341a488c10a62) (w 0x29841e183c512da 0x14c22e2c24703aa 0xd3457246278696 0x10c3e347458bea)) (q (w 0xc4c18581c707a2 0x7541f587448eff 0x26b43bf87388e8b 0x91c004858309de) (w 0x1d141e087930572 0x91c20e80090766 0xcb23bfc0cf01ae 0x2302313c8b70c4e))) (q (q (w 0xb2c22e85310696 0x5fc389818d04d6 0x91c0ea8a610c4e 0x189e20f83b30b8a) (w 0x5fc165826b0e25 0x189c1e089d308b6 0x171412381d514c2 0xa6c16246278766)) (q (w 0x14c42b8834b1182 0x22f612381d5135a 0x172c0bf87970e25 0x22f41a1832d0c32) (w 0x1d143bf83c10852 0x29840ea85c50c4e 0xcac00483b3048e 0x138a0f9c1f303b2))))) (q (q (q (q (w 0x19242e2c32d03aa 0x1af42c7859f046a 0x984139818f151a 0x244c491462784de) (w 0x1fdc30c85b900ce 0x192411a85988eff 0xf402184e3038e 0xd741b383d1135a)) (q (w 0x158c313877f06c2 0x23540c7854504be 0xa74546827304de 0x10c443e849a8c4f) (w 0x16e40c286350342 0x189a3bfc61d0be6 0xf0c1e2896d081e 0xf42313c3b30012))) (q (q (w 0xd2c2c687c715a6 0x99c2a283bf0ace 0x9a438985910bb6 0x2406780d70766) (w 0x29e43e3822c8acf 0x35c1d987130b2a 0x23543cbc009019e 0x9a413385670782)) (q (w 0x1712134c6270766 0x1d544f185690696 0x2a0c14e88eb1226 0x29922b3c6510766) (w 0x166c2b345c58a12 0x33c06b800902fe 0x159e31383bf04d2 0x154c40b84e30ad1)))) (q (q (q (w 0x1814243864f0a9a 0x126c17086010c12 0xf4021831b038e 0xd841ae836707a2) (w 0x2a0c06b8009141a 0x1c4c135818d077e 0x1f743aa8aa50766 0xefc2b3871304d6)) (q (w 0x7cc31383b304d2 0x138a40bc32b03b2 0xbcc033864f1016 0x15a41a587f70c32) (w 0x9ac40b8423083e 0xefc2b38713031a 0x2a0c31380d70012 0xcac0ec81f304d2))) (q (q (w 0x39c1e845678766 0xcb42db880b86c2 0x241d9817f0016 0xc62005c0cf01ae) (w 0x241a2dbc2f300ce 0x205e2078235048e 0x205c1628aed0861 0x102c30c85f30c6a)) (q (w 0xb1a40bc40f07d6 0x17242fd8169055a 0x193245ec5eb03da 0x1534483c4e3030a) (w 0x8d445e85531272 0x10c0e3849b048a 0x10ac1e889ad007a 0x205c1b0835d06ce))))))) (q (q (q (q (q (q (w 0x102c1d98a830012 0x241c2b14923881e 0x248c00549078a9a 0x103c3cb818d04d6) (w 0x2a0c2b383c107d6 0x764195862704d2 0x26620f9c3b303e6 0x9a61e8889f061e)) (q (w 0x159e170859f0186 0xb1a313ca010d2d 0x7cc37d479788b6 0xb8430485d49247) (w 0x10c18d855b1273 0xd841ae83d1007a 0x10c1e849998002 0x175417980670ab6))) (q (q (w 0x44cc86190fee 0x27e615c88aa93e3 0x2fc2ea85df04d1 0x1f1c29a83d084d3) (w 0x14d601480090766 0xb744f8861904d2 0x9a600483b30052 0x28d601480090fee)) (q (w 0x1bda530c9ad0f15 0x299637e86f10b8a 0x7ea533c2470a61 0xb43d641fb805a) (w 0xac601682b08f5b 0x42384c02d0e11 0xb400b4011805a 0x6e016801a802f)))) (q (q (q (w 0x842513c02d144d 0x2450a402d805a 0x2a9646b87808423 0x1792557c2070325) (w 0x174c243854d050e 0x2afc3aa8aaf0b9a 0x1b446b8a3507e6 0x1401483bf1246)) (q (w 0x7640f989990e26 0x27ba143c3b30376 0x3041e8854d061e 0x1b41d98535017e) (w 0x14d601481bb03e6 0x30430084870a99 0xfcc29a8a1105c2 0x7cc0ec83b3146a))) (q (q (w 0x6ec491806d0012 0x8b229ac2870052 0x7641438535131e 0x1b40f980290de6) (w 0x156a143c3b30376 0x14d61e88043007a 0x17963898a17027e 0x17944c782fd07a1)) (q (w 0x18d431c85cf0c26 0xb741a587f90862 0xecc143831f0646 0x248c0f981d900da) (w 0xa1e01483bf0376 0x1b1c35f85c50d71 0xd8429a42fd8312 0x16ac2d685e90ba6))))) (q (q (q (q (w 0x1400080d90de6 0x25c450645358012 0x3041b08a6b0e46 0x244c78a1507a2) (w 0x17cc2ce880a8bcb 0x9c3b185db0bbe 0x242f280030042 0x174c50b45e58a6a)) (q (w 0x28542d68713099e 0x240f983b301b2 0xf42267c1bb00da 0xc7c1b08999131e) (w 0x174e00886708b5b 0x183409fc1a1027d 0xf442d285a30bc6 0x70c0e4898f00ee))) (q (q (w 0x4fc0e345a38e26 0x1405f807707a2 0x16642d385af01b2 0x64c2e685d50c1a) (w 0x59c14f82c30b46 0xd0c1a584690ad2 0x7cc0368a3504d2 0x2a940ec841f0846)) (q (w 0xa40dd840b11d6 0x16e209fc3b31366 0x9a64758a230d3a 0x178c0c981a10385) (w 0x173c4898569053e 0x283431a863b0696 0x7cc0ec82870862 0x23ac09f806d0012)))) (q (q (q (w 0xecc0dd83c10052 0x2abc11a81c28b47 0x11bc24885d706d6 0x288c1e8889f0a9a) (w 0xfcc55f80bf0182 0xa1c2d184cf0646 0x1b400481f303b2 0xf0401488eb027e)) (q (w 0xa42d683b30376 0x76403683b30782 0x2832143c1bb03e6 0x294c1e8846f86c2) (w 0x1b400481f30766 0x6ec0ec83eb027e 0x190c2d945a3881e 0xd841e885a781ce))) (q (q (w 0x8d411e82470f0e 0x14d42d1800314ea 0xecc14383eb081e 0x1b400481f303b2) (w 0x7cc379813f0376 0x2a1c2f342878376 0x16b614b855d0b47 0xa7c40789490385)) (q (w 0xaac1548aed048a 0x123c2ad88b100ee 0xf4444f854d0922 0x14d42678a530182) (w 0x1a742f2842b0c32 0x7cc214813f0a9e 0x185c2d485d70766 0x7640368009050e)))))) (q (w 0x91c3c340778376 0x1dc53a8235047a 0x7cc1d98a350782 0x10a409f806d0012) (w 0x153c34e81d90856 0x7cc37981bb050e 0x778376 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,548888),(5,17614197995917986568899581444951810054),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,549711874340253387154758221972),(27,8892402629995650220201),(40,1148544363917541526),(42,119989023840511190087385094),(54,6198574430962116272153),(59,4612154440623094833173),(76,172881056573557672137484684199246769995780),(87,68723033915412),(89,18777597050402363529304283675741339692),(121,84122774044758),(137,34155954870293305093595161),(160,90713736257586),(163,57430765509114435138805830),(170,628941247698974383220416757902),(191,15089819494550180372486),(192,1324114368627269638),(193,129757942677573),(194,26643054691),(200,1315075283132653572),(201,1315079681447600132),(202,8560068465856640852101),(211,32038674249289998237229062),(212,1324114368224616454),(213,19949416080169151068422148),(214,855785096015585430),(220,1035923583082487942),(222,31435023117832311015792677),(229,17114734817),(232,238717171012993045),(233,69827377856572),(234,508963938873499696),(236,6198574434810541547561),(243,12349259839),(245,68175425380373),(246,1806001728584532012),(249,6198574430962116370473),(251,802216580480057762345920823300),(252,468412297619251205),(253,102266259734690),(263,9445818464106941382829),(264,1918569481602930360324),(266,1067474069577007252),(275,1035925232349929606),(278,427889798859579414),(288,32988368936977),(301,2109625644049131934415444317880324),(302,4058752127208505663561),(305,1459212463857246212),(306,53332555767860),(308,20771662150582052961071254800949592110),(324,2150158273491421285300415744196626),(325,1393940870916546152728006705537325753765634054),(328,12684984475),(338,67793163348700147004681933274860765188),(344,140200551743650),(347,4685981958109867147281),(358,80273342496835),(363,13691822212),(364,896305396087570564),(368,1459208065542299652),(369,12027736550504854511622),(371,1144046262788145326),(373,1405115745175660611559462192921343020300148742),(382,89618654298214),(383,13503584177088541343790),(387,117661570228358),(388,126457663250566),(400,572019282063188035),(405,756661917842055193),(406,15053020595190753755202),(408,923326993851793540),(409,631422266118210474853545541784),(410,932334193106534532),(412,9408839390521353044118),(413,986377388634980484),(414,1012666085185398941849200246788),(415,119860593524899),(434,38387453479846891496267846),(437,1842030525603495980),(438,572019280922140745),(441,1144046262788169902),(442,8191295734861366821014),(443,1035946675980648582),(455,508960089911697440),(456,563003284902903825),(490,572010485164728400),(503,210474592314445141816838766596),(504,4612194982365590298672),(510,45633759518740),(511,123709958086810),(522,168797668150216573936684183442075429158916),(537,311992929939422362203222278210),(550,1148536666665377990),(554,68727664771125),(561,53332488618009),(567,311992929976338370547667230786),(572,152458630924802334858062705820768063848457),(573,382843355748802585),(579,26106183779),(590,131407277514886),(598,8781690628261239111814),(602,67102983902946036691419280),(620,563017030140862524),(621,436900846203625504),(625,1639371844329504812),(626,1639378441399271468),(630,131957301805228),(641,13503521126143398363182),(642,13503584176538181550126),(643,936832844864536709),(646,132506722295983),(649,1148544913472209071),(650,1144046262788341934),(651,131957436235919),(652,1144045712428294318),(653,5152328797761643523430703074508974),(665,4685981958661636407358),(667,4169432579004164341805),(669,8523726907),(670,53330475188249),(691,2507405177298556357423798959169145481882939978346938810372),(694,441403896880578610),(695,22972210321121080456060934),(704,140203907670241),(708,3837386691974174941191),(710,22972247214609227875139588),(711,1751936540138848260),(712,1769950938648330244),(713,1886474563802689492889026456379398),(714,1787965337157812228),(715,53330340872217),(716,1751958533056086060),(717,1823994134176776196),(718,3318039),(719,1842008532686258180),(720,896320790592208983),(721,302089409883357692843901960236),(723,20771459326481179117581390002524405766),(726,2535563674575827167511146861543468),(728,3350805),(730,11140587543),(731,3837314620635906121735),(732,262470492037476332793191841836),(733,3350807),(734,3219739),(736,3318043),(737,3350811),(738,140203907670182),(740,3318049),(741,3350817),(743,3219749),(744,3252517),(745,8043708269820587851828),(747,3350821),(748,3186983),(750,140203907670214),(752,3350823),(753,1769972931565568044),(755,1783483730447679532),(756,14352044320389790793794),(757,1819512527466643500),(758,855785095612776583),(761,14499618272979467206722),(762,307041169819187842248950251586),(767,572025878461669447),(769,3219781),(770,3252549),(771,17181958366),(772,3318085),(776,3252551),(778,3318087),(779,1010197460063806521014512951362),(780,14942340130748496445506),(781,756685010740740136),(782,14610298737421724516418),(783,27381252195),(784,27112816739),(785,140203907621086),(786,2271892347914856037619194541916176),(787,633892403614634563391139348504),(788,1148541614467260566),(789,3318097),(791,20605184107796781495978786224519790596),(792,3318109),(793,8389484597),(795,1841985443277717510),(797,3318111),(798,80273342496875),(800,3187055),(802,80273342496840),(803,729663412976517192),(805,80273342496852),(809,80273342496892),(812,1143994578694602878),(815,1080944183911415920),(816,963850593599782998),(817,1035908187637710950),(818,684627416702812184),(819,1008886589873487968),(821,309519165997544756919897989124),(824,80273342496820),(830,572025877991931983),(838,5704802357),(839,54429382639636),(846,563017029469773901),(852,121504558719036),(855,2150098844208105591415719610859524),(862,2150098844208105591415721020260358),(865,1013422626436186257),(870,119860593524856),(877,20605184107797385848199119145862856708),(883,84122774044792),(890,1567320846489067599),(896,127558852591785),(898,9445818464106941522125),(900,1148519071593283734),(902,126449676247092),(904,17614177713508382658974751463701684228),(906,1080990362929848372),(907,84122774044724),(909,4464621031974131597329),(911,80273342496888),(913,262473212563341868572330221634),(915,140203907670185),(921,310765968152494085),(930,2515298597342057203464388349542448),(938,68725584339004),(951,262472608284899506942170570772),(957,54168616924539339162553746534389137414),(959,9683608120835325389195587526904504544927605424169),(961,32039744336098752479805460),(963,170159794802583351139189418821133040730156),(970,463922444504809545),(971,436901396898889788),(972,382835107532316694),(973,69827377741886),(974,51682885672982),(975,563009333223923780),(976,69825297276990),(977,126457663250575),(978,382838957635182617),(979,463922444504735766),(980,572024230469492798),(981,328780366661992465),(982,1013422079700615318),(983,51682885394454),(984,50583374045204),(985,122060287959193),(986,12950091770787864870978),(987,51682885673030),(988,977365238222078024),(989,140200081932438),(990,17114267798),(991,15101255833),(992,6789163015433339715717),(993,101715093651496),(994,2875675),(995,2435078316766309433348),(996,855768601864618126),(997,69826371084375),(998,19663732835),(999,47834460618772),(1000,32038674249289998237212676),(1001,69825498669118),(1002,382843355748802580),(1003,572019281996005438),(1004,1144046262788087982),(1005,12349366422),(1006,69827377725500),(1007,69827377725493),(1008,7969822190145161461893),(1009,13540387581146570522690),(1010,2271904730338006202848682145497134),(1011,572010484829143110),(1012,1182079707477549035912689670677829907248103428),(1013,170161456337568176345753891790966115942406),(1014,130300517498933),(1015,563003286044147789),(1016,68727664902197),(1017,572010484829167686),(1018,17114562779),(1019,262470492037476336092465086468),(1020,69827377856604),(1021,508960090515800137),(1022,90719708946482),(1023,508960090515644448),(1024,62126433837088),(1025,572010485164728345),(1026,508960090381426720),(1027,563003283896442905),(1028,68723033899040),(1030,4169401049959085973529),(1031,68727664943149),(1032,20771479616327491572077834781940203566),(1033,508960090515308561),(1034,414377898519330836),(1035,20771337604794015717013025674131505193),(1036,999903583431557270),(1037,314473646348532946167048814636),(1038,563017029805252677),(1039,277331515939624790701357154348),(1040,3837283095438648746009),(1041,436899746289025041),(1042,67623992074260),(1043,563000536660877337),(1044,6198669009303070113817),(1045,563003285439946777),(1046,544997683828957251),(1047,127004800778280),(1048,3837251568591855493145),(1049,88512363921416),(1050,68725651431484),(1051,563000536661000252),(1052,382835107532316680),(1053,62126567981073),(1054,382835108740366361),(1055,79172421296209),(1056,8117414157133011886213),(1057,69825297104947),(1058,436895898602676292),(1059,4612122915425703338009),(1060,563003286044188704),(1061,3837251556495415623705),(1062,238708374114467845),(1063,508960090515644441),(1064,17114710238),(1065,468430992672546863),(1066,62126433763345),(1067,7674638263316085088398),(1068,563000534983155732),(1069,72845455256526777146785932),(1070,436900845800595473),(1071,10067542163),(1072,828750302635262088),(1073,508960090381426713),(1074,999903581149773966),(1075,563017031214342189),(1076,963832449174519889),(1077,113260906021007),(1078,32988100558865),(1079,563003285440167968),(1080,262468981064678267941168398340),(1081,4058752127208035762198),(1082,572024230469492830),(1083,1013428677844263110),(1084,1013430327178879174),(1085,140754602959038),(1086,314470321470415540720478142508),(1087,4169432588350818648072),(1088,11419163622716618433032129338637514679485189898245),(1089,117270416693082401068769324),(1090,69827377872990),(1091,77380144799408473029337248),(1092,130857386434599),(1093,105011884302430),(1094,572019281995743291),(1095,4169432575156343152648),(1096,126451958226985),(1097,1080990362929848404),(1098,8191210148874247389319),(1099,572025879736934494),(1100,8855509140198292521126),(1101,9408852906269715513494),(1102,127005942268039),(1103,463918595878494230),(1104,122106119944511073196294188),(1105,8191210148874247389329),(1106,1148541614534877334),(1107,101165136601127),(1108,4685981960860727042096),(1109,140202632265839),(1110,999900284091367574),(1111,72846082459336082153635976),(1112,69827377872958),(1113,2150190453584585897409895756611588),(1114,131949516365865),(1115,123314603042287727034376258),(1116,62129588469808),(1117,118207835963539),(1118,2555846082364872515309647723429904),(1119,3173137230899041058820),(1120,37480722203628425615786028),(1121,50583642480660),(1122,53332421550148),(1123,572010485097603104),(1124,8191210140627239051399),(1125,7674638256168252801157),(1126,1144034165945630846),(1127,32040297616812779986280454),(1128,6494033124651959435400),(1129,328785314934104086),(1130,876604),(1131,8389484636),(1132,68725651243067),(1133,69827176046639),(1134,6174711875),(1135,69825296998447),(1136,554003234286264358),(1137,2271892346101135253292025345753104),(1138,118207634505852),(1139,549493036112388155),(1140,68725651152941),(1141,8389361723),(1142,468430992672219143),(1143,382828510462550021),(1144,3837386691975651647561),(1145,122609975935100),(1146,8523702366),(1147,8523595835),(1148,572024229395554336),(1149,69827377455136),(1150,328785314934104084),(1151,1148544913606688958),(1152,14429962406),(1153,69826370846779),(1154,8892262985418631422092),(1155,2535603291679730890118090350542892),(1156,68725181653069),(1157,277331515939624790701357154365),(1158,15053047628335000698926),(1159,68725651497020),(1160,1148550411701772454),(1161,1819512527466668073),(1162,69822209974304),(1163,981902380337037398),(1164,4649056922773817245740),(1165,2576128491365168170659189658861612),(1166,50583642480708),(1167,999917878961684551),(1168,887266306096152584),(1169,6198664512300647096361),(1170,122408425186410819356295234),(1171,119688342092277903713206338),(1172,122609975935060),(1173,17114521784),(1174,122060220317767),(1175,122060219670551),(1176,68722698330144),(1177,8117490733720645304465),(1178,8892267488468502978700),(1179,6493974569610130817159),(1180,1319596477093814276),(1181,6612323053149397517788560977592345),(1182,33853944681730844303654916),(1183,2271899774345981467347977513771069),(1184,468430992672694351),(1185,4464607518428148342854),(1186,1148538315999994054),(1187,5172564151737207253092909745405990),(1189,127556503502957),(1190,50780529785106249844572200),(1191,508963389319012425),(1192,126455112474729),(1193,7969822190145161560199),(1194,455600322464023716252833472585),(1195,8855193826645483528232),(1196,756688860038086696),(1197,463922444504834121),(1198,6789122479188201316485),(1199,104465953898535),(1200,414377900465627161),(1201,572019281391935567),(1202,9408920472359358152894),(1203,4685981958661636603942),(1204,563003285842878496),(1205,68725651120160),(1206,52232909922324),(1207,15053034108739421585474),(1209,68725986992195),(1210,9445746397716005191833),(1211,8302034753247350751377),(1212,77077913344508114605703313),(1213,8301967182757513920662),(1214,1153061708514517214),(1215,123153825849411),(1216,5839020054),(1217,9445881514501254799550),(1218,9445881516150522241214),(1219,1013431974700957838),(1220,4464440867097980248072),(1221,66525352976425),(1222,8302034741700733354119),(1224,3837283095438514528281),(1225,1787953244006555652),(1226,6789163011584847675537),(1227,67),(1229,1076417492459208774),(1230,122060287959175),(1231,1153045214564942040),(1232,572025879736934462),(1233,57179504140296),(1234,1148541614803345562),(1235,69827377520690),(1236,1013431976446263501),(1237,508967238012313617),(1238,508967238012370985),(1239,1148550411634589886),(1240,8892253978219376681096),(1242,120411020517526),(1243,752158315597078536),(1244,127004935659670),(1245,119860593524820),(1246,127005942423702),(1247,8302007711854148894868),(1248,84122639843412),(1249,17114120342),(1250,761196308224704647),(1251,47834460635158),(1252,13429720619805472890917),(1253,88859885128367218314510342),(1254,8486263457566811160592),(1255,563003285440069692),(1256,981897982155882520),(1257,123314344747336099095494722),(1258,1080990362527146057),(1259,252563344724350999821138575364),(1260,104464947396761),(1261,563017029805056045),(1262,67707741933633084106915988),(1263,1013431976379072665),(1264,15503769769),(1265,563000534513369133),(1266,3837283095438648746001),(1267,4021858626415561875526),(1268,572025879535558743),(1269,828746454143238280),(1270,563003285574426644),(1271,257522359432448806538612621316),(1272,1182081068773170219138751092532070464880975879),(1273,8560329699376254730374),(1274,3837386660635610390535),(1275,8560329699374241464454),(1276,17114579055),(1277,1260136399559269751729759626670037723579990020),(1278,4685909891720273322016),(1279,463918595274121235),(1280,77379554490089514397335704),(1281,4058752127208774099017),(1282,1416251145350923393561250464857670297913016324),(1283,54432000286740),(1284,1324083581899038729),(1285,8560118005452407775367),(1286,311992929976338370547801489474),(1287,8854932610720404930640),(1289,563017029335531597),(1292,131947905556497),(1293,8275485590897981956027835883208736),(1294,9445818456959444689056),(1295,508963937866604583),(1296,2515298598550982996049172416266306),(1297,68727664771117),(1298,2576128491667288936085707345477676),(1299,1013429776952729733),(1300,53332622811168),(1301,84122639843448),(1302,101716167983128),(1303,262463237744553761983627837444),(1304,3837386691974174916615),(1305,15973802153),(1307,163426221028544491710826299398),(1308,876597),(1309,4169459613798484222000),(1310,572017632325853246),(1311,1008926177124515936),(1312,262470492037476332790507159556),(1313,8389492795),(1314,122060287959187),(1315,262472305979671137239970709570),(1316,1062977068563013765),(1317,4686022496006420889679),(1318,778587062877597414863522444535021409837985480296792162325),(1319,423386199232208969),(1320,572004986935435337),(1322,119687567288493311217205314),(1323,13503521126143398363185),(1324,17614096571487847391846150224063021060),(1325,144294679154210597108698960016868626284550),(1326,130857387474983),(1327,3837206520499544596488),(1328,8854995662214498222121),(1329,572025878663061566),(1330,747666814893080628),(1331,508966138500743209),(1332,1643872141999194156),(1333,2150187984958800258232302042628102),(1334,32040297801484556246286402),(1335,118209849376921),(1336,55616122297514336965156958),(1337,127558852591751),(1338,468400752277233669),(1339,382835107062530056),(1340,119688268305299409180672066),(1341,1472713363241877508),(1342,2535563670948496279326199804018734),(1343,68726724976693),(1344,13691822229),(1345,7181320242),(1346,549493036447842323),(1348,68723436593188),(1349,963883583310864535),(1350,29140078370836),(1351,7305658333200229924999),(1352,3136185196506557620230),(1353,563003286044237904),(1354,1010197459362776192571587182654),(1355,7969961814928219381896),(1356,1157557060730872023),(1357,7932928701997742456968),(1358,4021858607171692167176),(1359,68723637919792),(1360,105011749494832),(1361,14647012043646870560774),(1362,876636),(1363,1842030525804879918),(1364,12349391001),(1365,17614096554156082120614521895129235460),(1366,53330475089945),(1367,1315111018065862660),(1368,20771378196846996932004104412875571244),(1369,25692293401736050794225685),(1370,307041169819187842248950194242),(1371,572019281391763503),(1372,21104009714348698306058638328865505342),(1373,1319612968828518444),(1374,68726725238869),(1375,68726725271643),(1376,3468402264857574121497),(1377,232759024658543926704322306069),(1378,14899929286),(1379,1010196855158174857030877593632),(1380,3837251556495415607321),(1381,14429765695),(1382,126457663250599),(1383,572024229798355023),(1384,15089828501747556081668),(1387,25994340330651076257693700),(1388,62126568210477),(1389,262463237744567271133242507268),(1391,2150158270771006118243477641109550),(1392,436895898468458528),(1393,117661570228375),(1395,4612235519711716900941),(1396,468426593351049284),(1398,1819524075560099884),(1400,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c060c1690591 0x64c17081c300e2 0x8d42eb85cb0c12 0x27bc2d6861f0c42) (w 0x4fe2ae854d053e 0xc6c03881bf0181 0x17242fd82e1055a 0xdac2f581ed0c16)) (q (w 0x30c09f849b0342 0xd741b383d10f8e 0x244f88a0d06c2 0x22f2060c29f052e) (w 0xb8209fc235048a 0x1724304816900e2 0x70c0e381930baa 0x7b410f88ce83db))) (q (q (w 0x154c09f82c50596 0x5a4165413f920e 0xb8418d8071037e 0x194432785cb0c12) (w 0x126c2a0856309c6 0x5a209fc13f092a 0x180c2e482e113ca 0xb2c15685f90bfa)) (q (w 0x7940f1823d058a 0x26b43e380c3027e 0xd841ae836707a2 0x30400489f1141a) (w 0x25b41e2806d03e6 0xf0c20789ed03b2 0x3060dd83b300ee 0x8d411e82470b4d)))) (q (q (q (w 0x9444081c907a2 0x27c44f680030056 0x25b41e1840f078a 0x240ec81f300ee) (w 0x4fe1d981bb00da 0x6fe14b829f0efd 0xb2c0e4807102d1 0x205c2b1823d040e)) (q (w 0x159c2a68723037e 0x175c2f085cb0c0a 0x153c30b861d0fee 0x27c409f80c10856) (w 0xf14036800903e6 0x103c4f681d912da 0x6ec1d980770786 0x248c0dd81f30de6))) (q (q (w 0x87c458406d8376 0x161431340778442 0x1a22060c6a50d3e 0x174a09fc06d0656) (w 0x76600d81bf802e 0x1222030c0610635 0x132c0cb81ed89d2 0xa1e07a87bc83e7)) (q (w 0xb8616b808503c1 0x10c618f83230861 0x123e008801b0c35 0x1a2c37880cd0679) (w 0x25ac2f544918766 0xa744a344cf91d6 0xf4435186990086 0x124418580d50016))))) (q (q (q (q (w 0xd0c19687270fee 0x237420f8423083a 0x4fc1d983c10052 0x115c2c587b10572) (w 0x15140a084888a6b 0x5062b4856509ba 0x1a8c34584cb053a 0xb6c09f853508c6)) (q (w 0x115c2c583b30782 0x156e47689ca8a6b 0x295413689e31325 0x15a42b2834b0a8a) (w 0x159e37086c9053a 0x133c165821b058d 0xa742b444cf853a 0x16a614385348b4f))) (q (q (w 0x14d42d482810acd 0xf0401488dd00da 0xf4229ac7b10766 0x2b4408d859f0082) (w 0x16a61d98165019a 0x181a2d6c54504d9 0x1a2a2d7c535083a 0xcb222ac6a308aa)) (q (w 0x237423185a90686 0x1ec41d983c10052 0x26540b386848ba7 0x1e4c37e80f5099e) (w 0x174c06485af0d4a 0xa42b38423083e 0xecc1e088dd0f62 0x14d42bf44cf80da)))) (q (q (q (w 0x174c20e86a50572 0x169a29ac423083e 0x1e4c37e86190696 0x14d414085af099e) (w 0xf0446e80290ace 0xecc211841f0f62 0xa6c2f544cf80da 0x3543774535852a)) (q (w 0x131c34c45678d2e 0xd9c0c584950912 0x283426e826d06c2 0x15142a085a7053a) (w 0x237426784550d16 0x4fc1d983c105b6 0x39418d858c8b5f 0xd841ae83d10222))) (q (q (w 0x133c2d780cd141a 0xecc1e0802911ba 0x18fc21845af8f62 0xba44f084910863) (w 0xf4456884308ba7 0xd2c2d3868b0ba6 0xa446e84cf0b5e 0x4fc3d883b30782)) (q (w 0x1bc444f82a48863 0xba41e589e10922 0x87c24d43cb8766 0x8ec29086210592) (w 0x1fac271831b0a9a 0x1944152859b0356 0x2b44087811101ca 0x33406a83cb07a2)))))) (q (q (q (q (q (w 0xfcc55f84551446 0x4fc21883270646 0xf0401488eb11ba 0x15920d5c7b10766) (w 0xc6c36742a58b5a 0xd841ae83d1007a 0xd2c3aa800b141a 0x237436485a7053a)) (q (w 0xecc1e081ab021a 0xc9e03684cf0f62 0xc9c14082870df9 0x18240fb43278356) (w 0x6441e885d5007a 0x278c136836106ba 0x1d540058545141a 0x169c14e834b0aca))) (q (q (w 0xa40d5810d064e 0xecc3d883c111ba 0xa1a0d5c4cf00da 0x35435181f7945a) (w 0x1b843c986fb0786 0x6ae03683b30356 0xc9e34f80d50ded 0xa1a1e5c2bb0a25)) (q (w 0x34c2d444318502 0x7ec15d88948923 0x102c2078a0c8577 0xfac50644cf87d6) (w 0x16a613281aa8a27 0x232a289c5130355 0x26c3388083144e 0x5640ae8139027a)))) (q (q (q (w 0x92c07082b90cde 0xd840ea83d10466 0x5bc19986f70a26 0x100420e83b30792) (w 0x1bbc03686c90dca 0x16a60d5840f0b52 0x16be17489e10e19 0x1b436484310b51)) (q (w 0x6c43af45a98df6 0x9bc2a489c3092a 0xd9c1e880e1053a 0xecc2b384cf06c2) (w 0x1b436a870b0b52 0x17b2267c1ab0816 0x37c33345d381f2 0x27843af45e581ba))) (q (q (w 0x93c12a81fa8bdb 0x1b5421884ce8bf7 0x10c60d5806d0816 0x133e2d480d50d45) (w 0x133c346876f0d45 0x133e21887690b52 0x7de08681f70dc1 0x10c426785fd80da)) (q (w 0x20c51380bc8863 0x7ec33289d1012e 0x4e409e809b013a 0x56411986690276) (w 0xae40ea824b02ba 0x115c20e86870182 0x17340c8409d86b2 0xac2b1858f040e))))) (q (q (q (q (w 0x11ec13782730a8a 0x1b406a80e501c6 0x3040b7809c8183 0xd8414e89c701c2) (w 0xfac20083c9141a 0x4fc21884570b52 0x16a434681ab081e 0x16640d48224813b)) (q (w 0xb0c15f829b0bb2 0xd9c316825f092a 0x1a3c139836106d2 0x17d4209811d04e2) (w 0xd24012802b0002 0x35434683c50db6 0x1b41d9809d0d46 0x115c2d481ab07d6))) (q (q (w 0x278434c409d8862 0xefc57486ce8353 0x270c18d882e844b 0xf142c9803d00a2) (w 0xd840868009044a 0x1ef2028c0e106ba 0xf4407080510502 0x1b41d98a0d06c2)) (q (w 0x434004845707d6 0x6ac2078431013a 0x1b40fb85a9053a 0xabc0fd4051813a) (w 0x14437e409d856a 0xda64f08776844b 0xecc28980c10459 0x6ac207840b0e4a)))) (q (q (q (w 0x8b61128051053a 0xf4418d803d0b25 0x28341b0835d15d2 0x89414e822d0e76) (w 0x103c39283eb0766 0x1e4c02881ab0816 0x2b043e3405180a2 0xf342328029008a)) (q (w 0x1ec405f83c111ba 0xf120d5c3b30f3a 0xecc2488ad10e66 0x119c1ad89d2844b) (w 0x1a2c0b2822d844a 0x6ac3ce83cd05a2 0x2a420d5c0510766 0xf3402289ed1056))) (q (q (w 0x1ec2218c79d0766 0xecc1e680451522 0xbac34844918f3a 0xf34022868d0922) (w 0x6ac218879d0766 0x8b44b0443180a2 0x1a341e6843102ca 0x1441d981ab0f3a)) (q (w 0x8b61bc857a8357 0xbaa218c02b07dd 0xc2c2c642eb8816 0xf0405f80290686) (w 0x11400487b108c2 0x12463ce83b3079a 0x1242267c09b0cdd 0x6ac028810d04ca))))))) (q (q (q (q (q (q (w 0x163620587388a27 0xf343ce804505d6 0x14424885130766 0x6ae0d5810d0012) (w 0xbae0b580c913b9 0xa2a248c1390059 0x14bc31084e10476 0xcb41ad83630a56)) (q (w 0x34c568859b0fd2 0xecc1e6804505a2 0xfda145c79d01c6 0xfc414545138aa2) (w 0x2b044b585e70476 0x16542df81330a26 0xf34168804501a6 0x1e7407183c311d6))) (q (q (w 0x16142bf43f18766 0xfc622283f10dee 0x4743388161099d 0x296c1f7856f003e) (w 0x4e437b828b078a 0x5bc0ae81590666 0xfc4200840f080e 0x38c37d84450572)) (q (w 0xb44022868b0dde 0xf243ce80e1079a 0x6ae0d580510766 0x1b243e189bd0e19) (w 0x1fc09c86708517 0x1aac094802d010a 0x38414583cc8667 0x6ac03683b30f3a)))) (q (q (q (w 0xa7406041ab80a2 0xa2e2f289dc8183 0xfba1f8c10d1521 0xf14130802b0512) (w 0x1d541d9826f04e6 0xfc614e83f1099f 0x133a289c4ef1355 0x1a3414e80c11522)) (q (w 0x35454840c1808a 0x1dd22d4c045099f 0xba439c82f113c2 0xecc1e680c1027e) (w 0x30602881ab0f3a 0x114086800907e1 0x10c6218827287e3 0x17f2247c017091d))) (q (q (w 0x1443ce83cd07e2 0x3060d583b30182 0x6ae17482f106d1 0x594232822513a5) (w 0x1b8c0d5873a844b 0x3041d983cd00da 0x3b4248405180a2 0x3b616f8a588183)) (q (w 0x167a0d5c2f10d9d 0x1e1a1b4c0cd01a6 0x1fda248c9a109fe 0x13e42ba45d9859e) (w 0x1fe457684e30bfb 0x193c1df8a2304d2 0x9a62a7869d0c32 0x1914060c0190181))))) (q (q (q (q (w 0xc7402e88608c03 0xf4401e83188c07 0xad40d6460d85e6 0x184e04e89d8835b) (w 0x18860d984c703bd 0x1b243e180f50665 0xe0c2d783168c4f 0x5bc31383e508fa)) (q (w 0x107403686c90792 0xf1406484250dde 0xecc02883c10802 0x9a437d46278dd2) (w 0x14421584290dca 0x188438a42698c4e 0x2742ba819703e6 0x19c403f85d3054e))) (q (q (w 0x153c19980df01ba 0xcce20080f50d56 0x18864f087d91465 0x9a43d883330be9) (w 0x1f0c0b986e905ba 0x107403686c90dca 0x1094377842b0852 0x9a631382db00a2)) (q (w 0xcb42d78ad107a1 0x1b941d982df05ba 0x189c134868b0dd2 0x1b436484290856) (w 0x16bc364426980a2 0x1b413483b3079a 0x8940b284da84d3 0x180a112c3b3079a)))) (q (q (q (w 0x324005816b068a 0x9a41d9860d078a 0x43414080510852 0x2c20786a28667) (w 0xecc30683c501aa 0xccc028842904d2 0x1802005c3b30782 0xa0407a8129010a)) (q (w 0x3240b58333938a 0x100420e83b3078a 0x3244f544db8016 0xecc26d83c08b5f) (w 0x1806103826c89b7 0x2bb42ba85230589 0x153c14e856310ce 0x189e57688b08c07))) (q (q (w 0x18b62ba8a570589 0xecc1e280d50d21 0x2e26d800b04d2 0x1b8226dc39f0901) (w 0x1b3c306817f0c2e 0xecc00586cb078a 0x2e028826900da 0x9cc2b182070321)) (q (w 0x20640fd460d853a 0x153c3064639813a 0xefc134805100da 0x175c21285f505be) (w 0x10ac2148349065a 0x183600582cf00a2 0x180c2ba84910c59 0x184c15381fd053a)))))) (q (q (q (q (q (w 0x54248c5d3035e 0xccc06f80dd0c8a 0xd2420082cf0a9e 0x18342fa81730502) (w 0x1864212841d04d2 0x10ac1a485f30caa 0x144214800b059e 0x51e15381468667)) (q (w 0x142306c8db0589 0x562309c2690fbe 0x194c0f98139013a 0x5cc4e280f505b6) (w 0x190e042878b0d8a 0xe5c47686211399 0xc6c321851d140a 0x5fc144805d07a2))) (q (q (w 0x1ec406480cf0b5e 0x9a4028856b0766 0x3d4456810d059e 0xb7416f828102e6) (w 0xb3c20e82dd065a 0x10ac00583330c26 0x184c39c80510852 0x12443d842898666)) (q (w 0x19544ee80c90bca 0x1a742f9861902d6 0x10a413483c90a9e 0xa0400582cf0856) (w 0x109414480f50d6e 0x10a455a433380a2 0x14421282cf0856 0x124417587b08923)))) (q (q (q (w 0xa0414480f50666 0x642144c00b0792 0x158c13982070056 0xcce1df82eb853a) (w 0x153c16786170bae 0x1b402882690016 0x184c4b084548c27 0x9a4028854f0512)) (q (w 0x124400544558766 0x2584351449188aa 0xa241d982690922 0x29343fb428988aa) (w 0x99c14c80d70a9a 0xccc3ee83c313b6 0x153c34e86170bae 0x10ac21482690766))) (q (q (w 0x1b4028800b059e 0x2e03682890dc2 0x33c06b859514f1 0xbaa144c3c50782) (w 0x153c1df8a790ba2 0x11444283630512 0xa261d9868d079a 0x2bc406780d7145d)) (q (w 0xa243ee83c313b6 0xf3444280450446 0x153c3cd868d0f3a 0x9a4028806d0766) (w 0x35455942898016 0x1a343ce83c5079a 0xbae00582690766 0x1f1c14d82610b45))))) (q (q (q (q (w 0x18bc15585550b26 0xd2416783b31572 0xbc416f88f7008a 0x39c130877a8667) (w 0xbdc2ce86150c32 0x6c414d872f15da 0xccc153827d0b26 0x115c1a482cf1572)) (q (w 0x1140708281021a 0x1443ce83b3079a 0xbac144800b04d2 0x2b4448687ca81cf) (w 0x2ae4199862f0556 0xbc416f8349059e 0x9cc103853088ab 0x47404c82bf0582))) (q (q (w 0x2ae4199845501c6 0xb7c1858a51061e 0xd241df82cf00a2 0x1e741d983cd008a) (w 0x9ca04cc2690016 0xfbc08e802b057e 0xb3c1d980e30ade 0x38e0228349077e)) (q (w 0xd241678ab90d46 0x9a4028809908ae 0x1e741d983cd08ae 0x39c17582890016) (w 0x9840c8827081cf 0x164c3e385d70536 0x9a4036809913a6 0x1e7402283bf059e)))) (q (q (q (w 0xf340288a5105be 0x1d7a04cc00b0766 0xa2404c433388ce 0x15e21f7c10d05d6) (w 0x164a22acaed10fa 0xb3c30c84550536 0x174c14544558692 0x100c55c82a702d6)) (q (w 0x1152145c2810792 0xcca22ac04505ee 0x9bc13e82bf0362 0x15cc2bc8545054e) (w 0x1154535835b06c6 0xefc16788f70516 0x384140810d0692 0x374329428b808a))) (q (q (w 0xf341f7828a8667 0x9a402883b30f3a 0x39c17582890016 0x100c38881a88517) (w 0x294417482f10bda 0xb3c16f83b3079a 0x38c55c41a98692 0x38e1a482cf0d2e)) (q (w 0x119c2bc82bf0b25 0x1154535835b06c6 0x23dc0718403044a 0xf340228349059e) (w 0xbac0d4879d0766 0xa24073828b04d2 0x1e72028c0510016 0xf0c4b0800b1586)))))))) (q (q (q (q (q (q (q (w 0x14613480510766 0xfc404c8a910789 0x11409f832b04d2 0x1443ce83b3079a) (w 0x1b402886cf0016 0x1b454883c280db 0xf34022832b04d2 0x2c028879d0766)) (q (w 0x14610281908017 0xc5a036c27104de 0x1bcc0054099868a 0x38c3f8878081c7) (w 0x2e00584d109ae 0x1c7a071c0f5137d 0x12a2073c10501fe 0x1f64253413f93e6))) (q (q (w 0x89620e88aa8353 0x2712134c51702b5 0x105c366428982d6 0xe841d386cc8517) (w 0xcae0b3882285d7 0x12221a2c4430d99 0x1f743c843ef89da 0x115626f881087e3)) (q (w 0x124620b84190035 0x13b603781610235 0x6fa145c4190515 0x18320dfc4170922) (w 0x20943f845938556 0xb6c4a545a3853a 0x183628883068bdb 0x145e0ae85170b05)))) (q (q (q (w 0x1f52309c1390e3d 0x150450146178056 0x190e20587de8c5f 0x1b6e18c803f0931) (w 0x28ca386c16b0f81 0x101c2dc471389de 0x29a42714723881e 0xace15988188e67)) (q (w 0x9fa3b1c16110a9 0x6c4310876f856a 0x1dfe222899e8ef7 0x1e1e17d82f71481) (w 0x20ea1ccc3990a5d 0x2ad41e147b182ce 0x3d42d747c7878a 0x27413f47e98502))) (q (q (w 0x10c621887d48fd7 0xada3fbc3950635 0x59c23242b78496 0x20462a4806c9017) (w 0xc1a40bc2c30a61 0x152424a481980a6 0x20ee20e8794905f 0x29da076c2cf01d9)) (q (w 0x2840fd485580e6 0x220645a86ce90c3 0x257a0d4c1a90951 0x21f244ac1c3013a) (w 0x22ae2bb85730552 0x9e2456c09d02b9 0x3d409748bd813a 0x18e031811a9197))))) (q (q (q (q (w 0x16e2467c16511f9 0x6d43b748dd84be 0x12940db8306836b 0xe0c4d6476f894e) (w 0x130451d49078902 0x248e212884e921b 0x2ca4a3c23b0a69 0x3d428b40b389e6)) (q (w 0x63413649498572 0x210606f88409297 0x71a4afc2bf08c9 0x1ec38f496180ce) (w 0x263e0c685ea92e3 0x29405082310959 0x29614085d28143 0x21c2256c2811415))) (q (q (w 0x12c445442d385a6 0x21c616889d68ba7 0x29aa2b7c2d10add 0x134422a48a985a2) (w 0x1e1e168878688ab 0x282059c4d30165 0x5ac01640a18456 0x8ae1688a94805b)) (q (w 0x1d1240dc8f51035 0x1042b747459172 0x30606e80c08adf 0x472115c8f50455) (w 0xd1245cc16100de 0xde457143458872 0x264e51989e1137a 0x18e24cac2090a59)))) (q (q (q (w 0x562451c09d1146 0x63c1384999827a 0x26ce040812a933f 0x241a4dfc3a10901) (w 0x255c4404907883a 0xafc4124881916a 0x1b8c261873a904b 0x255e1a782d6916b)) (q (w 0x12a24e2c4c30e59 0xf324e6c7e705d2 0x12dc39649d1891a 0x1bc425b86e893af) (w 0x27be25b873a93d7 0x24460c489110d8d 0x1bc2310c22f0c41 0x1cba4f8c6f70962))) (q (q (w 0x12f437449f38962 0xa5451b4a058dee 0x12f43484a0b83ca 0x27544f987349423) (w 0x27ce130827093ab 0x60250ac0e5079d 0xe8423e4181807e 0x27f64fe8466942f)) (q (w 0xb22517c2351229 0x251e57682c7128e 0x2da45ec7db1179 0x53609e814d144e) (w 0x110c51ac09f02b9 0x8a611481fa9483 0x2bb24fbc1b113ed 0x16842554a4d8486)))))) (q (q (q (q (q (w 0x1e842b982a709de 0x12ae21289cd0a86 0x28ca2d0c2d90e01 0x5bc0a646218c42) (w 0x2934165414d8116 0x9840624701858e 0x1c040f18534939b 0x97c13741e3928e)) (q (w 0x251e1d089ba8e03 0xa6c13981ff0595 0x294e25e852a949b 0x260252bc1b10955) (w 0x19408d4a598222 0x21c6020887094b7 0x18a534c3430631 0x39452d406381ca))) (q (q (w 0x7460e881c894b7 0xb2c16382a91225 0xf44211887094d7 0x6342f34871879e) (w 0xe5c0304a7784da 0xee41e7406182d2 0x36a548c429150f 0x36e004858f0b56)) (q (w 0x16ae123824b0cd9 0x26f614080ef1379 0x5a205bc09b016d 0x6e413e45cb8b96) (w 0x2ace07a87ba952b 0x279255ac5470799 0x1bc39b49e5872a 0x10dc4be4ab98d02)))) (q (q (q (w 0x2b0612881fa92fb 0x1e520c0c1810385 0x19fa43ac8750a86 0x88c48c467f9432) (w 0x2b0e0348ad09433 0x1e12034c0691099 0x10944fe484d91ea 0x15cc111850293fb)) (q (w 0x2b4e2a187a10a07 0xf341e780451151 0x2b764fc89ac95ab 0x283e26884d3141d) (w 0xc6c18b802504c5 0x9e013819095c7 0x2b9606880cb0b3d 0x1dda575c4bd0d61))) (q (q (w 0x12dc34849ef93de 0x73413f4aef8d32 0x20c6178883095e7 0x11f257ac1750901) (w 0x15244294af782fa 0x39417d83d295f3 0xbc44ff825a85f7 0xc86190871884b7)) (q (w 0x18be278862f0ae9 0xb12505c25f1415 0x16642f74afb8556 0xaa42dc45ef849a) (w 0x1e043f886f295fb 0x1cc257fc4d709a2 0x2c063bc8a0f0726 0x283e3bc8393141d))))) (q (q (q (q (w 0x21b2314c0fd0c51 0x142c252486d82ce 0x2c1618483de9607 0x2c1e153810904f1) (w 0x135626a84d31285 0x1fea4a1c0d511f9 0xff41e147fb8816 0x165453c80da87fb)) (q (w 0x110c50b40db8012 0x110c1ba847c942f 0x29e607e827e86eb 0x2ad2584c34b09c5) (w 0x29a55ac94106ba 0x5643e4837d0092 0x26741844049823e 0x46c497831a823f))) (q (q (w 0xf40358ad686fb 0x1f2608b811d04de 0x10c62a582610861 0x1f6a497c1751401) (w 0x13bc44c499d8212 0x5c184489985d2 0x138451b4a0186de 0x24c611e893095af)) (q (w 0x2c2e14f82971449 0x2c364b588eb0bcd 0x42413f81cf04f1 0x1642e241cf813a) (w 0xa844a540598bba 0x2c3e202832c9297 0x23e421288031452 0x178c2fc82ad0a9e)))) (q (q (q (w 0xb4a156c16506d6 0xf1c1e1803d004a 0xf5a2fcc117023a 0x1944272480385b2) (w 0x109443a44e586d6 0x154c2a884549623 0xee421487949627 0x15143f68488962b)) (q (w 0xa74139826f0316 0xcbc1a7851a8fdb 0x12b404285a0869f 0x26f414081b103be) (w 0xcfe20b833e895b 0x26a228dc2a714f1 0x62428d49a9874e 0xcfe20c833e962f))) (q (q (w 0x11f41d3895707dd 0x10f41f0817d067e 0x1f64180818703e2 0x26ac00e84a903ea) (w 0x62425384ef0d7e 0x7d600a800f0032 0xe4c29585ed062d 0xba40fa86b7030e)) (q (w 0x22c448886bf0952 0x62425384ef162e 0x22c448886bf097a 0x2c5c0c484a709de) (w 0x6400a800f0c8a 0x4fa0c3c6b90d8a 0x1ae40c38189002a 0x61e005864a827f))))))) (q (q (q (q (q (q (w 0x540078019095e 0x64007864a83eb 0xfac1e643ef802a 0xd2404c45ed8772) (w 0x255e26386a68133 0x4fa58bc52915c5 0x291a0fac6b503ea 0x147417e4b19869a)) (q (w 0x196422b857b0b16 0x2c6e00c8015001e 0x2c6c58ec7bf0d6d 0x3c0fa865908a2) (w 0x10ba58dc019002a 0xa7435547b58f6a 0x1b1458e840b0fba 0x7d60fa83ef1636))) (q (q (w 0xf2400780f31135 0x146c458489b87c2 0x26b44ab451b8312 0x226c35f86b70726) (w 0x6428d86590a12 0x13bc2578015001e 0x226e21f89de8a37 0x3c322851b0d89)) (q (w 0x7d400a849d0032 0x1ad20fac6b9027e 0x4fc25781f5030e 0x4fe00a800f0032) (w 0x6400a84b7030d 0x1b0409f8645001e 0x1a1c00a800f0032 0x2504176831683eb)))) (q (q (q (w 0x101c27e87b4893b 0x22c43cd8643081e 0x1b1c362829d0fba 0x3f435d86ad1386) (w 0x4fc0c48a79054e 0x54007866107de 0x33c02a413f8032 0x7d409f86aa80ab)) (q (w 0xf0a09fc6870d82 0xc220fac0cf076e 0x102c325436f86de 0x3c09f88630d8a) (w 0x24021f7c0150032 0x1e7a28dc2a70312 0x2a343c2dd09be 0x157413746b5897a))) (q (q (w 0xfbc358455d8a8a 0x1ae608489c287df 0x2bac38f479f8312 0x250600a8019001e) (w 0xf441f584df08dd 0x152c3d785650ac6 0x15ac35d86ad0a8a 0xa7415c827f01c2)) (q (w 0xfbc00786710d8a 0xf4600a80190312 0xf4413780d50c95 0x19c4362813f053a) (w 0xf4600a8019001e 0x166c1dc84291429 0x34406a80cb0822 0x147c442446f8c62))))) (q (q (q (q (w 0x1acc497800b083a 0x153c3ee85630802 0x741e886c70b0e 0x4fc14e810d0ec6) (w 0x19c41f786b70a3a 0x6400786c50792 0x1e7c330401d802a 0x5400c800f003a)) (q (w 0x18844d0866287a3 0x1f6c13f851b0506 0x198408681890212 0xf4428e86c7003a) (w 0x5400c800f027e 0xfcc47887c68a3f 0x1ea43eb85410a86 0x1acc31080d50cc6))) (q (q (w 0x146c3ed827f0506 0x1aec35681890212 0x14743638941021a 0x4fc28f867107a2) (w 0x3c00e866107de 0x3c32280150032 0x228a00ec0150032 0x102c32941898212)) (q (w 0x192c322839308c2 0xf7c20e843f147e 0xcd416c833b0212 0xf7a1e8c01d0662) (w 0x101c2b243ef88a2 0x146e2708b130b72 0x166a28fc40f0d0d 0x191a310c0cd01a6)))) (q (q (q (w 0x12f40c34647803a 0xf4448b86470e3e 0x7419d83350662 0xcd62608788830f) (w 0xf460ea84f71109 0x191e5768ab70bd5 0x1a1e040807b0cc1 0x96a356c40b0f25)) (q (w 0x11a212dc06b00ca 0x1aee1c586b3881a 0x20c2363c3011605 0x91c54f479f8976) (w 0x1f6e18088768f8f 0x20c610482030595 0xe6a43bc4c31591 0xe6e234846506ba))) (q (q (w 0x52a060c16b0181 0x98a148c1450522 0x10d41ec49418686 0x255e16d87ec886b) (w 0x277e00587cf095e 0x7fc1394a1581aa 0x24242344a798402 0xd440ec4aeb8816)) (q (w 0x6fa1b8c3f906e2 0x7621fcc3a5073e 0x5a258dc3a70742 0x3f40f34b1d8b8e) (w 0x41c080880283cf 0xe4c4d6410187b2 0x1bc425d86f70e2a 0x42c08186709007)))))) (q (q (q (q (q (w 0x2c7e4d5866e8ce3 0x221c50e81bf08fd 0x2c863548480910f 0x14c21bdc37b0f45) (w 0x221211fc4c1047e 0x47c4a247a389de 0x1ac0328594928b 0x1bb400586ea9647)) (q (w 0x1a2a593c3e1164b 0xe0c2344b2982ca 0x1bbc59486ef0802 0x130c39386c89653) (w 0xd4437483ad13d6 0x1f044de85a08e4f 0x130c0bb86c90f86 0x1ba41d789eb060a))) (q (q (w 0xf5437680fd07be 0xe0c35587270dfa 0x1bbc25783710802 0x106c19b8b2906a2) (w 0x16418343d586a2 0xfe437b40598bba 0xf561ea86e9097a 0xeb42d0c3370835)) (q (w 0x6fa393c351075b 0xd4439384710fb6 0x71a0dfc3d5164a 0xfe40df472794ba) (w 0x3dc231868a87f3 0x37c19d446387b2 0xc14058814301ba 0xa4c07b83df02ae)))) (q (q (q (w 0x5dc1fd86ab0fba 0x1bec377846307ce 0xebc1c1840106e2 0xfe41a8841b066e) (w 0x50e28488508163 0xdc40df80b10dfa 0x160a058c3d5164a 0x26c0ab41bf84d2)) (q (w 0xfec562836f00ae 0xd441b883a303b2 0xe0c058846902be 0x16841d742698802) (w 0x9a61a8845704d2 0x11d42388477110d 0x9a61b882690dde 0x113437e87151355))) (q (q (w 0x76458d8a010cde 0x1bdc1ea8351082e 0xeb405886e904d2 0xeb2058c26906a2) (w 0xd4413480b108e2 0x2c637c83d5164a 0x762134c60515c5 0x176219dc449089e)) (q (w 0x2541ab40298052 0x7ec1578900812b 0x946355825104ae 0x1b1a1a8c2dd1089) (w 0x140c2bb4371898a 0x15cc1b18316875b 0x2da1d7c427070a 0x10417143d580f6))))) (q (q (q (q (w 0x622171c317063a 0xe14230418982da 0x2c423f43f9884e 0x40c13d40b18906) (w 0x2c60b980b087f7 0x22141118af114f9 0x98a20dc54f0aee 0x58c3d5444d8c0a)) (q (w 0xc6c4a0831882c7 0x11c604d80b888c7 0x11d61588af304f1 0xd601a835505ad) (w 0x192a1aac35b1569 0x8a207cc0f901de 0x252a114c28f0416 0x1c9a147c80f0a8a))) (q (q (w 0x264418c852505d2 0x297223bc0730982 0x91c4d681c709de 0x140e0b2884888ff) (w 0x197a292c4c30c89 0x1cc4c445a1830e 0x1b1e1828a728cbf 0x120235fc01d0d7d)) (q (w 0x20841c183131066 0x1b7c19a87368e4f 0x6dc4e143359102 0x20c23d5c5a100ae) (w 0x242dc832d0b96 0xd9c1f587e48b97 0x15dc2ba821d0a46 0x1fc41a688d5058a)))) (q (q (q (w 0x1f0614e87dd0a9e 0x15a410d83470b71 0x25ac47582cb058e 0x18b41a687e28fb7) (w 0xfac2a787dd0ac6 0x1e6c1b3854f0aca 0x12dc17e462d9162 0xeac57a401d803a)) (q (w 0x1f8e0bd897885fb 0xba4249847f0de1 0x212c039831b135a 0x124c378447f848e) (w 0x188223bc4ef08ee 0x23ac1e185e7033e 0x17a437d83b5080e 0x2abc2e685d50ba2))) (q (q (w 0x1f9637286f3040e 0xaa42ac88e70589 0x17a42cc8505076a 0x64c2e68641090e) (w 0x622282c6e50de6 0x88428281fd087e 0x2c9435587e50a5a 0xb741238ac91096)) (q (w 0x1bbc1c3831905be 0xc6c1cb866f101a 0x2142282c073097a 0x14b437e84ef087a) (w 0x133424484dd0ba6 0xb6c37785050916 0x2c9428e8319101a 0x2b240c580730376))))))))) (q (q (q (q (q (q (q (q (w 0x11da282c247097a 0x11de29685310616 0x2b1223fc52108fd 0x11fc51d86ef087e) (w 0x212c28282e908ee 0x1a2c25e8b25048e 0x15044cd858288ef 0x1416180889a88ff)) (q (w 0x158a2acc435144d 0x190614f82c50406 0x2643fc834713cd 0x1f9611188848133) (w 0x244435f480d8f36 0x20ce0bb88408d7f 0x2c0a420c1751481 0x114c19c4845898a))) (q (q (w 0x139626884e48673 0x18ba440c16d1145 0xd4c1a7462f8966 0xd4e06589f2869f) (w 0x2c3212dc07304b5 0x149c58b488791ae 0x106e47a841a8a4f 0x1dd23edc8d70fb5)) (q (w 0x7ca451c739096e 0x271a170c19705c2 0xf0c1a481190ade 0x17aa2b7c7cf0766) (w 0x7ac35148e78bfa 0xb6c1df814083d7 0x16d44e34141853a 0x7cc3f545b59162)))) (q (q (q (w 0x1f3c4e382db01c2 0x1b144f082e90362 0xf0c46b802891eb 0x213456a40298782) (w 0x2af449f891c91af 0xecc19184070eaa 0x4416c85dc9223 0x2336466801b002e)) (q (w 0x1dd248ec58512f9 0x2c2c441493f8972 0x13fc26985e910fa 0x2212313c6190c4e) (w 0xa7c120488393a2 0xe7c1d288cc8483 0x12bc284891d041e 0x7c60f885850ad6))) (q (q (w 0x7740f082750afd 0xb5c0088033086e 0x65c29f839f074a 0x254412a84e903e6) (w 0x7862c284af03e2 0x15ac158801d0d61 0x11142bf800b03c2 0x343d5401d8b0a)) (q (w 0x27844fb81e18026 0x1ce425e878a83e3 0xcd40f889d4841f 0xf2400584af003a) (w 0x7c600885a0803b 0x153213ac13d0272 0x27da16bca8314da 0xcd429fc4af0792))))) (q (q (q (q (w 0x1dea3d5c00b13aa 0xcd44ea87ab020a 0x13bc2da477b8016 0x1eae4f08a3305d2) (w 0x1a92466c1eb11e9 0x1e4c4c98281142a 0x16d446648f58792 0x264c17484ef0502)) (q (w 0x23d41e489e11466 0x16d600e81b30ef6 0x16d437e87ab0df5 0x1b822dac01d0366) (w 0x1b223d5c7390986 0x1eaa466c6e90986 0x23d600588cd13be 0x10a413388d50659))) (q (q (w 0x197430f83ad0a9a 0x233447a868d02fe 0xecc2a7869d0cfa 0x122c00e877b0a3a) (w 0x2c2da87ab0076 0x7400585b5116a 0x165406189c68b6b 0x138a30fc61d1152)) (q (w 0x36c32887f913b6 0x153c06b80cf02fe 0xb5c06180ec9153 0xf0c1868407138e) (w 0x2c34e83b30f9e 0xcb421483ac861b 0x14fc00548b58cba 0x138c3f8453f8b6a)))) (q (q (q (w 0x1434324863903fa 0x1b6446681730bd2 0x1a7429f86890d4e 0x12bc2a7867d0852) (w 0x130c00e877b0a3a 0x10744e380e10016 0x1b8a214c3b3079a 0xbcc214853f93ee)) (q (w 0x2c25783c90986 0x10a600385b5003a 0x143446ac1fd0c71 0x99c0e984e301ea) (w 0x1f3c32480d902d6 0xb5c2f485b1083a 0x1a7445a88d70bb2 0x2444348854f0cfa))) (q (q (w 0x10a439886b10e76 0x147400584af0766 0x1c245801d0ef6 0x1ba206cc001000a) (w 0x271c2b782f301aa 0x1600280d901ca 0xcb41b489df0dd1 0x24442a7867d0d3a)) (q (w 0xecc39886ff0e76 0x1400e877b0a3a 0x99e4fb86d881b3 0x153c3e782cf0619) (w 0x2332167c3b30cfa 0xb3c06a82f393ee 0x122c25783c904ce 0x142da800b0986)))))) (q (q (q (q (q (w 0x364261853f01b2 0x7400584af0792 0x12bc29f40d98b6a 0x130c1e4801d0b6a) (w 0x22a4179430d8016 0x12bc1e48267059e 0x130c004848b0a3a 0x1a741d9867d0016)) (q (w 0x142da830d0a9e 0x99e00e877b01b2 0x187c00f80c10c89 0x2b5416b8401083a) (w 0x153c33e869d0052 0x1cc439d89110d22 0x1406c800904ce 0x743bd851d0766))) (q (q (w 0x1eaa002c5b50916 0x2c25783c913ee 0x198a002c0050b6a 0x2a404280490272) (w 0x3d40d6828901c6 0xaac15485cb0fd2 0x1fc40648755054e 0xa044ef829d0f82)) (q (w 0x1a7422b869902de 0x1c3c3b6867d0a9e 0x228c1d9895113d6 0x2c25b801d13de) (w 0x3941674029800a 0x27ac01480d50f06 0x228c25b876d0e1e 0x74005800513de)))) (q (q (q (w 0x228c50a89ea8053 0x189a024c00b000a 0xa0407a81ad11aa 0x1bfc358873112a2) (w 0x1cbc441816f083a 0x244433e854f0d3a 0x744f7877b0a3a 0x2c00288a30766)) (q (w 0x1601480490d22 0x762a883eb0ac9 0x2c12014c38b15c1 0x25d2009c0130206) (w 0x8bc28a4049882e 0x41c181815d0702 0xe8421d847c8153 0x38e1b085fe81b3))) (q (q (w 0x99e1af835d1109 0x88e10f82230935 0x112c144c16b1331 0xb5e0ba8682859f) (w 0xffa08fc11f07ad 0x143c742f3827a 0x47418a87388607 0x1052186c00b0f9e)) (q (w 0x1194022835b0806 0xf3451484670f3a 0x1da41d987210f02 0x21c21adc0d30606) (w 0xcf408d89c70622 0x286c00583b315a2 0x3341ad8423083e 0x1c843c0830d01a6))))) (q (q (q (q (w 0x59418187690766 0x295a066c3030ed2 0xc0c3b4800b095e 0x27f415f86bc8237) (w 0x102451e88d70556 0xf0c54684ef0806 0xba402284cf094a 0x130c37d87f30f3a)) (q (w 0x1e04245811b0dc2 0x2c25783b30e42 0x1da43c78793084a 0xccc4ee411b8606) (w 0xa9c0b5870d014a 0x1e7424680e1147a 0x1da421283c90fe6 0x12e437082810606))) (q (q (w 0x334351878f0016 0x2963c9811b0eea 0x1a8a08dc0cd1459 0x46c05280cd050e) (w 0x2963c7800b0f56 0x8bc183805702a9 0x3363ec83790142 0x15fa08dc13d037d)) (q (w 0x63c2cf41558896 0x8be54688c0837f 0xf0c1da83b701d9 0x3c44524303878e) (w 0x103c312430d87c2 0x2b0c08e4311880e 0x22dc3594333822e 0x2b1c211841f065a)))) (q (q (q (w 0xd6e212880c867b 0x89623082250a5d 0x17cc5918a690635 0xd7e17f86550cae) (w 0x125a1c0c16510dd 0x1eb21ffc4f50342 0x95c5604415865e 0x123639185608853)) (q (w 0x119a267c8230cdd 0x138c55e4515870a 0x74a29fc651065a 0x101420d856f9062) (w 0x1e6c2328a29055a 0x59447d835b11f2 0x1b9437984250a9e 0x2082156c6fd0df6))) (q (q (w 0x23c42d441b8986 0x1f7458c81d28b63 0x172e00286ea8b6b 0xab615686f90dde) (w 0x22c22e5c5cb0df1 0x13bc2ecc6fb1596 0xab437681b11466 0x107456245ff8dfa)) (q (w 0x176425186fb110a 0x1bf415686ed09de 0x1b2423b86f6855b 0x1be423bc6eb0dd2) (w 0x14fa2ecc10d0bfe 0x64c37d85d704ce 0xc640ff82dd05be 0xba40e281c70836))))))) (q (q (q (q (q (q (w 0x131425384a5033a 0x233403985d90a3a 0x1b9437982ad0dd2 0x1b2437c86fd0dd6) (w 0x1efc34542ad8bfe 0x1bb22ecc6ef055a 0x172e37785d90b96 0x19243cd82ab0b31)) (q (w 0xd043d984e3083a 0x1bcc37b837103b2 0x766156868b0dfa 0x239a2ecc95f0f35) (w 0x137c2ec892515da 0x1bcc59289b503b2 0x288c47584d90dca 0x1bac20580f50ff2))) (q (q (w 0x1a2c2e586fd0a9e 0x1be40dd88cd055a 0x13e422a41d98df6 0x2622ffc393135a) (w 0x17fc40f8ac505d2 0xfe42ec841d0842 0x1bcc37483e3119a 0x136422b81bb0dca)) (q (w 0x102c3fc8a2311d6 0x1bf42a786f90dd6 0x76637d81d90b96 0x172e212888b04ed) (w 0x9f415387130ae9 0x153c2e586ed01fa 0x6c4156868b0f86 0x1bec37e81d90d92)))) (q (q (q (w 0x172c3df86ee8b97 0x172e59282ad0d16 0x12bc25681990e2d 0x1aac156868b0b96) (w 0x1b244dc81d90d92 0x766156868b03b2 0x9fa156c0331491 0x73c0ee44ad8ce2)) (q (w 0x12b40cc81950106 0x26ac33784c70d56 0x15ac5328a3309de 0x1ba424581b103b2) (w 0x28120cac1d90572 0x2c920ccc6f90b8a 0x7640d88199032a 0x65446686f8832b))) (q (q (w 0x65423b4199964a 0x128c2c141cf8df2 0x162c2bf447787be 0x76422b84a388a2) (w 0x2c9c45244ad8332 0x73c07e84ad0dde 0x6640ec86e90986 0x26bc0ca86c90df2)) (q (w 0x6640ec845103b2 0x66609c88ba832b 0x6560ec82b90329 0x276436488030dd1) (w 0x1be4258849b033a 0x65428e87150de2 0x107444b86fa839f 0x2c920ecc1950de2))))) (q (q (q (q (w 0x65437884b1158a 0x73a0ecc1d90df2 0x7641748533054e 0x12c459287bf0dde) (w 0x73e0ca86f10df2 0x1bf40ecc2b90945 0x12c459287bf039e 0x65437886f90a3a)) (q (w 0x57c0b884ce839f 0x12b61848ac48947 0x26c2c184510a1e 0x128c0ae832b0cde) (w 0x73c37b80f504ca 0x65437e84510572 0x16141f080b084cb 0x99437440b188a2))) (q (q (w 0x1bdc37e80b10dde 0xd3c17040b1839e 0x2742fd84cb03e6 0x6b42b586ab055e) (w 0x9e40ca80f50502 0x2d20d6c0f50502 0x2414184807b00a6 0x3d4440808f04ae)) (q (w 0x2794337405382d6 0x1b241ef82e900a6 0x1aac37786e9035a 0x73c37b80f5032a) (w 0x2c943df8b250162 0x1ee06f89b280a7 0x59c23383950dd1 0x96411382508163)))) (q (q (q (w 0x21c54a41ad832a 0x2e405e8153024e 0x24d41ea8377035a 0x2c433783a90122) (w 0x10fc19d86ef02d6 0x6545928053083a 0x27ac0e786f701ea 0x1fe2029c1950df2)) (q (w 0x2b3c575896b103e 0x153c0b2840b118e 0x1be40ca89ea8163 0x12240f9847482a7) (w 0x64c4fa41ad8996 0x6b42eb83690d92 0x231426e82db0a7e 0x17e421980d3157a))) (q (q (w 0x102c575896b06ba 0x1aac0b288490702 0x65437886e50de6 0x2c28e80530d16) (w 0x2c9437e86fb0212 0x161443d41ad82a6 0x1bf415c81ad0dde 0x10544c68308835b)) (q (w 0x4240ca83df039f 0x89e0a98b25087e 0x91416d81f30d91 0x58403782c90632) (w 0x13a401b41f38dd2 0x14fc475836a806f 0x22c413384ff0622 0x208432f83430df6)))))) (q (q (q (q (q (w 0xeac12b80370d92 0x146437481f30cde 0x1b9437983df05d2 0x2c9428e86f90de2) (w 0x7f415386ef0ad6 0x10fc11382b5013a 0x1a2c0ca86ab0dde 0x54c592810900a6)) (q (w 0x2c437d4037835a 0xdc28e86e50de6 0x14c34581950de2 0x26c1844037835a) (w 0x14cc153815d1082 0x162a029c17505d2 0x11442bf83df039e 0x1ba2058c1090572))) (q (q (w 0x24943778053163e 0x203c5738aed07be 0x225c2a789a1083a 0x1bec05886fd0e2a) (w 0x1bdc4f88b250212 0x1bc437286f3006e 0x11a201bc6f9032a 0x2c8c52a40538fb6)) (q (w 0x218c1c9840d0636 0x86410e849a8163 0x1baa0a9c2230592 0xd1c2b04037806e) (w 0x16620cac40d08c2 0x138411f41ad82a6 0x7ce035831c839f 0xe3426f88170ac5)))) (q (q (q (w 0x8fe16983c4844f 0x2072128c44109b5 0xd5447142658692 0x109433e8ad485c3) (w 0xcee052874a8613 0x10e417943478eb6 0xd3e14c88d885e7 0x2a121b4c34b1279)) (q (w 0x143a6437784c2 0x26ea220c75d082b 0x9f223ac917000a 0x1d02025c04d0096) (w 0x128e3a8804d800a 0x74c267c20704e5 0x2c39f44db8542 0x215a2b0c74f0a33))) (q (q (w 0x7bc1b982e706fe 0xdce0688aaa85cf 0x20e21bfc2950f49 0x29aa2c1c07302ca) (w 0x32c2cd8a2f0a6a 0x32c51b45cb81a2 0x50441b45d984de 0x1e2c41587468bf7)) (q (w 0x112c4cc45ff8d3e 0xb9617280108c3f 0x1212313c92503c5 0xa7c1b54485874e) (w 0x15662ac847c8cab 0x4232bc43f0212 0x292337c419082e 0x27b40524671908e))))) (q (q (q (q (w 0x107e20f8a868d17 0x216234ec8671561 0x17ee205829d0bf6 0x260a07dc0fb0b41) (w 0x3ec1ec46ab8a22 0x3ec07883d881f7 0xf560b883d481f7 0x19be337849105b1)) (q (w 0x124420b801703e1 0x5ec24241f18832 0x1ac61d38976890b 0x9d40a2808b0761) (w 0x15543da400d801a 0x12a406684a68763 0x1ace27b8454819b 0x180615086010ac5))) (q (q (w 0x8b61eb822d023d 0x1b3a364c4190909 0x114c51a46e58f2a 0x1ac06881188dd3) (w 0x2d4027836e8dd7 0x2d61bd808f10ae 0xdbe368800b0da5 0x26426c890b0ff1)) (q (w 0x109c210854f0816 0x1bbe22c8ae28ddb 0x25322b7c56f15d9 0x4b4098895301e2) (w 0x4c6211851481e3 0x15a2211c29d10b1 0x111c4a2451589be 0x23741374337866e)))) (q (q (q (w 0xb1c165821b149a 0x1bc62028464888f 0x16e2379c54b0c01 0x26c13a46f79486) (w 0x21040ac815d1352 0x13e446d852e84eb 0xa6412f85d88df3 0x174a2ecc54f10ce)) (q (w 0x7fc2d646fb840e 0xa6c41882cb0fe2 0x1bf61d389468b5b 0x996132838d0639) (w 0x8c1e2854b1079 0xf8419b4023804a 0x12fc12481c8804b 0x1e6c1b387b48e1b))) (q (q (w 0x9ca387c54f0aea 0x122230bc0d70c2e 0x14bc18d819d1132 0x71c16d818b09ba) (w 0x223c386871b072e 0x12f428e824900e2 0x222418d42498376 0x292c34e470d838e)) (q (w 0x9ca34ec54f157a 0x3444cf4713831a 0xa1446d8ade8e2b 0x74c525852d157e) (w 0x153c57388851162 0x195614b86548e2f 0x1f8a28ac40d0a29 0x2c6221bc437082e)))))))) (q (q (q (q (q (q (q (w 0x1c6e3ee81d3003a 0x74a3b6c16f1439 0x63415081c30406 0x1e0e26187288ef7) (w 0x43c2ca8a290c39 0x18d421647ab81a2 0x11b41ef442d8be6 0x63454e43db87b6)) (q (w 0x1f3e1a684e288db 0x1f6614e85650fe2 0x169a3edc8f90b71 0x13c44d647e98816) (w 0x1f3c53f48038726 0xffc35747cf83ca 0x9bc0c6818f0a92 0x18c57243ff84e6))) (q (q (w 0x220433643338666 0x203635381fd0482 0x165c36a8005148d 0x1b2c36c88ab0406) (w 0x153c2b281d3069a 0x1b4240bc88509fa 0x1b844f486d5000a 0x69c4a88498903b)) (q (w 0x151c1dc8817053e 0x15c40d582fb079a 0x1b6415582a9103a 0x1b3a1e6c6e10916) (w 0x254438d8b0b0132 0x10ac27f86d5000a 0x1e6c45881ab084a 0x1b2c36c848b079a)))) (q (q (q (w 0x15bc16341ab8dc2 0x15be0bd8a16879b 0x167a38dc5851309 0x23ec3ed48178082) (w 0xb2c20684050406 0x1f743f881650b26 0x1bc23edc54f053a 0x1f943e9481d8842)) (q (w 0x193c40f8599124a 0x157c27183f90c92 0x101430c47e58412 0x15e40ce8aca9043) (w 0x1b7c27884b112ce 0x208e36880a50da6 0x1c02418c047034d 0x225c4114837852a))) (q (q (w 0x24041ba8acc9047 0xa9c07e81731136 0x1436983e10f36 0x15da41cc6df0da2) (w 0x1b5426c840b12be 0x1b84368854f1072 0x1b7a41cc48b0d12 0x2620d5c6d30356)) (q (w 0xdac310853f008a 0x90427688b915da 0x1b3c4a882fd0cda 0xaac36e86cb0db2) (w 0xbf621f86d10552 0x14fc1a087ad07b5 0x1b4436586d906d6 0x10fc17e880d0dc2))))) (q (q (q (q (w 0xaa415582a70dc2 0x140c36a42fd8212 0x221436f84fd05fa 0x122c36886e10f36) (w 0x6ae41188390356 0x1fe40ca82850fc9 0x153c3cd84d90816 0xf544a680bc85fb)) (q (w 0x23c15d861a87b7 0xacc21483db0116 0x1a9c22880f70182 0xaec4a8836e8577) (w 0x5940b386890cda 0x1184232838302be 0x1b8c24586e10816 0x1b821edc6d10356))) (q (q (w 0x1b3c1c984610816 0x1b7c36883db0dba 0xcdc06c848e87b7 0x243a19bc3e102fa) (w 0x11f2276c5b90e46 0x5e401283d71402 0x22e2012c43d07c2 0xcbc08f450381aa)) (q (w 0x140c34483e1004a 0x10f424586d10d9e 0x3544ab847a804b 0x1ac419b411f853a) (w 0x133408f868907c2 0xdc012866d0fc6 0x1b8424586d1087a 0x6ac37183db0daa)))) (q (q (q (w 0x1b4400286de804b 0x1b4c1d986e48357 0x24aa012c6d1004a 0xcde19a836f0506) (w 0x1aca1edc7a509d9 0xf6c578855f1186 0x136c27c84f70d3a 0xf6e06a88850a3e)) (q (w 0x98415f8b230239 0xed42aa854d0aee 0x258c1e1461b81aa 0x61430d85b90826) (w 0x191c31880d50bce 0x2ada30dc8f70536 0xe3449d46218556 0x185430d831f05ba))) (q (q (w 0x23dc005829b0c8e 0x2c1c421431f8c42 0xf6c141831f04de 0x1b2c36c803701aa) (w 0x115c368836f0d12 0xf6e28d81d2863f 0xcd419b831f0dc5 0xc7e01286cf0dba)) (q (w 0x1b7418f884f0da9 0x1b4a18fc6890d9e 0x146e3688005087e 0x186e368811f006d) (w 0x24742c28705091d 0x1b4c1b884c50a12 0x188636f86d1000a 0xc7c262861b0dc1)))))) (q (q (q (q (q (w 0xc7e01286d70d12 0x4040ae8657014d 0x143407e86c702e6 0x1a9c3cd851b054e) (w 0x1b4c1f08371098a 0x1b5c36f86d1000a 0x29e370831f004a 0x29c36a82fd0dc1)) (q (w 0x1b4436786cb0db2 0x102c40540a78a3a 0xe0c15d43718da2 0x57c3db84610da6) (w 0x19b4368840b08ca 0x1b8417486d506e2 0x29c37185dd0c42 0x29e18f80250dae))) (q (q (w 0x123c2428a990d61 0xf8406c80fd086a 0x1fec36a80d982fa 0xc7c36886cf0dba) (w 0xaee053833506de 0xa9c21f84b51201 0xdc28280fd153e 0xc7c15d85ab02f2)) (q (w 0x1fec36a833506de 0x9436b80a70dba 0x9637086d10d9e 0x1b44053c5fb006d) (w 0xe4c52942bb8dc2 0xcd61c3852a863f 0x1a221b8c3e10f65 0x9420e8371023e)))) (q (q (q (w 0xdc37082bb0daa 0x289c23e42bb8da2 0xf840be80fb10f2 0x1314012841d066e) (w 0xa9c4b244358576 0x3c2242c4570f62 0xf840be830512b2 0xaec2628337086a)) (q (w 0xe04143868881e3 0x1b7436a83930da2 0x131436780f10dc2 0x362078c6e30576) (w 0xaec0788283098a 0x3642c5860681b3 0x1b8c2628025083a 0xdc436a40d98576))) (q (q (w 0x26ac34484ef090a 0xdc06c866d0a06 0x1b74012841d0dc6 0x1b3c15d84af098a) (w 0xdc434440d98da2 0x1b4420e866d0a06 0x5f42ac80fa81e3 0x9ea07dc0fd07c2)) (q (w 0x9420e83df0942 0x3ec14181090576 0x1b3c012841d01e2 0x3c601b82bb098a) (w 0x3c436a86430dc1 0x36601b80d90da2 0x8405582f500e9 0xf1c43f8317022a))))) (q (q (q (q (w 0x102416e80290b4a 0x11541018a210bc6 0x109c36f831f1476 0x1b2c36c83930842) (w 0x1b5c27884b30da2 0x14ac10185e28157 0x10bc1c686350a5e 0xf8457b40f18f6a)) (q (w 0x1b2c36c80f081f7 0x3c627884b30792 0x3ec34480d5006d 0x10741c183970cda) (w 0x3ee368802512da 0x80c27282bd09d9 0x15d407d852f0a56 0x1b64078832307e6))) (q (q (w 0x1b5427884b30d96 0x36436b80250156 0xfc0d340ab8da2 0x126c18d852b0406) (w 0x2ac1b0838703aa 0x13c425980250db2 0x1b5a055c0d90dae 0x28ea078c2a9111a)) (q (w 0x5f627884b30476 0xaee37c8a1f11c1 0xaea0bec17d0dad 0x3ec3da42bb89e2) (w 0x1b6415d835d071a 0x1b5c25983c90d96 0x3c4055817d0daa 0x1b82055c02501b2)))) (q (q (q (w 0x1b5c27f82ab1162 0xe2c18b40f181b2 0x228410840fb85ba 0xedc01081150b36) (w 0xe2c5098029063a 0x824181881f05ba 0x136437687f905ea 0x12dc21084270816)) (q (w 0xbd4551417d8a9e 0x242404c83b7063a 0x2c2427183c70782 0xc6a104c4b70ff2) (w 0xd841ae849b1412 0x103c1f5872310fa 0x179c32885db0412 0xa5c14f86550bc6))) (q (q (w 0x6744804211896e 0x190415385710936 0xd9c29d429f8a9e 0xa7a15ec81f0e66) (w 0x103c15e87b506c2 0x8440e9801d0fba 0x12dc07886e102fa 0x1b2c36c80ab0dbe)) (q (w 0x1b5c1e480250da2 0x86447040ab81b2 0x2ac36740f191b6 0x5f620484328157) (w 0x13344f1851d103d 0x15142a883510b4e 0x102c26c88350bf6 0x1b6401b86e1053a))))))) (q (q (w 0x36436886cf0d96 0x4a414e87c28423 0x281c02e85650192 0x125418d80f70a82) (w 0x11a40af81650d12 0x1b8420586df096e 0x8441b38361070a 0x36436b80250da2)) (w 0x2118d9e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123703179010133),(4,548888),(5,6980034645),(6,594277717488728213050944028805),(8,119860593524869),(9,1035949974515990675),(11,119860593524871),(13,119860593524883),(14,68725852823612),(17,3136185197056112009221),(18,120957554114600),(19,1315075283132653589),(20,436895898267099168),(22,67103500285672163697148052),(26,1613965),(27,52),(36,9445746397715938082969),(37,104465953792135),(38,1035951617474347095),(40,1315084628981489668),(41,309514329667076999896671682592),(42,14647097636781151133702),(44,1148550411634524366),(48,5841613771736172991682704268525575),(49,391835709717291015),(52,238713322386694149),(54,10773137257317103992836),(59,69827377356839),(61,7969714099905612619909),(74,8707854109071898083461),(76,4686036001855420047430),(78,12819202210),(80,127007955738767),(82,8322211925),(83,127551738224725),(84,42207857213995476752897974104795234439),(85,990910126796824616),(87,68723033915412),(88,1393950400152392765469465746704506675129425938),(89,279808000370424893023302664236),(90,8486398587000874860689),(91,7674566190327542120583),(96,122060555886739),(102,628946084066479762274056978592),(108,1040452474631421992),(109,2535563671855190409825249164050436),(113,69827377619015),(115,10134519928),(118,262470492295739760873408970758),(120,4685968447862754123823),(121,84122774044758),(124,84122774044756),(125,3837359663229853835334),(128,999917878961782916),(137,34155954870293305093595161),(141,77077876473537965256589472),(143,1044903838731378713),(152,436896997912944672),(159,1335320),(160,8559852246888528388117),(161,140203907670238),(163,55616122220948195430154303),(166,8301732974134400450693),(169,468430990793367584),(170,140754602909886),(177,436889297707253777),(190,20937491109219495116379289342525947970),(191,15089819494550180372486),(192,727940178934465571109608914953),(193,129757942677573),(194,26643054691),(195,80273342496881),(196,999917326320287889),(200,1315075283132653572),(201,1315079681447600132),(202,563017030140936269),(204,14429618323),(211,32038674249289998237229062),(212,9372026980913873535142),(213,123706333126696),(214,963149390935632318124653903904),(218,15503581334),(220,1035923583082487942),(222,31435023117832311015792677),(223,123615100264526885496700934),(229,17114734817),(231,4612194969170645196841),(232,31434026881047496004640776),(233,69827377856572),(234,508963938873499696),(236,140203840504023),(240,1148549861878587527),(241,14905541230839514701856),(243,118209849270335),(245,83571205906453),(246,1085495066699866276),(248,131956496638158),(249,3837283095438514397189),(250,50583239565331),(251,140198001213480),(252,468412297619251205),(253,102266259734690),(260,4427193394138595613898981922154944128323436588),(263,131949717823593),(264,990910126796578856),(266,1067474069577007252),(273,468430990793498671),(274,631406848181408223436445712432),(275,37783433377475084505653281),(276,105016045478050),(277,15053115172981817532478),(278,9445881510103007035607),(279,2515288688985080321183901410467860),(287,262468980880201815603684622340),(288,68722496839697),(292,544997682218082321),(296,77380661380305079072579744),(301,257522661627167865631523676169),(302,4058752127208505663561),(305,1459212463857246212),(306,37783433377475084505653256),(307,69827377635407),(308,119989724897865631441428550),(314,594279229125663105553553080465),(323,17114267801),(324,999919526551429270),(325,123709890871416),(327,563012079385419817),(328,990886486760128652),(338,563000534983155748),(342,1062977067019214981),(344,140200551743650),(345,1148539963320828054),(347,572019281995833361),(349,4685981958661636489263),(350,21103766332864117073154846532382867500),(358,80273342496835),(359,1148538314254655638),(361,32039670540121858879045636),(363,123705863667728),(364,896305396087570564),(368,152464114761150223398815351631462210748432),(369,807168341448901064183173947460),(370,119860593467525),(371,76775645059141412754555025),(373,1013429776952729720),(377,1843419),(381,463922444504342535),(382,2576175538527417584764115617390658),(383,13503584177088541343790),(385,32039928803546089866297350),(387,117661570228358),(388,21104029996760115457125443911306281032),(390,1148541614467260563),(392,20771459326487225480858085001590751248),(399,4464621033075992436809),(400,1080933736537448515),(403,1080947480969519125),(405,53332488560657),(406,15053020595190753755202),(408,923326993851793540),(409,123615875086331373792002073),(410,4169459615997977288777),(412,1148531717184946326),(413,1015895),(414,1010196855158174857030407831584),(415,123709890871459),(418,123710025072760),(419,1753212),(423,68725651234869),(424,436895898602676297),(425,29139474259987),(426,468430991934496847),(429,572025878663061551),(431,11510574386814963489184223534510413179575968407570),(434,38387453479846891496267846),(436,4132561604457372418052),(437,1842030525603495980),(438,572019280922140745),(439,117659019313192),(441,2150158270771006118239077379776518),(442,68010194893606654997430422),(443,549493036447866899),(445,15436669071),(446,549710361042796223809450090504),(447,46733204037657),(455,508960089911697440),(456,563003284902903825),(460,4169459613798484017169),(461,831929559901807477600748306448),(470,110621398517234025747955790),(471,38387896246746154290192452),(472,2576170584953502769928000296812610),(485,140203236507823),(486,14905541237436584525856),(488,4686036006805034360880),(490,936832844864520327),(493,172884213875445632943427382281201384898606),(503,140202162569366),(504,1143983032882659388),(508,572010485164662857),(509,118209849376915),(510,414377898989232148),(511,18777495633402584228285849862475513862),(522,1144038008866938967),(525,4464472393944773500953),(527,53332421566486),(529,68725651185684),(532,1085469776657268881),(534,2555846082366163931531987982581826),(536,210471569778508172905779724294),(537,311992929939422362203222278210),(539,1148550411231912081),(544,1144038014772559993),(547,2150158270771006118242927549612052),(550,1787975236655292420),(554,309519165997544756919495245870),(561,97926828689894800309157892),(566,4021858611570007154696),(567,67294743390343628106073905321132367893),(568,7674638256168252833927),(570,8302016735549635264633),(571,77077544396111991228653718),(572,152458630924802334858062705820768063848457),(573,382843355748802585),(575,77077212210552893074104390),(579,26106183779),(582,20771662155538044174073443522212905004),(583,981897982156013608),(584,123709890871443),(590,3837386691974577856580),(593,1035951623715627110),(597,8560329672983143260247),(598,1035949974515990662),(615,490925348289355796),(618,544994385696727110),(620,563017030140862524),(621,572025875709927444),(625,1639371844329504812),(630,20771337580030681127386425495774412844),(641,382846104057880593),(643,936832844864536709),(646,132506722295983),(649,1076422440328437777),(650,563012082338471996),(651,77077876473537963310186646),(652,123152282419287),(655,563012081533165641),(658,5387052824449145184297),(659,802219301633099083632540696625),(665,4685981958661636407358),(666,1819512527668027438),(667,4169432579004164341805),(669,8523726907),(670,53330475188249),(671,8275532637153536919841301003255852),(685,88859885128367218314510359),(686,563017579627978772),(688,123159664459872),(691,1008889885857849365),(694,441403896880578610),(695,1013430876934627473),(704,140203907670241),(705,3579051196403711025177),(708,3837386691974174941191),(710,53332555767880),(711,1751936540138848260),(712,1769950938648330244),(713,69827176136751),(714,1787965337157812228),(715,53330340872217),(716,1751958533056086060),(717,1823994134176776196),(718,3318039),(719,1842008532686258180),(720,131951194325124),(721,68726724927508),(723,68726725247029),(724,382845004546236437),(726,68723033874464),(727,828746454143139861),(728,8892267487368991350926),(730,2576175536713659888930002244747324),(731,3837314620635906121735),(732,262470492037476332793191841836),(733,3350807),(734,3219739),(736,3318043),(737,3350811),(738,140203907670182),(740,3318049),(741,2576128482901322207637952708911110),(743,3219749),(744,3252517),(745,4686017992406793510960),(747,3350821),(748,2576175538828173128982547298197510),(750,140203907670214),(752,3350823),(753,1769972931565568044),(754,1008890439170834528),(755,1783483730447679532),(756,14352044320389790793794),(757,1819512527466643500),(758,51133398310982),(759,277330607474187983474303238160),(761,14499618272979467206722),(762,307041169819187842248950251586),(764,262471096758649569834780794900),(765,1044903839536947253),(766,572024230469156911),(767,1080947480969617461),(768,563017027187785773),(769,14905541237437054664757),(770,3252549),(771,17181958366),(772,3318085),(774,9408915964910768808070),(776,3252551),(777,85221144821880),(778,3318087),(779,46733271146501),(780,14942340130748496445506),(782,14610298737421724516418),(783,1148538314254712982),(785,140203907621086),(786,2271892347914856037619194541916176),(787,2576145826152753955805151369797664),(788,140202833797273),(789,3318097),(790,314474553042897657137050665020),(791,4685981958110806876222),(792,3318109),(793,8389484597),(795,1841985443277717510),(796,8191138089631076319382),(797,3318111),(798,80273342496875),(800,68727664525357),(801,572025878663045173),(802,80273342496840),(805,80273342496852),(809,80273342496892),(810,1842040974185308206),(812,1143994578694602878),(815,4464440867097980248089),(816,963850593599782998),(817,1035908187637710950),(818,684627416702812184),(819,1008886589873487968),(821,309519165997544756919897989124),(823,8302030241950000758918),(824,436896998315434009),(830,572025877991931983),(831,1080943082923106385),(835,7895895594564756512854),(837,53332153114644),(838,5704802357),(839,54429382639636),(852,121504558719036),(853,9445881510652964102334),(854,1143983581094977621),(855,2150098844208105591415719610859524),(857,2576175538829833561149505236582446),(858,544997683157966921),(860,17114521766),(861,563003284903239712),(862,2150098844208105591415721020260358),(863,127558852305022),(865,1013422626436186257),(867,127558852731015),(868,1153045214162165905),(870,119860593524856),(877,31435871780652443064893447),(883,84122774044792),(884,9408771827179080302737),(885,328791911534084101),(887,6571758232431269002365800670634054),(888,563003286044237856),(889,563017029201076269),(890,1567320846489067599),(891,2535568627544799430176282276905004),(892,4686022496006152257583),(893,38387859393793699971702821),(894,1013429776952729684),(896,32989308690452),(900,1148519071593283734),(902,589329278003206851123994763272),(903,2576175536713659888931101622157374),(904,17614177713508382658974751463701684228),(905,270245117720600596),(906,238718270792998917),(907,314474553079809162984198832194),(909,1148550411231813822),(911,80273342496888),(913,2535563671855448907461402672087084),(915,348486532767662094408142268925976389034004),(921,33853944816841031409844268),(930,307043285734533586578026545200),(938,68725584339004),(945,62126433706001),(950,1153054010859307213),(951,1071984270166900942),(957,38388006927186405009727526),(959,1153061707440685272),(961,66527500599337),(963,262474421489161483201370275844),(970,463922444504809545),(971,436901396898889788),(972,382835107532316694),(973,69827377741886),(974,51682885672982),(975,3800421132488487018521),(976,69825297276990),(977,131400163369054),(978,382838957635182617),(979,463922444504735766),(980,572024230469492798),(981,1182071540700742911100902374766373612128714758),(982,1013422079700615318),(983,51682885394454),(985,122060287959193),(986,262472306053458114634320543810),(988,977365238222078024),(989,140200081932438),(990,17114267798),(991,15101255833),(992,4686036000755170132021),(994,2875675),(995,563012079989465129),(996,212947752088533837111596621844),(997,69826371084375),(998,19663732835),(999,13429792697192867651637),(1000,32038674249289998237212676),(1001,69825498669118),(1002,382843355748802580),(1003,572019281996005438),(1004,13429792702691700809772),(1005,38388006936217794929664025),(1006,69827377725500),(1007,69827377725493),(1008,7969822190145161461893),(1011,572010484829143110),(1012,563009333559468085),(1013,94569141387414),(1014,1044942874078519316),(1015,563003286044147789),(1016,68727664902197),(1017,572010484829167686),(1018,17114562779),(1019,3837359656632313847816),(1020,69827377856604),(1021,4612194978517903646793),(1022,90719708946482),(1023,508960090515644448),(1024,62126433837088),(1025,38387564205356127261106217),(1026,508960090381426720),(1027,563003283896442905),(1028,68723033899040),(1031,68727664943149),(1032,10773344424549230477316),(1033,508960090515308561),(1034,414377898519330836),(1035,15089756444153048276996),(1036,117661570228367),(1037,38387896282777701094899756),(1038,572025878663094304),(1039,277331515939624790701357154348),(1040,1002769214664167623752805875778),(1042,553977392339886100),(1043,563000536660877337),(1044,6198669009303070113817),(1045,563003285439946777),(1046,544997683828957251),(1047,495453140528185395),(1048,32039153918680209994088487),(1049,990895282383364229),(1050,68725651431484),(1051,3959857172),(1053,1004359347591594057),(1055,79172421296209),(1056,1013423728363749521),(1057,69825297104947),(1058,132506654990534),(1060,563003286044188704),(1061,3837251556495415623705),(1062,17046528094),(1064,17114710238),(1065,468430992672546863),(1066,3136275284443231625238),(1067,7674638263316085088398),(1068,563000534983155732),(1070,436900845800595473),(1071,10067542163),(1072,837764099563708551),(1073,508960090381426713),(1074,999903581149773966),(1075,563017031214342189),(1076,963832449174519889),(1077,113260906021007),(1078,53330340814865),(1079,563003285440167968),(1081,4058752127208035762198),(1082,4685981958111276752969),(1083,4464440855001540362265),(1086,314470321470415540720478142508),(1087,4169432588350818648072),(1088,999893686149103761),(1090,69827377872990),(1091,1783494178089844768),(1096,126451958226985),(1097,1080990362929848404),(1098,455613924244684047221216583716),(1099,572025879736934494),(1102,127005942268039),(1103,463918595878494230),(1105,126452159684713),(1107,101165136601127),(1109,314473646016437503046470615084),(1110,8191129076934129139854),(1111,72846082459336082153635976),(1112,69827377872958),(1113,2150190453584585897409895756611588),(1116,40133852299281),(1118,12349440150),(1119,3173137230899041058820),(1122,53332421550148),(1123,572010485097603104),(1124,8191210140627239051399),(1125,972878685320454280),(1127,436889298781020180),(1128,6494033124651959435400),(1129,328785314934104086),(1131,5151984607508616071993987365961800),(1133,69827176046639),(1135,69825296998447),(1136,554003234286264358),(1138,118207634505852),(1140,68725651152941),(1141,8389361723),(1142,468430992672219143),(1143,382828510462550021),(1144,3837386691975651647561),(1145,122609975935100),(1147,8523595835),(1149,69827377455136),(1150,328785314934104084),(1151,1148544913606688958),(1152,14429962406),(1153,69826370846779),(1155,5192853998049329595529630612971561),(1158,4169459609948582707241),(1160,4612190471619271630920),(1161,1819512527466668073),(1162,69822209974304),(1164,4649056922773817245740),(1165,2576128491365168170659189658861612),(1167,999917878961684551),(1168,887266306096152584),(1169,4685981954812271992857),(1170,122408425186410819356295234),(1171,119688342092277903713206338),(1172,122609975935060),(1173,17114521784),(1174,122060220317767),(1175,77379554490089514397270161),(1176,68722496970784),(1177,8117490733720645304465),(1178,8892267488468502978700),(1179,6493974569610130817159),(1180,1319596477093814276),(1183,1035896092137168937),(1185,3136275284443231682585),(1188,9408920467961176916121),(1189,562979093835259945),(1191,508963389319012425),(1194,455600322464023716252833472585),(1197,463922444504834121),(1198,6789122479188201316485),(1200,3837251556495415623687),(1204,563003285842878496),(1207,15053034108739421585474),(1208,5645361291824506896504),(1209,68725986992195),(1213,8301967182757513920662),(1215,123153825849411),(1216,5839020054),(1219,1013431974700957838),(1221,66525352976425),(1223,122105418752059091603234853),(1226,4169459613796068098093),(1227,67),(1230,14429913251),(1232,572025879736934462),(1233,57179504140296),(1234,1148541614803345562),(1235,69827377520690),(1236,1013431976446238865),(1237,508967238012313617),(1238,508967238012370985),(1240,8892253978219376681096),(1243,752158315597078536),(1247,77379554490089513927573649),(1248,84122639843412),(1249,17114120342),(1250,1008872844031688745),(1252,13429720619805472890917),(1253,88859885128367218314510342),(1254,3025504733163744821267),(1255,563003285440069692),(1257,123314344747336099095494722),(1258,131956831363177),(1259,1008872844031746144),(1265,563000534513369133),(1268,572025879535558743),(1271,1144040757646008425),(1276,17114579055),(1277,1260136399559269751729759626670037723579990020),(1279,463918595274121235),(1281,4058752127208774099017),(1285,2435235959247418310662),(1286,311992929976338370547801489474),(1287,1080922741421121609),(1288,684613671397957656),(1289,563017029335531597),(1290,562997787881807897),(1292,4649079464411789738028),(1294,9445818456959444689056),(1296,2515298598550982996049172416266306),(1297,68727664771117),(1298,2576128491667288936085707345477676),(1301,84122639843448),(1303,69822142816288),(1304,3837386691974174916615),(1305,15973802153),(1308,876597),(1309,4169459613798484222000),(1311,1008926177124515936),(1313,8389492795),(1314,122060287959187),(1315,262472305979671137239970709570),(1318,29140078297108),(1319,423386199232208969),(1320,572004986935435337),(1324,391850002898657289),(1325,391853301903335431),(1327,3837206520499544596488),(1328,8854995662214498222121),(1329,572025878663061566),(1331,508966138500743209),(1335,118209849376921),(1336,55616122297514336965156958),(1338,468400752277233669),(1339,980480549862111492157183737897),(1340,29140346839060),(1341,1472713363241877508),(1343,68726724976693),(1344,13691822229),(1348,68723436593188),(1349,963883583310864535),(1350,29140078370836),(1351,7305658333200229924999),(1352,69825095983126),(1353,563003286044237904),(1355,7969961814928219381896),(1357,7932928701997742456968),(1359,68723637919792),(1360,105011749494832),(1362,876636),(1363,1842030525804879918),(1364,12349391001),(1366,53330475089945),(1369,140200081932441),(1372,79172890468361),(1373,1319612968828518444),(1378,14899929286),(1380,3837251556495415607321),(1384,15089828501747556081668),(1385,110621398472192531379150926),(1387,20771479616315401206964439781539463174),(1388,62126568210477),(1389,262463237744567271133242507268),(1390,9408839338838534520873),(1393,97926828689898649003040838),(1394,15089733919008555704326),(1395,4612235519711716900941),(1396,468426593351049284),(1397,563003285440143392),(1398,1819524075560099884),(1399,1035911485299957784),(1404,468430990323638319),(1405,69823015288879),(1406,2576128490155799620174094440710188),(1407,107),(1408,131948576833633),(1411,14429913151),(1412,1639371844329447468),(1415,1010196854899879905402200621122),(1416,4685981958111478079561),(1417,37783470270965980770877486),(1418,572013783632502857),(1422,1765463832702156816),(1424,633893310382759229058416877628),(1425,14647043593583743614985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159410cc29d006d 0x2bc01b429f8dc2 0x15242a0829f077e 0x1b5c25b849515d2) (w 0x1b4437086cf01b2 0x2be012836106ce 0x11ec00e82dd0859 0xdc1f0829d0d12)) (q (w 0x107436586d9045a 0x1b5437083c9004a 0x2bc05586e30422 0x1b3c36880d90dbe) (w 0xfac1f9829e81b3 0x161436e851f085a 0x1b8436f80af01b2 0x1b8c36782110daa))) (q (q (w 0x1b2c36c83c90156 0x1b52012c0250da2 0xdbc00284af014e 0x1b4401286d3014a) (w 0x10ec3d940258dbe 0x106420b848f07c2 0x29e0d586d3004a 0xf7a055c4ff1161)) (q (w 0x20a434440af8206 0x100436886e1014e 0x8ec0ea40a7804a 0x19441c284e308c2) (w 0x17342eb85990bd2 0xd442d384af0322 0x15442a985fb054a 0x35c14e84d90a86)))) (q (q (q (w 0x15144f140d98846 0x36614e84d901b2 0x100436886cb0db2 0x29c36a86cf004a) (w 0x35c53d4025806e 0x21fc17183b70082 0xb741a880fb078e 0x15418140a78726)) (q (w 0x9601286e081f7 0x26fa081c4c312c1 0x4841ef41ab8886 0x1f438f412187ae) (w 0x2892108c0250106 0x225c573853b0556 0x153c40784f11342 0xa7e15e88aa845b))) (q (q (w 0x9a630e862504d1 0x99c27e842b06c9 0xb763e08036857b 0x1232191c0090916) (w 0x194410443379486 0xa5c2af86550bce 0x74207881e8413 0x1a4419b82090fba)) (q (w 0x15dc2ba84fd09fe 0x153c34d80090c82 0x82615383230d32 0x1a4a191ca330049) (w 0x13c416e42098412 0xa9c00482091162 0x16e41c386908413 0x2cc296852b0476))))) (q (q (q (q (w 0x1c0216ec69b0012 0xa5e14b88eb077e 0x64417c882f04d9 0xcde2e880d700aa) (w 0x82610482b90d49 0x63c1ff88b31461 0x9cc2a4825f04c2 0x205a1a8c4bb04de)) (q (w 0x8618e83170042 0xd86253860d0951 0x1d643c888750ee5 0x195446d891486cb) (w 0x207430c832d079a 0xdbe2a781670722 0x11921b8c83f0cfd 0x23221c0c0290866))) (q (q (w 0x2a1c8c71f0dce 0x12e400543cd897e 0xfce258800a87af 0xffe3c889ef0015) (w 0x9203fc07f0049 0xa1448141df83be 0x113c2248a3e885b 0xaa411e836a886b)) (q (w 0x28bc55382c70596 0x121604d86128877 0x722246c2ab0bf9 0x1434941818302) (w 0x1a040028674891f 0x24405b44a18cee 0x274440804b068a 0xeac360809b0b62)))) (q (q (q (w 0x2de4c586fe8097 0x119a259c01d0de1 0x3dc1f744b58626 0x10d621f843487df) (w 0x257203dc17700f5 0x161412844e382ee 0x139607f885e84a3 0x6aa19fc33f0cdd)) (q (w 0x212405241ab82ea 0x146e26887328a0b 0x207a296c9110149 0x87407844d189a2) (w 0x87627c86b281e3 0xc4208dc44b0235 0x153c2c943118816 0xaf617b82bc8aa3))) (q (q (w 0x2a217bc4df0a4d 0x34c01140a98146 0x34e12980248047 0x92129c2550049) (w 0x131c01242558996 0x13262648024898f 0x9212cc2590049 0x21c012424f849e)) (q (w 0x2160428024810f 0x92041c0830049 0xa04012407d80fa 0x6ce0d980248503) (w 0x920d8c1b10049 0x7340124197832e 0x75e0eb8024839b 0x920d7c1af0049)))))) (q (q (q (q (q (w 0x77401241db83b6 0x6e60dd81b8804b 0x2220eec1bb0999 0x6ec14140898376) (w 0xa0e269835e8377 0x196420e82fd0869 0xb3431e8ac508a2 0x194c19882d9030e)) (q (w 0x74a0c3c6450c96 0x12a2166c2a108da 0x12dc32242fd8362 0xd7e086813e8663) (w 0x2c330813f030d 0x4fe325810d0a4a 0x12bc19882fd0cc5 0x192c0c386610016))) (q (q (w 0x1c7c09f835f05b2 0x61c0dd899c827f 0x95408f42fd827e 0x19942d082fd0663) (w 0x129217ec653027e 0x168428486bf05b2 0xb662d084c90cb2 0x221a17ec2fd0c95)) (q (w 0x166c2ca89130f9e 0x1a432886bd0196 0x18e14e833300c6 0x199400286710ccd) (w 0x192c17e8661027e 0xbf601b813f8e3e 0x14a21ac8db0bdd 0x1194234835d003a)))) (q (q (q (w 0x11b60bd88ae86bb 0x92252c08b04b2 0x228a265c1b10992 0x6dc49f44cd8952) (w 0x65c01241b7835e 0x13c269c7eb04a6 0x1ce426684c300ae 0x13e362820f036e)) (q (w 0x6de08486c509a5 0x75c269c3fb05f9 0x21426940318062 0xa4c10b41d78502) (w 0x1d2c16d803508f6 0x1fac12984e90912 0x42401881d70d46 0x129c1bc8307036e))) (q (q (w 0x228c26684c3006e 0x6de3628739041e 0x2a020ebc28114dd 0x5ec2fa814b0682) (w 0x11ec1e28293076a 0x1e0439082db006a 0x1a0c3b4810d03d6 0x100439c874b0a06)) (q (w 0xa4e28182d6842f 0x13d412182c30d5d 0xc3c2958531023a 0xf143c582df0616) (w 0xd5c1da84dd09ce 0xd041d380910bea 0x140c34187690e42 0x7ac17a83030802))))) (q (q (q (q (w 0xb5e1768781021a 0x20c329843f015d 0x11ac1ef430780fa 0xc3e47283de8617) (w 0x1b410281ad0b99 0x6b62a4868f04de 0x1644235c26100d9 0x6b44e544cd8b9e)) (q (w 0x1941bf84cd0bb6 0x1e04390811d00d6 0x2f20d6c10d03d6 0x2d41ee83070616) (w 0x10fc0c480d3011e 0x57c0b287690212 0x122c1a386c5035a 0x1b20d6c5030d06))) (q (q (w 0x65c0ed43079576 0x34c04180bc8617 0x13c0db408d811a 0x11da0dbc1b1009f) (w 0x274a1eec9c30572 0x11de2348467084e 0x109c22c86f90b71 0x7ea269c54f081a)) (q (w 0x1cf20fdc253049e 0x182c231424f887e 0xcd6279833489eb 0x1874305838715c5) (w 0x1ac0328b230b3e 0x1d6c0e9875c89e7 0xbe01780888a13 0x97c544802704dd)))) (q (q (q (w 0x173c2f180278532 0x6bc085827c8a4b 0x149e14d8ad88217 0x14ae02080450231) (w 0x1c7a012c2330049 0x57409c813b10c2 0xd0c312413b82b2 0x63411e88948a63)) (q (w 0x51c299455983fa 0x288c268414789e2 0x2c5404c8a470ff2 0x2c2a7872d05e2) (w 0x1d84385822d057a 0x14ce3b389d70ed2 0x157e0d882811551 0x1cfa2b8c5330ebe))) (q (q (w 0x15de0fe851b079a 0x5ac46b841d0c71 0xecc20384c30cfa 0x1adc2bb873f0016) (w 0xd342a882a90ad6 0x153c14e85650fe2 0xdc3e080f5036a 0x1d9c3b485710e16)) (q (w 0xa1a0dac5330ebe 0x271428c42878502 0x6d43b582870ece 0x146614c8700836b) (w 0x137c54481bf0659 0x11342db41bf88aa 0x137c0df861d0002 0x11360d8827a837f))))))) (q (q (q (q (q (q (w 0x293a299c34d0a35 0x169c2b28b1303aa 0x12a20eac29d106a 0x24da2b8c1b1098e) (w 0xaac055457780fa 0xbee21282fa8157 0xbf22c8c43d0afd 0x4600d80170022)) (q (w 0x1c4200bc37b02ad 0x1e542a583b90e2a 0x1fc042813e8037 0x114415c851682af) (w 0x167e22883d88b27 0x253c19b85d11021 0xcde05985b90bce 0x2c20580d90e55))) (q (q (w 0x169e0da874e81b3 0x1cf22d5c4510c0d 0x2c22dbc70701b2 0x1d04178811313fe) (w 0x2c39487030d26 0x2c042ff83470b6e 0x27540ec856113aa 0x82058c037050e)) (q (w 0x14da010c0cf077e 0x3f413c41138402 0xd7229bc2b90502 0x7dc1aec29d0816) (w 0x7de01b810d0012 0x158614080871195 0x23cc05a84e3061d 0x1c24129856b0d06)))) (q (q (q (w 0xc3e1af828101fa 0x176e0c885d10c99 0x185c15289cf1612 0xc3c14e87e90816) (w 0x147407e870903fa 0xd1a187c28106be 0x434004830f01b2 0x57c0b3803715fe)) (q (w 0x228a06cc0b103ee 0x7de01b84af0bf6 0x187c00840d981b2 0x4242cf430f8672) (w 0xd7c2db834686bf 0x36400583e71472 0x15b206cc1f7006e 0x134437b41f787da))) (q (q (w 0x1aec098815312d2 0xd7e25b82f10b5a 0x57c0b385610ce9 0xdc381874306be) (w 0x14dc1f1873d0e96 0x1ca43a080b10a3a 0x247c3fb43ed81b2 0x58c037841d01c2)) (q (w 0x14942f8416390ba 0x20242d6821b049a 0x58c01b8165100e 0x1d0c058851d0e96) (w 0x12dc1f6869307ce 0x58e06c87290e82 0x181412e86ef00a5 0xcb430e82830caa))))) (q (q (q (q (w 0x1d2c0a986bb12d2 0x1cf417889ff0262 0xfb4349816502c6 0x1d0c3818741096e) (w 0x14742b580d90e52 0x48c0cc40538162 0xcc43b440d982ae 0x1cfc1438697006e)) (q (w 0x2a5a029c0b100a6 0x10403a40b18502 0xa5c294831d062e 0x149419b85a51486) (w 0x20242d6823b0496 0xa743aa86170012 0x11144a440418a3e 0x4c6029807582f2))) (q (q (w 0xb5c08482b9061d 0xbd41768303042e 0x1a8c0d681eb0526 0x27540988aff08ae) (w 0x54e1a3877500a6 0x13842a48853066d 0x1d5428c85a304de 0xbd406d4163853a)) (q (w 0x138423f8569066a 0xbd403041ad90ce 0xcdc2928a0b0b8e 0xbd456b4061853a) (w 0x214c11182dd0a92 0x33c0d6806103d2 0xa743aa868d02c6 0x149458e40618a3e)))) (q (q (q (w 0x2a7c293824b0476 0x1a7c020820900c2 0x1f62020c29d0c2e 0x175c2f48651129e) (w 0x81c2a481910b9a 0x15741378273081e 0x10406a88270b46 0xa743aa86170d1a)) (q (w 0x8ec27d852e8083 0x17342f48599070e 0x168c13982070322 0x1a6428f80d506fe) (w 0xa743aa868d0ee2 0x115c21e804080c3 0x149c11d83368083 0x3541bf8163153e))) (q (q (w 0x1043ab86950a3e 0xa7430b875500c2 0x14c00281530c66 0x1064ea81310d1a) (w 0xc340bc81570161 0x1439584570f72 0x2cc17c849480c3 0x81c33585490862)) (q (w 0x168c1378273081e 0x3541bf882708f6 0x1bfc30b80610d22 0x275414e87550e6a) (w 0x14c02087390e5e 0x18621e85168083 0x182020c041006d 0xa9c0ba80618212)))))) (q (q (q (q (q (w 0x2c63a387630cea 0xb1c0af82b900c1 0x18631486930162 0x184058c29d0e95) (w 0x1860298041006e 0x1bf2059c0750d25 0x1594200847d0236 0x111415c817508fe)) (q (w 0x1d8c1f286750e96 0xbc44ea80b3021a 0x1ca43a387410e7a 0x18402980370162) (w 0x176c3ec40418082 0x2c626785a280c3 0x161438d81550021 0x46e04f80108167))) (q (q (w 0x4c6008850f0af5 0xbf20a9c43d0c45 0x3e00c800f002a 0x120c20b839f08e9) (w 0x16140b7876d0efe 0x10200ac3e5088a 0x69a00cc05302a6 0xa1c00a41538442)) (q (w 0x5602980410032 0x1b200cc24b0731 0xf14204802b1272 0x146c2d140418786) (w 0x1ba400840538a32 0x24620aac171059e 0x58e28c826f15f2 0x2ec048809f08e9)))) (q (q (q (w 0x1d3a0b8c175017a 0x1a5a0bac75f07e6 0x6c40eb41ad8b4e 0x7ae2fd86a283d3) (w 0x85e00a84c703d2 0x5410b81e90d2d 0x28ec0c58024842f 0x64075807906a6)) (q (w 0x17fc011803d00ba 0x8c26685a50b66 0x47408b803d0d1a 0x13bc06a810d0792) (w 0x540d884c7094e 0x66415820f02ca 0x131c00c811f0ed1 0x7aa00cc217002a))) (q (q (w 0xd8402b827b0502 0x6b40d884c70952 0x1e64158346804b 0x1cb43a786b50ec9) (w 0x5400c802500f2 0x5408483dc8033 0xd8200cc019087a 0x6c426384a903c2)) (q (w 0x171200cc019002a 0x6400a80258362 0x1e6508869e8033 0x2f200cc019006d) (w 0x7860b6808f01a6 0x6cc03e8107151d 0xa045594107860a 0x27020d9c0150362))))) (q (q (q (q (w 0x9c1b541eb8aee 0xcf42d6823b0bae 0x9e14e81650b2e 0xd1c01381b30d25) (w 0x1c0c3a181d90e7a 0x6ce00c87470e7e 0x1814308826305c5 0x6ca107c3930c3a)) (q (w 0x9ea0d9c015004a 0x131c254836100ae 0x6cc14086290362 0x6c435c4057802a) (w 0x11d211dc015042f 0x56c04f81f1134a 0x3fc16c8083029a 0xf944d48275020a))) (q (q (w 0x1d8c33a817b0ad6 0xae40d98445053a 0x15c349874b0476 0x160400c80150e8e) (w 0x6601b80150366 0x246202bc1a30205 0xf343e3875110a6 0xf5c3ab414d897e)) (q (w 0x15042a9814d0ee2 0xa942b2818d09ae 0x7641a3840b053a 0x5d20a6c0190ad6) (w 0x162c0a687650b56 0x5bc0848592829b 0x57c4a4415b829a 0x143ab80191002)))) (q (q (q (w 0x5341a3829d088a 0x58c3e341b382b6 0x3545468347053a 0x1d4c2b581b30d2a) (w 0x143ab84a30972 0x53600c815b029a 0x1aba0adc1771265 0xefc0de41b380aa)) (q (w 0x154c26c41bd84da 0x18a40ec423b8532 0xa4e0dd892a8497 0x892125c0190496) (w 0x91c3e382a710d2 0xf3425f874f0816 0x89612583470032 0x1fb414cc49f10a1))) (q (q (w 0xa743ea82db04fe 0x1a1c0b842d78572 0x26b44d583830942 0x52c10589f9097e) (w 0x11d404b82d70192 0x56409c828903e2 0x57405086390e56 0x3d40a683470572)) (q (w 0x8942228173001e 0xce41258019079a 0xae407a822502e6 0x1fb414c827682e3) (w 0x2a7c3ea82a705b6 0x3542228347053a 0x91c0b886950376 0x53400c83cd044a)))))))) (q (q (q (q (q (q (q (w 0x130c39a414d8496 0x92c0a687570016 0x26b20a6c0370032 0x1cc1c3831b06c6) (w 0x5ce0a6874a82e3 0x150c1dd81950f0d 0x107c1e783d3003e 0x3e63a180e101f2)) (q (w 0x91c48684ef0af9 0x1cfc3a3858b0e52 0x8960a682b90032 0x13ac2d082e506ad) (w 0x55437e809b08e6 0x19d404782751082 0x1ca405082490c72 0x5341258747001e))) (q (q (w 0x56409c815d059e 0x894222894901ea 0x1a4c222857f0032 0x1f1c153880902be) (w 0x5cc0a68747044a 0x3423e40a18032 0x10042d080c90ade 0x75408280ff0a32)) (q (w 0x87c13a89a91232 0x43425f884b07ca 0xa9c404815f051e 0x19d422287290f8e) (w 0x1d0c2b5880902c2 0x1cf411281730e06 0x28400c87470496 0x5343a38247029a)))) (q (q (q (w 0x1af2006c0370032 0xda050c00114ea 0x130c39c41058f8e 0xdec1f7414d8032) (w 0x5ac0ae83dd02e7 0x15ac47986a301fa 0x23f439c41d5868e 0x1da40ea80d502ca)) (q (w 0xa8a112c019054e 0x8140c985d10bee 0xd1c35c819d0386 0x5942cb88ef050a) (w 0x7543b4814d0032 0x163a0a6c2a7044a 0x2464324821f0206 0x1fa40c68b0906d2))) (q (q (w 0x20d41e082a5052e 0x35c067882b0012 0x2bfc14e840b10b2 0x3428e856b0327) (w 0x58a102c14d0032 0x5cc0dd85670ab2 0x57c0ae88ff0ebe 0xa9c007856b0596)) (q (w 0x53400c8761053a 0x2714102810908a2 0x6b20b1c2050032 0x8140b1874f142a) (w 0x146a0a6c037029a 0x2c242b441638696 0x146a0d6c40b139e 0x8162b28563081e))))) (q (q (q (q (w 0xa9c222876d0165 0x2ce0a6800d0b0a 0x8643b48aad03a9 0x53615c80b3058a) (w 0x3b210cc2190589 0x16142c8421f80ce 0x534112c2b9001a 0x2ce0598219068e)) (q (w 0x8ec3f48163139d 0x250c0ea414d853a 0x5940ea41638032 0x7540b1873883ab) (w 0x5cc0ae42198ed2 0x5ce22880fd02ee 0x13440e082ed0631 0x23ac14b8a89069a))) (q (q (w 0x1d54346823d1486 0x15042c4423b853a 0x8ec2f382050366 0x185c346823d046a) (w 0x103c02941b3853a 0x1d7c0d9872c8477 0x8f411a851d029a 0x53415c8218829b)) (q (w 0x640598aff001a 0x6ce07083d8829b 0x14fa0a6c14d006d 0x2bac234839b070a) (w 0x18ac32481ad0586 0x23ac2f5859906d6 0x5320d6c9730816 0x6b20a6c0191122)))) (q (q (q (w 0x2a940d6c245046a 0x6b210cc40b11d2 0x58a0d6c40b11d2 0x1ce401b82b903aa) (w 0x2cc10c81638ed2 0x756006851d0032 0x7040338a8915b5 0x50606781410632)) (q (w 0x185c0a0823b10b1 0xdc39682e9053a 0x1d8438584c50bba 0x2cc28e823d046a) (w 0x7540a6800d02c6 0x75439641418032 0x50600c81410986 0x2874098414d844a))) (q (q (w 0x128421b817b0b0a 0x2cc00c8245029a 0x5042228141001a 0x21b40b986748167) (w 0x643a58037053a 0x2cc39f82b90166 0x234c1f381b28263 0x1cfc34981650032)) (q (w 0x2cc09887290166 0x4c6059856b1252 0x4e405e8081027d 0x25c1d484290136) (w 0xacc0ae888102b2 0x4fe0b680f502aa 0x165c498823500c5 0x19d409f869302ca)))))) (q (q (q (q (q (w 0x1474007829d10da 0x1cf43818743001a 0x64098873f0e96 0x18e01b82b90166) (w 0x1d2a0a0c0f502a9 0x12cc170414d8166 0x55614e835f08ce 0x3e41ea81b91385)) (q (w 0x24d40aa81650d26 0x5b41a083a90122 0x112c22986750022 0x3428e829d10da) (w 0x10743a087030e86 0x1cfc39e8063029a 0xdc09880b30032 0x3e6006814300c7))) (q (q (w 0x18c228845300b1 0x188c02cc0f9001a 0x1e0c02c8445001a 0x11e200cc0b30032) (w 0x20c2d0405980de 0x34c468406380fa 0x7942688a7e80df 0x1cc0e888fc8107)) (q (w 0x3e605a8ac48167 0x189a098c1771361 0x1ffc3a58793071e 0x50e507878b0032) (w 0xaa43ee84d30ffd 0x1d343a187470486 0xa741ae82cb058e 0x241f480190286)))) (q (q (q (w 0x37406f86588287 0xf240be874c829b 0x55600c83eb06b2 0x283c0aa84090c4d) (w 0x58e3ff839308d2 0x5f618f834d0c4d 0x5540b181b39126 0x243ff8469141e)) (q (w 0x1a8a0aac1e90726 0x55434984690816 0x3c455341558726 0x293457682c70592) (w 0x1864234802102c7 0xd644638029065a 0x643c687710ef2 0x21c0f088808383))) (q (q (w 0x3dc0e0838306e2 0x61a0e0c00f083a 0x304054809f0a0e 0x3c0bb8019089e) (w 0x119c200838306e2 0x1a7c0f481c108ca 0x4400481550e8e 0x1cc431340a98286)) (q (w 0x50e39a80190e76 0xe3c0a1858d08c9 0x18640f141438e6a 0x2a40a1872882ab) (w 0x21bc3c940a98012 0x1d340e0c3930287 0xd4a0e8c0190f1a 0x8c0898b230322))))) (q (q (q (q (w 0x4743e489270bae 0xe4c06a838f08ee 0x1762089c7ff105a 0x219c269837d00ca) (w 0x20b41c9874b0a9e 0x20143ff83eb083a 0x6ca0eac3c90226 0x44c3ff8805105a)) (q (w 0x2c040ea41b38792 0xd4a0eac0a903a2 0x249c2e88b2300a2 0xc4c11f40518046) (w 0x89623383850433 0x1f24011806500a2 0xc9c014823b823a 0x7440ea87470e32))) (q (q (w 0x2a4580810d0792 0x1cec37f862683a3 0x119a0eac7350032 0xf40ea881313f6) (w 0xe3c463811d0046 0x1cec39a80d50f32 0x2c0400c87290dfe 0x702054c0a903a2)) (q (w 0x70600c874d0032 0x7043ff8b010c4d 0x74600480a90682 0x643c6877902c5) (w 0x7540f4877083ab 0x249434f84690042 0x244638427065a 0xd0400c878d0ef2)))) (q (q (q (w 0x21c0f0818883ab 0x10740ea838306e2 0x1e2a0eac00f0d3e 0x1d1c0ea84650816) (w 0x83a0e8c0a903a2 0x109c2458101003e 0xfac0e081b30226 0x20b43ff8805083a)) (q (w 0xf9c05483410792 0x7445808457021a 0xc9c11d401f801e 0x7c3a387190f1a) (w 0xf240e8810d1602 0x7e05483410032 0x1cc437f83410c4d 0x40600c873b0e6a))) (q (q (w 0x404233838902a9 0x1cc439d8735118e 0x6400f87290dfe 0x50a00fc0a90682) (w 0xfa400840a98032 0x4c405d8381013e 0x1a14043817704b2 0xe0c1ca838508b2)) (q (w 0x643c283c90152 0xe1418887928153 0x2a42338465072a 0x643c2874d0d4a) (w 0x2a6004801f0a3a 0x8e403685450869 0xa5429a82df0592 0x293422382e315da))))))) (q (q (q (q (q (q (w 0x231c196802102c6 0x61a080c4690052 0x1844080411381be 0xf2449389250ba2) (w 0x109c01480090a3a 0x64440a413195fe 0xa0454d4155949a 0x55a0bbc16b02c7)) (q (w 0x55406481770332 0x249c07d80010ba2 0x4c422c84270052 0x61a098caff0012) (w 0xec0c48a45011a 0x116433480fb02da 0xf240808383072a 0x17444928427083a))) (q (q (w 0x2434d89270c22 0x4c41f3800f0052 0x2a400f851d08ae 0x2bb446f82c88203) (w 0x1b6a098c6191236 0x15142a483ad05ea 0x5fc1df81ff04da 0x4c414d8a4d0596)) (q (w 0x186432d832d08ca 0xa44638467070a 0x64080884d0263 0x2a4004801f0a3a) (w 0x23ec1b784348203 0x5562a788090b5a 0x2fe2ca80bf00d9 0x1d2a05dc11b0175)))) (q (q (q (w 0x2408dc51d02aa 0x46a0aac4270e86 0x55423383850e86 0x7c00480a90202) (w 0x2a61c28142803f 0x100c1e284330969 0x1e1405485f905a6 0x35434680190792)) (q (w 0x2a6032806b0052 0xf243e48aff00a1 0x35408e80290d1a 0x144426822480a3) (w 0x47403580650152 0xa600c80d50052 0x1d3438187430fb5 0x2ea028c0290032))) (q (q (w 0x1d2a054c16d1362 0x7e00f802900a2 0x1ce2014c7db0e95 0x7c39486ff06ba) (w 0x27406980b4803f 0x26c08581af00b6 0xa040b1814d020e 0x146007808701ee)) (q (w 0x26c405483a30021 0x144342405b84b2 0x64352815f02ce 0x58c06e818680a3) (w 0x3c140808709c6 0x2ec08387748177 0xa043c5868314e2 0x190c0b3815f01ee))))) (q (q (q (q (w 0xa0413c410188b6 0x6bc05d867a8217 0x1ff40ed411b8362 0x46c1fd815702c6) (w 0x15e40fd81fd10fa 0xa9c157809d1086 0x40407b82810216 0x116c201840911ee)) (q (w 0x3c0b3800902be 0xc0c01d81868203 0x3c06480dd01be 0x58c06c812c8077) (w 0x57c07b803b0502 0x1a8c57f810107f2 0xee00f80510c86 0x14600780dd0225))) (q (q (w 0x2ec04e809b00dd 0x3c04380f70216 0x1a440af81670ce6 0x7c0b2801f0076) (w 0x34c0f581628077 0x19d404e8087011e 0x42c007815f02ce 0xec00f869301fa)) (q (w 0x15e200fc01f02ca 0x14201dc573104a 0xa0413d8163035e 0x55c028885e80df) (w 0x5ac07b806f00fe 0x6c42fd804e80a3 0x7c257805115de 0xf1418a8040809f)))) (q (q (q (w 0x22fc1db80c306a6 0x45c08e803d0046 0xf2400f81650d1a 0xa2011c04f01aa) (w 0x7a434987030e86 0x12dc3a080190e9a 0x7e00f80230e52 0x640ee85fb0f25)) (q (w 0xe4c5304023803e 0x1ce43ba878b09e2 0x8c3218023003e 0x26b450c87c68047) (w 0x1e4c20581cf069e 0x1e341c98aff003e 0x1c32014c0190e76 0x3ec2778067048e))) (q (q (w 0x29c21089271442 0xe4c24583f908c2 0x1024010822e807b 0x13dc01e89d30806) (w 0x190c1c98a6114ce 0xf2457f801f016e 0x1e2a011c0290046 0x8e01480230c86)) (q (w 0x8c01ec6430e71 0x8454640238052 0x16c422788ac8053 0x5b408483a3013e) (w 0x64c54f4041801e 0x147457f8793035a 0x13e011801f0032 0x109c22d843b13a5)))))) (q (q (q (q (q (w 0x21f401489d280a3 0xa6204840309fa 0xafc2a281bd11c1 0xa42bc85730076) (w 0x14409888f708be 0xc0c16180568053 0xbd4076406f87fa 0x4a402e831d0636)) (q (w 0x7d4234806f0192 0x117421d832c80df 0xc6a043c4210716 0x482053c317043e) (w 0x21c03780a705d2 0xfe40fa841d0842 0x244c02b80fa80df 0x16fa05dc6190c3a))) (q (q (w 0xb04099805701f6 0xed42aa87d307ee 0x23dc230838b0176 0x7d41fc806f0262) (w 0x312014c16b0052 0x151408180ed01d2 0x2b4c17185b90442 0x4dc546803b075a)) (q (w 0x8432d89130c1e 0x18642f985c30b76 0x23dc204840313a6 0x2bfc028813108be) (w 0x3a409b89cc80df 0x19c2ce85c10b2a 0x17ac2f382df077a 0xd8c28083170636)))) (q (q (q (w 0x2ee57f8a8d0076 0xaac15f805514ed 0xebc11582ef0a8a 0x2ec1df8021062e) (w 0x4c447b845f00de 0x2bfc201840900a2 0x21c49680a680a3 0x15607e841d0842)) (q (w 0x67c0e4818d1235 0x244c07d810300ce 0x19e47b86190c3a 0xb04189818d0391) (w 0x15543e988c51036 0x4c4230838b00ce 0x1440fa83f900aa 0x2bfc00f80b70052))) (q (q (w 0x13c011851d0792 0x1a8a011c0fd021a 0x13c01186430b06 0xf439d4023803e) (w 0x180a011c0230032 0xd3427b874b1042 0x1d1c1c98a67135a 0x146a014c74d0e86)) (q (w 0x1dec28d403d9296 0xa9c1548901033a 0x1e6a027c54f0fe2 0x10342a8804f0f2e) (w 0xa428e874b053a 0x1d34394801f016e 0x2432014c0190046 0xeba027c4f9046e))))) (q (q (q (q (w 0x63c268860904c6 0x29fc3e78a890c9e 0x1014206854f03ca 0x1560d887ba80a3) (w 0x22c04782b10275 0x5b402d4067801e 0x1e3c205874880b7 0x21e0fb841280df)) (q (w 0x5e09e80171589 0x5b422480f90311 0xb7c030408b801e 0xe841d3801080c3) (w 0x2d40578062814f 0x3c0c480d303c2 0x2be281868080c7 0x42402580410959))) (q (q (w 0x22205ac16f087e 0x11b426280bb855a 0x23c05a84e90136 0xeac0c485b104ae) (w 0x5bc39b85030d02 0x1a840378767087e 0x26e00781bb0e92 0x2d634082f305d5)) (q (w 0x5bc24087370a06 0x100404d8587087e 0x1a843a4806f0ece 0x1f417e409b8ad6) (w 0x62400981e1011a 0x10fc1d5800f0082 0x2bc39b401382de 0x1bc3b3801300fb)))) (q (q (q (w 0x4e35087490136 0x84c0c1829d08f5 0xc417e81390292 0x6c40f0808d011e) (w 0x13241d5843f0312 0x5bc03e8013020e 0x1e3c200806f0ece 0x3c04d86a10e92)) (q (w 0x12043b180b48027 0x1d9c200843f02de 0x1e3c14e86a100de 0x15ac00985870f12) (w 0x16143b680108027 0x1e4203ec16f04a2 0x18a046c0130526 0x1a843b1868105d6))) (q (q (w 0x1e3c14e878902de 0x85c21e82f300fa 0x4c3c88401011a 0x1d9c3df806f0ece) (w 0xa84389401380de 0x1f6356874c80df 0x23617682f506e5 0x7ca04dc02b04c5)) (q (w 0x1f7c3c740af85be 0x30e1bd8ac4816b 0x272016c00f0059 0x3c31c409d801e) (w 0x34e00787ea818b 0x62206fc00f1101 0x3c11440e9801e 0x3de007813a81db))))))))) (q (q (q (q (q (q (q (q (w 0x3a2007c00f027d 0x209c3a440f9887e 0x3ee3c786a10026 0x2d2061c0c302b9) (w 0x55a05ac7910026 0x376097812d01ba 0xcac34082b902e5 0x3ec05a87370026)) (q (w 0x1efc07d40b58ece 0xfc205ac0b501f7 0x4c3c7829d03b2 0x1d242fd87668027) (w 0x2d605a84c50f1e 0x4a007c2b9001d 0x30a009c0fb016a 0x3c40e340b58212))) (q (q (w 0x68c24d40c38342 0x22c12b80de81f7 0x2a44523408b8892 0x24bc364834481fb) (w 0xf943b187670d02 0x161c20087491056 0x1e3c3508013053a 0xa742a785650f12)) (q (w 0xd5a080c7910f1e 0x1d2204bc09709d6 0x1a84081c78f1056 0x44e10588568217) (w 0x11f434087f505d5 0xa743c483e50ec6 0x5bc08084450802 0x1d2405286a1104e)))) (q (q (q (w 0x42c3b380130eb2 0x1a8408187668203 0x42e15a897a8207 0x27c24883e508f9) (w 0x37c0f088570422 0x4f404a86cc8237 0x22410a81450066 0x27c236828b005e)) (q (w 0xce12b8857011e 0x474044c0d50e91 0x84425241218d42 0x46a073c0ff01ce) (w 0x81c03040ff82de 0xa742d187d504e6 0x5143a480c900c3 0xa2c04880b902a2))) (q (q (w 0x39c07f8443068a 0x58434083ab04b2 0x40428e854f0242 0x1e3c35080130e6e) (w 0x1e4205cc10302de 0x40c08080b90396 0x296c2e5811c8173 0xeac0b7803281ff)) (q (w 0xce0b7804b117a 0xcc07080890231 0x1c7407f81610d02 0x1cdc08087590efa) (w 0x6ec08186a10026 0x72c08040338172 0xce01987910206 0x784073843901bd))))) (q (q (q (q (w 0x1cdc039805d00b6 0x1a840198ab90756 0x34a019c1010206 0x1fec3a4404b8362) (w 0x22620583f080b7 0x2e606088330721 0x5740ac807b0909 0xaa43f785b880f7)) (q (w 0x221454984f9020a 0x39e1c9854f10ce 0x25c207fc2810899 0x22405240818102) (w 0x22600987590e92 0x226044829d0f1d 0x40620e895b0e91 0x40e04482870065))) (q (q (w 0xae42bf841d00b5 0x2243c4878f0b16 0x3a02dc4570e6e 0x21b43408505083a) (w 0x1d24052829d0206 0x4c3ac80890066 0x1394040400f80b6 0xf5451583e30256)) (q (w 0x3d40a080910752 0x57c0b386810572 0x115c019805b001e 0x3da007c0130112) (w 0xb202dc095012e 0x18bc3b9402d827a 0x2740cb81df098e 0x28ac0d7827d054e)))) (q (q (q (w 0x4c3ac82810252 0x3d4007876702f2 0x48c27240898066 0x3d406e808902ae) (w 0x3c3b381790502 0x1d2044c7910066 0x22414080f500aa 0xcc00787670e6e)) (q (w 0x94c18540558f12 0x28ac0d7827d013a 0x154140816b0252 0x15601980f50066) (w 0x1fc09c8a2b018d 0xcc02a815701de 0xd1401686cc80ab 0x28ac092889c805b))) (q (q (w 0x1c3203ac7730066 0xe5c15b87730a26 0x1fe12384c100e2 0x1dcc1b284f1120d) (w 0xa42044c7910982 0x56c24081510226 0xb41d386c30122 0x6ac044848b00ea)) (q (w 0x3d42c3807f0d02 0x1543c4879102f2 0x3c3b380130e6e 0x10043ef402d8066) (w 0x1d640528791005a 0x120a016c7490026 0x1b241a2804905d6 0xb42c3807f0d02)))))) (q (q (q (q (q (w 0x1d9c019879102f2 0x1cdc02a8789001e 0x1a041cb8adc805b 0x2f2024c4450982) (w 0x20403380b90416 0x4e430f804905d6 0xae40bc844502b2 0x11cc355404981ea)) (q (w 0x25243c4804903e2 0x1260bc82b9088a 0xae40ae886b1385 0x1444386406781ea) (w 0x1a04038839700ce 0xf2c062804900f6 0x3d422282b91292 0x1cdc12381790982))) (q (q (w 0xcc0078767005a 0x812016c0550f12 0x248401c40498aa2 0x9f4049819b024e) (w 0x28c51581b905fa 0x30403882f110ca 0x3d40858443018a 0xcc007876702f2)) (q (w 0x1cdc02a87730976 0xb1201cc0130eb2 0xa741228039054e 0x1d240098759014a) (w 0x248402d403980aa 0xa2436683a509ce 0x15425d82f102f2 0xb400987590e6e)))) (q (q (q (w 0xcc07a800f0ece 0x19e55080a480b7 0x4c3ac81010e6d 0x16c01c837480f7) (w 0x19c07a807102f2 0x3c3b38033048a 0x1d2403d80130eb2 0x1aa43b9873700aa)) (q (w 0x1d643a480a5053a 0x11b201cc7910026 0x37c040808f04ae 0x20ec02dc0f50182) (w 0x1d6401987490766 0x1a0439b87730026 0xb400787670072 0x27c2d880de80cf))) (q (q (w 0x106414580f5068a 0x1a041d5806700f7 0x1d9c01681790072 0x52a01cc033001e) (w 0x14e43d6820d01da 0x131442284e900ea 0xcc07a848b02f2 0x3c3b3839f065e)) (q (w 0x11f401c802d0a16 0x131428680c5073e 0x1d9c0bc8039005a 0x19e01980f5001e) (w 0x57440c886b0951 0x131403382c5054e 0x3d41228039053a 0x4c0bc878f0d02))))) (q (q (q (q (w 0x3c3b38055005a 0x1e8c3b740558066 0xe420e8443098a 0x1d9c01680130f1e) (w 0x152009c791001e 0x1e3c14e80130d52 0x5442d840138f22 0xf5451586c30522)) (q (w 0x5e402d83450122 0x1d9c00983ab0066 0xeac03d802d001e 0x1d9c01681790026) (w 0xb2009c033001e 0x3c3b380130396 0x4e06a8060801f 0x16d2016c2a90a35))) (q (q (w 0x2b4427a4033962a 0x15611084988073 0x2652023c04708c5 0x109c2b9405b8402) (w 0x14ac18d406789ee 0xd24171407580ca 0x78c31384270c2a 0xe4c43189230ffe)) (q (w 0x1ee0b2800f105a 0x1c6403fc7db0f15 0x1fa03dcb0100f6 0x1ec25e87190ef2) (w 0x1f4431407b801e 0xc6a03dc07b0f1a 0x1ffa03ec2f500ca 0x3c278886302fa)))) (q (q (q (w 0xc843ed878b02ca 0x20600784b71602 0x234521860b05ed 0x1f2410d891915ca) (w 0x201c01388090a2a 0x1e4c14e85ad1056 0x59443187ff07d6 0x1e34392839300fa)) (q (w 0x1ec25b8b010102 0xb9c0744027801e 0x131c19180cd083a 0x19e4291816d110a) (w 0x20243b181d30466 0x6c43b58769053a 0x1e8a03dc0270eca 0xdac1e8832312de))) (q (q (w 0x154443382a90582 0x1f742a787c103a6 0x1d7c03d8769053a 0x1dac25e870b0ec2) (w 0x1ee00780270eca 0x7457380d50821 0x153c11688970f92 0x18c43b4829d0fba)) (q (w 0x12f4385876103c6 0x1f63b284f1001e 0xb0431d83d1085d 0x8b444b8603003a) (w 0x1f43b4829d1342 0x1d8438584bd00f6 0x3c01387650ed6 0x219c0338afc803b))))))) (q (q (q (q (q (q (w 0x1f0420684050aa2 0x1a8c14e87dd0a9e 0x1a5c34d869f0012 0x1a52013c01d0d4a) (w 0x1a940138b11003e 0x3c00e869f0d2e 0x91c03f878c803b 0x2c0405b81650166)) (q (w 0x9e007801d0986 0x1ee00780b70fb5 0x1cfa03ec0270ed1 0x1af203fc8fd01aa) (w 0x1544040c84b0086 0x130c08c8247053a 0x153c4338073016e 0x22600787650ec2))) (q (q (w 0x1f04048c8a71095 0x130c08481bb048e 0x24e3b2800f016e 0x18242cd80470389) (w 0xd3c2b285eb04d6 0x11e00780b70986 0x25611b8a5f0bf9 0x14640b8829d07b5)) (q (w 0x25413280b701aa 0x3c26180730a9e 0x43c07e8046812f 0xdb404480d10196) (w 0x1fc04b80930e9e 0x1d841328867016e 0x1cc3b2854f012a 0x106a03fc00f0986)))) (q (q (q (w 0xfac0468a4704ce 0x23f406a80cb008e 0x3c03980b700d2 0x2c540df40698a9e) (w 0x1d3c0ba836d13fe 0x1074034815f016a 0x268444b8717054e 0x25403f848b09e2)) (q (w 0x1f42a7886704ca 0x9c3b2876b0ec2 0x7405b84c300e6 0x1a63518027801e) (w 0x17ac171809b1511 0x109420586050c22 0x1ffc2348927124a 0x39a03ec3930d76))) (q (q (w 0x2dc14e87dd08b6 0x1f4007854f00ce 0x1a42a7886700ce 0x13c34d80b70986) (w 0x3c00e86970d4a 0x1a9440180270d3e 0x3c00e84c30d2e 0x1baa00ec0270d3e)) (q (w 0x72013c00301d6 0x86200ec00f001a 0x21a027c387071a 0x17342ea84870c62) (w 0x7d41e283490322 0x22fc1308353076e 0x3c25e80af00ea 0x1ac027406781aa))))) (q (q (q (q (w 0x474526806700ca 0x115c3a580d5022e 0x1d143d0404f803a 0xf141e382bf0586) (w 0x6a2033c0d508f6 0x131c0d880e903de 0x5843ba8683087e 0x1d6c390801d009e)) (q (w 0xc0419f8726809f 0x35403382e9060a 0x2cc21f874b158a 0x1dd43ad82470b0e) (w 0x2bfc02780b70f26 0x3c25e801d08ae 0x38c4b78884809f 0x182417b852306d6))) (q (q (w 0x202447d85510fba 0x219c14e86030fe2 0x1f342a640678a9e 0x9841a983b70322) (w 0x474032806b117e 0x153c43380d5022e 0x1d6346870280d3 0x13c03a806900cd)) (q (w 0x1f6263811e80d3 0x1a403fc7770e9a 0x1bf45904069809e 0x16d4127867507d2) (w 0xb0415483d109da 0x1f0411385870aa2 0x153c433829d02c2 0x13c03a84bd08ae)))) (q (q (q (w 0x1a40af800f003a 0x242034c04f00fe 0x42412387c70376 0x1a4027800f097a) (w 0x91c14e808080ff 0x3c05b84bd0232 0x25c39e408180e6 0x13c034807f0eba)) (q (w 0x98405f404f9472 0x10b42f385d11646 0x45c3e4806500d6 0x1f5a034c4f1023a) (w 0x12341c3838d0762 0x1fe25e82bb0556 0x3543e4805b00d1 0x12f422b807f0e96))) (q (q (w 0x1aba034c4f1001e 0x21e08e806500d6 0x3c53c86fb04e5 0xc84034801c8113) (w 0x1a6027800f097a 0x2463d287d104e5 0x24e24a8831092d 0x150413782bf0f51)) (q (w 0x12f429d80930a92 0x115c03f84f10127 0x3543a5409f801e 0x22204fc09f0147) (w 0x12f404f805b0146 0x3a04fc4f1001e 0x118a049c4f10126 0x2ce2cd80af85ea)))))) (q (q (q (q (q (w 0x35406880cb022a 0x12f42f586090126 0x24e278800f0a76 0x12f4190809f0039) (w 0x1a6034804f001e 0x1e4a02dc05b0111 0xa743e4406980d2 0x99c279831a8113)) (q (w 0x2b9c44b87b5011a 0x3c25e84f10a9e 0x19a046c0cb01aa 0x24a04fc08901aa) (w 0x27c2a788670156 0x24e00784bd0642 0x1d32044c7250111 0x24c044809f81aa))) (q (q (w 0x42400b80a68113 0x10fc0b0868500c6 0x1d74044815f0916 0x13c00e80690126) (w 0x1a617a80fa80c7 0x272202dc4f100b5 0x91c4d685d3071a 0x167432880eb06a6)) (q (w 0x1af421685eb06d6 0x1a4039811900b6 0x2dc03f84bd09e2 0x21da02dc00f08ae) (w 0x166c123853b131e 0x1fc02d80d10196 0x13c403480b708ae 0x743c9800f097a)))) (q (q (q (w 0x11a02dc063009e 0x344065808d07d6 0x219c04a80970102 0x2dc25e88970a9e) (w 0xd42023c00f00e6 0x3c05b806f053a 0x18c02d8047013e 0x2bfc027801d08ae)) (q (w 0x11c006800e808f 0xc72027c33b008f 0xca43e58b230a42 0x18c42f3809b0822) (w 0x2c30185510c12 0x3c319829d097a 0x98422084df09c2 0x168c211826f04e6))) (q (q (w 0x14641e48457053a 0x11c00e804f001e 0x18e52c89a280b7 0x19c113846f0fb9) (w 0x18c005829d0c06 0x1d0c2a7800f097a 0x110400784bd0016 0x13c1e4801d08ae)) (q (w 0x34007804700b6 0x44401c400d801e 0x1e2a023c0d10073 0x1f43a3404f801a) (w 0x13e0068771009e 0x1e2c2a7829d0091 0x1e34546874706fe 0x1d1a024c00f0032))))) (q (q (q (q (w 0x13c024805b81aa 0x4c3a34049801a 0x643c6878b0a9e 0x22c2027c00f001a) (w 0x136c43e85b90446 0x12dc15e8b150132 0x19e007851905e2 0x38405587bd0f19)) (q (w 0x46442c834d0a36 0x1cc54685190b46 0x1e2c0dd805b053a 0x360068049009e) (w 0x8c44c340498d46 0x131c191843f0352 0x1f0415381090362 0x1a5400c86a50092))) (q (q (w 0x3434c8009003a 0x3c00e848f001e 0x29c334404f801a 0x5c4d5829d1642) (w 0x1074084816f0b0e 0x122c00e8049112e 0x6435284f100f2 0x3434f800f0d2a)) (q (w 0xfcc3494017809e 0x5c007804f0d3e 0x29c5904017801a 0x5642c3813d053a) (w 0x8240bd8109087e 0x1a9402482490cd2 0x1a7c00e86950032 0x123c0068017001e)))) (q (q (q (w 0x36006800f003a 0x3c39f801f0e79 0x7600c8776802f 0x1d343b580230eb9) (w 0x12a024c00f0032 0xd4c0c584cb04a6 0x19403580e1117e 0x13e08e811700ba)) (q (w 0x16e007801f0ed1 0x5c06a8165009d 0x16c3a787070eea 0xb6c0f6404f801a) (w 0x17401882e90632 0x3a408381e107be 0x6c4264843f0212 0x1d2c28186830756))) (q (q (w 0x1d6c0278775001a 0x6dc451800e8063 0xc601884af001e 0xc2027c0190f25) (w 0x8c3a540318676 0x1d6c3b48023801e 0x16e00780310986 0x13a404780bb08d9)) (q (w 0x6ec34188bd04ae 0x1d2c42a80e10a06 0x343ad84c50d8e 0xcec018877500b6) (w 0x236c03b81c68063 0x153c009405b8a9e 0x1d040d889008027 0x4c03a87c1054e)))))))) (q (q (q (q (q (q (w 0x136c28d40698a3a 0x153c3f8834d0aa2 0x1cf2037c29d0fba 0x3428e801300d2) (w 0xd3401640698062 0x1fc43e0802d8fba 0x1cc166805b053a 0x147403484c3016e)) (q (w 0x3c018854f001a 0x154426d805280b7 0x1fc414e87dd069a 0x1f6c39f40698a9e) (w 0x1474009897f0c66 0x2a4452885b480ef 0x16b4300810f0a96 0xaa4037846f15da))) (q (q (w 0x1f741a686330f82 0x1be2a787f1053a 0x4c03b8457132e 0x2c03740778a3a) (w 0x1dc26180b700f6 0x3428e805b0c66 0x47a02dc031001e 0x7400c874d098a)) (q (w 0x16c018800d001e 0x3c41558aac8063 0xa54130830680b7 0x45c57f8087117e) (w 0x4740358065149a 0x3c25b805b02ca 0x2044476405b80ea 0x2c8c08c80eb0002)))) (q (q (q (w 0x1be2e8800f096e 0x1744037800308d5 0xc42f585e70b3a 0x16ec013806c8007) (w 0x69431a863f0b9e 0x155447088f1085e 0x15e42ba85450a82 0x16c25b84ff0556)) (q (w 0x2bfc001800f0062 0x3e43414003906e 0x7f43ad88b90ed2 0x1c84018805b0006) (w 0x166c59180ae8007 0x2ca013c5e70c12 0x2bb402c805b8c12 0x12dc16382cb0556))) (q (q (w 0xa341fa813480b3 0x178c12f88f70aae 0xb1412685f10b7a 0x12dc01385ea80df) (w 0x9c0788914804f 0x1d614a800f096e 0x9a001c0a30005 0x2bb2013c0ab11f6)) (q (w 0x58408a806f00b6 0x4c05584b7004e 0x1a406580d1053a 0x3e433a4027801e) (w 0x7f4120873d002e 0x2bfc0018013004e 0x4e006851d0062 0x45412f85ad034d))))) (q (q (q (q (w 0xb544d189a70932 0x1a400982d1000e 0x147457f80030156 0x3c01884b7001a) (w 0xc027800e8007 0x5e00c874c8027 0x9e3ae81cb0e9d 0x21642ae8061002d)) (q (w 0x3428e8013053a 0x5a009c00f0006 0xc009801781aa 0x13f43d54003801e) (w 0x109417d825d0f4e 0xbc426a89ff096e 0x1d2a009c00f162a 0x135425b800b00ce))) (q (q (w 0x162027c00f05e2 0x227a02cc00f00ea 0x7fc136854b0072 0x27fc02c829b0596) (w 0x135425b800b01a2 0x14c202cc00f05e2 0x1e9c18c831b0856 0x1640b0810f022a)) (q (w 0x147458a804f0026 0x3c17884d5096e 0x15242ea806c8027 0x394035825b0b36) (w 0x27fc25b8117023a 0x194231404f801e 0x17342ea858f0c12 0x227c021815280b3)))) (q (q (q (w 0x15242a58a030932 0x135425b819104e2 0x1262021c00f05e2 0xa842a48a0302a6) (w 0xc64015827304e2 0x135425b800100d6 0x6007851905e2 0x10c015c2a10161)) (q (w 0xbc428c800100b2 0x3c4ff84b70016 0x10e0b2804e8003 0x10c3b481cb0829) (w 0x6009800f0002 0xee41b380550505 0x1e9c44f88730a8e 0x3c4ff82f1096e))) (q (q (w 0x406880390087 0x2c178851d0026 0xbfa000c00f096e 0x17840d3865d09b6) (w 0x12642ad85190442 0x1c844c080631406 0x4192800705aa 0x147400182f109aa)) (q (w 0x3c01884b7001a 0x63453c8ac88003 0x15d42aa842e8007 0x18ec42584930076) (w 0x1af429a82bf0586 0xc47e82f505da 0x1cc06180b715fe 0x1e467800f096e)))))) (q (q (w 0x1af4137854911d9 0xe7437a81f48027 0x15c0fc859508c6 0x179c304862b0c62) (w 0x22e441b85350586 0x1c20d865f0686 0x30c00988cf11fa 0x1cc08c800315fe)) (w 0xa7400784b7016e 0x2dc57f80c30026 0x12dc00180730232 0x3801e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,684587279091826713),(1,2576143349365575092872170216562708),(2,123703179010133),(4,548888),(5,6980034645),(6,131951596478517),(7,983093),(8,14631420108),(10,140203168571432),(11,567520077059137557),(12,2089081),(13,144296839291685567187284862469377897078809),(14,126452293902438),(15,968340446848131112),(16,8295763047532366175352370523185173),(17,968342096585695285),(18,140203907670056),(19,1085485166396964950),(20,7932644944431133990965),(21,68723033874452),(22,314474553042911146495053250604),(23,684629066171596841),(24,684603223352713241),(25,172884213733461341402508058400873194733628),(26,1613965),(27,52),(30,2535578531971291479010751478612009),(32,132505581248657),(33,2555860939761960315943518015266838),(35,17281728722835416122069665393477345301),(36,1008875592743567413),(37,127005136961576),(38,1035951617474347095),(40,1416267479901456590495330038045893100382363689),(41,37783064275932384474791956),(45,8214633412140037117675958131818500),(65,309518863065059534166198542389),(66,84121834528808),(69,8892366591853251969169),(72,17613995097535270386615641046327132164),(76,4686036001855420047430),(78,1564844),(80,17614380478175136118235019674200121349),(82,8322211925),(84,8892312542607792283784),(85,69827377815599),(90,1035949974515859616),(91,8120721449),(96,122060555886739),(97,4685941425711475925000),(105,11544084630),(108,8006855286031663931432),(109,2535563671855190409825249164050436),(110,65288783381669163634696232),(113,69827377619015),(121,84122774044758),(124,123709487939729),(127,127003861893160),(163,55616122297514336965156934),(171,689131016530862120),(177,7932820611758059225128),(191,15089819494550180372486),(192,88859885123836129285840932),(194,26643054691),(202,563017030140936269),(215,11208286248),(216,15503515688),(218,123155570753623),(221,12416385065),(230,101716034101288),(233,69827377856572),(235,118208641310760),(243,118209849270335),(258,309521886191296826383117172780),(260,860271100101074968),(270,314474553079813667132507963450),(278,314474553079791146386464628802),(298,16175145000),(308,1248986028123200653214962993826795935578472464),(320,12416393256),(327,563012079385419817),(328,990886486760128652),(335,172883715394672237984342038447637311897644),(350,572025879065714767),(358,38388006927186405009727496),(388,21104029996760115457125443911306281032),(392,2535578531065224425210870703341584),(400,1080933736537448515),(401,15973802024),(406,15053020595190753755202),(409,123615875086331373792002073),(419,1753212),(423,68725651234869),(426,468430991934496847),(429,572025878663061551),(443,549493036447866899),(488,4686036006805034360880),(511,1144040757645729877),(525,4464472393944773500953),(529,68725651185684),(544,1144038014772559993),(554,309519165997544756919495245870),(568,7674638256168252833927),(583,1013393487162957848),(590,3837386691974577856580),(597,8560329672983143260247),(612,132506789404712),(618,544994385696727110),(620,563017030140862524),(621,572025875709927444),(644,1144031960344739900),(662,504453191883726920),(665,4132561616001506328620),(669,8523726907),(670,53330475188249),(680,69827377463343),(687,15503401000),(696,15503769640),(717,1823994134176776196),(723,123159664861280),(724,382845004546236437),(726,68723033874464),(727,828746454143139861),(732,262470492037476332793191841836),(740,3318049),(754,1008890439170834528),(755,1783483730447679532),(757,1819512527466643500),(758,51133398310982),(765,1044903839536947253),(769,14905541237437054664757),(779,46733271146501),(780,14942340130748496445506),(786,2271892347914856037619194541916176),(790,314474553042897657137050665020),(793,8389484597),(795,1841985443277717510),(801,572025878663045173),(830,572025877991931983),(837,53332153114644),(838,5704802357),(865,1013422626436186257),(889,563017029201076269),(903,2576175536713659888931101622157374),(913,2535563671855448907461402672087084),(938,68725584339004),(957,38388006927186405009727526),(974,51682885672982),(975,3800421132488487018521),(983,51682885394454),(986,262472306053458114634320543810),(988,977365238222078024),(991,15101255833),(992,4686036000755170132021),(994,2875675),(995,563012079989465129),(1006,69827377725500),(1008,7969822190145161461893),(1011,572010484829143110),(1016,68727664902197),(1017,572010484829167686),(1024,62126433837088),(1051,3959857172),(1067,7674638263316085088398),(1090,69827377872990),(1099,572025879736934494),(1109,314473646016437503046470615084),(1116,40133852299281),(1147,8523595835),(1150,328785314934104084),(1152,14429962406),(1194,455600322464023716252833472585),(1243,752158315597078536),(1268,572025879535558743),(1286,311992929976338370547801489474),(1289,563017029335531597),(1329,572025878663061566),(1349,963883583310864535),(1380,3837251556495415607321),(1405,69823015288879),(1407,107),(1411,14429913151),(1415,1010196854899879905402200621122),(1418,572013783632502857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516497 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x11c40a7802f0d85 0x215c0548011016a 0x22c21f8257011e 0x1dac1d580f90082) (w 0x59401380190d0a 0x57c07080031172 0x3428e88fd0232 0x1cc00780310916)) (q (w 0x16c2f540038002 0x1cc00780b7096e 0x1e06580d101aa 0xfd421787c50269) (w 0x14ec29e828d09fa 0x97c47b82a90aae 0x8f45644011852a 0x2bfc0088007031a))) (q (q (w 0x1cc00784b70186 0xc00780170196 0xcca001c0010062 0x1094196862502c2) (w 0xd0c00d851d162a 0x106c1aa80b70f3e 0x3c17884d5096e 0x17b4211874a800f)) (q (w 0x2c47e845d141a 0xd543cf83430036 0xbc426a84b70836 0x11c00780b7000e) (w 0xbc400580070086 0x12dc00080b70006 0x3428e800f0062 0xe2a8802c8003)))) (q (q (q (w 0x1e0fe81090095 0xaac15485330fe1 0x153c14e87dd0f82 0x34004851d0d46) (w 0x400780190d4a 0x434c8695000e 0x12ac2478696800f 0x3434c84c90362)) (q (w 0x1e00780070002 0x1a6400380250d49 0x1a8a003c001001a 0x1d5414f40118002) (w 0x1f743f8834d0d26 0x2ac2a7829d0027 0x24006851d0022 0x6435280070d36))) (q (q (w 0x122200bc001001e 0x9e40e68291006a 0x954084815f1202 0x137410180c90596) (w 0x74c26d82090802 0x7f414d86a30fba 0x1a5400c86a5002e 0x5e0078001001a)) (q (w 0x400dc00b0d25 0x3c00384b7002e 0x153c37987e6800f 0x2c15e8032802f) (w 0x9614e800f096e 0x6ec14e8b070c59 0x1a6c004800d0a3a 0x643528011000e))))) (q (q (q (q (w 0xd3a013c001001e 0xb600784c300a2 0x147414e80ab0025 0x9c34d8009001a) (w 0x6435280110a9e 0x36000800f0d2a 0x1dec0ce82091201 0x64352800d0022)) (q (w 0x1c26180010d2a 0xc0e9400d801e 0x130c00d40038c5a 0x4006800f000e) (w 0xd6c01685ea8003 0x1e00784c30016 0x20c03880c30b71 0x3c261809904d2))) (q (q (w 0xaf404c8619000e 0x3c261800b162a 0x1c4134400785e2 0x26400382cd002e) (w 0x130c0058b15057a 0x1cea003c2f1001e 0x274480400d8032 0x1cac05287288023)) (q (w 0x5e00087388027 0x6e00780010019 0x8b2013c40d161d 0x12c428e86330642) (w 0x4394402d801e 0x1544048402f81aa 0xa7430b802b15fe 0x5c01780010e52)))) (q (q (q (w 0x360078001001a 0x1c8c25f824707a1 0x2bfc41b855100a6 0x1a34211840f0056) (w 0x1ca414e800f01aa 0x3600b800d0002 0x6a00bc02b00a5 0x4348400d801a)) (q (w 0x2a2c07f4001801a 0x6e2af8000801b 0xa040f387c10ee9 0x74000810d0012) (w 0x2143f0401d801e 0x414080dd01e6 0x7400d87508057 0x34000401d8036))) (q (q (w 0xf242b8832306f2 0x1340da400d803a 0x3c00e800d0002 0x1a2c2d4879c801b) (w 0x1d3200ec7f3084a 0x3c00d801507fe 0xc600e8740805f 0xc44aa801d0e51)) (q (w 0x4140800f0036 0x94394401d805e 0x1d0c000810d0012 0x7400685a7000a) (w 0xd1c0178001001e 0x40608156801b 0x1d742a785650802 0x3c00d829d002a)))))) (q (q (q (q (q (w 0x16bc00b401d801a 0xa742a8800101ea 0x3d40718146804b 0x107400e87b5004a) (w 0xa043a9810d0012 0x12dc2b28407081e 0x1cf414e84d90e56 0x400a875d0a9e)) (q (w 0x3c00d800d0ea2 0xc440568318803b 0x5fc1df802105ea 0x13f42d684db065a) (w 0x7444288971156 0x103c203872b096e 0x408680090aca 0x1cf414e87510ea6))) (q (q (w 0x6c00a875d0a9e 0x361a3800d001e 0x56006801f001d 0x58c2f281af03ad) (w 0xf240b5802b07c2 0x200dc001001a 0xac00d800d01b2 0xf2400a800102d6)) (q (w 0x8d457d400d801a 0xa740114015801a 0x6c3ee80228037 0x3c1e480490052) (w 0x6c14e87688037 0x1da42a78204803b 0xb2c40082a9047a 0x7e0068015058e)))) (q (q (q (w 0xb0439183d10409 0x1f741a6870f0552 0x242a7875503a6 0x1da400a8001021a) (w 0x12439f801f15fe 0x67400840158792 0x7f40c6823d0386 0x6c006801d002a)) (q (w 0x1ce2008c0010f7e 0x130c39484af0bf6 0x1cb200ac00f001a 0x4426180150f7e) (w 0x46000800f001a 0x19f40228637004d 0x152c13087af0fce 0xaa4202821d007a))) (q (q (w 0x10943ee81d3032a 0xd6c2a78a6313d2 0x34000810d0012 0x443ad4015853a) (w 0x1cf4321875c8037 0x400785a70032 0x60200ec0110036 0x36c2ef87b9093a)) (q (w 0x17401f859b0256 0x33c06b83bf0a92 0x8f4166877b0192 0x81400b803d031a) (w 0x3d42a7850902f2 0x103c2a8870f0552 0x1cf414e87dd080e 0x6c006810d0012))))) (q (q (q (q (w 0x110400084570ea6 0x440078019003a 0x91c1e88454802f 0x154438782a9002e) (w 0x14243ee8407081e 0xa7400c873d0882 0x434004801d08ae 0x1d4c007800d0002)) (q (w 0x1d2a00bc01b0022 0x169a00dc0170016 0x1d340088001002a 0x5c00587430032) (w 0x1ca200ac01b001e 0x34a00ec0170016 0xc0fe877b033a 0x434004801d000e))) (q (q (w 0x6c07a829d0e86 0x400680190e9a 0xe00780170016 0x166c13f805f136d) (w 0x5a42f3818506ee 0x2842e482a70552 0xb414787c71002 0x115c00182470c06)) (q (w 0xa742a880f5002a 0x434004801b0a9e 0x643a6800d0002 0x3c00b800b0e86) (w 0x284c18485a68007 0xecc002852d0a9e 0x1cac39487310e76 0x12fc26180010026)))) (q (w 0x6400680030972 0x1b8011001e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1078 21),Z2329,Z3632⟩,⟨Z178,(R u91 Z1428 91),Z2485,(R Z3915 u124 124)⟩,⟨(R u79 Z551 79),Z1808,Z2826,(R Z4080 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,(R Z3262 u123 123),(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1142 21),Z2385,Z3668⟩,⟨(R u79 Z343 79),Z1518,Z2630,(R Z3937 u124 124)⟩,⟨Z601,(R u37 Z1874 37),Z2862,(R Z4099 u126 126)⟩,⟨Z943,Z2046,Z3328,Z943⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1196 32),Z2416,Z3765⟩,⟨(R u1 Z414 1),(R u32 Z1614 32),Z2666,(R Z4012 u124 124)⟩,⟨(R u78 Z715 78),Z1905,(R u57 Z2923 57),(R Z4117 u106 106)⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3447,Z1001⟩⟩,⟨⟨Z148,(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z512,(R Z1735 u50 50),Z2768,(R Z4032 u126 126)⟩,⟨(R u32 Z794 32),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4135⟩,⟨Z1041,Z2256,Z3506,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1085 21),Z2340,Z3639⟩,⟨(R Z191 u100 100),(R u21 Z1456 21),(R u114 (R Z2590 u113 113) 114),Z3922⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1814 u100 100),Z2837,Z4084⟩,⟨(R u85 (R u65 Z868 65) 85),Z2019,(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z4162 u124 124)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1157 85),Z2394,Z3692⟩,⟨Z353,(R u32 Z1557 32),(R (R Z2644 u113 113) u123 123),(R Z3983 u90 90)⟩,⟨Z612,(R u37 Z1882 37),Z2875,(R (R Z4103 u100 100) u106 106)⟩,⟨(R Z960 u27 27),Z2053,Z3359,(R Z960 u27 27)⟩⟩,⟨⟨(R u65 Z115 65),Z1201,(R u79 Z2421 79),Z3810⟩,⟨Z459,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2680,(R Z4017 u90 90)⟩,⟨(R u78 Z721 78),(R u37 Z1910 37),(R u57 Z2927 57),(R (R Z4121 u106 106) u124 124)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2170,Z3473,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z155,Z1296,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3895⟩,⟨(R (R Z537 u15 15) u27 27),Z1765,(R u114 Z2792 114),(R (R Z4038 u90 90) u100 100)⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1973 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4139 u126 126)⟩,⟨(R u21 Z1050 21),Z2276,Z3522,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1110 85),(R Z2351 u14 14),Z3645⟩,⟨(R u78 Z288 78),(R u85 Z1481 85),Z2610,(R Z3928 u100 100)⟩,⟨Z567,Z1828,Z2849,Z4090⟩,⟨(R Z906 u50 50),Z2026,Z3319,(R Z4166 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R Z2406 u15 15),Z3747⟩,⟨Z383,(R u91 Z1592 91),Z2652,(R Z3994 u100 100)⟩,⟨Z617,(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),(R Z4108 u100 100)⟩,⟨(R u91 Z971 91),(R Z2060 u100 100),Z3420,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z126 65),Z1218,(R u79 Z2427 79),Z3817⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z4023 u106 106)⟩,⟨(R u79 Z765 79),(R u101 Z1933 101),(R u57 Z3111 57),Z4126⟩,⟨Z1021,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3491,Z1021⟩⟩,⟨⟨Z160,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2472,Z3905⟩,⟨Z542,Z1773,Z2811,(R Z4043 u90 90)⟩,⟨(R u79 Z808 79),(R u101 Z1986 101),Z3231,Z4150⟩,⟨(R u85 Z1061 85),(R u37 Z2287 37),Z3546,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1130 21),(R u78 Z2370 78),Z3661⟩,⟨(R Z296 u69 69),Z1507,(R (R Z2618 u59 59) u179 179),Z3933⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1842 u44 44) u164 164),Z2856,Z4095⟩,⟨(R u114 Z925 114),Z2031,Z3323,(R u114 Z925 114)⟩⟩,⟨⟨Z87,(R u32 Z1190 32),(R u79 Z2412 79),Z3754⟩,⟨Z403,(R u91 (R u79 Z1598 79) 91),Z2656,Z4004⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1896 101),Z2908,(R (R Z4112 u100 100) u126 126)⟩,⟨Z985,(R u57 Z2076 57),Z3428,Z985⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2437,Z3823⟩,⟨(R Z480 u14 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z4028⟩,⟨(R u79 Z773 79),Z1958,(R u57 Z3124 57),(R Z4130 u124 124)⟩,⟨Z1033,(R (R Z2219 u105 105) u123 123),Z3498,Z1033⟩⟩,⟨⟨Z164,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2478,Z3909⟩,⟨(R u91 Z546 91),Z1784,Z2815,(R (R Z4047 u90 90) u124 124)⟩,⟨(R u78 Z816 78),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4154⟩,⟨(R u85 Z1073 85),(R u101 Z2304 101),Z3608,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1080 21),Z2330,Z3633⟩,⟨Z179,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2486,(R Z3916 u126 126)⟩,⟨(R u91 Z554 91),Z1809,Z2829,(R Z4081 u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,(R (R Z3263 u123 123) u125 125),(R Z4159 u126 126)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1144 21),Z2387,Z3670⟩,⟨(R u79 Z344 79),(R Z1525 u14 14),Z2639,(R Z3938 u126 126)⟩,⟨Z606,(R u37 Z1875 37),Z2863,(R Z4100 u126 126)⟩,⟨Z946,Z2047,Z3351,Z946⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1197 32),(R u79 Z2417 79),Z3769⟩,⟨(R u1 Z420 1),(R u32 Z1620 32),Z2667,(R Z4013 u126 126)⟩,⟨(R u78 Z718 78),(R u37 Z1906 37),(R u57 Z2924 57),(R Z4118 u106 106)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3449,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z149,(R Z1256 u27 27),(R (R Z2457 u44 44) u176 176),Z3868⟩,⟨Z516,(R Z1737 u50 50),(R Z2776 u50 50),Z4033⟩,⟨Z795,(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4136⟩,⟨(R u21 Z1044 21),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3517,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1104 85),Z2341,Z3641⟩,⟨(R u78 Z284 78),(R u21 Z1458 21),Z2594,(R Z3923 u90 90)⟩,⟨(R u91 Z558 91),Z1819,Z2838,Z4085⟩,⟨Z883,Z2022,(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z4163 u126 126)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),Z2399,Z3694⟩,⟨Z370,(R u32 Z1562 32),(R Z2645 u123 123),(R Z3984 u90 90)⟩,⟨Z613,(R u37 Z1885 37),(R (R Z2880 u64 64) u184 184),(R Z4104 u100 100)⟩,⟨(R Z962 u27 27),Z2057,Z3412,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1202 32),(R u79 Z2424 79),Z3811⟩,⟨Z462,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u114 Z2686 114),Z4020⟩,⟨(R u78 Z723 78),(R u37 Z1911 37),(R u57 Z2928 57),(R (R Z4122 u106 106) u126 126)⟩,⟨Z1016,Z2188,Z3475,Z1016⟩⟩,⟨⟨Z156,Z1305,Z2466,Z3899⟩,⟨(R (R Z538 u15 15) u27 27),Z1770,(R u114 Z2798 114),(R (R Z4039 u90 90) u106 106)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1974 37),Z3211,Z4140⟩,⟨(R u21 Z1057 21),(R u37 Z2278 37),Z3524,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),(R Z2353 u14 14),Z3647⟩,⟨(R u78 Z290 78),Z1500,Z2613,(R Z3929 u106 106)⟩,⟨Z570,Z1831,Z2850,Z4092⟩,⟨(R Z908 u50 50),Z2028,Z3320,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R Z2408 u15 15),Z3749⟩,⟨Z395,(R u79 Z1595 79),Z2653,(R Z3996 u106 106)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1892 101),Z2903,(R Z4109 u100 100)⟩,⟨Z972,(R u57 Z2067 57),Z3424,Z972⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R u79 Z2428 79),Z3818⟩,⟨Z474,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z4024⟩,⟨(R u79 Z770 79),(R u101 Z1937 101),(R u57 Z3112 57),Z4127⟩,⟨Z1022,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3493,Z1022⟩⟩,⟨⟨Z161,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2473,(R Z3906 u100 100)⟩,⟨(R u79 Z543 79),Z1774,Z2812,(R Z4044 u90 90)⟩,⟨(R u79 Z810 79),(R u101 Z1987 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4151 u124 124)⟩,⟨(R u85 Z1064 85),(R u37 Z2290 37),Z3559,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),(R (R Z2376 u106 106) u126 126),Z3663⟩,⟨(R u79 Z331 79),(R u32 Z1511 32),(R (R Z2619 u59 59) u179 179),Z3934⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1843 u44 44) u164 164),Z2858,Z4096⟩,⟨(R u114 Z928 114),Z2034,Z3325,(R u114 Z928 114)⟩⟩,⟨⟨Z88,(R u32 Z1191 32),Z2413,Z3755⟩,⟨Z404,(R u79 Z1599 79),Z2657,Z4007⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1898 101),Z2909,(R Z4113 u100 100)⟩,⟨Z989,(R u57 Z2080 57),Z3430,Z989⟩⟩,⟨⟨Z139,(R Z1229 u96 96),Z2439,Z3824⟩,⟨(R Z481 u14 14),Z1712,(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨(R u79 Z774 79),(R u37 Z1959 37),Z3129,(R Z4131 u126 126)⟩,⟨Z1036,(R (R Z2220 u105 105) u123 123),Z3500,Z1036⟩⟩,⟨⟨Z172,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2482,Z3911⟩,⟨Z547,Z1785,Z2816,(R (R Z4048 u90 90) u126 126)⟩,⟨(R u78 Z818 78),(R u101 Z1997 101),(R (R Z3258 u123 123) u125 125),Z4155⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3610,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1081 21),Z2332,Z3635⟩,⟨Z181,(R u21 Z1449 21),Z2487,Z3917⟩,⟨(R u91 (R u79 Z555 79) 91),Z1811,Z2830,(R Z4082 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2016,Z3298,Z4160⟩⟩,⟨⟨(R u1 Z39 1),(R Z1154 u151 151),Z2388,Z3689⟩,⟨(R u79 Z346 79),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z2641 u113 113) u123 123),Z3939⟩,⟨Z607,(R u37 Z1878 37),Z2869,Z4101⟩,⟨Z955,Z2051,Z3352,Z955⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1199 32),(R u79 Z2418 79),Z3773⟩,⟨(R Z429 u137 137),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 Z2674 114),(R Z4014 u126 126)⟩,⟨(R u78 Z719 78),(R u37 Z1907 37),(R u57 Z2925 57),(R Z4119 u106 106)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3469,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z150,Z1293,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3870⟩,⟨Z521,(R u114 Z1757 114),(R Z2778 u50 50),(R Z4036 u90 90)⟩,⟨(R u32 Z796 32),(R u37 Z1971 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4137⟩,⟨(R u21 Z1046 21),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3519,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1105 85),Z2343,Z3642⟩,⟨Z285,(R Z1470 u157 157),Z2600,Z3926⟩,⟨Z565,Z1821,Z2839,Z4086⟩,⟨Z894,Z2023,Z3317,Z4164⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1169 85),Z2403,Z3742⟩,⟨Z371,(R (R Z1579 u15 15) u27 27),(R (R Z2646 u113 113) u123 123),Z3991⟩,⟨Z614,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),(R Z4105 u100 100)⟩,⟨(R u91 Z967 91),(R Z2058 u100 100),Z3417,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z117 65),Z1205,Z2425,Z3813⟩,⟨Z463,Z1659,(R (R Z2698 u100 100) u124 124),Z4021⟩,⟨(R u79 Z761 79),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4123 u106 106)⟩,⟨Z1017,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,Z1017⟩⟩,⟨⟨Z157,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2467,Z3900⟩,⟨(R u79 Z539 79),Z1771,(R Z2803 u126 126),(R Z4040 u90 90)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1983 u167 167),Z3226,Z4148⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2281 37),Z3525,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1112 85),(R Z2354 u14 14),Z3649⟩,⟨(R u78 Z291 78),(R u32 Z1501 32),(R (R Z2615 u59 59) u179 179),Z3930⟩,⟨Z576,Z1834,Z2854,Z4093⟩,⟨Z921,Z2029,Z3321,Z921⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1187 32),Z2409,Z3752⟩,⟨Z400,(R u91 (R u79 Z1596 79) 91),Z2654,Z3998⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1894 101),Z2906,(R Z4110 u100 100)⟩,⟨(R u91 Z980 91),(R u57 Z2070 57),Z3425,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1221,Z2429,Z3820⟩,⟨Z475,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z4025⟩,⟨(R u79 Z771 79),(R u101 Z1938 101),(R u57 Z3117 57),Z4128⟩,⟨Z1026,Z2201,Z3495,Z1026⟩⟩,⟨⟨Z162,(R u91 Z1372 91),Z2475,(R Z3907 u106 106)⟩,⟨(R u91 (R u79 Z544 79) 91),Z1775,Z2813,(R Z4045 u90 90)⟩,⟨(R u79 Z812 79),(R u101 Z1988 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4152 u126 126)⟩,⟨(R u85 Z1065 85),(R u37 Z2291 37),Z3560,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1133 21),Z2382,Z3665⟩,⟨(R u79 Z334 79),(R u32 Z1513 32),Z2626,Z3935⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1844 u44 44) u164 164),Z2859,(R Z4097 u124 124)⟩,⟨Z936,Z2035,Z3326,Z936⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1193 32),Z2414,Z3756⟩,⟨Z405,(R u32 Z1608 32),Z2664,Z4008⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1901 101),Z2910,(R Z4114 u106 106)⟩,⟨Z992,Z2122,Z3443,Z992⟩⟩,⟨⟨Z141,(R Z1230 u96 96),Z2444,Z3825⟩,⟨(R u78 Z486 78),Z1723,Z2753,Z4030⟩,⟨(R u79 Z775 79),(R u37 Z1960 37),Z3168,Z4132⟩,⟨Z1038,(R Z2221 u123 123),Z3501,Z1038⟩⟩,⟨⟨Z173,(R (R u91 Z1392 91) u123 123),Z2483,Z3913⟩,⟨(R u91 Z548 91),Z1788,Z2823,(R Z4049 u90 90)⟩,⟨Z821,(R u101 Z1999 101),(R (R Z3259 u123 123) u125 125),(R Z4156 u124 124)⟩,⟨Z1076,(R u101 Z2317 101),Z3611,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1083 21),Z2335,Z3637⟩,⟨Z184,(R u21 Z1452 21),(R Z2511 u50 50),Z3921⟩,⟨(R u79 Z556 79),(R Z1813 u100 100),Z2832,Z4083⟩,⟨(R u85 (R u65 Z862 65) 85),Z2017,(R (R (R Z3312 u96 96) u124 124) u126 126),Z4161⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),Z2390,Z3690⟩,⟨(R Z349 u69 69),Z1553,(R (R Z2642 u113 113) u123 123),Z3982⟩,⟨Z611,(R u37 Z1879 37),Z2872,Z4102⟩,⟨(R Z957 u27 27),Z2052,Z3357,(R Z957 u27 27)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1200 32),Z2420,Z3774⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2677 114),Z4016⟩,⟨(R u78 Z720 78),(R u37 Z1908 37),(R u57 Z2926 57),(R Z4120 u106 106)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3470,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z151,Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3871⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1760 u100 100) u106 106),(R u114 Z2791 114),(R Z4037 u90 90)⟩,⟨(R u32 Z797 32),(R u37 Z1972 37),(R (R Z3183 u58 58) u190 190),(R Z4138 u124 124)⟩,⟨(R u21 Z1048 21),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3521,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1106 85),Z2346,Z3644⟩,⟨(R u78 Z287 78),(R u85 Z1475 85),Z2606,Z3927⟩,⟨Z566,Z1822,Z2840,Z4089⟩,⟨Z897,Z2025,Z3318,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R Z2404 u15 15),Z3746⟩,⟨Z373,(R u91 (R u79 Z1591 79) 91),Z2647,Z3992⟩,⟨Z616,(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),(R Z4107 u100 100)⟩,⟨(R u91 Z970 91),(R Z2059 u100 100),Z3418,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R u79 Z2426 79),Z3816⟩,⟨Z469,(R u37 (R u1 Z1666 1) 37),Z2700,(R Z4022 u100 100)⟩,⟨(R u79 Z764 79),(R u101 Z1932 101),(R u57 Z3106 57),Z4124⟩,⟨Z1020,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3489,Z1020⟩⟩,⟨⟨Z159,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2469,(R Z3901 u90 90)⟩,⟨(R u91 Z541 91),Z1772,Z2806,(R Z4041 u90 90)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1985 101),Z3227,Z4149⟩,⟨(R u85 Z1060 85),(R u37 Z2284 37),Z3545,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1128,(R u78 Z2359 78),Z3651⟩,⟨(R u78 Z293 78),(R u32 Z1504 32),(R (R Z2616 u59 59) u179 179),Z3931⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1839 u44 44) u164 164),Z2855,Z4094⟩,⟨(R u114 Z922 114),Z2030,Z3322,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1189,Z2411,Z3753⟩,⟨Z401,(R u91 Z1597 91),Z2655,Z4000⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1895 101),Z2907,(R (R Z4111 u100 100) u124 124)⟩,⟨(R u91 Z982 91),(R u57 Z2074 57),Z3427,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2435,Z3821⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z4027⟩,⟨(R u79 Z772 79),Z1957,(R u57 Z3118 57),Z4129⟩,⟨Z1029,(R (R Z2217 u105 105) u123 123),Z3496,Z1029⟩⟩,⟨⟨Z163,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2476,Z3908⟩,⟨(R u79 Z545 79),Z1782,Z2814,(R Z4046 u90 90)⟩,⟨(R u78 Z814 78),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4153⟩,⟨(R u85 Z1068 85),(R Z2299 u173 173),Z3601,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2383,Z3666⟩,⟨(R u79 Z335 79),(R u32 Z1515 32),Z2627,Z3936⟩,⟨Z600,(R u37 Z1873 37),Z2860,(R Z4098 u124 124)⟩,⟨Z942,Z2045,Z3327,Z942⟩⟩,⟨⟨(R u1 Z91 1),Z1195,(R u79 Z2415 79),Z3757⟩,⟨(R u1 Z408 1),(R u32 Z1609 32),Z2665,Z4010⟩,⟨(R u78 Z702 78),(R u101 (R Z1904 u69 69) 101),Z2911,(R Z4115 u106 106)⟩,⟨Z995,Z2135,Z3445,Z995⟩⟩,⟨⟨Z147,(R u57 Z1242 57),Z2450,Z3854⟩,⟨(R u78 Z496 78),Z1727,Z2767,(R Z4031 u124 124)⟩,⟨Z777,(R u37 Z1961 37),Z3178,Z4134⟩,⟨Z1039,(R (R Z2222 u105 105) u123 123),Z3505,Z1039⟩⟩,⟨⟨Z175,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2484,Z3914⟩,⟨(R u91 (R u79 Z550 79) 91),Z1791,Z2824,(R Z4079 u100 100)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R (R Z3260 u123 123) u125 125),(R Z4157 u124 124)⟩,⟨(R u21 Z1077 21),(R (R Z2325 u105 105) u125 125),Z3613,(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
