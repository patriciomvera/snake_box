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
private def s2610682 : Store4 := (node (node (node (node (node (lf 57349) (lf 128105521160329) (lf 132505178595473) (lf 3293467)) (node (lf 84122371432581) (lf 97318524493969) (lf 123709890928845) (lf 3293535)) (node (lf 10268876933) (lf 139100905971885) (lf 57731273269289) (lf 704547)) (node (lf 999903581619568790) (lf 745551) (lf 811091) (lf 835656))) (node (node (lf 1409359877) (lf 1925307) (lf 50583239802900) (lf 3195179)) (node (lf 1171471) (lf 29140480991253) (lf 69825364451415) (lf 3285391)) (node (lf 10268893331) (lf 4161241120) (lf 68727060930605) (lf 116559507521576)) (node (lf 15100813457) (lf 6241787981) (lf 563017030879117372) (lf 15033172054))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 15034163412) (lf 3309887)) (node (lf 114908697059469) (lf 1564839) (lf 53332488618016) (lf 123154966773776)) (node (lf 119307280490633) (lf 11953868503918561476612) (lf 69826572574823) (lf 12080431156)) (node (lf 99517145063557) (lf 5302181903) (lf 17249042672) (lf 1925222))) (node (node (lf 40133852209159) (lf 16040452239) (lf 68725718605909) (lf 3260747)) (node (lf 46730922074131) (lf 12819341499) (lf 15839297700) (lf 123155503644696)) (node (lf 14698373275) (lf 57729259987013) (lf 62129722499121) (lf 1597542)) (node (lf 96218610196615) (lf 44535523123217) (lf 3293449) (lf 16912449656)))) (node (node (node (lf 548871) (lf 8560118005452542083208) (lf 132506252353681) (lf 3195173)) (node (lf 756688309476966532) (lf 132503030833321) (lf 15101305037) (lf 3228003)) (node (lf 117108257235077) (lf 1564735) (lf 66527500509225) (lf 1335398)) (node (lf 2214797329) (lf 1695949) (lf 8523849851) (lf 983112))) (node (node (lf 2483200005) (lf 4094042157) (lf 120960776315028) (lf 3326251)) (node (lf 13892722831) (lf 29140413874196) (lf 15101321435) (lf 3187075)) (node (lf 1237139) (lf 565315) (lf 13429788191944845393964) (lf 11275165736)) (node (lf 417827) (lf 7315628109) (lf 140754468831420) (lf 16107044950))) (node (node (lf 4764803079) (lf 1433647) (lf 6376104027) (lf 3227973)) (node (lf 7674638256168252850316) (lf 12416524441) (lf 8302034753247350751392) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 1630279) (lf 69826572574767) (lf 12080578612)) (node (lf 12148121765) (lf 14966989007) (lf 3187075) (lf 1032294))) (node (node (lf 40133852209157) (lf 62125695688745) (lf 68725718556749) (lf 3211601)) (node (lf 46732801155093) (lf 4094124085) (lf 56631493189671) (lf 131951596797976)) (node (lf 14832328845) (lf 57729259986953) (lf 508966138500743216) (lf 1925315)) (node (lf 1384489) (lf 62127843418185) (lf 3277077) (lf 1384489)))) (node (node (node (lf 1335429) (lf 483373) (lf 5839167571) (lf 3326245)) (node (lf 95117487743109) (lf 1080961229026328744) (lf 16980353237) (lf 3195245)) (node (lf 14295670933) (lf 1564859) (lf 893035) (lf 983075)) (node (lf 1319065) (lf 1695939) (lf 8523833403) (lf 123159530176596))) (node (node (lf 9463472261) (lf 7315234853) (lf 52232641470535) (lf 3195187)) (node (lf 927837190414786694) (lf 103366442524836) (lf 53332690051153) (lf 83572547584016)) (node (lf 13745439023113) (lf 1614019) (lf 139104396091597) (lf 138549740404776)) (node (lf 1351717) (lf 15906480269) (lf 69827243663455) (lf 15033221216))) (node (node (lf 9597689991) (lf 4228243495) (lf 8255168603) (lf 3162439)) (node (lf 1543675923) (lf 4228358203) (lf 9445746396616225063072) (lf 10939990040)) (node (lf 7969822190145161560200) (lf 47833655336967) (lf 110621361578709332567638062) (lf 1597512)) (node (lf 1368103) (lf 16040714439) (lf 3252619) (lf 1925240))) (node (node (lf 40134926016521) (lf 62125695672361) (lf 12839492374438441861196) (lf 3195229)) (node (lf 10182981059645284720658) (lf 8389107765) (lf 468430992672604198) (lf 11275624488)) (node (lf 990895282853200020) (lf 468414498119122952) (lf 9445818464107210014928) (lf 1597560)) (node (lf 468396903785332744) (lf 62128917192777) (lf 3227927) (lf 468396903785332744)))) (node (node (node (lf 1335443) (lf 1433773) (lf 5839151123) (lf 3260711)) (node (lf 11610988677) (lf 11289668610479358230546) (lf 69825498701915) (lf 3342701)) (node (lf 47830433718279) (lf 4228259873) (lf 1941739) (lf 98967321215016)) (node (lf 15100813465) (lf 1925339) (lf 68726792364093) (lf 131955623329876))) (node (node (lf 11074117765) (lf 12685025453) (lf 51682885648406) (lf 3326259)) (node (lf 44533509398537) (lf 12819308711) (lf 53332622934096) (lf 13087408144)) (node (lf 13745371906056) (lf 42336097181701) (lf 15906480301) (lf 12080185396)) (node (lf 10773096719422698307588) (lf 6376005711) (lf 69827176546366) (lf 15033368672))) (node (node (lf 11208417415) (lf 12819243183) (lf 122060556427418) (lf 3342663)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 15839592644) (lf 13087473688)) (node (lf 1269907) (lf 98531217785703672605851654) (lf 1974385) (lf 1597526)) (node (lf 56628003266567) (lf 8781650092566125265038) (lf 3326211) (lf 1925246))) (node (node (lf 79791760605864921497911300) (lf 7583703081) (lf 139103322218715) (lf 3342685)) (node (lf 117108257235091) (lf 12685107381) (lf 62129454243913) (lf 1597603)) (node (lf 12819062927) (lf 630851) (lf 9445818463007429755056) (lf 1597566)) (node (lf 128104984289447) (lf 101553901283135817486237712) (lf 3162395) (lf 128104984289447))))) (node (node (node (node (lf 155653) (lf 6789194545579406164104) (lf 132506252353741) (lf 3293473)) (node (lf 92918464454789) (lf 132503030849705) (lf 139103322218709) (lf 3318163)) (node (lf 12147957909) (lf 16980091061) (lf 66528037642313) (lf 1335382)) (node (lf 999903581619568782) (lf 745539) (lf 811059) (lf 876616))) (node (node (lf 2483101701) (lf 1053944579064430754) (lf 46734747664404) (lf 3244331)) (node (lf 9731956871) (lf 33538661720085) (lf 69825364418639) (lf 3309935)) (node (lf 10268893319) (lf 4161142816) (lf 62129722466349) (lf 11274993704)) (node (lf 123705863905425) (lf 7315529805) (lf 68726725247036) (lf 835670))) (node (node (lf 1105927) (lf 15906349229) (lf 14564360344) (lf 3350935)) (node (lf 114908697043081) (lf 104465954029718) (lf 141302345490649) (lf 9664512016)) (node (lf 119309428007061) (lf 14295867589) (lf 62129856897103) (lf 12080472116)) (node (lf 12148088997) (lf 7449862223) (lf 17249042656) (lf 16107044966))) (node (node (lf 40134925950983) (lf 8781505959783715618958) (lf 53332555767885) (lf 3293515)) (node (lf 46732801122323) (lf 12685107355) (lf 61029942616135) (lf 10201382936)) (node (lf 10403094669) (lf 40136939708425) (lf 508967238281003088) (lf 876611)) (node (lf 11342766215) (lf 62128917192783) (lf 3326217) (lf 1032312)))) (node (node (node (lf 548883) (lf 8560118009301034123400) (lf 1080987069898670284) (lf 3227941)) (node (lf 756688309946753158) (lf 132503030833297) (lf 16980386013) (lf 3309923)) (node (lf 117110136316053) (lf 8523341883) (lf 16175145129) (lf 1335403)) (node (lf 6509830169) (lf 1679555) (lf 8389615707) (lf 16912449608))) (node (node (lf 4630683653) (lf 3288702989) (lf 118761551593620) (lf 3178801)) (node (lf 11745222791) (lf 32988905898004) (lf 15101321423) (lf 3219847)) (node (lf 1237127) (lf 581699) (lf 16980517101) (lf 15771959336)) (node (lf 811043) (lf 7315496973) (lf 140754468700348) (lf 983126))) (node (node (lf 2617434119) (lf 3288719399) (lf 6241869907) (lf 3260741)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 9445746397716005191840) (lf 9664659472)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 69826438291535) (lf 138550545711156)) (node (lf 11611185285) (lf 16040730831) (lf 3195139) (lf 16107044971))) (node (node (lf 40134925950981) (lf 3288719377) (lf 105181121531399715726983244) (lf 3260753)) (node (lf 46732801122309) (lf 8389107771) (lf 61029808136231) (lf 10201530392)) (node (lf 14832607387) (lf 44535120437257) (lf 141303419314385) (lf 16107044931)) (node (lf 22542605918217) (lf 44535388905489) (lf 3293461) (lf 22542605918217)))) (node (node (node (lf 1597573) (lf 876589) (lf 6107603027) (lf 3162407)) (node (lf 11611021453) (lf 1080961229026328720) (lf 16980353229) (lf 3244397)) (node (lf 117110136283269) (lf 1564847) (lf 909419) (lf 1335416)) (node (lf 1319057) (lf 1794255) (lf 114248139091603012690067514) (lf 14227914836))) (node (node (lf 10000343173) (lf 7315365933) (lf 47834326425623) (lf 3227955)) (node (lf 1187857) (lf 103366442524820) (lf 53332690051105) (lf 10939924496)) (node (lf 18143619768329) (lf 1630403) (lf 139104396091565) (lf 11275321384)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 69827243532351) (lf 15033262176))) (node (node (lf 10134560903) (lf 7449468967) (lf 6376087579) (lf 3227975)) (node (lf 3422724115) (lf 4094124083) (lf 13060772241828601151522) (lf 92369177608216)) (node (lf 155035032051730) (lf 56629748359175) (lf 132507191861423) (lf 14227767363)) (node (lf 25841275035655) (lf 13893165199) (lf 3260675) (lf 16912449643))) (node (node (lf 40134926082057) (lf 3288702993) (lf 12839492372788973043788) (lf 3244381)) (node (lf 10182981059645083369476) (lf 8389107757) (lf 495453140528185382) (lf 12080930868)) (node (lf 990895282853200012) (lf 468418346611163144) (lf 9445818464107210014896) (lf 16912449603)) (node (lf 468400752277372936) (lf 53331750363153) (lf 3277079) (lf 468400752277372936)))) (node (node (node (lf 1597587) (lf 1417379) (lf 1744981) (lf 3309863)) (node (lf 13758472325) (lf 1482805) (lf 53332690001999) (lf 3211631)) (node (lf 1252013892092182534) (lf 4094042145) (lf 1958123) (lf 11274838056)) (node (lf 15100813457) (lf 1053962173398220994) (lf 68727664902236) (lf 14228062292))) (node (node (lf 11074183301) (lf 11879686285) (lf 47834259308566) (lf 3277117)) (node (lf 44533509529617) (lf 12819308695) (lf 436900847076114464) (lf 9664266256)) (node (lf 17593863946248) (lf 46734143692805) (lf 139104127393965) (lf 116560312827956)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 69827176415294) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 1810525) (lf 3162443)) (node (lf 84672462880915) (lf 8254906427) (lf 15839592612) (lf 10201137176)) (node (lf 1532059) (lf 98531217821735768159698950) (lf 62129856946257) (lf 15033172035)) (node (lf 10846892702916925472774) (lf 1712209) (lf 3350935) (lf 16107110512))) (node (node (lf 84122371432583) (lf 62125695639569) (lf 15101305051) (lf 3211615)) (node (lf 12147925139) (lf 139100906021045) (lf 62129454243881) (lf 589859)) (node (lf 14966546575) (lf 745549) (lf 1007715) (lf 14227767368)) (node (lf 101716705222821) (lf 101553901350691461298487312) (lf 3195163) (lf 101716705222821))))) (node (node (node (node (lf 548869) (lf 8560118009301034123428) (lf 123709085556881) (lf 3326241)) (node (lf 92919001325701) (lf 132503030849681) (lf 15101305045) (lf 3342687)) (node (lf 14295441557) (lf 16980091053) (lf 66528037642281) (lf 15033720928)) (node (lf 999903581619536014) (lf 876635) (lf 679987) (lf 1925192))) (node (node (lf 4630585349) (lf 1417261) (lf 50583239688212) (lf 3260715)) (node (lf 96216999387271) (lf 32988906012708) (lf 12913153249393756520526) (lf 3342703)) (node (lf 1253527) (lf 4026925088) (lf 13429788193594314408012) (lf 123156577386536)) (node (lf 303139) (lf 6241755205) (lf 141304224522429) (lf 876630))) (node (node (lf 1543577607) (lf 15906218125) (lf 15034163352) (lf 3178821)) (node (lf 6493974569610265067656) (lf 12416622761) (lf 141302345474265) (lf 9664552976)) (node (lf 119307817394313) (lf 14295801989) (lf 62129856897071) (lf 15772057652)) (node (lf 11342749829) (lf 7449731087) (lf 17248944352) (lf 983142))) (node (node (lf 13745036271621) (lf 1450033) (lf 68725987057749) (lf 3342667)) (node (lf 29138736029701) (lf 104466222637210) (lf 61029808365639) (lf 10201423896)) (node (lf 14832328853) (lf 57729796874311) (lf 508967238281003056) (lf 1925187)) (node (lf 11745419399) (lf 53331750412305) (lf 3178773) (lf 16912466044)))) (node (node (node (lf 9518817198302440767492) (lf 8560118009301034107016) (lf 1008921229322190992) (lf 3260709)) (node (lf 756688309946753156) (lf 132503030800529) (lf 139103053717709) (lf 3342691)) (node (lf 12147925125) (lf 8523341871) (lf 16108036264) (lf 1925283)) (node (lf 6509830161) (lf 1794253) (lf 8389615675) (lf 1032264))) (node (node (lf 4630814725) (lf 7315267629) (lf 120960574849172) (lf 3211569)) (node (lf 13892706439) (lf 103916265447589) (lf 123160269373646) (lf 3277179)) (node (lf 1253401) (lf 680003) (lf 16175177933) (lf 131952670539816)) (node (lf 1351843) (lf 3984911095072614285324) (lf 139104060407996) (lf 16912449622))) (node (node (lf 4764917767) (lf 4228259887) (lf 8255152219) (lf 3293509)) (node (lf 7674638256168252833928) (lf 101716906541208) (lf 9445746397716005126304) (lf 138548129792016)) (node (lf 7969822190145161576596) (lf 56630151028807) (lf 69826438291503) (lf 12080627764)) (node (lf 12148056197) (lf 14027448463) (lf 3219847) (lf 16108052592))) (node (node (lf 22541666230281) (lf 7583703087) (lf 12839366271999406669900) (lf 3293521)) (node (lf 10182836929063844724740) (lf 68723570860085) (lf 495453140528414790) (lf 138548666662936)) (node (lf 846764701211852940) (lf 57729259970569) (lf 141303419314353) (lf 16107724912)) (node (lf 26940786663433) (lf 62128917192781) (lf 3326229) (lf 26940786663433)))) (node (node (node (lf 1335431) (lf 876603) (lf 5704933395) (lf 3211559)) (node (lf 13758505101) (lf 3959857203) (lf 1826911) (lf 3260781)) (node (lf 1237015) (lf 4228358193) (lf 876643) (lf 16912769148)) (node (lf 1843361) (lf 1925327) (lf 2072701) (lf 14227955796))) (node (node (lf 11074084997) (lf 3984766962290204639244) (lf 52232641372183) (lf 3277107)) (node (lf 26940249612297) (lf 101167217803412) (lf 53332689952801) (lf 92368640737296)) (node (lf 18143619751945) (lf 1613893) (lf 16980484301) (lf 12080144436)) (node (lf 29139809902597) (lf 1695823) (lf 69826438225983) (lf 15772418144))) (node (node (lf 11208302727) (lf 7449600047) (lf 4501428942933745877018) (lf 3260743)) (node (lf 1812127763) (lf 4094124059) (lf 15637979301) (lf 98966247473176)) (node (lf 155037179535378) (lf 56630687948871) (lf 131957436268750) (lf 14228676692)) (node (lf 56628003282983) (lf 14966972559) (lf 3293443) (lf 16913358972))) (node (node (lf 79790579942186610048679940) (lf 7583703085) (lf 12839492374438441812044) (lf 3277149)) (node (lf 10268876947) (lf 68723570810925) (lf 1908841) (lf 548899)) (node (lf 990895282853150860) (lf 468418346611146760) (lf 8892402629997261095088) (lf 16913031292)) (node (lf 468400752277356552) (lf 62127843385361) (lf 3293463) (lf 468400752277356552)))) (node (node (node (lf 873787397950718084) (lf 1925293) (lf 51132995510293) (lf 3326247)) (node (lf 13758734477) (lf 33538661834789) (lf 69825498701911) (lf 3244399)) (node (lf 1252047976952643590) (lf 34088887386144) (lf 1941613) (lf 13087604776)) (node (lf 10805780625) (lf 1679437) (lf 68727664902204) (lf 138552693194836))) (node (node (lf 13221666949) (lf 12684992677) (lf 51682885550102) (lf 3211583)) (node (lf 2951695242168969052168) (lf 1564857) (lf 53332622934048) (lf 116557896908816)) (node (lf 17593863929864) (lf 46734412128261) (lf 9298240007368015970476) (lf 12080300084)) (node (lf 99517413531813) (lf 6375989319) (lf 69826371108926) (lf 15033417824))) (node (node (lf 1122313) (lf 16040452263) (lf 53332555817045) (lf 3195211)) (node (lf 1220629) (lf 3959840795) (lf 129757942939812) (lf 116558433779736)) (node (lf 1794203) (lf 13826056386) (lf 62129856946225) (lf 15033983072)) (node (lf 10847144907794593103878) (lf 53331750412361) (lf 3178761) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 7583703057) (lf 14832853205) (lf 3244383)) (node (lf 14295408787) (lf 16980091067) (lf 66527500755017) (lf 1335368)) (node (lf 855771900466610318) (lf 876621) (lf 1007699) (lf 704584)) (node (lf 101716168319113) (lf 132506252353743) (lf 3244315) (lf 101716168319113))))) (node (node (node (node (lf 155655) (lf 8560081976655523119240) (lf 132505178579089) (lf 3178789)) (node (lf 92919001391241) (lf 97318390276241) (lf 139103322218701) (lf 3162467)) (node (lf 99516071190661) (lf 1135011022429913260) (lf 62129453998121) (lf 835619)) (node (lf 1318945) (lf 12175328519692063703106) (lf 67076786634802) (lf 16107044936))) (node (node (lf 4630618117) (lf 3288703013) (lf 120960776315076) (lf 3309867)) (node (lf 11745239183) (lf 32988906012692) (lf 12913288357932669026382) (lf 3252619)) (node (lf 10268893319) (lf 1597507) (lf 13429734148749316948012) (lf 11275124776)) (node (lf 319523) (lf 7315497029) (lf 140754468831452) (lf 1925206))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 1794139) (lf 3195205)) (node (lf 7674566190327676371080) (lf 12416622745) (lf 141302345441489) (lf 15771762704)) (node (lf 119309428007049) (lf 954875284410613892) (lf 69826572574799) (lf 131953475846196)) (node (lf 99517413499013) (lf 4058707078566841466894) (lf 3162371) (lf 16912449638))) (node (node (lf 22541666164741) (lf 3288719401) (lf 68725987057741) (lf 3178833)) (node (lf 46730922074117) (lf 1548349) (lf 61029808365607) (lf 15771828248)) (node (lf 12684845197) (lf 44535120453641) (lf 508967238012370992) (lf 1597547)) (node (lf 783718705347707014) (lf 53331750395977) (lf 3227925) (lf 783718705347707014)))) (node (node (node (lf 1106053) (lf 385069) (lf 1080978823360118928) (lf 3309861)) (node (lf 9731940485) (lf 797232803100295312) (lf 14832804045) (lf 3178861)) (node (lf 14295408773) (lf 1432213954964701230) (lf 1925227) (lf 16107462768)) (node (lf 1297089471455625232) (lf 1925325) (lf 8523833435) (lf 14227783764))) (node (node (lf 2508919334607006007301) (lf 4094009381) (lf 990910679573102740) (lf 3162419)) (node (lf 13892968591) (lf 846777897163456660) (lf 1843297) (lf 3309947)) (node (lf 18143619768341) (lf 811075) (lf 16175177901) (lf 11275272232)) (node (lf 1368227) (lf 15906480325) (lf 1153060608667254972) (lf 1032278))) (node (node (lf 4765048839) (lf 7449485359) (lf 6376087635) (lf 3342661)) (node (lf 1204243) (lf 1531963) (lf 9445746397715736690848) (lf 9664708624)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 110620845065368920025317422) (lf 589891)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 3227907) (lf 983147))) (node (node (lf 40133852274697) (lf 3288703017) (lf 12839492374438441861204) (lf 3178845)) (node (lf 10182981044251920580612) (lf 4094074925) (lf 495453140528414758) (lf 10201579544)) (node (lf 990879889287708812) (lf 468418346611163204) (lf 132506789224625) (lf 983107)) (node (lf 468400752277372964) (lf 53331750395921) (lf 3211543) (lf 468400752277372964)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 6107619411) (lf 3227943)) (node (lf 112711552868493) (lf 3557187603) (lf 53332690034775) (lf 3309933)) (node (lf 47830433718291) (lf 4228358177) (lf 1007723) (lf 1335422)) (node (lf 10805780625) (lf 1794243) (lf 68727731888189) (lf 15772319828))) (node (node (lf 13221568645) (lf 11879686309) (lf 51682885648454) (lf 3309875)) (node (lf 44532435656713) (lf 103366241058964) (lf 53332555735073) (lf 98965710602256)) (node (lf 17593863946260) (lf 46734412161093) (lf 16980484269) (lf 13087703092)) (node (lf 29140078338053) (lf 5436465223) (lf 69827176546398) (lf 131956428636256))) (node (node (lf 11208351879) (lf 11879702695) (lf 14967070875) (lf 3293511)) (node (lf 3422740499) (lf 8254890043) (lf 15906414757) (lf 10201096216)) (node (lf 155037179789339) (lf 56630687883271) (lf 131407344681134) (lf 704579)) (node (lf 56627600613383) (lf 16040714383) (lf 3318163) (lf 1032299))) (node (node (lf 79791760533807327459983364) (lf 3288670225) (lf 123709890978005) (lf 3293533)) (node (lf 99516071190675) (lf 11658900734477227950124) (lf 66528037642343) (lf 1335363)) (node (lf 10403111055) (lf 647245) (lf 9445818464107209818288) (lf 1032259)) (node (lf 97318121824421) (lf 101553310987325458780586000) (lf 3326231) (lf 97318121824421)))) (node (node (node (lf 1089541) (lf 1925295) (lf 50583239802948) (lf 3162411)) (node (lf 918828891648401540) (lf 33538661834773) (lf 69825498701903) (lf 3260783)) (node (lf 10268893331) (lf 4161241136) (lf 68727060930637) (lf 11274879016)) (node (lf 15100813465) (lf 5436448837) (lf 68727664771132) (lf 14228111444))) (node (node (lf 13221798021) (lf 11611185293) (lf 123709622493337) (lf 3277119)) (node (lf 97316511015053) (lf 1515671) (lf 53332622835744) (lf 9664380944)) (node (lf 119307280507017) (lf 11953832472922519257092) (lf 1957999) (lf 123157382692916)) (node (lf 11611218085) (lf 7449731143) (lf 141304224686305) (lf 876646))) (node (node (lf 22541666164743) (lf 12819226767) (lf 68725987057755) (lf 3244363)) (node (lf 29138736029715) (lf 4501284810151336230938) (lf 15570862244) (lf 10201251864)) (node (lf 12550627475) (lf 44535120453701) (lf 62129722695729) (lf 835651)) (node (lf 11745435815) (lf 62127843434569) (lf 3211529) (lf 16107159664))) (node (node (lf 92919001325703) (lf 91882494582086001678942224) (lf 16980353243) (lf 3277151)) (node (lf 117110136283283) (lf 12685058221) (lf 66527500754985) (lf 14228414548)) (node (lf 999887088542466190) (lf 647235) (lf 1007667) (lf 15033172040)) (node (lf 128105521225897) (lf 123709085573265) (lf 3277083) (lf 128105521225897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da2c9c5170b25 0x126c21b47e7869e 0x12442d647e986aa 0x1fb607481368fd7) (w 0x4340e382ff055d 0x1fbe2c485ba838f 0x5b23f8c4110871 0x107a3f9c23d047e)) (q (w 0x16ea3fac59b0afa 0xd3c21e47f78afa 0x1fee2a085b88ff3 0x169a3fec1c3056d) (w 0x12a41cd47ff8a56 0x161421c48018956 0x201620884209007 0x201e08f81230039))) (q (q (w 0x1d2a30cc6a10c31 0x53a404c7470a56 0x42c214480b8332 0x203e355865c901b) (w 0x1c9234ac6a10d29 0x52a408c721087e 0x10fc3bd48138332 0x13dc2b348158efe)) (q (w 0x20662be85b6902f 0x1aac2fd481b886e 0x46a40ec67b0bf7 0x6440be481f8bde) (w 0x208e0c8817e9043 0x17d2412c52b0b5d 0x1a0c33145d78bae 0x17d610b83870c4e)))) (q (q (q (w 0x206a413c0ff0565 0x18a21e0c3c1078a 0xb0a1e2c2170bb6 0xc0c2d5462983c6) (w 0x20a618483229037 0x17c2415c1910295 0x41439d45f18d4e 0x1244214482d8206)) (q (w 0xb1c1648718905f 0x17de2ed85f69063 0x8dc11148338236 0x1c4c3b8801c906b) (w 0x14c629885ae8ee3 0x104421148378926 0x20ee18182b29073 0x16ea41ec1df0585))) (q (q (w 0x1614211483f8b1e 0x189e31382169083 0x155a421c5410b79 0xa242bc43d187a2) (w 0x1fdc21c45338a66 0x1c0c3ac8806908b 0x201e3bc8806908f 0x167a424c45b0b3d)) (q (w 0x2136178884b8b12 0x12b2427c10102a1 0xbc42cf445788ae 0xe1c407869a90a3) (w 0x127421b48538a9e 0x215e19a836e90ab 0x173a42cc0710d61 0x34311885b8d4e))))) (q (q (q (q (w 0x1724322834090bb 0x88a42fc3870cb6 0x14742b443018602 0x218e22d842c90c3) (w 0x197a180c2fb0601 0x216e1c3800d10b6 0x12e2432c51d0b39 0x173440f486788ce)) (q (w 0x16722e6c00d0b96 0x104442a486985e2 0x21b60ae845890d7 0xbf617e83050445) (w 0xf629d803d0765 0x176229dc1c309b5 0x37421245d98bb6 0x1724322833e8bb7))) (q (q (w 0x21c61c3865b10df 0x166a439c0fb0565 0x4340ba48758b12 0x21e61f884be90ef) (w 0xc9243dc2790649 0x62c25e487d84ca 0x22061f884c090ff 0xbc4441c18b0641)) (q (w 0x221e1788324910b 0x2226283827903e5 0x141c445c3f106e5 0x223e290859c911b) (w 0x4ea448c50703e5 0x173c0064893822a 0x6c426e45cf8ba2 0x22560c5813c8ba3)))) (q (q (q (w 0x1a9244bc15b0301 0xe9c2cd4899878a 0x172434785269137 0x85a44ec3870cb6) (w 0x1cc1b9485d90ba 0x22860e482b0913f 0xa9a451c3f30981 0xbc407488a58afe)) (q (w 0x22a623288a790a2 0x85a455c3f106dd 0x1cc1b846238c46 0x197e32f8386915b) (w 0x22be17f82f90445 0x107c458c57d0b3d 0x22d601a80889167 0xaa245bc23d0565))) (q (q (w 0x23c0ba48b981d2 0x22f629b85ac9177 0x108a45fc53709b5 0x15fc2dd48c1866a) (w 0x17242e3800c9187 0x3443785c68b93 0x119407488048b8f 0x23160ae839a90df)) (q (w 0x9542a7830b1131 0x4f244cc5b70b76 0x21e438f48c781ca 0x37422d84289193) (w 0x23360c588789197 0x5c2432c2f110c9 0x9f419248cf82b2 0x234e04980c891a3)))))) (q (q (q (q (q (w 0x2356153857f0b3d 0x136a2fcc6a90bf1 0xa2c06441f783ee 0x23661f984be91af) (w 0x10ba46dc3450859 0xbc442448dd868a 0xa9c06e842c9093 0x1c8c24e873291bf)) (q (w 0x238e20b885491c3 0x36a472c49d0979 0x23a607e88e782b2 0x31a475c1250291) (w 0x21c06548ed8102 0x23c60ae817091df 0x532479c15902f9 0x6440c248f58322))) (q (q (w 0x148417a859c91ef 0x23ee08a843a91f3 0x203e1c3880f0cf5 0xc1a476c08f11d9) (w 0x96c05848fd85c6 0x240613b832491ff 0x23ba481c1cd0569 0x15242db48ef851a)) (q (w 0x6041e988c4920b 0xf4e1998801030a 0x136a400c0731121 0x10ba1d7c4df075e) (w 0x1cc0f94891866a 0x241e1fa8568918b 0x242621d858109d9 0x32a485c3f506e5)))) (q (q (q (w 0x15042db490d814e 0x1cc03686ba921f 0x244e19a84e09223 0x5d2323c6ab0c8d) (w 0x15342fa4915847e 0x160427849178a96 0x246e29f84f29233 0x16da48ec57b09d9)) (q (w 0x1354215491f8b12 0x53c019814c9243 0x249605382629247 0xb92493c48b0b55) (w 0x56c0b8492982b6 0x142427f87809257 0x24be28e84e0925b 0x1e4a498c5a90fa9))) (q (q (w 0x20d2499c7990a82 0x150448f483584b2 0x17662ec800c926b 0x10ea49bc07106e9) (w 0xd3c2794939869e 0x24f605381849277 0x24fe1fa85410acd 0xb0a45bc8b70569)) (q (w 0x250e0e889418612 0x1b224a2c5410ac9 0x6124a3c27904ee 0xc4c4a4c2c304b6) (w 0x253620480cc9297 0xa424a7c03902e9 0xd3c1b84237846e 0x254e241842892a3))))) (q (q (q (q (w 0x16e24aac0370855 0x14143c349578b12 0x15c47f49598a12 0x155e28d855691ff) (w 0xd722aac51b0aa9 0xcc41a3435d8666 0x79e0d781e6868f 0x73a29ec5190a79)) (q (w 0x146c1e841cf835a 0x20d60d6883487a3 0x14a2292c5110a49 0x144429345298a22) (w 0x76e0d381da8a4f 0xa620eec1a703b9 0xca41a041a98352 0xcfe194833e8533))) (q (q (w 0xd621a0c32b06b5 0x144c2a843598656 0x153e289854e86b7 0x6e2269c51509a5) (w 0x6940dd41b9834a 0x6ee38b8806834b 0xf4a2a8c19d11d9 0x128c1e043d3832a)) (q (w 0x201e28989168783 0x32476c4f9127d 0x172c00645d58baa 0x362e9800c8b97) (w 0x85a2e9c61f042d 0x189410b461f8c42 0x188631981a8842f 0x6a2312c6350351)))) (q (q (q (w 0x18dc0d446318c62 0x18be31781a88c67 0xe1a0d4c6390351 0x19741c346358cb6) (w 0x18e633083868c6f 0xe1a32dc663070d 0x1a2426943878cca 0x198634684d28cbb)) (q (w 0x134a331c68b09a5 0x1ab42c944d38d0e 0x164e35785928ccb 0x1942309c6a90c25) (w 0x1aa42e946518d52 0x18be354862e8ba7 0x134a31ac6a90c69 0x1aac30444d38d52))) (q (q (w 0x19c635586708c13 0x172a343c6ab0d21 0x1aac30f45cb8d56 0x18c635586308c3f) (w 0x179a31bc6ab0c6d 0x1a9c30545e78d4e 0x185e35386168c17 0x194a324c6a70c91)) (q (w 0x1a9c31046538d4e 0x1976353865c8c43 0x1a7a306c6a10c19 0x1a8432546898d42) (w 0x195635086548c97 0x32335c6a10cd5 0x1a8410b400d8d42 0x18e63508638842f))))))) (q (q (q (q (q (q (w 0x17aa2f0c6830bc1 0x1a0c30045eb8d06 0x180e34186028c03 0x195a326c6830c99) (w 0x1a0c33646578d06 0x19de34186768cdb 0x1752340c6830d01 0x1a0c32d45d58d06)) (q (w 0x184632186108cb7 0x178a30ec6430c39 0x190c2f645e38c86 0x181632186048bdb) (w 0x720d4c6430351 0xe4400e46438ed2 0xcc6198801c8723 0x72341c7670039))) (q (q (w 0xccc00e4327864e 0xe2e1c5801c8667 0x721cbc3970039 0x1d4400e468b8e3a) (w 0x1a463aa801c8d1b 0x7234fc7750039 0x1db400e46a18ef2 0x1aa63ac801c8d4f)) (q (w 0x72355c7610039 0x1d7400e46ad8db2 0x1b6639b801c8d5f 0xe6a00ec6b90039) (w 0x1be41cd401b8036 0x4e009839a8d73 0x1ae200bc0170735 0x1c34321439b8e1a)))) (q (q (q (w 0x1a0e38586828c87 0x1982193c6f7064d 0x6ac33146618356 0x134e0d584d28cc7) (w 0x1a2a32ec1ab0cb9 0x1bf4346468b8de2 0x1a4637f86908d73 0x1a8234fc7150d3d)) (q (w 0x1c3c35346a18e2e 0x1aa638186a88d4f 0x1ab2355c7090d55 0x1c1435746ad8da2) (w 0x1b6637986d88d5f 0xaa200ec6b30039 0xa5442e46b38b06 0xa9c0da86f9852e))) (q (q (w 0x6c3b8470d8556 0x1c763e88013002e 0x1cde09381210661 0x1d4609381210ee1) (w 0x1d023aac1c30569 0x173a3acc739069e 0x10e421e841906a2 0x1d1c2a087408ebb)) (q (w 0x1d9e0e082b48ec3 0x10b23b4c503120d 0x62c440476d866a 0x96412f80c48eeb) (w 0x220601d82b08ef3 0x216e20a841310b5 0xa9a483c3f106e9 0x75c42e48419082))))) (q (q (q (q (w 0x126441f491783aa 0xf8c1f68386907f 0x256e07d8690927f 0x12fa06ac0d502a9) (w 0x144c2b2495d8b6a 0x11741c3495f8a22 0x47400685f292c3 0x196c34b852892c7)) (q (w 0x117424c84bc92cb 0xbdc10b863a92cf 0x18ee00685e885ef 0x25a624881110851) (w 0x17d24b5c08f0199 0x12e42a3859108c6 0x25b641f85bd0b76 0x1f6400980170d41))) (q (q (w 0x25c622d842092df 0x13b24b9c51d0ac5 0x144c2b149758a82 0xf0c2b149778a22) (w 0x25ee039813a92f3 0x158a431c0dd10c5 0x16743e9497d8a82 0x10a24bfc5110a2e)) (q (w 0x145c2cd498181ba 0x26162c6859e9307 0x261e126824f0b71 0x26261968329083d) (w 0x262e126824f0b79 0x263628b85130b71 0x199a315c5d30c55 0x263e1fc86678c6a)))) (q (q (q (w 0x188a492c3131249 0x264e16c89918c42 0x260a4cac2d30b0d 0x8a42d149838a22) (w 0x26661758984932f 0x13c231dc63b01e5 0x39c09e499b809a 0xf0c276499d80ce)) (q (w 0x266a4d0c3bd133f 0xdec1fc499b8096 0x38423949a38702 0x197c31c85cf0cea) (w 0x145c28985b6934b 0xc2c2c885ba934f 0x26ae28e85a69353 0x127c25f83bb0b6d))) (q (q (w 0x26be1858320935b 0xcc24d8c0d10c75 0x1cc09e49b3807e 0x26de1f98374936b) (w 0x265a4dcc02903e1 0x44c34f4997845a 0x26ce0d689b29377 0x16e24dec69d0a9d)) (q (w 0x100406449bf8b22 0xe8c3fa49c18152 0x1a942a747f5873e 0x2176179885c9387) (w 0x26ba4e2c58b0b3d 0x9bc31349af85d6 0xc0c15b49c784ce 0xc8a4e5c1111393)))))) (q (q (q (q (q (w 0x5c35449cd861a 0x273e3d3801b0026 0x17d24e8c63f061d 0x104c20f49d39352) (w 0x275618487f68827 0x31a4ebc08f0191 0x276605484010326 0x7ca4edc33506e1)) (q (w 0x126432d41d383a6 0x6c4b749dd893e 0x37441d496f8fb2 0xfbe1f784c093bf) (w 0x1a9a4f0c2850191 0x278e3e6801b002e 0x10aa4f2c2f30649 0x220415949e781fe))) (q (q (w 0x27a604a81749103 0x27ae14280a70191 0x27b608888af0565 0x26da4f7c0a30189) (w 0x44415b49b780de 0x267e1a6899e93e3 0x12fa4f9c9890ea5 0x193434b49a19342)) (q (w 0xac293833f13eb 0x9fa4fbc4210466 0xedc276462b8c56 0x26864d089f98776) (w 0x1d3a4fdc69b06b5 0x27f6195832906de 0x149a4ffc2730649 0xb0a500c5d30d1e)))) (q (q (q (w 0x28160e88a03822a 0x169a503c1030565 0x9f43b44a098b7e 0x282e1a787268ed3) (w 0x1a2a506c51d09b9 0x7941614a0f8026 0x284e03d868a9423 0x28562a1834d09d9)) (q (w 0x283e00d8017141d 0x285e38f84fd0e4d 0xefc2a485910be9 0x286621b85bd0b76) (w 0x74448cc9190fcd 0x1fe418481150586 0xd3c27e87ef1437 0x287e281872c943b))) (q (q (w 0x522510c4110fcd 0x240a511c1010102 0x7441614a258226 0x28a60748420944f) (w 0x1762515c5470b6d 0xe1c3ae81170232 0xf041e34a2d8cbe 0xf1e2a3834b0783)) (q (w 0xdca517c335084d 0x4344814a31869e 0x28d612b81e69467 0x28de16180570309) (w 0x228251cc06f1215 0x125c25e48a185fe 0x265c1924a3b88be 0xcf4212499785e6))))) (q (q (q (q (w 0xcf631b85cb08d2 0x113e224844f0841 0xca419680e90845 0x28fe2c48586947b) (w 0x2622520c085109d 0x10fc4064a4388ca 0xcac28188aa948b 0x102426648ab8652)) (q (w 0xcac47d4a478b7e 0x2bc0c248fb865a 0xcb419588549493 0x27f41ed84c89497) (w 0xcb4195843a949b 0x294602e8370949f 0xdc21e6c3cd0309 0xca41958a538a12))) (q (q (w 0x17452bc74f14ab 0x14243a74a598e36 0x2976276875e94b7 0x297e08a843b0ead) (w 0x2952530c32d0656 0x12ac5244a5580e6 0x298e30581b89493 0x4040ba80310295)) (q (w 0x29961b8874e8063 0x299e0cb80870291 0x136a534c481085d 0x6542654a6b8a56) (w 0xcb4195843694db 0x29c60cf815094df 0x20aa539c1230309 0x4143a9482b822a)))) (q (q (q (w 0x255a53ac0dd0846 0x116c2d34a778a82 0x16fc3ff4a798a56 0x29f6122853c94f7) (w 0x29fe194832b06e1 0x10dc3ab4a8180ba 0xcb419584951507 0xcbc1968a3e950b)) (q (w 0x2a260cc84c8950f 0x223a545c09502e5 0xfd42b3488f85e6 0x11ec22c4a8d84fa) (w 0x2a3e13c856688b3 0xa92548ca4b0eb5 0x2540664a9385e2 0x1bd43154407880e))) (q (q (w 0x214193462b8ec6 0x119420f4a9580fe 0xc0445e8222952f 0x10ae082842a9533) (w 0x29663b782c914b1 0x108c21d80dd1055 0x20ae194832d0656 0x2964415842b0ea5)) (q (w 0x21543bb442b8eae 0x1d6c3ab832d0656 0x10ac47d880a9057 0x53247dc82b0eae) (w 0x20ac194819914ea 0x1c6a215c42b065a 0x10ac0908a9514ae 0x10ae3b788fb00ba)))))))) (q (q (q (q (q (q (q (w 0x1d6a47dc19f0299 0x21543ab4a59833e 0xcbc195897494eb 0x20a254ac4fd12eb) (w 0x20a60a482c3030e 0x1d6c412c5bf1049 0xb9c17884b70ee6 0x2a6e22d831f0646)) (q (w 0xcb419585b51505 0x2a6c16387349507 0x178430d48299052 0x7b405c81db00ea) (w 0x2a0c4148009000a 0x27f406e81d104a6 0x27cc21184f109da 0xcb41958a7f00ba))) (q (q (w 0x13f4096832f0652 0x1ddc54a876b0836 0x2e6129835a800b 0x22ac34484f109da) (w 0xcac21d811b0be6 0x2c004832d06fe 0x215427e812d065e 0x1d4c21f875b0eae)) (q (w 0x16196832b000a 0x298421586898e9e 0x109a215c76f0ebe 0x42c15a48298906) (w 0x1cde1a2873693e7 0xcb4195885514b1 0x2964540814e94b3 0x1d5c3af84fd000a)))) (q (q (q (w 0x163b7874f0eee 0x1322530c4fd0ebd 0x116c3ad8a81892a 0x212c42a843714b2) (w 0xcb419587770eae 0x14244fe83db05e2 0x1dbc3a782c90e36 0x296600282c70e6a)) (q (w 0x175c4cc89c70649 0x10dc08d84b1096a 0x10fc3ad8757149e 0xbc428489fd14b2) (w 0xb2439a876f0e36 0xcac3a78005058e 0x243b186f5065a 0x20aa002c12d0016))) (q (q (w 0x66452649fd887e 0x1dcc542848313fa 0x29d43bb4005800a 0x16002882a93fb) (w 0x143b78a610e9d 0x1621586f70e6e 0x6443b786890299 0xcac21180dd14be)) (q (w 0x143a98329065a 0x67c0a4442b8ebe 0x107c22d8a7a8d13 0x1d4c19683290e6f) (w 0xb6c18f482b800a 0xa8415185d30b0e 0x1bd40ee81ef0366 0x1c6c19780090ec6))))) (q (q (q (q (w 0x1cd419484230592 0x143a9842b058e 0x159216dc613065a 0xb6c10785490a52) (w 0x1c6c13c837912ea 0x1dac3bb842b0592 0x19bc33a86951056 0xe0c1bc877308e2)) (q (w 0xcb4194875b083e 0x77216dc0050ea6 0x188c0f786958c2e 0xc2c4ba82a1111e) (w 0x1ddc5438589061a 0x1d8c37a8279063e 0x108c164871b0012 0xcb400287530652))) (q (q (w 0xb1c39a82db05e2 0x2a0c52e40058856 0x2802415c32f0656 0x20ac18f826704de) (w 0x2a1c2c482950b3a 0x1c6c1bc87630dea 0x1cd416d82f10592 0x1ddc002842b058e)) (q (w 0xb6e11f81ce800b 0xcb419589fd0009 0xb243b7871b14b6 0x13f427640058856) (w 0x10ae197832b06f3 0xc8414a82ef0c55 0x1bc09985870646 0x25d42d8854d1506)))) (q (q (q (w 0x1d7c27e842b06e2 0xca4196832b0eee 0x1436b8a55065e 0xfec336861a8857) (w 0x10dc215874e8c57 0x1d5c195832d0876 0x16c62d887768857 0x264c19082d31321)) (q (w 0x1bd600587630dea 0x9bc1918a83061d 0x18c430c863d03b6 0x2437a82110c4a) (w 0x2992005c2530016 0x16c42c3800b0266 0xcb419584ed09e2 0x1436b832f0652))) (q (q (w 0x2c27e874e8017 0xcb4195843b086e 0x2e3af842b0eae 0x1b5a099c2c50ea9) (w 0x1a42215c00514aa 0x1e5c00b80130036 0x3d408086908b63 0x1bd6208843a8c63)) (q (w 0x1d8e1d48449070d 0x76a415c03f039d 0x264627684f104a6 0x28524fec1110569) (w 0x3ac2ec4a1589f2 0x11944594a4d81c6 0x5c00d86ac94ab 0x36a52cc6e70026)))))) (q (q (q (q (q (w 0xbc42944a5b81fe 0xc4c1888a9894bb 0x13f428187c294bf 0x2996170822294c3) (w 0x29d62d585a70486 0x278e3e6801313c5 0xa9a541c1250585 0xbd42cf46f98df2)) (q (w 0x2a56220814c950b 0xe8c1db835f131d 0x168c21b84b90b16 0x104423288b30b3e) (w 0xa5c01685cc931f 0x173620e82a70556 0x16741d482311401 0x8c42d14a018b3e))) (q (q (w 0xd6254cc2f5054a 0xd3c2784a9b876e 0x2a7e31b881e953b 0x2a72550c33509b9) (w 0x212a0d3c1ab034e 0x68c06541ab88b6 0x206421c4aa38812 0x2a962f180769033)) (q (w 0xdba553c2e70b59 0x12544874aa9874e 0x162424e85b69557 0x2abe0c88148955b) (w 0x1672558c4651009 0xb2c5334ab38a4e 0x2ade1af84b8956b 0x2ae6093807f0291)))) (q (q (q (w 0x1bec38384fd034d 0x11040a541a78e22 0x1c1e24885aa8df7 0x24320afc15f01b5) (w 0x10fc4a947118502 0x2aee1e484d092a7 0x161a4a9c10512a5 0xe842394abd8b1e)) (q (w 0x21fe24e887e957f 0x2152560c3130309 0x2b0e4d683b70afa 0x1c02562c2c90291) (w 0x1436b41a7834e 0x198e1978662800b 0x198232ec32f0cb9 0xcbc2694661865e))) (q (q (w 0xec61d88a7c89a7 0x1d8a36bca3d0009 0xb2455c47018a22 0x259628889648ec7) (w 0xf1a51ec22f14b9 0x3c04643c78946 0x11a43fa408b8116 0xf1e1ef83c6811b)) (q (w 0x216c5268961083d 0xdc41f383dd00c6 0x1fd60d380eb06de 0x216e22e8463070d) (w 0x285a4b0c3030e0d 0x216436d4a17925a 0x17c0f848599222 0x69c2e3491183ae))))) (q (q (q (q (w 0x297623f881a8b8f 0x1d5253ec3db06e5 0x45c21d475581fe 0x132a563c34f0832) (w 0xd3c2764ac98886 0x2b363b6836e9597 0x150421d804b09e5 0x196c2ec866306a2)) (q (w 0x69c2c083c7070e 0x2b462c08420959f 0x281a569c04703b5 0x45c21c42cb8596) (w 0x1fc0f1820895ab 0x18dc33d84a695af 0x2b6e3bb87d715b3 0x2b761c38461083d))) (q (q (w 0x2b7e0d385d90b8e 0x2b86234889b083d 0x107c2cf802b10b9 0x3b242ec1a70842) (w 0x2b8e0d385c90bca 0x16a572c2270349 0x986130855306ba 0x16b255dcabb0995)) (q (w 0x12242664ae78916 0x94c2b34ae98806 0x15f45154aeb8496 0x2bb6179859e9457) (w 0x2992577c18913fd 0x5bc0b8825f0482 0x16da532c1811046 0x5fa578c58f0942)))) (q (q (q (w 0x19641ac4af38336 0x128425185f495eb 0xffc0094af7834e 0xe8425e4af9880a) (w 0x69c44c4afb897e 0x201e0d388069133 0x1c324b6c1a712d9 0x69c48b470d834e)) (q (w 0x17260d385c8922f 0x172a006c1a70019 0x69c2ec45cb834e 0x173e0d385ce8bb3) (w 0x189a2eac1a70ba9 0x69c1e24627834e 0x188e0d38622878b 0x187a2e9c1a70ba5))) (q (q (w 0x69c10b461f834e 0x1d760d3875c842f 0x274a4b1c1a712c5 0x69c2fa49d3834e) (w 0x264e0d389928beb 0xbda4e3c1a7138d 0x69c4d242f7834e 0x18ee0d3863a934b)) (q (w 0x28624d8c1a71361 0x69c19e4a19834e 0x28b60d38a2c867b 0x1be22e6c1a70b99) (w 0x69c50046f9834e 0x69e0d38a4c9403 0x15d2526c3dd0be9 0x78c1054afd8a56))))))) (q (q (q (q (q (q (w 0x21c3614aff80fe 0x4043b84b018dc6 0x45421c4b0381ea 0x2c1e31c8674960b) (w 0x17543134b09957e 0x153c2e7869c9617 0x1f9c42a83bf06a2 0x1e42e485dc961b)) (q (w 0x6e42ea860e80f3 0x188c30b81da961f 0x2c4e25185bc9623 0x12f258ac3f10acd) (w 0x16f258bc49708ba 0x161c3328b19893a 0x1dc403f814e8ccb 0x1aba520ca410ea2))) (q (q (w 0x1ed400d8013002e 0x2c762ec83869637 0x2c7e1ee834b06dd 0xbc41858a010549) (w 0x15ca590c57b0b06 0x90c0ba4b238a16 0x19bc2364245848a 0xa45874b258c6a)) (q (w 0x158a593c2a5054e 0x2ca62a385b70772 0xd440ec854d09e5 0xe1c32f81a70cba) (w 0xd2c21b4b2b8bea 0x69c3304b2d8946 0x207a597c34f06a2 0x89c37c481f8b96)))) (q (q (q (w 0x4f415581190046 0x85c4e84b31826e 0x2cce16282b093a3 0x197a59ac0d115c5) (w 0x153a59bc49b092e 0xb1c4814b39849e 0xcdc58e4b3b820e 0x2cfe089842c967b)) (q (w 0x1f525a0c5190b51 0x146422d84650b5e 0x2d1624e87ee9687 0xd625a3c0730f09) (w 0x197a329c65f0ca6 0x6c44894b498cba 0x244e28c81f506ea 0xe3c1b8834f139d))) (q (q (w 0xfda5a5c399072a 0x127425183a30cce 0x251440c856715e2 0x2d363b2850f0a82) (w 0x754015893b10e1 0x20145788af7083e 0x13ec3b2850f0822 0x273c2a085890b6e)) (q (w 0x133422d859f05a2 0x14841ed84950772 0x25142b385b70a3e 0x1f642a0858914ee) (w 0x13ec1cc8395071e 0x2d3e3cb872b0f9a 0xdba5a8c5210be9 0x6c45504b53869e))))) (q (q (q (q (w 0x2a8603981f506e2 0x2d563958b4703e5 0x244a57ac5d915e9 0x1fac3ea4b5780e6) (w 0x136c41584d896b3 0x161a415c519043a 0x4040a44b5b8cba 0x3dc083864296bb)) (q (w 0x16402b88f696bf 0x116c2d687d480b3 0x2d8e24284cc96c3 0x14ea5b2c5190b4d) (w 0x7ec26d453b8a32 0x146421e81150586 0x7ee3e0834f092a 0x7ea29dc53b0e89))) (q (q (w 0x1e141a7843713aa 0x7ee24a87c10f4e 0x1f342e28a771261 0x1ed40c686c7051a) (w 0x1d124eac7c10a32 0x2b9c16587d505e2 0xb9c28c81890dce 0x13b421a8b4c8597)) (q (w 0x1fec2de857b1596 0xa343e684f70a82 0x2d9e3e082650d8e 0xb2e13282cb0645) (w 0x127425e87ef16c1 0xb9c16587b513aa 0x2d9c18f87a70a32 0x2a0a165c7a704ca)))) (q (q (q (w 0xd3c5a649d58592 0x150427b82651212 0x8c437c4a838f82 0x1d1432182ab003e) (w 0x60416280a302b2 0x46409782c3030a 0x13dc4a28a83022a 0x624363828d0f9a)) (q (w 0x9943b2850f030e 0x2754373830d0f82 0x2d3613283250612 0x16b43da845b10fd) (w 0x146417887d515ce 0x1b9c5a6853b05ce 0x1e9c165830913aa 0xbc45ac41fb83f6))) (q (q (w 0x1f62165c51905ce 0x105c21b41fb83f6 0x2d3627e87848a77 0xc245acc2f1063d) (w 0x2da618489d496c3 0x1f425b5c7f70fcd 0x40c15a41fb83f6 0x2dbe1a7878496db)) (q (w 0x2a825b8c18b0645 0x1f041a782650a32 0x2dce19a84d89543 0x18dc33483fb06de) (w 0x2cb421b8ae10942 0x1b9c21f87970822 0x1464287834f1542 0x13fc2c487b50eca)))))) (q (q (q (q (q (w 0x17425bac7a70f82 0x6d415245d18a32 0x266c40f874505e2 0x160420c82c3058e) (w 0x10f421b83090b0a 0x1f0427f87650fde 0xb1c0a64b778dce 0x212c17887450206)) (q (w 0x2ddc24a84c908b6 0x1cac0cb82910812 0x87c10e828f0dce 0xd3c55086e7024a) (w 0x2dd43e084ff0f4e 0x15c42df87d50f0a 0x1ed428d85190812 0x2cc14885590fa2))) (q (q (w 0x1cac10f821d051e 0xbcc2fa4aa183f6 0x2dde0da81f496eb 0x207c163806b0e8a) (w 0x28b25bcc7650dce 0x2bec09e81f50052 0xb0c5bc818b00e6 0x266c2db83090a96)) (q (w 0x105c20c87f7022a 0x1f9c21e857d0b02 0x1e143d3849d069e 0x143c3e884ff1542) (w 0x1cac3e082650eca 0xd3c48c41fb83f6 0x7ee0fd87d89233 0x188a550c22f0649)))) (q (q (q (w 0x11842cd4b7b8c16 0xb1c1574b7d8b16 0x1f5417887450206 0x99418f82e71682) (w 0x2dfe285872a9683 0x24c25c0c07303e9 0x24c628c82e705e2 0x99418f82e7140d)) (q (w 0x6c45a381f4940f 0xb9c5b382b10e56 0x1b9c191831f0312 0x9941618309140e) (w 0x1f643e881fb09ea 0x28cc3214a078f4e 0x281e503812b0252 0x2d1e08a89390f09))) (q (q (w 0x15b45c1c443099d 0x66c0fd82910ade 0x2e1610f821d051e 0x2e1e24a8b6f086d) (w 0x2e163d387c1170a 0x1f045c28b8716c5 0x7ec148856d0ade 0x87414787a70336)) (q (w 0x1cc5a54b85843e 0x4442168785066a 0x2e142088797090a 0x1e9c39584f50f82) (w 0x190a5a5c6e703f6 0x28c05f82e710ee 0x614192845b02b2 0x12b40c5887f0302))))) (q (q (q (q (w 0xafc5a581930f6a 0xb1c14786e7057a 0x87c10e8a0703fe 0x7ec1328399072a) (w 0x236a05fc7a70fb2 0xa9c3cb80dd090a 0x2d1c32185850822 0xb34161812b0252)) (q (w 0x6243da86c7051a 0xc7c19283090316 0x1f043a282651262 0x7ec2b686e70f4e) (w 0x75c40f42bd817e 0x1fe43f389190832 0x28c321801f0f0a 0x12740c0818502b2))) (q (q (w 0xe641ca87b5095a 0x7ec27a87a70eca 0x61c09687d90f82 0x120c42587d490ef) (w 0x21dc21f84d108b6 0xc940c3831f0612 0x207a43bc7d904ca 0x38c5bc48db81c6)) (q (w 0x13b422d81d715a2 0x12542da84cd09e6 0x1e141a78939086e 0x15b43e084f504ca) (w 0x1cac3ec812d0ade 0x1e9c20881fb03fe 0x16a40b585a6940f 0x12744c781810faa)))) (q (q (q (w 0x1e5c50387b5095a 0x1cac14780b310ee 0xc240c382c303fe 0x494498831f064a) (w 0x15642b6856f057a 0xe641ca821f043a 0x9943b285190a1e 0x7ec05f87450f4e)) (q (w 0xc2450140bf8fb2 0x7fc5b38a8302d7 0x1f3414982910166 0x7ec10f821d017e) (w 0x2fe3d387d90fa2 0x2fc28c81f903ed 0xae4158874483ef 0x61417382cb0362))) (q (q (w 0x66c18f81ef00ae 0x1ed4395828f03ce 0x7dc08a84950b6a 0x160449c843710aa) (w 0x8741a784f109e6 0x2fc0e88265043e 0x1f043c284fd0fb2 0x2d343e040578f4e)) (q (w 0x7ee5b787a683f3 0x99405f81d116a9 0x2d020ffc1f903ee 0x174421b856d0b6a) (w 0x1e9c1a384f30822 0x6c40ff86e703f6 0xa440f381ef001e 0x8740fc81f70e56))))))))) (q (q (q (q (q (q (q (q (w 0x744132838f043e 0x15c3cb87c1017e 0x15142fa40578fb2 0x7de1518324817f) (w 0x167202bc0570fa1 0x121440641ff8b12 0x26442ea861a851f 0xae622f88068527)) (q (w 0xaf63f385811595 0xfc41a3c49d0971 0x16a607488408adf 0x17460828857085d) (w 0xc92406c8cd0f09 0x9e418f48578316 0x24c622f84b890ef 0x190a4c7c49d1439))) (q (q (w 0xbd448b4a038146 0xa9400f80df05da 0x6c40e781f10552 0x1cac3b2850f043a) (w 0x37c58e4a078e8a 0x2a0e14a82a4943b 0x127c568c54b0b6d 0x2d1e01589b09683)) (q (w 0x2d2e2ec864f0531 0x2d562ca84af0b85 0x13f41b9834f0f4d 0x1b1c03787c10fa2) (w 0x146c2ba83db0812 0x104a5b3c0570a32 0x142c5b34b7988c2 0x2c2a5b3c7cd0f6a)))) (q (q (q (w 0x13c186802901a2 0x26bc09d813d05e6 0xc94462832303ea 0x227c36382770312) (w 0x1d9428783db0812 0x2e1603987d10a12 0x261c5c3c5d30d1d 0xc941d4822d0a4e)) (q (w 0x1624287884b0b3a 0x13ac1b84b89935e 0x245c18a802b12ae 0xadc0d881f103ea) (w 0xb9c17882f30e8a 0x4f406880dd1712 0x1d9428789af0276 0x1cac03987d10a12))) (q (q (w 0xa5c4b14b8b8dce 0xa541378916971b 0x281c0f881f5003e 0xcd427081b1039e) (w 0x1e9c1a78ac706e2 0x1464287821d0536 0x1cc3e885090eca 0x13ac0f84a078e56)) (q (w 0x13844ab81b1171f 0xdd448983350632 0x1f442848519113e 0x2de431b491380e6) (w 0xd7c1a683fb0cd2 0x22725c8c7650a1e 0x212c2ce854b08c2 0xc64137831b12ae))))) (q (q (q (q (w 0xcd427081b103ea 0x143c0468b9106e2 0x14242c487650a32 0x2c94425408d8fa2) (w 0xd3c3b683709723 0x1e5c08884850f4e 0x281c3a28913011a 0x1f442848b8b0312)) (q (w 0x1ed43ec872b00e6 0x271c192408d8dce 0x199e33383fa9227 0x2d545b3808d0f81) (w 0x4a4474408d8dce 0x2360468784940f 0x6243da84090d8d 0x2e143ec4b558316))) (q (q (w 0x15c28c851b0aee 0xef432f4b678f0a 0x130425f845f08ce 0xac2e78b670f6a) (w 0x4ec09e804d01a2 0x1e1444f807306ea 0x15cc27a87650a1e 0x146c2bb8b5507b6)) (q (w 0x15cc5bf80570a32 0x15c28c851b011a 0x1e5a046c6e70f9a 0x21ac1b8845b0eda) (w 0x13025b3c34f10fe 0x2e161f38375074a 0x3743ec8b670f4d 0x1cac0398509027a)))) (q (q (q (w 0x1b9c0c587d10f0a 0x2343ea85bf0f6a 0xbda5b3c7c10f9a 0xb44117830d0546) (w 0xc94191813d03ea 0x21643ec82770a1e 0x1cac04684090d8e 0x15dc5aa857309ea)) (q (w 0x15c28c851b16ce 0x130217bc6e70f9a 0x2d5417b87b514f2 0x146c5b3857707b6) (w 0x1b9c3e680570a32 0x1e9a17bc08d0faa 0xf6c25f8b55893a 0x146428d850b0aea))) (q (q (w 0x172c3164b6780ae 0x2e2e13f806900c2 0x1f643da818b16cd 0x2c8c3ea87cd0b7e) (w 0x146c3e6808d05ee 0x23637380570a32 0x10da17bc30b137d 0x2b9a515c3b71456)) (q (w 0x14644158ae78606 0x2b9e28c8ae69647 0x1ed42ac850d1645 0x156c4ab4b23811a) (w 0xf6c5b18b4e96cf 0x15044878817092a 0x34c09b4b4f8f82 0x16240ca8b4e9727)))))) (q (q (q (q (q (w 0x9e459187d50b82 0x23439587b50ab2 0x2d5c3c24b238fa2 0x2d5e242842c969f) (w 0x1414373855b169d 0xdd25a7c7d1011a 0x2b9c3a24b9580e6 0x2e6612881f2972f)) (q (w 0x12f422d85c516c9 0x62c257808d0ab2 0x2c8c5aa86e70faa 0x16dc2ae8b4e96cb) (w 0x2d3e5aa8589011a 0x1fbc48282d116e9 0x117c59487650a1e 0x2d3c2cd859d08ce))) (q (q (w 0x1f442c4808d0a0a 0x1cac5918b6516aa 0x11242cd49058fb2 0x117c49f4b238b16) (w 0x17625a7c4bd097e 0x16725b2c1170232 0x17d25cdc58d05da 0x15043e04b9d88ce)) (q (w 0x2e860468567173f 0x2342c7890f0f81 0x3940db82aa9747 0x18dc33483f7145a) (w 0x2e963b2850f0bea 0x2e945d3c3e90f09 0x2b9c3a28ba11456 0x1ed40468189062e)))) (q (q (q (w 0x1b9c5d1830b061a 0x2ea61778b96974b 0x28ac5d48ba70be9 0x2e8c5d283251742) (w 0x1ed404687650a1e 0x1f025d0c30b061a 0x1f445d08ba389ee 0x16f25d0c7d9011a)) (q (w 0x2e843ec808d173e 0xe8c2944b9f8faa 0x2345d187d09743 0x2e9e2a48622974b) (w 0x2ea622d82e70b5d 0x13ba5cfcb9f0f4d 0x20642bd81191622 0x2eae3e08541121e))) (q (q (w 0x7a4046850f0616 0x2eb65d286e7120a 0x23428789a91755 0x1b9c4828ba503d2) (w 0x23413a826d0fb2 0x2eae11485f4974b 0x2e7e5cf8ba50f4d 0x1624186888f1759)) (q (w 0x2e965cf87d9011a 0x2e7c5d287ef0fb1 0x70c2704b9f8f4e 0x2eb649f84be974b) (w 0x1b9a5d7c3351071 0x20365cf808d101a 0x11c25cfc0e9172d 0x128c5d8c6390cea))))) (q (q (q (q (w 0x20343b2850f1767 0x2e7c41c8805074a 0x1ed43ec84a10dce 0x159a5cfc80d0faa) (w 0x143c18c8b250742 0x158a5dac08d0eca 0x9d457b83a10752 0xc341858bb5064a)) (q (w 0x2343b2850f0b6a 0x2ed640684a10946 0x10ec5dbc3510b9d 0x161414b812f01ca) (w 0x8c43c282a50556 0xe8c3a2865f0bea 0xc642b3856515ce 0x1b9c04687650a1e))) (q (q (w 0x120c28c85ad05ce 0x4ec03087849773 0x39406f85cf0232 0xb9c3b2850f1662) (w 0x2e5c24185190b5a 0x2ee419282750c46 0x143c2da830d0616 0x128425186e7011a)) (q (w 0x16b4173880d0fb2 0xb7a5cbc4830a32 0x2ee62c8829502aa 0x143c31c85f50bfe) (w 0xd441b945ff8eca 0x188a31cc78507d2 0x18e42e785fd1772 0x39409a80df0bfe)))) (q (q (q (w 0x128c04687650a1e 0x16b4173880d0942 0x2b9c3a284830a32 0x1fec3e045ff8dce) (w 0x1d142ff82a70afe 0xc7c13a826d15ce 0x16b41738b970642 0x1f645cf87970906)) (q (w 0x1ed43ea808d0a32 0x18e61d28bb08bff 0x1f622ffc5ff0f4d 0x2e5e40687a7093a) (w 0x17fa5cfc4630981 0x2343e88ba3172e 0x17641ab87c08bff 0x4bc07080e70dea))) (q (q (w 0x2b225cbc6e70eca 0xe1c5cb880508b6 0x162425184a115c2 0x1d9428787d90b82) (w 0x165440684950ab2 0x104420d808d0bfe 0x4ca5cbc1870f4e 0x2e925dcc90501ba)) (q (w 0x14642248413066a 0x1ed25d2c80d120a 0x2ee43a24bbb972e 0x197c25187d89773) (w 0x45c08c80250b9e 0x201409b813d08d2 0x2e945dd8bb91072 0x1e9c40687650a1e))))))) (q (q (q (q (q (q (w 0x2e963a285ff0dce 0x15a2482c1331209 0x4444824bb98742 0x24165d287450f2e) (w 0x212c2ce851f1649 0x1f642c484a30942 0x20343b2850f172e 0xbc404687a70f6a)) (q (w 0x158a5cbc9050bfe 0x2e9628f859b0742 0x1f642ff8bb51095 0xc841368b3101d2) (w 0x1d9428782f1064a 0x2342ff86e70f4e 0xdba2ffcb97120a 0x2032373c3b9077a))) (q (q (w 0x17fe3ec85ff16aa 0x2036186830b0c4d 0x2e8c2ff490593ba 0x13ca046c7d1011a) (w 0x17fe3e08b6f0a82 0x24762a0891d0ff5 0x1f52598c7c116de 0x7442ff4ae795ce)) (q (w 0x17fe04682c70586 0x4942ff83091661 0x16d421b45ff811a 0x2dbc27884f30b02) (w 0xc2416181d10f82 0x79a598c08d058e 0x16447f8b5f156a 0xe5410f82c3030a)))) (q (q (q (w 0x1660468125058e 0x7d42ce826f0a4d 0x18d402e82e70d1e 0x40c57081490566) (w 0xb1c3b2850f0822 0xa3a10fc72b011a 0x6c410f8797087e 0x66409282c716da)) (q (w 0x70c5b6421f811a 0x16242ff82c7043e 0x2cc43f784a10946 0x1e9c573808d024a) (w 0x17fe2088ae0843f 0x234164850d1055 0x2ad607a808c91ff 0x7cc0da81b3122d))) (q (q (w 0x245e3b2850f03ea 0x1c41b9834f0f81 0xf6c20487850d8e 0x146428d85bf0aee) (w 0x1f5447f8ae180ae 0xb2439587b5043e 0x25043fd48ff811a 0x2b2c279857b03a2)) (q (w 0x1f043c2854103f6 0x250655a864283f7 0x16fc5708b7f0ae5 0x1f5402b85190a36) (w 0x23fc09281fa8ae7 0x1ed42b987cd011a 0x27c0ba41fb8f4e 0x41401880b30ae7))))) (q (q (q (q (w 0x11843cb818f087e 0x180c2db8547070e 0xc2c4068af7078a 0x874192831f061a) (w 0x4b43b2850f071e 0x2340cc845b0b12 0xc2c57b48ff8f6a 0x9b42ae85b70b72)) (q (w 0x1d94287888f11fe 0x16242ce884b0752 0x7d40d9880c91ff 0x2b8613b8071063e) (w 0x1b1c551808f1405 0x5d432d815915c2 0x10442308b2d02e2 0x51c0a187850f2e))) (q (q (w 0x15c3b2850f087e 0x167442583a908b6 0x1d140cc82f10b12 0x1f020a1c08d043e) (w 0x245e18f830b122e 0x12543f783191711 0x9dc36384090992 0x2ad40a5805d122e)) (q (w 0x212c22d8643019e 0x1d140cc812505e2 0x1cac3e6808d043e 0xaac0d9870c922f) (w 0x2a8e3b2850f1407 0x3740a5807b0ae5 0x87418f830d1546 0x10c22d808d071e)))) (q (q (q (w 0x37403d814a8ae7 0x261c13b870d0d8e 0x245c021857304de 0x212c2c487650a1e) (w 0x1d140cc812505e2 0xb243958143043e 0x50c01887cd011a 0x212c22d82c90e56)) (q (w 0x1d140cc812505e2 0xc63e6808d043e 0x2b840c789af1225 0x2cb41c3865b0c0a) (w 0x1e143cb841108c2 0x4b43b2850f087e 0x167442583a9011a 0x1d140fd82f10b12))) (q (q (w 0x2a8a0a1c7b5043e 0x3740218573130e 0x50c491814d122e 0x66442585890e56) (w 0x23409288ff0062 0x1654183874505e2 0x7ec10f821d0442 0x74454e41438f6a)) (q (w 0xc3459089d50f82 0x15ce046850f0612 0x63c05d80b51461 0xc8418f824f0a9e) (w 0x181435185730b72 0x118459683870cb6 0x10fc3c287970822 0xea409687650a1e)))))) (q (q (q (q (q (w 0x23fc2c4859d1096 0x1d14178808d024a 0x8741108595060e 0x50c3da81fb043e) (w 0x53403f8940816b 0x50c05a814f1246 0x4940cc88ff0062 0xc1c3a282f1011a)) (q (w 0x87411081fb0b2a 0xc63d387b5043e 0x237205ac3bf070d 0x74427940bb821e) (w 0xc43ec41438586 0xc45a687d08063 0x1f9c3e040318f82 0x87e18481fb8fee))) (q (q (w 0xe5425784ad00b2 0xc43ec849d0732 0x12fc1f986c680b3 0x1e1402c8187032e) (w 0xc43ec849d011a 0x12f45d4832480b3 0x25b22b9c0310a32 0xbbc3cb8a1907da)) (q (w 0x20fc18f85490596 0x1d9428787f70b7a 0x25aa1f6c031093a 0x56420586430102) (w 0x15cc0c686c70146 0x23402b8395071e 0x6040c28031095e 0x23e42a38b9c8ae7)))) (q (q (q (w 0xbc4556884b08be 0xc342b987d50b12 0x9e42e283ed0612 0x12b43b2850f0ab2) (w 0x1d141cc8395095e 0x1f6424e89a900b2 0x20aa1f6c72b0062 0x20404780cd0ad6)) (q (w 0x1b1c0ac80a30c86 0xc40468057031a 0x1e5c4b385f48ae7 0x1d9428782cb05de) (w 0x1f9c44c42cb8062 0x9bc2fa858f082e 0x2bec1ee82cb064a 0x6140c08573097e))) (q (q (w 0x1d942878309061a 0xe641ca84af095a 0x1f34018849d1352 0x1d1439583ed0f0a) (w 0x7ea165c7d900b2 0x12e20fdc031093a 0xb2c2bb83db14f2 0x146428d878503f6)) (q (w 0xc43ec849d00ae 0x23409283ed0f9a 0x414060817483f7 0x116c3cb840d030a) (w 0x212c5a185770612 0xc1c2e182f10fde 0xfb43e681fb0faa 0x88428d821d024a))))) (q (q (q (q (w 0x23402b8519071e 0xe641ca84af095a 0x1d1401887d9093a 0x644046405780b2) (w 0x15ec277405780ae 0x3062a0890f00b3 0x27540e889190f81 0x12743c2821f011a)) (q (w 0xc63ec80570062 0x3ba02bc07106e5 0x2d72046c6230bce 0xe8c2d141fb810a) (w 0x87632d84670982 0x53a10fc46707dd 0x11942cf42218882 0x7e401887a68597))) (q (q (w 0x46409c40318fa2 0x13c0f941f980be 0xe561ac8049071f 0xe661e183b90acd) (w 0x10dc1f6c04d1669 0x103600284110fe2 0x88c0ac831105c9 0x28c053868b115e)) (q (w 0x7d2172c0310de2 0xef421d450f805a 0x189a28dc7f10a33 0x175412882d1045e) (w 0xc8c19281f303ea 0x15ce09781310232 0x7bc09a8aa10349 0x171c20f457783e6)))) (q (q (q (w 0x205c2b283a30e02 0x1764307857709d6 0x10ec1cc83570baa 0x39c20885730fe2) (w 0x190e13c895f01c2 0x2d942ec83570875 0xcfc22484128d8f 0x1bd2395c64f070e)) (q (w 0x75c1ab81f3008a 0x19344068b128e8b 0x1d96194833f10e2 0x18cc16c82d3063d) (w 0x16fc18189268f0b 0xb7616e84548f2f 0x145c10a86250b0d 0xc84097851a8f4f))) (q (q (w 0x161c23082d90cbe 0x189c2c6899905d6 0x39c20885d50b9e 0xcfc56e451b81c2) (w 0x11342c347b58c9e 0x1f361df891e8f83 0x283a3e8c4a3086e 0x297456488370956)) (q (w 0xc40ca85bf0606 0x113c33c84708fab 0xca421d843716ca 0x10442108423074a) (w 0x20ae1c084708fb3 0x176421d805f071d 0x2ce44df438f96ca 0x23fe40684a311bb)))))))) (q (q (q (q (q (q (q (w 0x188a3d3c5150f4d 0x271246ec69d11ba 0x117432f491388c2 0x10dc57d84bd076e) (w 0x18ca48bc411097e 0x18ca16ec57f05ba 0x92c0ee492785b2 0x18d24a0c1f103ea)) (q (w 0x11c43ec866f077a 0x108421183a5089e 0x2d9442d47d98822 0x1084259849b026e) (w 0x17c09c496b8822 0x7c24b6cb650bb2 0x17c21d89c5809e 0x19bc2384a0f8232))) (q (q (w 0x69410886329433 0x11344a085871463 0xd2c51686150c1e 0x172c2ea866100e6) (w 0x46408b8b650b8e 0x29761d284370656 0x29e63de87970fbd 0x13ac13c83190b7a)) (q (w 0x26740f881f50316 0xd3c2e38025005a 0x9bc3114a9d8656 0x25040fa824b0c2e) (w 0x2974012802d03e2 0x2a8608c89a71352 0x45c00687a714b9 0x297621b832b0232)))) (q (q (q (w 0x19c432b882b06b1 0x25040c586150c36 0xcec012802d133a 0xa6c2ca8a9d14ba) (w 0x46408b8411086e 0x16345594a9d874a 0x17d4559c68f1547 0x1f9455ac4610c6a)) (q (w 0x9bc18c85bd12fe 0xc6c0ea84eb04f2 0xb44ce81f103ea 0xd3c1aa85c7004a) (w 0x167256ec3a50656 0xe042388ae78b1a 0x1e9c29383590c3e 0x9bc33886870cae))) (q (q (w 0x185430d861904f2 0x7d40c5831b0496 0xb44ce81f11282 0x2b7452e833b004a) (w 0x108421183a5153a 0x45c20884370536 0x77254ec7f10232 0x2b940d281f3041e)) (q (w 0x271c2b94add9282 0x45c08c85d51352 0x8bc187831c9643 0x2b940d28211041e) (w 0x1634234859e863b 0x29e43f2851b05d6 0x754274826f138e 0x2c8418e81f103ea))))) (q (q (q (q (w 0x2b741a789170c86 0x185431e860f0f4e 0x172c2ea800d0b9e 0x2a74073812f0262) (w 0x1fc408c81170536 0x146e20884370656 0x45c52e834f0b8d 0xe9421b832b0232)) (q (w 0x227c1dc838694bb 0x2d9400685c70f4e 0x2a7621a81170652 0x29e4251898d0c69) (w 0x11c433782790632 0x161a4c6c4b30b2a 0x139e16989bf09ce 0x286631a8ab51431))) (q (q (w 0x17e42e980d505bd 0x15ec2ce85270d1e 0x128c27687e50b06 0xc644bf8a190786) (w 0x263418d827904de 0xca412584b3086a 0x9401681f503e2 0x7e41d28a9d133a)) (q (w 0x108414d8423089e 0x1f9206ac51b0822 0x149c30f8ae714f2 0x128c18d827904de) (w 0x186434387a70c6e 0xca406a89410c2a 0x92c4ce84b3022e 0x9401681f503e2)))) (q (q (q (w 0x7e421083a5153a 0x108c14d851b089e 0x158c3e540d58822 0x19c3c18870931b) (w 0x10ec09c83bd00e6 0x113c19483a501aa 0x146c20884210846 0x29e61758aa281ab)) (q (w 0x190c2b989c704de 0x1a5c2e78b3708e2 0x343d385c90cde 0x17543078add0822) (w 0x39c07085cb0c2a 0xdc4224829b0232 0x2a8e21a8131083a 0xc2c2c884e70641))) (q (q (w 0x15cc57289c703e2 0xddc23184e7894e 0x4bc28d84491546 0x104400687a70cf6) (w 0x18542ea860f15ba 0x39c09880e10b96 0x2a8e14d811901aa 0x7d413b827907f5)) (q (w 0xe04250889f063a 0x10d454e8b370b8e 0x1e9c334863d0b9e 0x172c2ea860f001a) (w 0x139a18ec29b0232 0x343d3867b025e 0x18542ea860f15ba 0xa6c08c81310b96)))))) (q (q (q (q (q (w 0xddc1bd839f0982 0x1044551841f063a 0x4bc07080e70a36 0x130218ec0d50262) (w 0x139e42d841f073e 0x3540988a570639 0x17645728a0e863b 0x283a52bc611071e)) (q (w 0x1e9c306800d034a 0x13ac2dc42138426 0xc640f887a78b22 0x2a8e3078ae5138e) (w 0x161c11785b3063d 0x7d43c284e9034a 0x2bd43078aa303e6 0x2372551c3bd0baa))) (q (q (w 0x2b9418c82790c16 0x283c1ca822704ce 0xef409d8aa306ae 0x84c52b86590876) (w 0xc84272899491bb 0x271c4068591137e 0x13a42c3499584de 0xc8c2bb87850b66)) (q (w 0x175457a860f132a 0x15de46e805f026a 0xe845ca8685094e 0x293c52b8213070e) (w 0xef414d80e701c2 0x1124208831d0876 0x216c06a841d0a36 0x146c21d83bd0426)))) (q (q (q (w 0x38418e8a4f14ae 0x104414d80d501ce 0x164e2c985868b67 0x175430a860f15b9) (w 0xd3c1a887858b96 0x129c1bd872b00e6 0xe1c19b8576932b 0x295c21d83bd0942)) (q (w 0x39c0708a4f0426 0xef410989950822 0x293c52b86850876 0x84e20880e701c2) (w 0xa6c06a831d0a36 0x146e20885b3083e 0x1304039839f067d 0x193c28d818b0276))) (q (q (w 0x38418e8a4f14ae 0x107c14d80d501ce 0x1eca06ac4110b66 0x2b940f9431d8992) (w 0x8bc0fa451b83e2 0x11c433087c08aef 0x171c33c8633069e 0x45c1d28b650baa)) (q (w 0xb9456045b38232 0x5c40e4815b0446 0xcec38f42e5856e 0xa6c20885b30f83) (w 0x13942a745b38e36 0x1a6c0d4888f0b0e 0x95419e83870bea 0x118448f87ef077e))))) (q (q (q (q (w 0xa6c4d485b30b12 0x108c1d287290e36 0x45c20884370842 0x1ccc06a87f10232) (w 0xd8c2e341a981aa 0x62c0d4433d804a 0x45c08c833d027a 0xe9438d87f1086e)) (q (w 0x35420884210846 0xe1c25187328353 0xe94394871b16ca 0x113c20884210846) (w 0xb922d9c0d50352 0x16ca172c0310de2 0x35420884230f82 0x941b188708b67))) (q (q (w 0x1f0621d8139077a 0x12cc4cac0250279 0x1044211842112d6 0x113c2d987c092d7) (w 0xe94394871b0352 0x35420884210846 0x1fc422787c08353 0x10442108423074a)) (q (w 0x1f544be872c8b67 0x1ccc43a87310916 0xddc1cf83a715ea 0x283e38d841b067e) (w 0xb742c3858f0e65 0xcdc1a58661070e 0xa6c20e8a0f069e 0x193c38d85d50e52)))) (q (q (q (w 0x161a16ec411086e 0x113439985bb124e 0xdd433083a1070e 0x107c38f834f0696) (w 0xa6c208843705ba 0x1c9438d85d50e52 0x724172809e85bb 0xc0c15b8175039a)) (q (w 0x129c43a87310916 0xddc1bd839d074e 0xb9624a8725032a 0x283e1c384a10e65) (w 0xb942e383730772 0x1a1406e8729083a 0xdc438f42e58e36 0x45416e843505ca))) (q (q (w 0x126c2738b3685bb 0x2d942e782dd122e 0x104408c812f0262 0x39c394871b025a) (w 0xb7606a81a901c2 0x1c7c1a885d9141d 0xb961de87290e36 0x1fc417283370e3d)) (q (w 0x15a2172c4110876 0x39c172491784fa 0x35416e81a901c2 0x17641a8871e85cb) (w 0xef4394871b070e 0xf62507c4490876 0x14fc055801707fe 0x27c2b1868b0446))))))) (q (q (q (q (q (q (w 0x1cb40ae815902b6 0x6543ea817102ea 0xc0c15b81cd0392 0x11a41d083a90e62) (w 0x107c22d8a0f073a 0x4b420d872505ca 0x38407380dd0de2 0xd243f884950352)) (q (w 0x35420882dd0876 0x139c1c3409f8062 0x4ec02485d905cb 0x1c6c04f818b092e) (w 0x6a407080e70e52 0x1fc4208843b077a 0xc7a04fc0d505ba 0x189c4e388c504a2))) (q (q (w 0x11342c38295053a 0x25b433c8471070a 0x25040d985d50cc6 0x172c30a85c7069e) (w 0xcac08c8117067a 0x108452e83a5086e 0x35620887f10846 0x6a6288851710d1)) (q (w 0xd2c06a8461145a 0x46408b8a5d0b8e 0xe9421b832b0fe2 0x35620884210846) (w 0x1d3455084eb0b79 0x10dc18c831b0556 0x104421184210fe2 0xb44ce81f103ea)))) (q (q (q (w 0x104421180d5004a 0x1d0c590874c81ab 0x1fc406a80e901ce 0x27c20884370656) (w 0x269c1df85f481ab 0x17d216ec32b123e 0x2a743e0434986aa 0x139e19481f90e86)) (q (w 0x145c28a82970b0d 0x10ec09c85b3067a 0x61c18e83868f83 0x110c09e83db0772) (w 0x2d942e38073113e 0x12540968117086a 0x139c3e0832903f2 0x116c22781f90836))) (q (q (w 0x108421183a50652 0xc7606a809f0822 0x1d32273c4a10e99 0x9bc13c89c711fe) (w 0x196c363838f0d36 0x1d0c39a83870c6e 0x1754319438f89ce 0x1f06523874689cf)) (q (w 0x15cc13b82790d6e 0x122c3a18735032a 0x1f023eac73f0e96 0x1b41ac86b70c86) (w 0xe845ca88dd00be 0x84c3a68195083e 0x122c39a8a570cb2 0xef41c7873f0e96))))) (q (q (q (q (w 0x38424a87d50876 0x2b22036c41101d2 0x190e20d838f832a 0x128c2c485ff070d) (w 0x9e42b947c18942 0x107c57685270426 0xdec22484511646 0x3840748a570d32)) (q (w 0x227c39c42138822 0x84c25383bd0772 0x295c03687c10d0a 0x1cd43a1841101c2) (w 0xc74074809f01aa 0x108c19d873880db 0x1b404f841101ce 0x35418d82aa81ab))) (q (q (w 0x2674211802d03ea 0x104403680e700ce 0x108c52e87f080db 0x267206ac4110842) (w 0x171a06ac0d50316 0x216c20f84bb073e 0x183c56e834f06aa 0x2d942e585d50c2a)) (q (w 0x354073812f0262 0x1fc408c81170e86 0x35620884370656 0x118c109c33d1129) (w 0x35407484210846 0x10dc08b81190656 0x130206ac4110fe2 0x107c1cf831d8316)))) (q (q (q (w 0x38452b838710b6 0x1cd43a1896b01ce 0x35424b849b0822 0x25aa25dc06d013e) (w 0x12ec36b80e90fae 0x27c03680d5093a 0x16f422680b480db 0x2d62ea880d0b76)) (q (w 0xe9438d8a0b0b8d 0x230a06ac119022e 0xb445c82ab062e 0x1ccc19e813d01aa) (w 0x108421183a50e36 0x104421b871901d2 0x27c3f88119022e 0x95416e40d580da))) (q (q (w 0x11c216ec91f0fde 0x19bc01682ab05e2 0x128c1c3863516ca 0x1ca438d85b30e66) (w 0x10442108423074a 0x1c6407480d5089e 0x84a06ac09f00da 0x1fc421b81170232)) (q (w 0x108c1d280d512d6 0x1c6c39480e90842 0x104404f806d0e32 0x3562df87de813f) (w 0x2bc41ac84e50b0d 0x11c4109c381089a 0x192432886730977 0x171c19f80d70c8a)))))) (w 0x10dc02683a5000a 0xae7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(5,991299),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(24,235),(30,626464158473250091408106291333),(43,3837283095438648746001),(44,554003234286264358),(54,50779349004302458756079641),(60,178283314408939000453610389508),(69,92369178460297),(70,2150143409444798691863075154444292),(79,6198651001501764984857),(90,4549524901556820678545424012304464993990000644),(92,13503584177088541343783),(93,120960776315013),(95,18777597050402363529304283675741339692),(96,4685981958661636603942),(106,1157564207555657840),(153,12148088980),(161,57430765509114435138805830),(175,102814404739219),(181,101166210342935),(210,1315079681447600132),(211,15089819494550180372486),(212,8389484597),(213,121504558719036),(220,1315075283132653572),(221,84122774044798),(227,101167217877125),(231,810742502202318980),(233,3837138965954975301639),(237,1324083581899038726),(238,1324114368627269638),(243,95668787273862),(251,238717171012993045),(252,391835709247488007),(253,6789163015433339715717),(255,69827377856572),(265,54168616924539339162553746534389137414),(267,1806001728584532012),(270,8214685406528861160272186181124128),(271,563003284902903825),(272,67707668146656789268709512),(283,1080961229026295973),(290,1067474069577007252),(304,72846598963669845264105607),(327,1013428677709832345),(329,2109625644049131934415444317880324),(332,1459212463857246212),(348,21104030009139818081447655068085469228),(350,4058752127208505663561),(357,563017030140862524),(365,810740302977540228),(366,314474552378742798596153229356),(370,8275485590897981956027835883208736),(379,8523726907),(382,1139539361270186146),(384,9335106447525834768546),(398,53332488618009),(403,80273342496835),(408,887298196832829572),(409,896305396087570564),(414,22972210321121080456060934),(415,1459208065542299652),(416,12027736550504854511622),(419,572010485164728400),(420,17614360255194815450199068847160803372),(428,12027736546106405347334),(429,13503584177088541343790),(430,1687751),(444,4464607518428148342854),(451,15053020595190753755202),(453,923326993851793540),(455,9445746397716005159064),(456,932334193106534532),(458,807168341448865030987638505513),(459,986377388634980484),(460,508963938873499696),(461,119860593524899),(471,15570935972),(472,138554573168781),(480,38387453479846891496267846),(482,1842030525603495980),(483,572019280922140745),(486,8191295734861366821014),(488,16040648878),(489,8634089648575770771606),(502,21460868502577773818322948),(503,436899746557460497),(515,8892253978219376681096),(518,28412966877247168307175428),(521,50583642480708),(533,66525352976425),(551,52232909922324),(555,123160269275291),(556,123709958086810),(605,31791295806298546339615226164111533334713745162246),(617,26106183779),(627,19949416080169151068422148),(647,3837233542096905895941),(652,427889798859579414),(653,88255421988844984502124548),(658,1639378441600868428),(659,1639371844329504812),(660,1639378441399271468),(664,9445872508950931939516),(665,77380587593332631719485609),(669,51683154124870),(670,1135039063399170220),(679,13503521126143398363182),(680,936832844864536709),(682,16108085454),(683,16040706222),(695,4685981954812607651913),(697,1416266116113330081170274145231667389733724164),(699,3837197513300155637768),(713,1000293637481139055464473378866),(724,382843355748802585),(728,981901280825409620),(729,32039744336098752479805460),(739,22972247214609227875139588),(740,1751936540138848260),(741,1769950938648330244),(742,1886474563802689492889026456379398),(743,1787965337157812228),(744,544758907138828594254279417926),(745,1751958533056086060),(746,1823994134176776196),(747,3318039),(748,1842008532686258180),(749,81919790981188),(752,3318025),(753,3350793),(755,3252501),(757,3318037),(758,3350805),(760,3252503),(762,262470492037476332793191841836),(763,3350807),(764,3186971),(765,3219739),(767,563017029469773901),(768,3318043),(769,3318049),(770,3350817),(772,3219749),(773,3252517),(774,3285285),(776,3350821),(777,3186983),(779,3252519),(780,3285287),(782,3350823),(783,1769972931565568044),(784,1787960941393371154),(785,1783483730447679532),(786,1801471740275482642),(787,1819512527466643500),(788,855785095612776583),(789,89162411699641512257749008),(791,1751932144374407186),(792,954847243642388564),(793,1819486138784964626),(794,14352044320389790793794),(795,14499618272979467206722),(796,307041169819187842248950194242),(797,25389877416323669033009156),(801,9445746397716004667477),(803,3219781),(804,3252549),(805,3285317),(806,3318085),(808,3187015),(809,2150187984958800258232302042628102),(810,3285319),(811,3318087),(813,14942340130748496445506),(814,26643054691),(815,14610298737421724516418),(816,27381252195),(817,27112816739),(818,544472392338743929706584993514618278592562),(819,2271892347914856037619194541916176),(821,3285329),(822,3318097),(824,3219805),(827,3318109),(832,3318111),(833,80273342496875),(835,3219821),(836,8301863579623441465480),(837,756685010740740136),(838,729663412976517192),(840,954843394345042004),(842,1787985130246430726),(847,1134987379439861884),(848,80273342496894),(851,1080944183911415920),(852,80273342496854),(853,80273342496870),(854,684627416702812184),(855,1008886589873487968),(857,54429382639636),(860,80273342496840),(867,1012666085185398941849200246788),(875,5704802357),(876,810728206269186100),(883,468426593351049284),(890,47834460635158),(892,2150098844208105591415719610859524),(893,67707668038566549719777416),(896,15053034108739421585474),(899,140754468643004),(902,2150098844208105591415721020260358),(904,7674633757517434462344),(910,119860593524856),(917,8275485590293334547251287871209476),(923,9335137992507992457284),(930,31435871731119442756968455),(936,84122774044792),(938,959367887847760019),(940,98961885552692),(942,119989355976491107170304004),(944,1080962875139153972),(945,761196308224704647),(946,21103725760612433535612300698828767236),(947,828761848581095557),(948,544997684567154705),(950,120960574455877),(952,80273342496888),(954,508960090381426713),(956,7047444454062500708488),(962,2109623158496982611349121594867716),(971,139104395993269),(979,4685936904520669290535),(986,67793163348700147004681933274860765188),(992,1010197460063806521014512951362),(998,572025878461669447),(1000,572025877991931983),(1004,20605184107797385848199119145862856708),(1011,463922444504809545),(1012,463924093772251215),(1013,139104060350652),(1014,382835107532316694),(1015,69827377741886),(1016,51682885672982),(1017,779213455983067284),(1018,144297005506027315841188187230833469628437),(1019,69825297276990),(1020,463922444504735766),(1021,572024230469492798),(1022,103366241099924),(1023,140754468872412),(1024,4169292949822187552793),(1025,51682885394454),(1026,50583374045204),(1027,314470321470415540720478142508),(1028,1067452076055724084),(1029,8302007711854148894856),(1030,1819524075560099884),(1031,12950091770787864870978),(1032,8006643616846426308648),(1033,8302007694811517321352),(1034,977365238222061640),(1035,4464621033075656753200),(1036,572017632124526614),(1037,140754468700341),(1038,2875675),(1039,2435078316766309433348),(1040,855768601864618126),(1041,999883789940473998),(1042,1139543211977179324),(1043,959370087072440467),(1044,1139534415280120004),(1045,12839492374438441771084),(1046,84122639433780),(1047,139102718173332),(1048,101715093651496),(1049,1841985443277717510),(1050,1053947328648847525),(1051,1153060609002676412),(1052,47834460618772),(1053,139100570427540),(1054,855785096015585430),(1055,69825498669118),(1056,382843355748802580),(1057,572019281996005438),(1058,572008835561537558),(1059,84122774044758),(1060,121504424476725),(1061,69827377725500),(1062,69827377725493),(1063,7969822190145161461893),(1064,68727664771125),(1065,2271904730338006202848682145497134),(1066,572010484829143110),(1067,53330340872217),(1068,83572547723273),(1069,123314344747336099095494722),(1070,170161456337568176345753891790966115942406),(1071,262470492258846274375257702404),(1072,1067415241073754160),(1073,117111142457365),(1074,130300517498933),(1075,563003286044147789),(1076,68727664902197),(1077,572010484829167686),(1078,14899970267),(1079,4612122915425703338009),(1080,262470492037476336092465086468),(1081,103366442524819),(1082,69827377856604),(1083,62126568210473),(1084,508960090515644448),(1085,62126433837088),(1086,11878760480),(1087,572010485164728345),(1088,103366442524805),(1089,53330475188249),(1090,563003283896442905),(1091,68723033899040),(1092,508946892819054600),(1093,4169432588350818664456),(1094,4169401049959085973512),(1095,68727664943149),(1096,990910679572709445),(1097,83015275585544),(1098,53327991832584),(1099,999903583431557270),(1100,314473646348532946167048814636),(1101,563017029805252677),(1102,277331515939624790701357154348),(1103,3837283095438648746009),(1104,12349513901),(1105,436899746289025041),(1106,67623992074260),(1107,563000536660877337),(1108,563003285439946777),(1109,544997683828957251),(1110,3837251568591855493145),(1111,1053946228801650850),(1112,68725651431484),(1113,563000536661000252),(1114,756695457309204614),(1115,101167217877140),(1116,382835108740366361),(1117,8117414157133011886213),(1118,139102986404013),(1119,139103791587492),(1120,108307600261140),(1121,69825297104947),(1122,3837251556495415623705),(1123,238708374114467845),(1124,6198614968856924717088),(1125,118761550749717),(1126,508960090515644441),(1127,990895282853150867),(1128,62126433763345),(1129,7674638263316085088398),(1130,563000534983155732),(1131,72845455256526777146785932),(1132,436900845800652817),(1133,210469755910001258964296187908),(1135,8117526766908999114802),(1136,92365487071272),(1137,572010485097619526),(1138,572010485164728352),(1139,10067542163),(1140,14295416979),(1141,828750302635262088),(1142,4685981958109867147281),(1143,72845455238512379174199438),(1144,990912327162527892),(1145,855771900198150286),(1146,972878684850667668),(1147,999903581149773966),(1148,563017031214342189),(1149,8302007711854148894868),(1150,1135011022027194523),(1152,32988100558865),(1153,101167217672325),(1154,314468810091802611547632033836),(1155,4169432588350818648072),(1156,4058752127208035762198),(1157,4169432575156477370376),(1158,7674638264415596716168),(1159,572024230469492830),(1160,3837386660635610390535),(1161,68725584339004),(1162,8117414164280978440340),(1163,508966138500743185),(1164,3837386689776091471910),(1165,1076417492458979366),(1166,4685981958661636407358),(1167,69827377872990),(1168,1049457474728665236),(1169,7969822190145161576581),(1170,1071953480082833553),(1171,1819488887564034066),(1172,12752224443),(1173,990895284665188500),(1174,8121032745),(1175,13154680941),(1176,563003286044237904),(1177,1080980467325198420),(1178,572025879736934494),(1179,3837283095438514528273),(1180,463918595878494230),(1181,4058752127208035786790),(1182,8191210148874247389329),(1183,123314603042287727034376258),(1184,88859885123832280323784710),(1185,101165136601127),(1186,4685981960860727042096),(1187,131951059410985),(1188,8191210153823056429206),(1189,999900284091367574),(1190,72846082459336082153635976),(1191,8117414159882596286597),(1192,3837386685926861209608),(1193,139103322153113),(1194,972894627433619589),(1195,69827377872958),(1196,131949516365865),(1197,7822234720708013883476),(1198,4685972947612547407904),(1199,62129588469808),(1200,140754468642997),(1201,3173137230899041058820),(1202,37480722203628425615786028),(1203,572010485097603104),(1204,139102718173365),(1205,262472608284899506942170570772),(1207,119860593524862),(1208,121501739794452),(1209,1067415241476603984),(1210,572019282063188035),(1211,62129588469840),(1212,4169450606599095320655),(1213,328785314934104086),(1214,4685981960860727042128),(1215,16912310332),(1216,120960776314901),(1217,8389484636),(1218,68725651243067),(1219,69827176046639),(1220,6174711875),(1221,69825296998447),(1222,8854932610720404930640),(1223,455600322464023716252833472585),(1224,88859885128367218314510342),(1225,32038858743756181790359570),(1226,310765968152494085),(1227,68725651120160),(1228,8389361723),(1229,468430992672219143),(1230,382828510462550021),(1231,3837386691975651647561),(1232,3837386691975785865248),(1233,12396716470724299653136),(1234,168797668150216573936684183442075429158916),(1235,8523702366),(1236,8523595835),(1237,140754468700269),(1238,572024229395554336),(1239,69827377455136),(1240,25389877416324768745963524),(1241,108312969494662),(1242,328785314934104084),(1243,3837359656632179695633),(1244,3837107435808439205893),(1245,76170185763930494244798588),(1246,14610325770565971460142),(1247,69826370846779),(1248,8892262985418631422092),(1249,15053047628335000698926),(1250,3837242545447534395399),(1251,1819512527466668073),(1252,139100368961684),(1253,139102516584612),(1254,69822209974304),(1255,119860593524822),(1256,4649056922773817245740),(1257,2576128491365168170659189658861612),(1258,104464947396761),(1259,7674638256168252850309),(1260,1085481319381696648),(1261,887266306096152584),(1262,122408425186410819356295234),(1263,139100570427413),(1264,72845455265533976401526924),(1265,1080983771162443888),(1266,68722698330144),(1267,972894630655205523),(1268,8117490733720645304465),(1269,8892267488468502978700),(1270,8634035594383917957282),(1271,6493974569610130817159),(1272,117110606307492),(1273,959367887847719065),(1274,2990405),(1275,2271899774345981467347977513771069),(1276,468430992672694351),(1277,14462814868921438027822),(1278,117110337872036),(1279,32988368994321),(1280,309521886191391401975291953189),(1281,262463237818372264576912883718),(1282,104465952989207),(1283,1745043),(1284,1139543212715417820),(1285,756652571053580328),(1286,127556503502957),(1288,855785096015429767),(1289,50780529785106249844555816),(1290,508963389319012425),(1291,11275280489),(1292,1248986026793911810201538397366616841875996716),(1293,455593370328782586904215863359),(1294,17614096554156082120614521895129235460),(1295,8855193826645483528232),(1296,463922444504834121),(1297,6789122479188201316485),(1298,117110337872005),(1299,104465953898535),(1300,414377900465627161),(1301,4685981953163004616783),(1302,17614177713508382658974751463701684228),(1303,120960776314949),(1304,122112280913831813676417028),(1305,12349513861),(1306,97318054715526),(1307,8191210153822049714311),(1308,4169432575156477435921),(1309,563003285842878496),(1310,13429720619805472890917),(1311,572025878730129458),(1312,65288783422205408773816440),(1313,68725986992195),(1314,1013430876733087897),(1315,76473450434700800018350225),(1316,8301967182757513920662),(1317,69825498636355),(1318,17614238560735380151456110419145769004),(1319,5839020054),(1320,617050328453922884),(1321,4464440867097980248072),(1322,563003285440069692),(1324,981897982155882520),(1325,959366236768223379),(1327,9335106464568936145058),(1328,131949516365897),(1329,1787953244006555652),(1330,4746633559128831132590811559149716),(1331,6789163011584847675537),(1332,8302007727800557535380),(1333,139104396050596),(1334,1153045214564942040),(1335,6308945987),(1336,8302007711854148878472),(1337,8191210140627440353415),(1338,77380587561800836117282978),(1339,572025879736934462),(1340,13429792697191726800940),(1341,139104395993308),(1342,941309501624598536),(1343,57179504140296),(1344,8302025743848535490655),(1345,32989308690468),(1346,563017029805056045),(1347,69827377520690),(1348,8302034753247350751385),(1349,8117490733720645353617),(1350,508967238012313617),(1351,508967238012370985),(1352,123153825849411),(1353,68723033915428),(1354,67707668146656789268709524),(1355,563003285440184388),(1356,563000534513369133),(1357,12027736547755672788998),(1359,2150158270771006118223134326931462),(1362,123615321494837635043082244),(1363,139104060407869),(1364,4021858626415561875526),(1365,1004372544080191591),(1366,572025879535558743),(1367,828746454143238280),(1368,563003285574426644),(1369,117270416693082401068769324),(1370,170159794802575921080843803880496147316780),(1371,3579091739247060246597),(1372,6789163015433339699335),(1373,9445746396616225054880),(1374,572011034853392434),(1375,12839492372788973043793),(1377,4685909891720273322016),(1378,6235720156976914792584),(1379,463918595274121235),(1380,77379554490089514263117976),(1381,4058752127208774099017),(1382,66498779058369929702613062),(1383,1416251145350923393561250464857670297913016324),(1384,572024229798330447),(1385,1324083581899038729),(1386,423386199231766547),(1387,8560118005452407775367),(1388,311992929976338370547801489474),(1389,4649011904371877331020),(1390,5963751411892368446702149406081028),(1391,170158797455621243920695779439963656994820),(1392,8194407948685624809215280317538321),(1393,19949194593122984313012228),(1394,1315079681783144452),(1395,68726724984891),(1396,9445818456959444689056),(1397,508963937866604583),(1398,68727664771117),(1399,32988368936977),(1400,69826371084375),(1401,8302034716959037333646),(1402,252563344724350999821138575364),(1403,2576128491667288936085707345477676),(1404,8634089656273022886021),(1405,53332622811168),(1406,9335137999664684073136),(1407,8560118009301034016903),(1408,761183660417417232),(1409,84122639843448),(1410,83019436843090),(1411,12876304794493026664514),(1412,2515281262251981731508037960171586),(1413,262463237744553761983627837444),(1414,1416249785052081217925436198531683246273609732),(1415,19948899517284195091136516),(1416,32038674249289998237229062),(1417,572017631654699070),(1418,4169459613798484222000),(1419,436899197473169440),(1420,572017632325853246),(1421,1008926177124515936),(1422,262470492037476332790507159556),(1423,3837359664329499680836),(1425,68726725271643),(1426,262472305979671137239970709570),(1427,163426221028544491710826299398),(1428,4686022496006420889679),(1429,778587062877597414863522444535021409837985480296792162325),(1430,572004986935435337),(1431,245138425051357206955090681877),(1433,103366241099940),(1434,19949194593124084025966596),(1435,119687567288493311217205314),(1436,13503521126143398363185),(1437,12147957893),(1438,17614096571487847391846150224063021060),(1439,990909029164687493),(1440,572024229798355023),(1442,572025878663061566),(1443,25389988159855548839403526),(1444,32040297801484556246286402),(1445,25390246427791075900964868),(1447,1010196855158174857030877593632),(1448,20771479616327491572077834781940203566),(1449,3837386685927331012676),(1451,123709353918612),(1452,68723637919792),(1453,1787996129121157170),(1456,105011749494832),(1457,9445746397715535364256),(1458,15089828501747556081668),(1459,4686036006805369921598),(1460,92919873871935),(1461,4685936917166730846270),(1464,53330475089945),(1465,15839592517),(1466,2535563670948496279326199804018734),(1467,3837161484502867968005),(1468,68725584339012),(1469,1319612968828518444),(1470,68726725238869),(1472,3837251556495415607321),(1473,77379554490085115948171416),(1474,3837359658831538552840),(1475,1643872141999194156),(1477,152458630924802334858062705820768063848457),(1478,25994340330651076257693700),(1479,33551528880983088218537992),(1480,21104029996758301810114578389641216060),(1481,229701174859841555),(1482,3837283095438514528281),(1484,3837206520499544596488),(1485,68726724976693),(1487,436895898468458528),(1488,1639378441399312428),(1490,4612235519711716900941),(1491,119688342123810798424244268),(1493,2150158270771006118243477641109550),(1494,1010193228122421062065237540896),(1495,108307734503444),(1496,307041169819187842248950251586),(1497,21104009714348698342952134173939826754),(1499,119989097659022580941733892),(1500,4169450606598961078320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610682,get4 s2610682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c303861715b9 0x187456e46738c6a 0xd8c1a786728fab 0xd3c56e48dd8696) (w 0x1874308887106c6 0x2e3c32948ff870e 0x23fc19d8025005a 0x23fe230891f077e)) (q (w 0x25b608182c71075 0x134c33086070fa9 0xd8c1a785870fab 0x1440f857301ae) (w 0x15ca507c437009a 0x14507844d11ba 0x1fc421b804d074a 0x84c1a445738822))) (q (q (w 0x1854311862103ba 0x9bc4e386570c3e 0x7d40f8824b1352 0xc19d8025005a) (w 0x1341d280050ae6 0x23fc3f88411086e 0x10dc02683a5000a 0x19ca1a4c7f10822)) (q (w 0x35c3ea8587089a 0xd8c1a785738f0a 0x14208878d0696 0x46a339c04d074a) (w 0x195c33148dd8bae 0xe0422683590b0e 0x19cc19d878c91ff 0xd2420884370fe2)))) (q (q (q (w 0x17d41758a188693 0xbac573467388c2 0x1a1c53c861e941f 0xd544a086150d0f) (w 0x92c13782790ce6 0x9401681f503e2 0xd2c58e4a19874a 0xd242114a578676)) (q (w 0xd2604f84110842 0x193c309861115b9 0x257a309c33f0c8a 0xb1c1594a5d84f2) (w 0x2a760818a7985ce 0xd24550c9a70fad 0x2d62ec80b48693 0xefc25f83191625))) (q (q (w 0x26a413385f5076e 0x1a5634a86229547 0x161a551c26f1545 0xc08d42d785ae) (w 0x17de42d88710bee 0xcec1a583630ae5 0x1341d284110fce 0x104421b86db0ae7)) (q (w 0x17da560c0050fe2 0x17de22e83a5000a 0xcfc3098aa50c9d 0x143e012850e8c27) (w 0xedc25f818d0c26 0x13455185f70fd2 0x10dc1d2845d0ae6 0x184e00287f10822))))) (q (q (q (q (w 0x1194551c96d0fc9 0x15cc56086130e72 0x104421b809f000a 0x25b43e945738fe2) (w 0x15cc309c6e50e86 0x1084211834908ca 0x210a1a4c09f0822 0x26e22b9c0c11286)) (q (w 0xa40fa49438042 0xb1c37649b98042 0x237646e89c6954b 0x207c02680d11372) (w 0x144d389a91583 0x1341a480d1013e 0x2c4e3f88411086e 0x19ca590c96d0ddd))) (q (q (w 0x11a43e483550fae 0x9e41378b210fca 0x1420689b904ce 0x161a598c411086e) (w 0x2cc228bc5170a2a 0x2d0e1a4809f1626 0x2502590cb210fc9 0xa6c5a14b4d8c2a)) (q (w 0x10dc026881e9687 0x2d5600287f10822 0x107c21b802b07d9 0x27c00284110fe2) (w 0x2d0c14d83ed8692 0x2d7617782aa9687 0xc544614b5f8366 0xb415482ab03ea)))) (q (q (q (w 0x3ac46d4b6d804a 0x2d25b7c00511b7 0x108c5af83a516da 0x1340028ac096db) (w 0xd243a189a901a2 0x104421b8b43013e 0x163c1c34ac18fe2 0x2d0e2de85bb077e)) (q (w 0x207a5bfc22d03e9 0x2e3e0268b89800a 0x99c18a83c51685 0x163c1df8bb09687) (w 0x7ca5cbc5bb0b7a 0xcfc1b1834f03ba 0x2034311864d0c2e 0x26a45a18b97061a))) (q (q (w 0x1e1601587849687 0x2e761b1834f1281 0x2e8e02680eb103d 0x2ea607180eb16a9) (w 0x2d0a37dc05d0df5 0xe943f88437009a 0x269c20884210846 0xbb416e4b43854e)) (q (w 0xa5c1538b4308c2 0x140da81b316aa 0x108421183a5086e 0xa5c5b642dd8822) (w 0x269c16e8b438552 0x1fc421b804d000a 0x1446d84110842 0x1fc42088437009a)))))) (q (q (q (q (q (w 0x16a16ec09f1582 0xefc32d4ac18146 0x15fc46185b7124e 0x1f9c4384b6d934e) (w 0xb442dd4bb58fd2 0x94c2de4bbb8b22 0xd8c4c581f3101a 0x269c329865b0bea)) (q (w 0x262e5dd846308ba 0x262c1df834b0ec9 0x2d5414b82a7176a 0x13400281b50366) (w 0x117421187f1086e 0x269c208842108c6 0x269c00284211686 0x1fc42088437009a))) (q (q (w 0x10dc026800511b6 0x27c58987f10822 0xedc25f42dd85ba 0x169c29587de8ecb) (w 0x140da881e91b7 0x7d2589c04d1317 0xa545c7802511ba 0x23760268b130552)) (q (w 0x1fc420884370846 0xd7c2b487de9627 0x13942b287de9687 0x14742958b4311fe) (w 0x11342c3833509c2 0xd3c3e348ff8822 0x6c447f878b1687 0xcfa47fc26705e2)))) (q (q (q (w 0x19d431a864b0696 0x11c61d284710cde 0x1974324834f067d 0x113447f85870c46) (w 0x104417482f108e2 0x23fe0d983a5000a 0x2d561a5834f1691 0xd2c5aa865b0b25)) (q (w 0xaa447f82a68b27 0x108c5898003052e 0x104421b804d0842 0xbc43e948ff8fe2) (w 0x1f5c47f4b1392fe 0xd2616e809f0692 0x9c613882690c45 0x23fe23484610cbd))) (q (q (w 0x2a0a5c7c48b0efd 0xd8c3c24a8385da 0xddc4154785869e 0x2e8e0688ba29057) (w 0x2ea25dac437000a 0x18aa5dec349013e 0x250413b82790742 0x8401489b906ea)) (q (w 0xd3c3c2841f081a 0x103600284110696 0x134315c0d11711 0x2efe3f88411086e) (w 0xac20f8b310e71 0xb7404f840d177e 0x10dc026834901a2 0xd265de87f10822))))) (q (q (q (q (w 0xd3c1c3861d03b9 0xe942e3440d8696 0x168a598c4210846 0x145c2c94bbd874e) (w 0x11742e6829d05d2 0xd7c19b81f50972 0x10dc026800506c6 0x1f5c42d4bbf8822)) (q (w 0x107c5e0c423034e 0x1fc40268005177e 0x2efe20884370696 0xd7c25f831b0b99) (w 0x10445e0804d000a 0x2f061a5804d000a 0x2f0455bcab7083d 0xb5c1534bc18822))) (q (q (w 0x2d5452b82970b26 0x2f045df42d78822 0x164e20887f1086e 0x10dc2c98465156d) (w 0x134c33245938822 0x191432582e9062e 0xefc19f82a7097e 0xc14b87e9076e)) (q (w 0x10dc02688dd0bee 0x118c22e87f10822 0x19962c987d7083a 0x23762e3833d16ed) (w 0x10443328ba90845 0x171c1cf84b88ccb 0x108420f80d101d6 0x10dc02680050cca)))) (q (q (q (w 0xd242c987f10822 0x1ed2332c09f05ba 0x3ac0d383b7073e 0x108420f89830972) (w 0x1342c9866508ca 0x1420887f1086e 0x164e1a482dd013e 0x27c332cb210e99)) (q (w 0x164c1a4846505ba 0xb742c983ec85bb 0xd2614a89c685bb 0xaa216bc35105ad) (w 0x40da88dd0692 0xb5e16b88710006 0x116c0028aa70b99 0xfb61b9833e8693))) (q (q (w 0x10d41a48001008a 0xb5c21d4349874a 0x2cdc32d86490692 0x29ec3de849b0962) (w 0x1f5c3f287df0a56 0x108c227845b074a 0xb5e00284110842 0x295a2c9c48b0f65)) (q (w 0x1fd246ec33706a2 0x122c50447f586a2 0xd6c27987c89413 0x12c02281f304ce) (w 0x196c21d85cf0d46 0x104419b88dd166e 0x1e3424b849b0fae 0x1fd43c64a57800a))))))) (q (q (q (q (q (q (w 0x295c20f885b034e 0x14ac50487bd0936 0x38c3eb87e50fbe 0x1420882d701d6) (w 0x271216bc2dd013e 0x1140f847f58092 0x1fd63fa843b0096 0x1ecc3e58a7b0fa5)) (q (w 0x108c22d83a51762 0x2b841fd49c58842 0x18c3fa83730546 0x21c40d3866911ba) (w 0x10441c3865b0c6e 0x63a504c0e301d6 0x203418f832104ee 0x1ffa52bc1b30546))) (q (q (w 0xcdc3bf85bf171e 0x1ecc2c98a7a956f 0x1455b8a088b27 0x1cde2088736956f) (w 0x6443bf86fb06e9 0x1bee20d8737024a 0x1bec37085bf071d 0x107c22d8bb10742)) (q (w 0x125420d8593156e 0x128425189c501ba 0x1416b82dd093a 0x1e1a2c9c411013e) (w 0x1bee3e58a09066e 0x61411d83130521 0xffc05480cb018e 0xdd449b805d0d92)))) (q (q (q (w 0xe741d089e30f0e 0x57437d841f1762 0x494245819f14ca 0x1f2c374870f0f6e) (w 0x271406e84950b26 0xb7424e84a10946 0x104404f800505ae 0xcdc3c5423b8062)) (q (w 0xdba148c7d31412 0x2ec41d0878b1686 0x8ec3e98291083e 0x27c0028411138a) (w 0xb7425184a1093a 0x12c45d8423b85ae 0x2d7c1d289650ad2 0x29742108423089e))) (q (q (w 0x15a2148c2790732 0x164e1cf82d7874e 0xea45dc46fb90e2 0xe416d47379762) (w 0x2cbc150858685b7 0x1b3c038837303ea 0xbf41898185014e 0x10442b4851d0b5a)) (q (w 0x207a4e2c0310e2e 0xd7c0f9843b0096 0x1420889c506d6 0x1bbc09280e301d6) (w 0x1ef437781990f1a 0xdac24587bc86d7 0xdae13c849508a2 0x129c33d85930c6d))))) (q (q (q (q (w 0x9e41cc800506d6 0xe64224873686d7 0x107c1b587e48b27 0x9e400284110b26) (w 0x24fc16b838686d7 0x15a41d3896485af 0x6cc1518325096a 0x297416b81a70fea)) (q (w 0x104414882790732 0xa8c3fa42d7892e 0x216c25981a7064a 0xe6452e82d7083e) (w 0xb5e208829104f2 0xe9c4b282ef063d 0xe6454785690b6a 0x295c3fa473784f2))) (q (q (w 0xe1c32d8605034e 0x107c2508737073e 0xa4416b859306d6 0x104413c8a5d0732) (w 0x8ec16e809f000a 0xa4614e85868477 0xdca14ec05d03e5 0x2a9c15342d780c6)) (q (w 0xe1c1cc852686d7 0x1764133868f0e6f 0x6d45af870d0b92 0x271615382970556) (w 0x17d403189c703a5 0x174a0e9c8710cb6 0x149c0f9868f04ce 0x10ec54780450096)))) (q (q (q (w 0x74c1de83b90786 0x15fc14a859d138a 0xaac153897f036a 0x74e2ca82f116be) (w 0x754253880709e5 0x18dc2fa865d0cf6 0x11a40e949c58cbe 0x142108423089e)) (q (w 0x2e7421d41d38822 0x16841d385c7103e 0x185414f857f083a 0x104415087f50b96) (w 0x168600280e301d6 0x173c47f881f0a31 0x38c07584110fea 0x107c4bf89e3800a))) (q (q (w 0x1654150829f0b42 0x1cda2d0c1d30822 0x244c54c85a3074e 0x145c1788999138e) (w 0x69c2ea86990822 0x168407180eb000a 0x168a39bc1d3083a 0x161c2c682710a4e)) (q (w 0x193432484d30d2e 0x7cc279833f0c8a 0x10ec022804b06e6 0x2b641de83b90786) (w 0x107428b80eb000a 0x10443fa82a30366 0xa8c4258913177a 0x168420e87370fea)))))) (q (q (q (q (q (w 0xb7411d81d30822 0x22342934a09813e 0x196c1a880630d2e 0x125c2d183a710e2) (w 0x6cc1518a090936 0x1420e87370fea 0x168428b81d301d6 0x104404f82dd0476)) (q (w 0xef408d843a8e6f 0x341c385f3111b 0x3ac0028411034e 0x18c1b8400d81c6) (w 0x9e455a4a0986a2 0x129a52bc46904ce 0x19ec52b831f101a 0x1124232865b0c6e))) (q (q (w 0xc3c1904a5788d2 0x85c301863f031e 0x19743494ab58c4e 0x2b9c2c3865d8a4e) (w 0x9dc1338ab50b1a 0x11402581f309e6 0xf0c251843b151e 0x1452b83bd0772)) (q (w 0x11a423284110a2e 0x161c32e859c956f 0xa8c55b800c8cbb 0x112423489e30366) (w 0x168428b8737083e 0x8ec16e809f03a6 0xd8c56e41d38822 0x35c11dc43b1272)))) (q (q (q (w 0x10ea2d0c33f0bb2 0x1cde08d84a70f4e 0x1cda3d3cac90dc1 0x250431b867b0bde) (w 0x7c4002865b0c36 0x1cdc25983208e6f 0x94319892705a6 0x19142d08003005a)) (q (w 0x18d41c3860f0c36 0xe9422780050cb6 0x18ce20884210846 0xb401286191281) (w 0x35c08d881f0be6 0xef41e1843b09da 0x108c2c180050c66 0x183c51846338822))) (q (q (w 0xef41dc82d68e6f 0x1cdc326865b067e 0x18cc00380010fea 0x1084211844f074a) (w 0xb7404f80050822 0x27c30942d783a6 0x2b6216bc2d703a6 0x3543de4613874a)) (q (w 0xf0c3f28a8f11b6 0x116c00286130772 0x1cfc2df874681ab 0x145d980d48c27) (w 0x113c16b8517013e 0x108421183a505ba 0x193430740d58822 0x12c1b9851b067e))))) (q (q (q (q (w 0xef41dc843b008a 0x12c21d42d78002 0x183c1a880630a36 0x416b865b10e2) (w 0x1cde24e86648c67 0x74c16e809f01aa 0x484093869e81ab 0x183c30d823a91b7)) (q (w 0x1e1421d423b81a2 0xac0028411103e 0x18cc32d823b0f0b 0x14208802b066e) (w 0xf6c49b86b68477 0x107c22d84cd148e 0x1d1c30987390476 0x6643a184950822))) (q (q (w 0x1bea309c73f0daa 0x1bee4dc80050476 0x9e437d8593083d 0x10443a186130df7) (w 0x199425184a1000a 0x1411d88708c27 0x6c43fa49278056 0xb1c06984e7056a)) (q (w 0x1410a86e50a2e 0x25b436d421581ba 0x104401582150476 0x1ac24f1c4a10946) (w 0x66c173832504ee 0x1ba45648825030e 0x107c22d841b12da 0x1ffc3db4a318822)))) (q (q (q (w 0x107c22d84951462 0x25b43744a318822 0x25b43704a478b7e 0x19944f18a31148e) (w 0x297437d46138c26 0x128400284110c26 0x1f1a309c6650946 0x1743c5823b12a2)) (q (w 0x2a9409281990292 0x1f4c3a586ed0f76 0x199425084a30c26 0x74c16e809f01ba) (w 0xb7404f873701aa 0x9e42b440d583a6 0x88e01882228c27 0x22ba17ec03105f9))) (q (q (w 0xc41e946658062 0x1bee018883487a7 0x4a180c0310601 0xc400b40138062) (w 0x6e018801a802f 0x297a39bc03113d9 0xc453a48358062 0x25460188af8915f)) (q (w 0x352018c03114c9 0x1f4a4f1c1e90b2a 0x8c40d249ed9306 0x161c16986249463) (w 0x28c4303860d09a6 0x249c2288b231226 0x107406a806d1306 0xb5c3fa80070056)))))))) (q (q (q (q (q (q (q (w 0x10440f482dd03a6 0x161c1b187d485a7 0x1e1406880d30876 0x7a40e9806d0822) (w 0x134c2c346258056 0x2b7c19f80d30c8a 0x104449384510c4a 0x1b400281d305ba)) (q (w 0xb4c01581e901aa 0x85610a874289a7 0xb4c269862b0a31 0x74c015821505ba) (w 0xb4e20881e900da 0x10ec02580450a35 0x1fd4572839509a7 0x18ac1ac843a8c4b))) (q (q (w 0x19fc30486550c4a 0xe9c43a84a70cf6 0xb4c1bb837b066e 0x74c16e806d0822) (w 0xac20e81e901aa 0x18341de84d285a7 0x8542f285e90c6a 0x14003800101da)) (q (w 0x2d5451f8ad889a7 0x10ec06983bd0ca6 0x1896002862b15c6 0x186c31b85d71119) (w 0x8401489410c2a 0x134c00286250006 0x195611985268c4b 0x1fd43a2860d15c9)))) (q (q (q (w 0x10440768ae30bd2 0x7a4036800503a6 0x183613281ee8bd3 0xef416b862b0875) (w 0x289c0f842d786ee 0x1e1600986d88e8b 0xe52446c12b0585 0x187c328839583aa)) (q (w 0x1dc21d85df0bba 0x1fd40f781f50c56 0x10ec1ca81f28bbb 0x3b400380d100ee) (w 0x19442e985e10bd6 0x17740d286070c1e 0x168c0c682f30636 0x8ec1cf83a70982))) (q (q (w 0x126c0e9806d124e 0x278c4f682dd092e 0xac0f484651332 0x17d2003c411152e) (w 0x3b64cc8aed0bfe 0x187c0d281d503dd 0x18244e385a305e6 0x2b6433d8681074e)) (q (w 0x74c16e82d3094e 0x2664003806d000a 0x10440f4841f0056 0x28c413381ee8477) (w 0x1cac2748611078a 0x2bb421d89390b0e 0x114459180d101a6 0xb4c11d85e906f6))))) (q (q (q (q (w 0x1b400281d305ba 0x107c0158999000e 0xac16b841103d2 0xb740368411083e) (w 0x2b6211dc1e903a6 0x104459a843b077a 0x1c036800503a6 0x11a40f482dd0892)) (q (w 0x46c34385ee85a7 0x19cc1de843b05af 0x26e4133826f04f2 0x11a426982d30006) (w 0xb74208823b0892 0x7a4036800503a6 0x29e44bf423b800e 0x1b411d86e50e86))) (q (q (w 0x3740f489e303a6 0xb4e5ad86228477 0x7ba1cac2eb0b2e 0x9dc179888f1402) (w 0x1dc186830b101a 0x13a4272851b12ae 0x34c21d89390b0e 0x196c26985e9166a)) (q (w 0x16242ff86250946 0x10440e984a1000e 0x8ec3e085e30c22 0x7a416e806d000a) (w 0x9bc13c867280ef 0x107c03b89b904ce 0x140e98411124e 0x128c250800700da)))) (q (q (q (w 0x8ec2c485ff05ba 0xc544dc400783d2 0x144c10a897f12ae 0x74c0368411000e) (w 0x1e11d81e913c6 0x94403bc18f0645 0x69419f81ef00e2 0x99c30886050c9a)) (q (w 0x1f541ca86610cc6 0x34e2cb858705e6 0xdcc03881ed00ed 0x180c31f833f061e) (w 0xf1431382170c9e 0x35c06984f303aa 0xee41e1843b103e 0x143198ad9077a))) (q (q (w 0x2ad203bc2f305d6 0xcfa069c26704ee 0x180c326818f00e2 0x7bc0f981a50c1e) (w 0x8541288694842b 0x1634069831f064a 0x63c19240d38cba 0xdcc03881ed042b)) (q (w 0x1a5c302864d067e 0x15ec2ce85270d32 0x34e06984ed09e6 0x180c19f8057031d) (w 0xc3c31e86410c8e 0x83c137831f064a 0x207c06b80d30422 0xee41e1843b151e)))))) (q (q (q (q (q (w 0x143198ad9077a 0x108c03681d300ee 0x11a455882dd089e 0x7a420880070842) (w 0x9bc13c82d680af 0x28640fa843b04ce 0x2ac4001802d004a 0x108423484230c66)) (q (w 0xb740e98007089e 0x10440f4806d000a 0xbac17989c480ef 0x7d4038818e81a7) (w 0x16741378231064a 0x161c5aa80d314ae 0x187430286490b42 0x1f0432f88710c22))) (q (q (w 0x1dc02b84a30b12 0x1b400281d30c66 0x2ac416e844f0846 0x1044003842108d2) (w 0x2a744bf400783d2 0x1b400386e50e86 0x3540f489e303a6 0x6c34f400783d2)) (q (w 0x6c00b86aa80af 0x27c369406d8026 0x28a43774077800e 0x5c3c240d38e9a) (w 0x13720e9c01b01ab 0x85e28581bf0a5e 0x8ee1bb837b094d 0xb5e009801b0d15)))) (q (q (q (w 0x1b543a080e10d8d 0x265c31342dd8822 0xb1403b43959332 0x13a64cd899089a7) (w 0x298a297c08f0081 0x15fc59b82a51532 0xbc42d1859f074e 0xc822cbc7310e32)) (q (w 0xbc41ca8325049a 0x168617885a2872b 0x4ec2ec80490875 0x10440c580e116ca) (w 0x17862bf82a48bbb 0x1b52269c2c709a5 0xe1a2f1c6ed10a2 0x262418e85dd073e))) (q (q (w 0x2014208841f0056 0x1c0998732863b 0x1b3a2f4c80501ba 0x4941ca8a67031a) (w 0x37437787e50e9a 0x165c24d8497063a 0x2624402802b0bd2 0xe560038411083e)) (q (w 0x126c24b831d0ddd 0x196c1d385a0863b 0xb241ca87e50e9a 0xac2f48597063a) (w 0x125c402841f1312 0xc7600384110936 0x15e009801700ad 0xa945938227063d))))) (q (q (q (q (w 0xba41778626872b 0x1b84074873e8b2f 0xf0c27686e28c07 0x178c2bd8ad9077a) (w 0x18962f48989063a 0x4c408c83730b8d 0x2b641de83b90876 0x262418e862501c2)) (q (w 0x2014208841f0056 0xb74342823a8b8f 0xc742e383a70b42 0x104420f802b1312) (w 0x1ed211dc5e9100a 0x10d416e87411272 0x94427942dd8822 0x9b42ad86630646))) (q (q (w 0x217429383730b0e 0x1a643da85d509ce 0x2d9409781310232 0x38407482dd0876) (w 0x114459185e315da 0x262411d838106f6 0x104420f802b1332 0x167a11dc5e9100a)) (q (w 0x17a43a642dd8bc2 0x11432683ec88a3 0xee40dc843b0c1e 0x2b6454c82a5077a) (w 0x167c489800d0afe 0x11442d082f1074e 0x2624015823b025a 0x1c2088805083e)))) (q (q (q (w 0x137211dc7e5063a 0x108218ec50b0a56 0x8ec20884d313be 0x11460d682b487db) (w 0x2a522e3c50b09b1 0xb2425781250322 0x2140ac86a08bd3 0x1d8c09281490062)) (q (w 0x17a43de819f0916 0x34c164842101ba 0x8ec1f687330e2e 0x125400384110836) (w 0x8ee07385dc81a7 0xc0c1f6c1c31665 0x5c009868a8bbb 0x18ce17583208c4b))) (q (q (w 0x31231fc27d0b25 0x112456c4641814e 0x194611d896a8c8f 0x18a2323c64701a5) (w 0x4043574629824e 0xa24111465d81ea 0x56c11146638506 0x5d40b880930cf7)) (q (w 0x69c211468785fa 0x2b6425383a50d0a 0x181c0dc472b8892 0xb42ce85c90462) (w 0x16a415382ab0afe 0x1c0748119022e 0xdbc024872a8f0b 0x88a395c6e706ea))))))) (q (q (q (q (q (q (w 0x22843dac3130622 0x1f2427981d10586 0xef41e1843b022a 0x134c32387d58e2e) (w 0x11a43bb84110e9a 0x1462428c0d308ca 0x1ddc20886470f0a 0xbc4069846908ca)) (q (w 0x1142e6451990a2 0xee4373843b06e6 0x14643c68ad9077a 0x1124208885105e2) (w 0x34c23284690eee 0x191e395878c8a33 0x194624d865110b5 0x3745d883a50845))) (q (q (w 0x1124208883b0faa 0x14643f2877701a6 0x1ddc377865109a6 0x164c3ef46e781a6) (w 0x4f41558a7b0636 0x116c3ec8025005a 0x19443de85190fca 0x3a421180d30eee)) (q (w 0x1bbc373874d0822 0x1a8403f82208b27 0x17a40c8810101ea 0xb2420d84af024a) (w 0x88600387330b26 0x17a62c985191545 0x2b6c1d083a50c8d 0x88420887770892)))) (q (q (q (w 0x191e06985e90e9a 0x29ec1a489730fbd 0x1e3433a872b0c96 0x4b43bb845b1056) (w 0xf0c1dc82210f7a 0x1d3432383bd0876 0x14643f285930bd2 0x108a069c41101a6)) (q (w 0x104411d8b65132a 0x8ee2ee86ec8443 0x2cca1a4c02d1661 0x37454a4519837a) (w 0x56401845938322 0x1fc0ac86d88bd3 0x1bcc0a48031010a 0x192e32e8a948c8f))) (q (q (w 0x2cc2328c12d16dd 0x108c14b802d11ba 0x244c20882a70556 0x2dba328c2f10ca2) (w 0x1b9e026867581d2 0x13409680050ca1 0xd261a482aa8ca3 0x2c3a16bc01705ad)) (q (w 0x1f22395c02d05de 0x88442d4785869e 0x31a110c18b097a 0x1e143c647d5814e) (w 0x34e0698411086e 0x1f6617e892b0445 0x2bec5b283b7070d 0x4bc07384bf12ce))))) (q (q (q (q (w 0x2232428c32b093a 0x47c2f4488d83c6 0x82e285820a823f 0x25222f4c9390e4d) (w 0x19cc139831f0612 0x13342e0855907f6 0x52402e837307b6 0x9242f48115086a)) (q (w 0xb9c425845b0cca 0x17fc31b86690566 0x1c6c20885950b12 0x128c25084950de2) (w 0x1274392871f0332 0x17a6003807701a6 0x1c2f4883b0e61 0x47a2f4c0770206))) (q (q (w 0x2cf2493c1990916 0x20c42f4492b8676 0x1c7a2f4c077000e 0xd3c38f49419416) (w 0x25064a084369293 0x17a600384110bd2 0x25ae094812b0d5d 0x17a24b9c83b0f8d)) (q (w 0x153433949898266 0x24bc2ce467394ee 0x16240e183ed05ce 0x104406e8423066a) (w 0xe9424e8bb101a6 0xca425184a1100a 0x34c20880dd0846 0x16e24cac5e91312)))) (q (q (q (w 0x203429389c58a92 0x107457680ed10ea 0x16242ff865b0d2e 0x277e00c811e81db) (w 0x17447549e38d72 0x1141b848eb86ea 0x20f24f6c3510876 0x1ed44ea4a018626)) (q (w 0xfb2505c1df13ab 0x286638487c70602 0x2172513c1031311 0x46c18685f111fe) (w 0xcac4d485890fde 0x1fc42088437009a 0x39c5b24a3f81a6 0x17fc51f8461070e))) (q (q (w 0x107c21b832b0b12 0x1fc4208842301a2 0x3744b94a3f81a6 0x28fc20884d30846) (w 0x10445968437069e 0x198455e497381a6 0xcec46e8b6509ce 0xd3c3718973022e)) (q (w 0x10dc026832b1352 0x34c4ca87f10822 0x3744c44973944e 0x28fe20884231313) (w 0x2176068841d10b9 0x13942c380d716d9 0x217440284610ca6 0x247c2ff830d077e)))))) (q (q (q (q (q (w 0xcac4d485890fde 0x1fc42088437009a 0x20d441e485d81a6 0x28663e387091432) (w 0x264c34785250469 0x243c27285870c5e 0xc5c18c858f15e2 0x4f45cb8bb1061a)) (q (w 0x9c50c83550476 0x26a42088025005a 0x9e1d2845b0656 0x139c32c86790975) (w 0x13419589a90bb2 0x17a211ac411086e 0x4542088437004e 0x20141d28235144e))) (q (q (w 0x1fc44b9885d1312 0x134c51f80d3132a 0x9c08b86da804f 0x26544b98a270fe2) (w 0x8d62088b30804f 0x8d401288950db5 0x262401386db022e 0xcac5138973147e)) (q (w 0x1fc42088437009a 0x4943234027932a 0xdba11ac7191062 0x110c26483db0eb2) (w 0x1c20d8195046a 0x9c24e873f092a 0x107c22d842301ba 0x9c39c841101a6)))) (q (q (q (w 0x1d1c40485c6846b 0x33c46e837307ea 0x1adc02e80850db2 0x3b453381490ec6) (w 0x128c250873501ba 0x1cfc0cc8739066a 0x34c0928831093a 0x8d401380070e32)) (q (w 0x16e410b876081db 0x1b6431483090f6a 0x1624323810101ea 0x2ec422d81250de6) (w 0x1ce419b80ed100a 0x1c6439a88310332 0x128c2508495000e 0x9c069849d0e7e))) (q (q (w 0x10ea076c235066a 0xcdc1c3875916ca 0x1ce439a84110676 0x128c11a80ed0daa) (w 0x3b601380d30942 0x104421b80270eb1 0x62c3b2402781da 0x3b620884370442)) (q (w 0x340c883a111d5 0x10444f6842301ba 0xb2406984a1004e 0x18fc3744221825a) (w 0x1bb41ba80750b7e 0x11a41d085df0996 0x180c00685cb032a 0x108c07480e301d6))))) (q (q (q (q (w 0x1c20886d713da 0x127424a80270536 0x110c22d80d30942 0x6543d342358836) (w 0xa6c20d80e90c06 0x107c11082348477 0x2144f142218822 0x1d8c16481250292)) (q (w 0x12ee06e8191046b 0x116c24a84110846 0x37455744d38442 0x1044269841e89cf) (w 0x149611882a489a7 0x20342dc855d063d 0x1624178859d11f2 0x17a640689568b8f))) (q (q (w 0x180e2dc8b39063d 0x104421180e90db5 0x8862698221004e 0x3a437485bf0475) (w 0x134e2a086e28477 0xff4266462f8ac6 0x1da4396463f8b7e 0xdd403a86250c7e)) (q (w 0xe741d085df0e62 0x342e587c10e02 0x57438f89ed034e 0x3ac22d811f0062) (w 0x108c20f80dd01c6 0x1dc39281250332 0x88404f871b0de2 0x125401380070822)))) (q (q (q (w 0x34c25184a1093a 0x167411881b880eb 0x88a110c2f10556 0x8822efc7b5112e) (w 0x9c06980070b12 0x12745d8833b083a 0x12841d283870c22 0x1d419480d30946)) (q (w 0x16e433986028443 0xc2411282f10b8e 0x180e31481e313aa 0x40407a86b9002a) (w 0x116c1948589046a 0x2ec40cc82c9074a 0x127424a80270442 0xe9431b869b0cb6))) (q (q (w 0x128403a83290946 0xc240a1422181a6 0x8d64c3831e8287 0x1896013884d01a5) (w 0x47c26685bf0d3d 0x1ed40c046478332 0x122c34f821702b2 0x1d8c09283350c8e)) (q (w 0xc7438a46478332 0xc7619a8647035a 0x1f7438789270d4d 0x2140cc8763063a) (w 0xfd44cd8b00863b 0xdcc1ed831d159e 0x69c46e805d0876 0x201406e80e309ce))))))))) (q (q (q (q (q (q (q (q (w 0xca401380d30822 0xcec1648125025a 0x125419b8387066e 0x1d411086250652) (w 0xc7606984a10946 0x1e2c4028b8f0975 0x127424a8625063a 0x2012110c22101a6)) (q (w 0x2a5406e865d0c06 0x18dc32d81910d36 0x9c20d85890bfe 0x1d419484a30942) (w 0x88409287050592 0x18e218ec0d3093a 0x127419484a30942 0x164c40244bb81a6))) (q (q (w 0x884092831d0976 0x88603a841b0592 0xaac118802d0371 0x159218ec2f10b3a) (w 0x107418e45938a92 0xca43e086110c07 0x34c01380750b12 0x28a42f14625800e)) (q (w 0x1654110829b0c4a 0x104401380d30b12 0x178c25d80748bc7 0x13240228a7c8c4b) (w 0x106c46e84430876 0x3443883290822 0x1d419484a30942 0x122c0ca80eb01c6)))) (q (q (q (w 0x28a437088050dda 0x88431285e30822 0x9c24a80d3093a 0xe7c1d3862e801b) (w 0x2014245823b001a 0x12743708075092a 0x189451486ed01a6 0x178c1108411004e)) (q (w 0x161c5958870801b 0x2a1414f82ed01d6 0x1844301884b0842 0x10442c485ff0f82) (w 0xca425184a1004e 0x88600380d300ea 0x23c05382fd02e9 0x1cb41fa86b50aa2))) (q (q (w 0xdcc1ed84cd0b7e 0x10c21d868b008a 0x249c38f892b11ba 0x108406e80e30916) (w 0x66411087310976 0x3437880770e4a 0x128425180750652 0x1c2088495093a)) (q (w 0x23fa006c02701a6 0x107c07180eb0b9e 0x182c18e40758846 0x1d42c4841d11fe) (w 0x10dc026891f077e 0x2c2a03ac4110dae 0x2a145dd80e301d6 0x95403a884b0842))))) (q (q (q (q (w 0x1fc421b891f009a 0x10442c487ef0dae 0x3401380d3000e 0x10dc0748ba280eb) (w 0x104436b87f10846 0xb4a110c00d004e 0x173440f82ef052e 0x2e5c238830d0b1e)) (q (w 0x1341d283290822 0x8ee1a7833b1352 0x196c08d82970425 0x20341aa85d70cae) (w 0x8ec2e682ef0f02 0x12bc1d28329172e 0x104421b804d025a 0x3401380d30fe2))) (q (q (w 0x2bc2109c22100ea 0x11c41868b651386 0xe941948b970476 0x15a214fc34f0676) (w 0xc5c18c82ab0462 0xa7c08b813d016a 0x2cb41b18b970476 0xca4069833b06be)) (q (w 0x10dc02683a5083a 0x9c00687f10822 0xb418b82aa816b 0x45c19e8b31027a) (w 0xe9420e83290822 0x12ac52c423b809a 0xb9c3d388370952 0x1ba42e685bf032a)))) (q (q (q (w 0x106c5cb823b0dda 0x12bc1d2832908b6 0x20ac1ac429f809a 0x2c4432b86770182) (w 0x8ec2e682ef101a 0x2d45cb829f061a 0x9c06980071352 0x13425783a50652)) (q (w 0x343f88411086e 0x306109822100ea 0xbbc14b81b90551 0x216c2e6881f0c22) (w 0xca40138007016a 0xcec3f8804d083a 0x104421b80d3165a 0x12fc3d840b5801a))) (q (q (w 0x88403a80b48427 0x201c2de429f825a 0xbbc2e642d3901a 0xe94194865b05a6) (w 0x644314864a85a7 0x106c22e8b970612 0xd54169431d8592 0xc5c10942d3809a)) (q (w 0x16dc2de857f054e 0xb4c32983b7077e 0x107419489a9063a 0x13408a812d074a) (w 0x2bfc18886fa8427 0x1a7a18ec62915ae 0x1fc35c435981ea 0x10dc14f821286bf)))))) (q (q (q (q (q (w 0x9c06984110fe2 0x3041108075001a 0x117451686e28427 0x10dc596834f0f62) (w 0xe94194833b0822 0x1b8411d8b96853f 0x173211dc3a50652 0xefc25f85bd062e)) (q (w 0x3b41698653076e 0xca44d4823b08ba 0x104421b804d074a 0x9c110829f0fe2) (w 0x3403a80c10426 0x2ed43f8407581a6 0x10442108a29001a 0x108a03ac02700ea))) (q (q (w 0x9c32880b516de 0x10dc0268077013e 0x3403a87f10822 0x1e00380750e3e) (w 0x9c0038b6f0841 0x104421b804d013e 0x1e00680750fe2 0xaa4153822f0371)) (q (w 0x9e1d0836e801b 0x14542898acb0f7d 0x1e0038783000e 0x1dc203ac12511f5) (w 0x10da03bc12b0252 0x27e20887f110a2 0xc4c3da86650a31 0x1c38980770586)))) (q (q (q (w 0x3ec086877103c6 0x239205ac0070266 0x6443b140c188ca 0x3b6232842081a7) (w 0x2d600380b50e91 0x1d22109c1bf117d 0x2d600380b5058a 0xff4110c47b0e39)) (q (w 0x8be26784cb15d2 0x8ee1ff84050e39 0x1c7214fc18d1145 0x1e5c3f042d38956) (w 0x11c6255863e8743 0x2ae40a480850ee1 0x14ac28584da8977 0x146603f86a0899f))) (q (q (w 0x2d422e6c5411595 0x122400d45e38a3e 0x122c536460388f6 0x18be0e184ce8c4b) (w 0x352110c4890441 0x8d206ac47b0c06 0x22944344235861a 0x9b42c9463f85e2)) (q (w 0x1c4c08f84ba8b27 0x2b5c0df87b4823f 0x3d408087710c52 0x130c3898125023e) (w 0x1d225dc19f098a 0x67c25d8a4101ea 0xcd450644bb8a16 0x128c49585a88c8f))))) (q (q (q (q (w 0x24e456384370232 0x1e243e285a9869e 0x229c23082f10ede 0x1c20886eb016a) (w 0x1c3f085c10976 0x16a225dc0070fc6 0x1dbc3f187c50822 0x1bac453846105e2)) (q (w 0x1c3c487e1016a 0x1dc225dc4bb0592 0x173c33e45a982b2 0x1dbc46e88b28c97) (w 0x24ac2114651800e 0x19662bd8aca8ca7 0x52c043829f0d95 0x1ee420d84410322))) (q (q (w 0x12ec2e1429f800e 0x1976232884c8977 0x1a7a339c19103f5 0x17d233ec1290256) (w 0x1e2237dc46908c2 0x2e1c2934719800e 0xc44331820a8ecb 0x3d43b8862903c6)) (q (w 0x67c0fd87130292 0x239a105c2c90f72 0x82c03f877101ea 0xb243dc819f03f6) (w 0xc243fd87c48417 0x52407a87710c52 0x1da63ed82c903f6 0x1b2c13e88ed0f89)))) (q (q (q (w 0x1da43e0c0870f4f 0x1e240cf820b0fb6 0x1f842c487b9024a 0x1c37587e3000e) (w 0x1fc424b86508417 0x45446a80e30876 0x119405a82f10822 0x235406e829e8ca3)) (q (w 0x119425780b505e2 0x1c6400386eb0ca2 0x82e00387e10416 0x1f6c365818911a1) (w 0x12a438e8403080a 0x110c26884cb1576 0x116c14fc195025a 0xbc4003841b114e))) (q (q (w 0x1f8425d87b9016a 0x82c45480070416 0x82e00387e1016a 0x88425dc40309a1) (w 0x8bc25484ab0e3a 0x132e0ae816e845f 0x22f2328c18d11b1 0x131438985df05fa)) (q (w 0x66409284c31296 0x7445b487fa898b 0xd3c56584f30af6 0xa1c10147198a82) (w 0x1da604389d5037e 0x202a262c0070989 0x1f8c09284c50f82 0x131600385bf0fb6))))))) (q (q (q (q (q (q (w 0x10443e0c7e70f89 0x1bac26287b9093a 0x1f8c0038789000e 0x163c48744c5800e) (w 0x131410548098942 0x3d418e8770898b 0x4940c88a9503f6 0x17e4303431d8836)) (q (w 0xb24262415782ae 0x2eb2262c0070dd6 0xbbc18b83c5162e 0x108c31c84208bf3) (w 0x194e20886528c73 0x3a4153872b1171 0x194e08b86528e57 0x18e625184a10c71))) (q (q (w 0x1dbc2ca84110fc6 0x1314003820b01d2 0x1fb405a481f816a 0x1fb640f84c50316) (w 0x1fb408c86530f11 0x1dbc40f849b092e 0x2d426280e9000e 0x1fb613a83248ca7)) (q (w 0x7a4208872b0845 0x45c3b780b501d2 0x1cae00384c50232 0x1cac2bf890f0f89) (w 0x1f8c2df87db0fe2 0x1c329820b0f72 0x45c19e84368e57 0x1dbc208813d0232)))) (q (q (q (w 0x62c2118421074a 0xcf63f8841101d2 0x2d426286530e56 0x49408f44c5800e) (w 0x67c24584950592 0x194e1ed836e823f 0x1cae164812509cd 0x1f1208fc0dd023d)) (q (w 0x1f8c53d87db0e32 0xf5c0c24719800e 0xff429985710f6a 0x1c621ebc50b0a56) (w 0x1c3c4841112e2 0x1bac3dc8007023e 0x1e2208fc0070416 0x1c299c4110f82))) (q (q (w 0x1c6617381748ae3 0x1f8a08fc11f0ae1 0x1c08f8571893a 0x8ba08fc0070a66) (w 0x231a117c1950886 0x584111406580ca 0x4b4221862482c3 0x16bc173829e8c4b)) (q (w 0x12ac254871d0a6a 0x47c262841b0c4a 0x1c3dc820b0916 0xa7e1a488408417) (w 0x82c19ec5710679 0x2d605a811f000e 0x15a208fc27d11d9 0x133c387420b8636))))) (q (q (q (q (w 0x4542b94349835a 0x12543f344c58872 0x1896194892a8b5f 0x17d240fc0ab0445) (w 0x256438f48518a92 0x1ccc28287de90b7 0x21c606e88c090bb 0x183244ac57b121d)) (q (w 0xa14486460d83a2 0x228e4948222912f 0x201a453c47f0b59 0x22ce2dd85b70616) (w 0x1ee420885710fcd 0x1ffa2b8c7890f8a 0x15c445cc5bf0916 0xa7e08b829e8ae3))) (q (q (w 0x53a45ec3e5097d 0x1ed445148bf824a 0x2512451c5ad0a6e 0xc3438648c189f6) (w 0x127418685f891bb 0x25922fcc2e90dae 0x17c09d48eb8746 0x23ee0c589b480bf)) (q (w 0x2a3a486c2fd0b55 0xd4442a492791d6 0x11741e38387034e 0x14208856f08c6) (w 0x141c13c895f01d2 0x13341ed8a8e8adf 0x233624e88cc9257 0x24324b8c26d0b2d)))) (q (q (q (w 0x150c05f49738916 0x262604a83b2817f 0x22ea4c9c1b30549 0x104431c48bb8202) (w 0x21442de46398b2a 0x20142fc846308ba 0xba417783c7093a 0x1f3c20887c10c72)) (q (w 0x1f8c3c487490ede 0x7ca2fcc5710fb6 0x2d7c406463980c6 0x108c19b865b10ee) (w 0x17e43e287e70942 0x1f3c20887e3078e 0x1cbc3c487490ede 0x1dc22fcc5710fb6))) (q (q (w 0x6cc31347c180f6 0x18c60828630900b 0x2972314c2c90c51 0x13dc4a248518a0a) (w 0x25161958af490ef 0x178a3b4c2c90ed1 0x144c05f45e38a22 0xc60c88030817f)) (q (w 0x28aa206c3510819 0x269c44c49958772 0xc0c08882b29133 0x275607a89de9387) (w 0x1032130c25d04c1 0xbf4451440d8656 0x20403d86b89147 0x278e0358b1c93bf)))))) (q (q (q (q (q (w 0x4f2475c8eb0acd 0xb4a506c18900de 0xcf43dc42d38952 0x8ba19ec6eb0e92) (w 0x1f1427c87db0b7e 0x17e405a841b067a 0xc72117c7890f9e 0xb243e780b509ea)) (q (w 0x1c7218ec22f0bf2 0x11e424382d307ae 0x13e43ed8a7b0b7e 0xc740cc87890f8a) (w 0x2d41178713024a 0x17d2117c7cf0bf2 0x116c2d6431d878e 0x62c4da8788867b))) (q (q (w 0x8ba1ebc7b90dd6 0x177411745f992da 0xf5e2fc83d70e5e 0x1cba1d0c5950741) (w 0xe8411745dd936a 0x15044a243a187ae 0x8cc2b245f98a8e 0x1ed449e85de9433)) (q (w 0x289e27c87c4927b 0x1f6c3e785dd016a 0xe863c486eb0742 0x20d445180a70305) (w 0xffc202871d02ba 0x122c29984950992 0xe840c381890d96 0x1c4c20d86eb0886)))) (q (q (q (w 0x28da1d0c3d7045e 0x3dc3b881c90f6a 0xc0415882b31102 0x125409281991296) (w 0xf5c1d082c70a66 0x602117c22f0e26 0x6d415442b182ba 0x8bc04f86ea8743)) (q (w 0x1f6a04fc49d0f9e 0x1d243c485710ade 0x27c4b6872f045e 0x288204fc7b90fc6) (w 0x2040a543d7892a 0x15be28381f48a67 0x13322eec1950999 0xb4c266483587fe))) (q (q (w 0x206c3a44a21832a 0x8bc37580e90916 0x12c5c4481b813e 0x24aa514c90909e6) (w 0x1504245892b892a 0x10443f187c50fce 0x15c43ed85070332 0x206c04f87890e5e)) (q (w 0x1cbc2838a289037 0x1e243e28541069e 0x206c2df87db0fc6 0x3a404f80eb01c6) (w 0x15ba515c22f0e92 0xadc0d8878900e6 0x8bc06e86eb0606 0x16fc3ed872f04f2))))) (q (q (q (q (w 0x27e515809f1036 0x27e04f896d1455 0x8be13a826d0789 0x15c43c48a270fb5) (w 0x27e04f87cf016a 0x2d6208833d0841 0x1c9419ec4ff0f61 0x1b4c27f86e28adf)) (q (w 0x1c9428287b68ae3 0x256450f885a9037 0x229618b88a490b7 0x12fc2db85bd0cea) (w 0x215402683b7077e 0x2566208849d0872 0x1ccc50fc5090f19 0x27c50b8006944f))) (q (q (w 0x1bbc50588a29457 0x20e420f80e908b6 0x104410984d9066a 0xd24295800709ea) (w 0x107e04f8a2b0ab2 0xb9c022836d053d 0x20e405a813d026e 0x1c20880e90316)) (q (w 0x1d3205ac09f0dae 0xd842fb429f883e 0x13433a84210846 0x21544ac89a70872) (w 0x1c208849d016a 0x138c21b40b5813e 0x17de27e877e883f 0x27c00380b50f62)))) (q (q (q (w 0x1ce205ac29f0a56 0x1c14fc74109fa 0x1a8205ac0b5013e 0x13f43c646758256) (w 0x2d645c80b48daf 0x2d605a862f1455 0x1c05a8a610f0d 0x13dc3c04959813e)) (q (w 0x256653089591417 0x28ae10882e9164d 0x27c00380b512b1 0x29845058786813f) (w 0x256614b82a8816b 0x196c54d844b086d 0x46421c4a0b8cae 0x196c505844b146f))) (q (q (w 0xc821f1c3e30897 0x11c0ee4a0b901a 0x28fe07e882e83bb 0x28b201dc03b085d) (w 0x1a41ee836711c6 0x290656184be91c7 0x127421e85f91031 0x291e28e85ac8bf3)) (q (w 0x1ef252bc2671399 0x25c41914a5d8b7e 0x5d24b8c80d0642 0x31a52fc08f021e) (w 0x5bc0ae817712a2 0x12ac054818482ef 0x6141e480ca92a3 0x9641114a618152)))))))) (q (q (q (q (q (q (w 0xc9413a880c94c7 0x163c22a4a658642 0x2bdc23a8153082e 0xfa430086770cb6) (w 0x14742c985690b2e 0xbbc174831b0b5a 0x180604f859505ce 0x25c4532820f0b2d)) (q (w 0xa9a532c5d512e3 0x3f44674a75852a 0x29e61ff85b0919f 0xbbc15582270649) (w 0x2a1603585ce94fb 0x7d254bc5030ac5 0x6c1984a9984ee 0xd141a1839b002e))) (q (q (w 0x269c1f189709537 0x21e424e818b15f6 0x62c24e887f097e 0x131c448837487c7) (w 0x4bc532489187b6 0x299606f80e50232 0x25c409d80610ba9 0x2a8e0988a4e953b)) (q (w 0x20643ae83bf1379 0x18409d49bd887a 0x25160248944955f 0x2bc441f830d1619) (w 0x12741ee8a2d082e 0x2ade2e58b4c956b 0x17a55cc39f06e1 0x464557405f8232)))) (q (q (q (w 0x2af6248886c955f 0x12fa0fbc1f703e9 0x12744d38b85156a 0xc8418589c6959f) (w 0x126c4a24ad7864a 0x10e24a2c4390876 0x3ba56ec4a1082e 0x179600285c90bca)) (q (w 0x15a42b38523174d 0x9c632f827107d2 0x1a1a2fcc62b0bf1 0x161415246878326) (w 0x10f4025888895bf 0x10e2444c35100c6 0x2b862f2862b0832 0x2b82571c5071371))) (q (q (w 0x9e4571849d1112 0x2d7c46e831e95cb 0x3e408486ae91bb 0x105c3ae827095eb) (w 0x28c06342718872 0xdae461836a8ebb 0x63a3b6c0dd0ed9 0x11c2fc418f8c0a)) (q (w 0x7bc14b8ae51372 0x141415282ab03ea 0x3e435345f984f2 0x200c4c082a69187) (w 0x2b962c084369303 0x2be636183f30f01 0x29840be84570309 0x1bc3c44457814e))))) (q (q (q (q (w 0x21640fa4a618d96 0x163c3f3889895ff 0x1c454c4b01882e 0x2c2e4dc8ae09533) (w 0x24643f381eb15bd 0x2b7e24887fe83d7 0x7ba586c2850445 0x2bc432d41dd83ba)) (q (w 0x243c2be84c4961f 0x243c2be87e6898b 0x2c7656f87de962f 0x19b432d8b0107f1) (w 0x12fc57d880d1586 0xc9413782770642 0x1dac17383f9893a 0x1a9a561c72d0f96))) (q (q (w 0xf242a880c700f6 0x5f40ae8167095a 0x49449e87b511d2 0x1244182890d014e) (w 0x62c0c686e90d92 0x1c3c58e8ac3030e 0x21ec4644ac395be 0x21ec39982e7093a)) (q (w 0x1c9a464cac305ce 0x1c7c399849d162e 0x22245858a029603 0x1c5c48682490f1a) (w 0x9e44af8005013e 0x22263a685050922 0x15a428e84910b4d 0x14140c58889096a)))) (q (q (q (w 0x22264b082e704f2 0x150443b8ba10acd 0x169c1f88860921b 0x1a6448684910f02) (w 0x16542fc81b3078a 0x12744d4895f013e 0x141418f8889061a 0x23240c58b0104f2)) (q (w 0x2c522fcc2e71586 0x22242fc87390ec2 0x232458082790a0a 0x1c1c4b08ac315be) (w 0x1c1e12a89d08bf3 0x1ef2430c10b0859 0x26ac43b48898bf2 0x1edc13c88890f62))) (q (q (w 0x12442fc872515be 0x222643b87b08bf3 0x23a422b80811425 0x232618f8309024a) (w 0x1ec00b84010195 0x233c0ae868b012a 0x4140b888bb02ea 0x1f9c03289a29177)) (q (w 0x165c44c866d0baa 0xc342c7818b05de 0x105c21c8117107e 0x257e583847280cb) (w 0x2d924b0c07b0291 0x19c46349ab80ce 0x214642887ca80cf 0x2262501c49d1481)))))) (q (q (q (q (w 0x2ad43f389b904de 0x62c25f8a03136a 0x284e24e8439022e 0x62c501806507f1) (w 0x127420b84390232 0x46e14b811a956b 0x2b0e28e81b109c1 0x24dc2b481f5066a)) (q (w 0x26f213dc27b00e2 0x2b34035834f0866 0x15f42db825506ea 0x10ce21683350fee) (w 0xdc22b4c5c90c89 0x10f249bc34f145e 0x1f9c1a7858109d2 0x9bc2bb8324937b))) (q (q (w 0xd9c39387c91132 0x105c22684370fce 0x27c2ca83dd1612 0x2a8457d812d000a) (w 0x7ba2bbc4bf097a 0xc5427584e50522 0x10dc39c83f90f02 0x113441f8af112da)) (q (w 0x1e345018b09082e 0x2bec55085770e3e 0x27c2ca84bd097e 0x1a82148c12d000a) (w 0x29c4eb80cb00f6 0xfcc3678687050a 0xfe60c8871707b6 0x257c1d2878506dd)))) (q (q (w 0x4144ea83f90982 0x1e343eb81910922 0x125424e849b092e 0x27c2ca85c50522) (w 0x4b400284af0bf2 0xfe62ac85c48523 0xa4625785f90522 0x280c58484171281)) (q (w 0x27c2ca87290e66 0xf743c6457794de 0x27c2ca895f1482 0x2a845378afb097e) (w 0x1b6c3f386e29283 0x284c3e44a2f882e 0x2a845378afb0fce 0x1427)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(3,66527433515093),(5,991299),(6,10773137257317103992836),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,3837341644433029382212),(24,67103500285672163697148052),(29,8117540287062857785477),(30,626464158473250091408106291333),(43,1135026966690889852),(44,554003234286264358),(47,391835709717291015),(50,95042914159337488374467044154333728970314479239897094),(51,238713322386694149),(54,119860593524838),(58,1013428675763445908),(59,10134519928),(60,178283314408939000453610389508),(69,92369178460297),(70,2150143409444798691863075154444292),(79,16979255381),(90,16107118697),(92,13503584177088541343783),(93,120960776315013),(95,279808000370424893023302664236),(96,4686035998007800537120),(105,92919001415815),(106,8302030241950336450612),(118,563003285440184340),(141,10256628423801918644230),(143,572019281995833361),(153,12148088980),(161,55616122220948195430154303),(171,161084493742107),(175,102814404739219),(176,986383987449807003),(181,101166210342935),(187,4564086902801515780616983267049605),(199,1842025026367455248),(210,1315079681447600132),(211,15089819494550180372486),(212,8389484597),(213,121504558719036),(220,1315075283132653572),(221,84122774044798),(227,101167217877125),(231,810742502202318980),(233,981897982156111924),(237,1324083581899038726),(238,727940178934465571109608914953),(243,95668787273862),(245,2109625642840833335635516124897289),(251,31434026881047496004640776),(252,391835709247488007),(253,6789163015433339715717),(255,69827377856572),(261,4169450606598088532001),(265,139103791587497),(266,10625756965009499553808),(267,132504305901737),(270,8214685406528861160272186181124128),(271,563003284902903825),(272,123709890871416),(273,102266259734690),(279,1842034377115516977),(282,69827176136751),(283,1080961229026295973),(285,1013429776952729720),(290,1067474069577007252),(304,8892407100056280301703),(312,11601929382714764338634285429426164552165983698948),(317,4169432579004969590801),(327,1013428677709832345),(328,5131977042961137861749478089482272),(329,2109625644049131934415444317880324),(332,1459212463857246212),(334,617050326775963686),(335,98964167532596),(344,999919526551486614),(348,21104030009139818081447655068085469228),(350,4058752127208505663561),(357,563017030140862524),(361,123710025072760),(363,981897982156013608),(365,98967322140813),(366,563000534983155748),(370,8275485590897981956027835883208736),(379,8523726907),(382,139100905914530),(384,1139514621721690274),(398,172882219891435474867188310754404166123564),(403,80273342496835),(408,887298196832829572),(409,896305396087570564),(414,1008872844031688745),(415,1459208065542299652),(416,12027736550504854511622),(419,572010485164728400),(420,139099563647088),(428,9297848145815211638908),(429,13503584177088541343790),(430,1687751),(431,6235688627930359955528),(437,626468994618899083486350974996),(444,4464607518428148342854),(451,15053020595190753755202),(453,923326993851793540),(455,9445746397716005159064),(456,932334193106534532),(458,163426825749722230154764369926),(459,986377388634980484),(460,508963938873499696),(461,119860593524899),(464,238718270792957957),(471,15570935972),(472,138554573168781),(480,38387453479846891496267846),(482,1842030525603495980),(483,572019280922140745),(486,8191295734861366821014),(488,16040648878),(489,1013422079700615318),(491,1004359347591618633),(497,314470925896463391132351897625),(502,12617949353),(503,436899746557460497),(508,17248813169),(515,8892253978219376681096),(518,262470492369517729969126883367),(521,50583642480708),(527,4095650118955552137298),(533,66525352976425),(537,20098022744131823620181291463770358942094856831017),(549,4516045199375589387113056489969447148821430297),(551,52232909922324),(552,101167217795220),(555,554654568070324189892155941000),(556,123709958086810),(568,9335137992517053178016),(605,77380144799410672119685280),(610,55615273684231603673088087),(613,990912325283381388),(615,139104395534500),(617,684616969932890136),(627,828746454143139861),(628,88859885128367218314510359),(647,468412297619251205),(651,7181320242),(652,6235688627930359955582),(653,88255421988844984502124548),(658,490925348289396781),(659,1639371844329504812),(660,1639378441399271468),(663,7231862348606625349765),(664,9445872508950931939516),(665,65287897906426778783719557),(669,51683154124870),(670,1135039063399170220),(679,13503521126143398363182),(680,936832844864536709),(682,16108085454),(683,16040706222),(692,1463706163987136516),(695,1008898683628757088),(696,756688308402987032),(697,55616122297514336965156958),(699,42040243051700158770825093948497002528),(713,572019282331631663),(715,1819512527668027438),(720,68726725247029),(724,85221144821880),(727,1004359347591594057),(728,981901280825409620),(729,32039744336098752479805460),(739,14905541237437054664757),(740,1751936540138848260),(741,1769950938648330244),(742,38387564205356127328329801),(743,1787965337157812228),(744,544758907138828594254279417926),(745,1751958533056086060),(746,1823994134176776196),(747,3318039),(748,1842008532686258180),(749,81919790981188),(750,1153045214564942032),(751,8191138089631076319382),(752,67623992074276),(753,309519165997544756919495245870),(754,3099161102320341663748),(755,3252501),(756,14905541237436853338156),(757,3318037),(758,3350805),(760,3252503),(762,262470492037476332793191841836),(763,1008872844031746144),(764,77380587516760990008942679),(765,3219739),(767,563017029469773901),(768,1551050122502637860278118033734774692671003437602005327890),(769,123709890871443),(770,3350817),(772,3219749),(773,3252517),(774,797228950245154852),(776,3350821),(777,508966138500743209),(779,3252519),(780,3285287),(782,3350823),(783,1769972931565568044),(784,1787960941393371154),(785,1783483730447679532),(786,262470492295739760873408970758),(787,1819512527466643500),(788,104464947290247),(789,108099036849946628),(791,139104395632809),(792,84122639843412),(793,68723637968928),(794,14352044320389790793794),(795,14499618272979467206722),(796,3837251556495415623687),(797,25389877416323669033009156),(799,68726724927508),(800,6494042131851214160008),(801,9445746397716004667477),(803,127554355568709),(804,3252549),(805,1580799754298769412),(806,3318085),(808,53332622778385),(809,941309501624598596),(810,1639371844329504829),(811,3318087),(812,4538394495273078022217),(813,14942340130748496445506),(814,572025878663045173),(815,14610298737421724516418),(816,27381252195),(817,1085469776657326242),(818,103915996954786),(819,2271892347914856037619194541916176),(821,3285329),(822,3318097),(824,3219805),(825,828755250437603461),(826,83022926872702),(827,3318109),(829,95669055668379),(830,138548599619708),(832,3318111),(833,80273342496875),(835,9335043388883439091857),(836,8301863579623441465480),(837,756685010740740136),(838,729663412976517192),(840,954843394345042004),(842,32040297616812779986280454),(847,1134987379439861884),(848,80273342496894),(851,1080944183911415920),(852,80273342496854),(853,80273342496870),(854,684627416702812184),(855,1008886589873487968),(857,54429382639636),(860,80273342496840),(867,1012666085185398941849200246788),(875,69277353582695),(876,810728206269186100),(883,382845004546236437),(890,47834460635158),(892,2150098844208105591415719610859524),(893,2535563671855448907461402672087084),(896,15053034108739421585474),(899,4649079464411789738028),(902,2150098844208105591415721020260358),(904,7674633757517434462344),(908,990879888884990013),(910,119860593524856),(917,92919001317397),(923,959367887847800994),(930,57430765509111132375515144),(936,84122774044792),(938,959367887847760019),(940,98961885552692),(942,7674566190327542120583),(944,1080962875139153972),(945,761196308224704647),(946,33853944816841031409844268),(947,828761848581095557),(948,761199607363608721),(950,120960573808661),(952,80273342496888),(954,508960090381426713),(956,7047444454062500708488),(962,69275071619143),(971,139104395993269),(979,648588173383704649),(986,12819202210),(992,5645361291824506896504),(998,572025878461669447),(1000,572025877991931983),(1002,7674633752568625463432),(1004,76472675441738631538278548),(1011,463922444504809545),(1012,463924093772251215),(1013,139104060350652),(1014,62126433869856),(1015,69827377741886),(1016,51682885672982),(1017,779213455983067284),(1018,3837314625581896466439),(1019,69825297276990),(1020,463922444504735766),(1021,572024230469492798),(1022,103366241099924),(1023,140754468872412),(1024,4169292949822187552793),(1025,51682885394454),(1026,122105418752059091603234853),(1027,314470321470415540720478142508),(1028,572019281995980887),(1029,8302007711854148894856),(1030,1819524075560099884),(1031,12950091770787864870978),(1032,8006643616846426308648),(1033,8302007694811517321352),(1034,977365238222061640),(1035,4464621033075656753200),(1036,572017632124526614),(1037,8855446054064213532768),(1038,2875675),(1039,837764099563708551),(1040,855768601864618126),(1041,999883789940473998),(1042,1139543211977179324),(1043,959370087072440467),(1044,1139534415280120004),(1045,1567320846489067599),(1046,84122639433780),(1047,139102718173332),(1048,101715093651496),(1049,1841985443277717510),(1050,77379554490089513927573649),(1051,1153060609002676412),(1052,47834460618772),(1053,139100570427540),(1054,855785096015585430),(1055,69825498669118),(1056,382843355748802580),(1057,572019281996005438),(1058,572008835561537558),(1059,84122774044758),(1060,121504424476725),(1061,69827377725500),(1062,69827377725493),(1063,7969822190145161461893),(1064,131949516382249),(1065,2271904730338006202848682145497134),(1066,572010484829143110),(1067,53330340872217),(1068,83572547723273),(1069,131952670613609),(1070,1080956278002360425),(1071,262470492258846274375257702404),(1072,990909029164687513),(1073,117111142457365),(1074,130300517498933),(1075,563003286044147789),(1076,68727664902197),(1077,572010484829167686),(1078,14899970267),(1079,4612122915425703338009),(1080,108311895253074),(1081,103366442524819),(1082,69827377856604),(1083,4686017992406793510960),(1084,508960090515644448),(1085,62126433837088),(1086,11878760480),(1087,572010485164728345),(1088,103366442524805),(1089,53330475188249),(1090,563003283896442905),(1091,68723033899040),(1092,67704531916411640576999472),(1093,4169432588350818664456),(1094,104465954054279),(1095,68727664943149),(1096,5213136407654937053191846025043976),(1097,83015275585544),(1098,572019281996046430),(1099,8892267488468502978696),(1100,38387896282777701094899756),(1101,563017029805252677),(1102,277331515939624790701357154348),(1103,3837283095438648746009),(1104,12349513901),(1105,139102986289314),(1106,553977392339886100),(1107,139104060399804),(1108,563003285439946777),(1109,544997683828957251),(1110,3837251568591855493145),(1111,9445872497404113436834),(1112,68725651431484),(1113,314473646016437503046470615084),(1114,756695457309204614),(1115,101167217877140),(1116,16980517089),(1117,328068759802287528196709969255021707116584),(1118,436900846203306001),(1119,972878685320454280),(1120,4685981960860659482665),(1121,72543408178985816348983408),(1122,3837251556495415623705),(1123,238708374114467845),(1124,304928395026686056685531660881249203257384),(1125,118761550749717),(1126,4685981954812271992857),(1127,990909028627644563),(1128,62126433763345),(1129,7674638263316085088398),(1130,563000534983155732),(1131,72845455256526777146785932),(1132,436900845800652817),(1133,1134991228871409788),(1134,2576128482901580516106977337835526),(1135,8117526766908999114802),(1136,92365487071272),(1137,172881056634407380153433250105285157265417),(1138,572010485164728352),(1139,10067542163),(1140,14295416979),(1141,20605326119331164377463208779991875628),(1142,4685981958109867147281),(1143,72845455238512379174199438),(1144,990912327162527892),(1145,855771900198150286),(1146,972878684850667668),(1147,999903581149773966),(1148,563017031214342189),(1149,436889298781020180),(1150,1135011022027194523),(1151,119688268305299409180672066),(1152,32988100558865),(1153,101167217672325),(1154,314468810091802611547632033836),(1155,4169432588350818648072),(1156,4058752127208035762198),(1157,4169432575156477370376),(1158,7383111569980351549989905383161900),(1159,572024230469492830),(1160,3837386660635610390535),(1161,68725584339004),(1162,8117414164280978440340),(1163,508966138500743185),(1164,3837386689776091471910),(1165,1076417492458979366),(1166,4685981958661636407358),(1167,69827377872990),(1168,1049457474728665236),(1169,7969822190145161576581),(1170,1071953480082833553),(1171,20605326119331164377463208779991842857),(1172,12752224443),(1173,5192853998049329595529630612971561),(1174,8121032745),(1175,13154680941),(1176,563003286044237904),(1177,1080980467325198420),(1178,572025879736934494),(1179,544758907138607917323252211720),(1180,463918595878494230),(1181,4058752127208035786790),(1182,8191129076934129139857),(1183,123314603042287727034376258),(1184,76468137182365093257207840),(1185,468396903785209861),(1186,2069045966237253913933491984211972),(1187,131951059410985),(1188,756661368086126632),(1189,999900284091367574),(1190,72846082459336082153635976),(1191,8117414159882596286597),(1192,8301967182756507205777),(1193,139103322153113),(1194,972894627433619589),(1195,69827377872958),(1196,29139474219027),(1197,7822234720708013883476),(1198,4685972947612547407904),(1199,307041169708493863709275947074),(1200,55616491349509745386070151),(1201,3173137230899041058820),(1202,37480722203628425615786028),(1203,572010485097603104),(1204,139102718173365),(1205,123155436830816),(1206,16980025497),(1207,119860593524862),(1208,14905541230839514701856),(1209,1153060607928680610),(1210,572019282063188035),(1211,62129588469840),(1212,4169450606599095320655),(1213,328785314934104086),(1214,4685981960860727042128),(1215,16912310332),(1216,544758907138562872529073381398),(1217,8389484636),(1218,68725651243067),(1219,69827176046639),(1220,8707854109071898083473),(1221,16019779909554262643982342),(1222,8854932610720404930640),(1223,455600322464023716252833472585),(1224,88859885128367218314510342),(1225,270245118056177705),(1226,572019280922157135),(1227,68725651120160),(1228,8389361723),(1229,468430992672219143),(1230,382828510462550021),(1231,3837386691975651647561),(1232,3837386691975785865248),(1233,12396716470724299653136),(1234,168797668150216573936684183442075429158916),(1235,8523702366),(1236,8523595835),(1237,123615875086324775648419849),(1238,572024229395554336),(1239,69827377455136),(1240,25389877416324768745963524),(1241,108312969494662),(1242,328785314934104084),(1243,3837359656632179695633),(1244,468400752277233669),(1245,76170185763930494244798588),(1246,88859885128365020432375848),(1247,69826370846779),(1248,8892262985418631422092),(1249,139102516609205),(1250,572024230469156911),(1251,1819512527466668073),(1252,139100368961684),(1253,139102516584612),(1254,69822209974304),(1255,119860593524822),(1256,4649056922773817245740),(1257,2576128491365168170659189658861612),(1258,999920074293977235),(1259,7674638256168252850309),(1260,1085481319381696648),(1261,887266306096152584),(1262,122408425186410819356295234),(1263,689131017068421192),(1264,72845455265533976401526924),(1265,17614096554156082378927494518110494726),(1266,68722698330144),(1267,972894630655205523),(1268,8117490733720645304465),(1269,8892267488468502978700),(1270,3837314625584044212231),(1271,6493974569610130817159),(1272,117110606307492),(1273,959367887847719065),(1274,2990405),(1275,2271899774345981467347977513771069),(1276,468430992672694351),(1277,14462814868921438027822),(1278,117110337872036),(1279,32988368994321),(1280,101166815191190),(1281,572010484829118496),(1282,104465952989207),(1283,1745043),(1284,3837314620635906121735),(1285,14905541226988136923168),(1286,40133852299281),(1287,8389492795),(1288,855785096015429767),(1289,166076406358969746552709413337306813956121),(1290,508963389319012425),(1291,11275280489),(1292,4169459613796068098093),(1293,455593370328782586904215863359),(1294,17614096554156082120614521895129235460),(1295,69277353582633),(1296,9445746396615688159352),(1297,6789122479188201316485),(1298,117110337872005),(1299,92367433441385),(1300,272378244514514771672616288260),(1301,19949452978160349835575302),(1302,17614177713508382658974751463701684228),(1303,684598826514440216),(1304,1315111018065862660),(1305,12349513861),(1306,97318054715526),(1307,423386199231766535),(1308,4169432575156477435921),(1309,563003285842878496),(1310,13429720619805472890917),(1311,139102718173331),(1312,4685909895568966672416),(1313,68725986992195),(1314,1013430876733087897),(1315,139102986403949),(1316,8301967182757513920662),(1317,69825498636355),(1318,17614238560735380151456110419145769004),(1319,5839020054),(1320,617050328453922884),(1321,4464440867097980248072),(1322,563003285440069692),(1323,69822142816288),(1324,981897982155882520),(1325,959366236768223379),(1326,1157564208629399648),(1327,8117526762517664243845),(1328,79172890468361),(1329,860289795288826018),(1330,2576145826152384890306640849592341),(1331,6789163011584847675537),(1332,8302007727800557535380),(1333,139104396050596),(1334,1153045214564942040),(1335,6308945987),(1336,8302007711854148878472),(1337,8191210140627440353415),(1338,32989308690452),(1339,572025879736934462),(1340,68010121088617062100770900),(1341,139104395993308),(1342,29140078297108),(1343,57179504140296),(1344,8302025743848535490655),(1345,68723436593188),(1346,119988581118646823786979334),(1347,69827377520690),(1348,8302034753247350751385),(1349,8117490733720645353617),(1350,508967238012313617),(1351,508967238012370985),(1352,123153825849411),(1353,68723033915428),(1354,67707668146656789268709524),(1355,4464621033075992297545),(1356,468414496172703761),(1357,119861063303365),(1358,172882219891393378558143319950736662609924),(1359,2150158270771006118223134326931462),(1360,876638),(1361,391850002898657289),(1362,1135008823070654488),(1363,139104060407869),(1364,4021858626415561875526),(1365,1004372544080191591),(1366,572025879535558743),(1367,391853301903335431),(1368,563003285574426644),(1369,117270416693082401068769324),(1370,172882053737953334122585877115417687040025),(1371,2109623158496576760461501847879684),(1372,3837287601237500936200),(1373,9445746396616225054880),(1374,139103120875733),(1375,12839492372788973043793),(1376,7305658333200229924999),(1377,13154230309),(1378,6235720156976914792584),(1379,463918595274121235),(1380,77379554490089514263117976),(1381,4058752127208774099017),(1382,66498779058369929702613062),(1383,1416249783889006704278242428896396532533755908),(1384,572024229798330447),(1385,1324083581899038729),(1386,423386199231766547),(1387,14905541226988136898592),(1388,311992929976338370547801489474),(1389,4649011904371877331020),(1390,69825095983126),(1392,28412966872728175315566596),(1393,4169292949822187413509),(1394,54432134520902),(1395,68726724984891),(1396,9445818456959444689056),(1397,508963937866604583),(1398,68727664771117),(1399,32988368936977),(1400,69826371084375),(1401,8302034716959037333646),(1402,8265100695865148883040),(1403,2576128491667288936085707345477676),(1404,79171683098705),(1405,53332622811168),(1406,9335137999664684073136),(1407,5608458773931871248420),(1409,84122639843448),(1410,83019436843090),(1411,12876304794493026664514),(1412,2515281262251981731508037960171586),(1413,2109603357804395221400086636568582),(1414,8892168410377017901201),(1415,1002769819274691912755181092930),(1416,32038674249289998237229062),(1417,16912310325),(1418,4169459613798484222000),(1419,4685981958111276752969),(1420,572017632325853246),(1421,1008926177124515936),(1423,3837359664329499680836),(1425,68726725271643),(1426,262472305979671137239970709570),(1427,163426221028544491710826299398),(1428,4686022496006420889679),(1430,572004986935435337),(1435,119687567288493311217205314),(1437,12147957893),(1439,990909029164687493),(1440,572024229798355023),(1442,572025878663061566),(1443,25389988159855548839403526),(1444,32040297801484556246286402),(1445,25390246427791075900964868),(1447,1010196855158174857030877593632),(1449,3837386685927331012676),(1451,123709353918612),(1452,68723637919792),(1454,29140078329876),(1455,29140078370836),(1456,105011749494832),(1457,9445746397715535364256),(1458,15089828501747556081668),(1459,4686036006805369921598),(1461,4685936917166730846270),(1464,53330475089945),(1465,15839592517),(1466,2535563670948496279326199804018734),(1467,3837161484502867968005),(1468,68725584339012),(1469,1319612968828518444),(1470,68726725238869),(1471,4021858607171692167176),(1472,3837251556495415607321),(1473,77379554490085115948171416),(1474,3837359658831538552840),(1476,108099036648620036),(1477,152458630924802334858062705820768063848457),(1478,25994340330651076257693700),(1480,21104029996758301810114578389641216060),(1481,229701174859841555),(1482,3837283095438514528281),(1484,3837206520499544596488),(1485,68726724976693),(1487,436895898468458528),(1490,4612235519711716900941),(1493,2150158270771006118243477641109550),(1495,108307734503444),(1499,119989097659022580941733892),(1501,69825297096763),(1502,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3455a89690e71 0x12bc2228a2f1426 0x11345508a6f097e 0x15dc25e8941082e) (w 0x12fc25e8afb0522 0x15de25785f907f2 0x276c217494191c2 0x26d409d80dd086a)) (q (w 0x12bc222878d00e6 0x2504248849d0dde 0x1c9a148c2910aee 0xb9c464831916d6) (w 0x12bc14287331176 0x1a1c05381870e3e 0x1ad43788491020a 0x17e42e28291031a))) (q (q (w 0x18c2e44577895e 0x10dc1b980250832 0x11cc1a58b1f0cde 0x10cc3e4447392be) (w 0x115a219c105069e 0x228c3da86b5850a 0x1fac18287090d86 0x10cc21c81150a56)) (q (w 0xdbc1ba834f00ba 0x165425c8473074a 0x140c68187013e 0x2a842bb82910316) (w 0x9242064433895e 0x7cc3848af90d0e 0xd9c3e489a9138e 0x4141f38aa1069e)))) (q (q (q (w 0x28245428370881b 0x10dc20c842d066a 0x196c32f8105081a 0x1421983dd07ce) (w 0x2a842bb82910316 0x2d7c4b68758881b 0x16ec44c83191616 0x1f9c1c0818b013e)) (q (w 0x105c21b8439009a 0x105c3f387c90b1e 0x12442bb8291081a 0x1ed44ef84568703) (w 0x864142812511d2 0x1aec24881050d0e 0x6340c383810dfa 0x17e42e284af0522))) (q (q (w 0xfe42fc4381895e 0x7aa1c0c381095e 0x1b8c49b836b062e 0x20bc06e81110daa) (w 0x1bbc24884af088a 0x62c29586db0316 0x17e41c086d30b8a 0x7ae148818b095e)) (q (w 0xcd4065856b09b1 0xa141b9836f00ba 0x1f24343834f014e 0x1c5c3678491020a) (w 0x171424e852b0f1a 0x6340c384af0bf2 0x1bbc14881eb096a 0xa440c581eb093a))))) (q (q (q (q (w 0x2c241b2853a83d7 0x280c25e84bf15f6 0x7ae50b81ea8523 0x105c30a8671157d) (w 0x197a1b2c7e7137a 0x15f420b86171682 0xdae4d387e7137a 0x19ac2cb89ff1345)) (q (w 0x17bc2f985d70c3e 0x1aec0828a668703 0x5221fcc2c9024a 0x4140ce8417160a) (w 0x1f2c096800512be 0x10ce0928a66881b 0x23bc38880a90aad 0x11ce2ba8197010e))) (q (q (w 0x1c441ed87851599 0x1b3c08280870d0e 0x14ee24885590692 0x14fc177887d0ae9) (w 0x11343e48af11132 0xd943a08aa112be 0x12f457d83db07ba 0x7a404f8595097e)) (q (w 0x14ac285812d000a 0x2b322abc5590c5e 0x15de1a7836b07ce 0x17be16484330d85) (w 0x7a424881050aee 0x63429d812d000a 0x14ee0f58557030e 0x1b2416480870819)))) (q (q (q (w 0x2bec43c83dd07e6 0x10ca206c4bf097a 0x1b241648433820a 0x2b341a785ee8aaf) (w 0xfc425c845b020a 0x14ec206818d0aae 0x10360f5809f0b2a 0x14ee0928a011145)) (q (w 0x12f422d86fd0592 0xfe22abc40d03d6 0x7ac2068557031a 0x1036146847287f3) (w 0x11ce28885131319 0x155e31b825313f5 0xdcc1b780250531 0x15dc3248b368aef))) (q (q (w 0x13041b783a50bdf 0xfcc20686ce8be7 0x1f241a785f307b6 0x1404f850b0a56) (w 0x103624e87d7025a 0x10342f983f10fbd 0x1f5c0968005013e 0xfe40f5849d0f0a)) (q (w 0x63421986ce881b 0xfe424e81eb0592 0xa40dc440d881a 0x1274206878c8867) (w 0x37c2ec43f987f2 0x46c2c3440d81ca 0xc34272804d0702 0x20fc5788439086e)))))) (q (q (q (q (q (w 0x145848417089a 0x290457d84bd097e 0x1504587411b9352 0x29041b5811b12e2) (w 0x16543718afb0dde 0x140f581e9013e 0x270a08dc3f90dca 0x1b540f58381858a)) (q (w 0x17ca08dc3f90236 0x17ce1f884e5869e 0x185e2c0843109d9 0x46c317c49d0ddd) (w 0xa4570411b87f2 0xa618b82a7054a 0x200c21e884506ae 0x19c61a786da8cd7))) (q (q (w 0x16043fb899b0051 0x10da014c66b0b0a 0x1b8c37780290ce2 0xfe408d809f0daa) (w 0xfe40f583810c5e 0x106407280788053 0x29bc21c81370276 0x269203cc43d06ae)) (q (w 0x10e409b841701ca 0x12457d84bd14de 0x1e409d843d07ca 0x26845844079897e) (w 0x2bf208dc581082e 0x14fc19282650a16 0xf6c3c68af100ca 0x7a403c8b090232)))) (q (q (q (w 0x12fc57d8aa114de 0x12f42ca809f06aa 0x12fc0f581e906ca 0x165404f8029097a) (w 0x7a425e83650f0e 0x165404f84bf03d6 0x1134487878c80cb 0x1fa421b80651612)) (q (w 0x27c2ca83650236 0x2bec53781eb03d2 0x19655084bd097e 0x29bc57d836b0e71) (w 0x7ac032874d03d2 0x231c06f8ace80cb 0x12fc53788e3027a 0xc342a7407995f6))) (q (q (w 0x1a8c584883f15e2 0x280c1f180790896 0x1943df87410f92 0x29bc25f84bd15f6) (w 0x196014809f0b2a 0x2d9401186b309d1 0x187409b813d086a 0x39406f86c68047)) (q (w 0x2e427840238046 0x8c2c084310c2e 0x8e31b83870d36 0x1f5c04f84e50f19) (w 0x1e6032849d0eee 0x8c03c83e70f19 0x7ac0f487d70eee 0x19424b849b093a))))) (q (q (q (q (w 0x17cc3c640238052 0x19424e809f0fae 0x12743bb874d0046 0x19424e87c900ca) (w 0x19609486748047 0x62c0f583810045 0xa605a80238052 0x1e637184f70dd1)) (q (w 0x2e620b841f15e1 0x1f2208dcafb12bd 0x127414843658dae 0xd24248853a8523) (w 0x7ae0f582c90ab2 0xa4458480b90f01 0x280c25e84bf15f6 0x2e624e89a71496))) (q (q (w 0xa4637184fd0db5 0x7ac1b280b90316 0xa4011809f0b2a 0xa61a788ac8047) (w 0x1f9c3fc84191711 0x28c06786ae8173 0xc242da81851452 0x246c2ba41eb892a)) (q (w 0x7ac18f826503da 0x1ac03886c10172 0x28241b7837107b6 0x1dfc1a78335068a) (w 0x7ae011852b09b2 0x1ed411182e30301 0x3340658241014e 0x2e436084950483)))) (q (q (q (w 0xdc402e806b00e2 0xd261a787051412 0x10644cd898b0549 0x1f9c3fc85850b02) (w 0xa6413b8b7686d7 0x197c334864907f6 0xf8e1b9839f0c6e 0x17403882410d81)) (q (w 0x15b42b5834907c6 0x1d6c2ac809f03d6 0x4941a787050f66 0xdac25084a3092a) (w 0x29743bf812d05ce 0x9dc36041eb8046 0x7ac0c38197064a 0xdc20f5c02305ce))) (q (q (w 0x7ac2d6424187c6 0x17e439f87250a56 0x9020f5c4910046 0x24da1a4c4a30942) (w 0x1b8422280730922 0x8c392877f03d6 0x1354329857483d7 0x10b412b825d066a)) (q (w 0x1ed42d283010586 0x49445b82b30a56 0x1c14163810b13e6 0x10ba12ec0230bf2) (w 0xdc419a81110922 0x974370844500e6 0x8c392877f069e 0x8c3d8856f03d6))))))) (q (q (q (q (q (q (w 0x105c4fc824083d7 0x9061a487e70b02 0x7ac12ec48314f5 0x7ac2e285f883d7) (w 0x1d1c12087de8693 0x18da120c34f013e 0x185443b85670746 0xc3458881db04ea)) (q (w 0x15ec02587fb0616 0x2b2c48484f315e2 0x1cb439983c70a82 0xdae1a7871b0e52) (w 0xf6c0d18a810fcd 0x2b2c54786cf0b02 0x14745b943e3951a 0x278a1f2c61306de))) (q (q (w 0x160420b84191336 0x12543f387f9126e 0xfd436781a30992 0x150c1f283db07d2) (w 0xd3c241843f07c6 0x75c0168b4a8347 0x227c40081f507d2 0xd3c56380730052)) (q (w 0xf8c0d186ee87c7 0x214404f87df04f2 0xcd441441a38856 0x2e21fcc43f06de) (w 0x13240358063092a 0x8c1fc83db0482 0x10ac428834f0906 0xa3c3748199087e)))) (q (q (q (w 0x10b2147c6e9087e 0x227c19a82410222 0x8c14780730052 0x10ac428834f0906) (w 0x852120c85b06d6 0xe1c4b286050466 0x2a345788a8f0746 0xf1c2a0887707c6)) (q (w 0x10ac0d1824104f2 0x27c2ca836b10a2 0x7d20d1c85b0046 0x8c41fb8325016e) (w 0x18dc4b286690466 0x21dc54783a3132a 0x1e342a0827915e2 0x1c7c3a787870f06))) (q (q (w 0x216c01185950346 0x68e1a481eb0a1a 0x260446e89b90c55 0xd44553831f0b6a) (w 0x184c54783e50a3a 0x120c13c86e3087e 0x1d7c3c087c90f7e 0x137401c81ce842b)) (q (w 0x2a6c29a83b3012e 0x1b0c25584a900da 0x8541ed83f50992 0x120c28687410332) (w 0x216c39387c30f02 0x68c371843f03d6 0x120c3718a450692 0x2e5204bc3490346))))) (q (q (q (q (w 0x9c210ac6130c8e 0xc341618af7022a 0x9061e383090616 0xa8c09c81170c01) (w 0x6cc120831f0646 0x1d7c1668741036a 0x4b413c83c70f7e 0x1372120c72700e6)) (q (w 0x12a454d806d0a6a 0x272c120406d8956 0x7440d8821507d2 0x25c039880103ea) (w 0x1f0c3c082790f92 0xd2424181a30e4e 0x7ac011885b0a1a 0x44e08986ac812f))) (q (q (w 0x53c0d1c0f90a31 0x66409280751246 0xa9a0f5c2c9087e 0x187c2e582ef01ca) (w 0x26f408c85850c2a 0x85656387f90fce 0x90608c83570879 0xa4a138c41915a9)) (q (w 0x1daa147c34f158e 0xe043a3429392ea 0x4641ab89088693 0xd5e01187bc86a3) (w 0x25c1ab81eb0ddd 0x150432c85b883d7 0x88c0af89b286af 0x2bd4267821309b2)))) (q (q (q (w 0x142c3828629107a 0x8320afc2c90a56 0x85c0df833514a2 0x57c18887b50cc6) (w 0x1c1428582c9024a 0x1da20afc023069e 0x2a3427986c103a2 0xd3c0af87b70a82)) (q (w 0x8c38286e10efe 0x230a0afc1eb012e 0x10fc09280751246 0x242450284f28427) (w 0xb2431482130a82 0x1ae2109c309069e 0x18a40a6892301f2 0xc2410981250592))) (q (q (w 0xf6c2e84213887e 0xd3c5b584950992 0xd7a10bc43f0906 0x534491880b01f2) (w 0x84c10b81250592 0x9740f5843f0332 0x21da109c09702be 0x185413a86370a46)) (q (w 0x12c10bc1db1622 0xd3c1e3890909e6 0xc34185854115e2 0x2b2c2bd87fb06bf) (w 0x1b9437485410db6 0x7a40af825d0426 0x57e0f58005012e 0x2d427e825d0efd)))))) (q (q (q (q (q (w 0xd7a0afc02302be 0xd5c2a08acb0a2a 0x9840fe84ce83d7 0xc4c055883d04c6) (w 0x84e0f188a30506 0x25ac10981eb0f6d 0x111451f80bb0d5e 0x1244382875b03d2)) (q (w 0x4b43de877f0046 0x84e01185f70046 0x4542c085af1279 0x2a344848acb0d9e) (w 0x28aa1afc717069e 0xc14123436b852a 0x6fc29b82870126 0xd7e546835f0d9e))) (q (q (w 0x19fc1b9861915a5 0x13c456c84a707d2 0x1fe449c8581082e 0xfd405e43e3869e) (w 0x2840c4827d00de 0x1ed449e81850d9e 0x86445140a18e2e 0x85424a80a1017b)) (q (w 0xf8c08a811906d6 0x6541af85450a86 0x1f7c3bb87d70e2e 0x9742418023158e) (w 0x57c3c681e90426 0x24f436440a1812e 0x16dc1778aef092a 0x4542bd836b1622)))) (q (q (q (w 0x2424565835109e6 0x1f2c563834f0526 0x9f612482190e1e 0xdac1ca82ef1621) (w 0x4e43b6837086bf 0x1534278835f00c2 0x24242da85850b02 0x2b1c1a787f91272)) (q (w 0x2dac186821486bf 0x1c3c13e88a2842b 0x3940db8b5c84fb 0xd3c278828f1622) (w 0xce40348370836f 0xbbc2cb88070baa 0x16d40db8583072a 0x854250827d0a9a))) (q (q (w 0x6541af811906d6 0xd3c56381eb0f96 0x24320dbc2930906 0x174c593868f062a) (w 0x149443b421586d6 0x1fec10a827505de 0x85c27785830af6 0x55a10ac54106d6)) (q (w 0x364153800d05aa 0xe001829701be 0x83c13688eb0b25 0x3643c1821481b3) (w 0x20641aa84310006 0x2bc41a881e91212 0x269c10a40038a82 0x2bc41aa843501b2))))) (q (q (q (q (w 0xc3410b40d98a82 0x145444a87fb0946 0x36427984ed0af6 0x2bc4001811706d6) (w 0x6dc3c3854106a2 0x7a42ca80a10526 0x57c04b821304ba 0x2861c0874c8007)) (q (w 0x1ce206cc1330e71 0xd240f580d90222 0x7a400180a10526 0x57c04b821304ba) (w 0x57c109825d016a 0x1fc3554003812e 0x1d40a7892301f2 0x10fc1648199024a))) (q (q (w 0x25c37180230f62 0xc3e440a18006 0x39406f8a9c81b3 0xf2c2558b6282af) (w 0x29c14082630aaa 0x9744b981df0626 0x4a44a8415f832a 0x98c03e85550d56)) (q (w 0x1c444eb81df0626 0x224434380a70502 0x62409a86c302be 0x1efc3af80dd02ae) (w 0x9743e184830e12 0xffc2aa4157832a 0x29c140871104c6 0x228c0afc1df0626)))) (q (q (q (w 0x283409c86c300ba 0x974241870902ae 0x7f40364157832a 0x57c500893d0402) (w 0x65412e87090432 0x299450686c31146 0x1efc3af8157022a 0x9743e184830e12)) (q (w 0x8c3d880970f02 0x1b600180a101b2 0x25c03683810e81 0x97405a406d8006) (w 0x8c00187b100da 0x11cc1f887828007 0x13fc27640238f96 0x25e0c6890080db))) (q (q (w 0x28628a851306f1 0x142e788ff0bc9 0x12ac1e684c881b3 0x57e1d3852682af) (w 0x6de4fc83b915c9 0x2c2100c28b0445 0x60441083d500a2 0x23443d44051827e)) (q (w 0x84e23c8a6c8163 0x1e6210ac479071d 0x85e3bd85030ffe 0x2e3210acabd0429) (w 0x4f4153804500d2 0x5840c04219826e 0x1bfc2d388af0486 0x1af20b0c5ab024a)))))))) (q (q (q (q (q (q (q (w 0x61440880a700e2 0x5844a583130592 0xf6c3c9834f06e6 0x85c0cc8125099a) (w 0x85421f88150f1e 0x5861098479095e 0x1cf2109c19b1591 0x1a4210ac73b013e)) (q (w 0x1c0c10bc003013e 0x6400880150487 0x586254816084bb 0x16c213ec0590b71) (w 0x2d4a16ac9cf013e 0x9bc4f2433989f2 0xbcc1758af68693 0xdae17a899286bf))) (q (q (w 0xde65af82350e19 0x2bec1c0c45f070d 0x16244d6849d10fe 0xf1430f863d061e) (w 0xfd413d430f8316 0xf1434c852884f7 0xb9c41682b2871f 0x127458b43958536)) (q (w 0x16342c585e28797 0xf8e0c48900879b 0xf9620b84a10fcd 0x6c42bf886509b9) (w 0xfde17882ab054e 0xfe604f80030f21 0x85639e80030429 0xbc4379882d056d)))) (q (q (q (w 0x10da218c1ad05ce 0x9a21ac4170892 0x15842bb4027874a 0x112e1d48b248873) (w 0x136a226c80f0949 0x167428e8473835a 0x1c21884798b12 0x5410b871509fa)) (q (w 0x13c2253c0110032 0x27e42ac8acb0aae 0x14f42bd858b004e 0xd0c2ce85a306de) (w 0x11cc26f851d066a 0x1bdc0d6821b094e 0x10c4348834f0e16 0x85c38a84fd000e))) (q (q (w 0x129e0088019002a 0xd6c2bb83f115b1 0x196c31a86a30c8a 0x13c421b82530786) (w 0x16242c580271596 0x16742d1857b0afa 0x1c1a7870b0dee 0x5410b871509fa)) (q (w 0x1a8226ac0110032 0x1ac18f80b90b6a 0x1a9c285868b03da 0x11c1b784a70ab6) (w 0x1474270833506e2 0x1c0d6843109aa 0x1c5438484fd069e 0x1b4438986b9042e))))) (q (q (q (q (w 0x1ae00c80150022 0x1254382843f1511 0x167c21b845b0962 0xf6c276857b0b02) (w 0x1474270833506de 0x1a440d6843109aa 0x85c38a84fd000e 0xd3c0088019002a)) (q (w 0x10d425886668173 0x1a2c2cf843700e2 0x13c4285857b0b02 0x2e42ad806b0d4e) (w 0xdbc1b883a3036e 0x135428e84e1066a 0xd3c38586f7035a 0x1c5427e80070862))) (q (q (w 0x1c2435c84a7042e 0x5400880190e26 0xd341b7406b8da2 0x1ac35440b993f2) (w 0x1ae00a80190022 0x38c0f6c4150841 0x14f40d683ae8863 0x16d438b43af89b6)) (q (w 0x1c2c37b8904894f 0x158c13a83a90e2e 0x21e41f884a7162a 0x140c03587750316) (w 0x5400c80110ee2 0x16644bc85f4894f 0x1c2c37b863308ce 0x9d4224818b0642)))) (q (q (q (w 0x13560358b7104da 0x135438a82170d51 0x6428188790eea 0x62c1f880150022) (w 0x6b44fe44d580d6 0x129c26a871289cb 0x6b410d83ae894f 0xebe4f886f28437)) (q (w 0x37407489c90de5 0x129c37e44d5835a 0xb9c17883ae894f 0x13d410d43af835a) (w 0xf1434284a48437 0x1a2c01487088a1b 0x145600a80190022 0x10b419a86b9058a))) (q (q (w 0x1a44088848509ca 0x1c0c10b821b000e 0x129c382855900d6 0x5400c80110ee2) (w 0x105c2508a368a33 0x3a406f846d0baa 0x1c22291c67701ca 0xcd44f6837903d6)) (q (w 0x6b410d84e10d72 0xa9c2c2851d0ab2 0x16242ce851f0a46 0x1c5c425870b0b8e) (w 0x1ac17886f7094e 0x146436c82170e2a 0x5400c80110ee2 0xec438c859c83d7)))))) (q (q (q (q (q (w 0x7ac354421b8a3a 0x7ae00a80190022 0xf342fa84610b3d 0x116c3ba43798a42) (w 0x38407385d4879b 0x14662428426894f 0x2452294c1eb0d19 0x14ee12284e1047a)) (q (w 0x2c6c22283cd084d 0x140c00386910662 0xe5c1c58391139e 0x1ab4294877103d6) (w 0x6c44978868879b 0xbc415382ab0afe 0x10b406e81110db2 0x1c3488331090a))) (q (q (w 0x273c10b869f0a06 0x7ac1cb838b0722 0xf361e685290ee2 0x14f620b8b23086d) (w 0x1aaa28cc43f0a31 0x2cdc3248577069e 0x1a0c2cd84b90a3e 0x1a7c2818007064e)) (q (w 0xe2c1c889cf042e 0xfc43b881eb072e 0x18c421645458a52 0x1a44198854508b6) (w 0xe444e78503000e 0x1dc40f583970716 0x109a2a2c3cd0a52 0xf342a28b1b087e)))) (q (q (q (w 0x14a428180070d22 0xe2c1c889cf0ee2 0x12140f58331072e 0x1c34885451636) (w 0xe2c1c889cf0a06 0x14a43b881eb072e 0xf342c486a0879b 0x273c3b882170d3e)) (q (w 0x7ac1cb838b0722 0xf362be843a83d7 0x14a609d8b470279 0xe661cc8547123d) (w 0x1a222a2c10b0565 0x1ec354454f8206 0x21435445578102 0x37c2e5456180fe))) (q (q (w 0x1a4030828e8ad7 0x7d4039878c851f 0x15f623384c08adb 0xfc01d459387ce) (w 0xfe28080288077 0x5322ccc27916b1 0x68e0dd814f0346 0x68c084803502a1)) (q (w 0x126c21e41518332 0xb7446582aa8347 0x70c39945a585e2 0x12c09d45a78e9a) (w 0x120425d45ab80c2 0x264430e87008977 0x8cc11683248b8b 0xef42248ada8ba3))))) (q (q (q (q (w 0x62c09788030876 0x17ce12889d08877 0x25ba2fcc1b10ad9 0x111c4f58951012a) (w 0x11b4204831300ca 0x7340c387bd0446 0x1d3419088830392 0xa544cc82eb05b2)) (q (w 0x1a5c2e98677059e 0x1f5c38b85270d1e 0x1ebc3cf80030fca 0x1e32167c7df0fc6) (w 0xb3c1d383a3172a 0x9dc13c82670d9e 0xb3e3f18a1f0bf2 0x287c167826f0ad9))) (q (q (w 0x10ea167c7e30362 0x9344e842d98b0a 0xb642e883250642 0xa5415582dd0752) (w 0x1ccc0e1874d05e2 0x1f940d887d7059e 0x1f8c3d7879f0006 0x188408b8b92859f)) (q (w 0xb66133831b0c46 0x1ccc16c8a1f0bf1 0xbac3a681110ffa 0x167443482e705e6) (w 0x1f943eb857f059e 0x1f8c3d7879f0006 0x287c2fc8732859f 0x19450042d98e66)))) (q (q (q (w 0x10ee16281c10e6e 0x2a4c3a6871705b2 0xc3f281b1059e 0xb663f187af0f3e) (w 0x169a2b6c5091701 0x1f940d882cf1526 0x1f8c3d7879f0006 0x14a401487c88b4f)) (q (w 0x142403981f10b56 0x2a4c3bb878d0b4e 0xc3f281b1059e 0xa63f187af0f3e) (w 0x22d221dc7170875 0x1ed444b82c300a6 0x14a608888b70e6e 0x5743da895112dd))) (q (q (w 0x5c411f809500ca 0x14a4156817514be 0x1f7c0f8840903a2 0x1ccc513827900e6) (w 0x1b3c242878d0876 0x61c0c581890f7a 0xb6409687170052 0xb3c549874d0222)) (q (w 0x1ebc00187e50362 0x542014c79f0fc6 0x27044b74151887e 0x5ba11fc48f08fa) (w 0x674082823f02b2 0x99401a807b0d42 0x14240fa82790fbe 0x1ccc02e81b10f1a))))))) (q (q (q (q (q (q (w 0x59c06d423f810e 0xb3e0a3813f10e6 0x135c2e180c30af1 0x10a44f38921090a) (w 0x1f7c11f82db059e 0x14240fa826504f2 0x1ec399878d0d42 0x1ebc00181b1010e)) (q (w 0x30e01a805d020a 0x1ccc13b8a1f03e9 0x16943a6423f80ba 0x12544ea42cf8eaa) (w 0xfcc26084bf08b6 0xb3c21f81450f7a 0x7f403f878d0d42 0xd406186cf047e))) (q (q (w 0x1ebc00187e50362 0x5160c889d48187 0x130425f845b092a 0x6ec0a542cf87e6) (w 0x1ef421f819f05b3 0x30c3c68105059e 0xb3c06986a0859f 0x23415542cf820a)) (q (w 0xa5414b827304d6 0x1d341788a93064a 0x1f5c167801f0382 0xa437787e50362) (w 0x1f8c3cf87af0006 0x7140dd8ac4803f 0x7c367819d011b 0xa437780c3020a)))) (q (q (q (w 0xb6200fc79f0fc6 0xb6a0e0c105087e 0x4140dd8149058e 0x8f4156830684d7) (w 0x9ac0b7817505c6 0x9ae08281bb0292 0x2a44ec81691045 0xfcc1f886cf0fbe)) (q (w 0x12f4260896f092a 0x9ac22d848f08fa 0x7043de81bb0f1a 0x99432086ce84e7) (w 0x8f419280970446 0x5bc0ba82e305ce 0x87c36742658e2e 0x92405785f5018e))) (q (q (w 0x1d32057c7770fae 0x5b417382f905ba 0x2bc0e5822302b6 0x25bc24b849b07b6) (w 0x12f44cb89990982 0x99422d848f08fa 0xc3f281b10e2e 0x121401d40af8072)) (q (w 0x9cc05787bd087e 0x30c00f87330322 0xc01486ef020a 0x7e3f1879f0f5e) (w 0x8f418382ad1205 0x61c0b7817505c6 0x178a01dc039020a 0x12e43098aeb092e))))) (q (q (q (q (w 0x31c13c83db03de 0x276405487df10ba 0x25bc0c683b50d9e 0x123c23e89990f7a) (w 0xe401d845b090a 0x61c0d88777006a 0xee00187e50e66 0xf2411b87790309)) (q (w 0x2a44ec80c7018a 0x16c30680ca815f 0x208c35083cf0792 0x2bc16d816914b6) (w 0x25bc054878d0a12 0x6ec247847d0d9e 0x7043de826b031a 0xc39981870362))) (q (q (w 0xba057c7af0076 0x175407883a70756 0x1fd41da85eb0cb6 0x22c44b789c70b16) (w 0x266416e85a30b3e 0x1f5c22d848f08fa 0x7d418d80290eee 0x1e7c3d780030fca)) (q (w 0xbe00f81b10fc6 0x5643f98a5b039d 0x33c0178429027e 0x1ec3c686a10a12) (w 0x2bc02e823f0d9e 0x1bbc0d881050076 0x1f8c3cf87af0052 0xbe399801f030e)))) (q (q (q (w 0xee0b788fd02e9 0x23608281870119 0x1b3c0c681510f79 0xbc04681fd010e) (w 0xa4377879f003e 0xa61cf8298803f 0x20e427a833507ed 0x11f4214402f800e)) (q (w 0x2be1a2852e811b 0x30e11482270555 0x29a2062c4850851 0xff406a40cf8686) (w 0xffc0e940d58806 0x47c35b40f1880a 0x6ac26640f181e2 0x5463b08aac827f))) (q (q (w 0x5b20b4c53f123d 0x1842e7416d82b6 0x1c39d41bb80d2 0x1cf20e0c43f0e7a) (w 0x116c1ed874d068e 0x3543a341cf8e7e 0x3560e787390a06 0x1d341a384850e7d)) (q (w 0x35439e80070e76 0x3563a4845b07b6 0x188c0e7c6490aed 0x266405f881704da) (w 0x111c1ed87430e6a 0x1ce427c851f0a42 0x15042f440bf8e92 0x2fc3ac873c83a7)))))) (q (q (q (q (q (w 0xf6c4be874c817f 0x2fe3a484f7017e 0xf6c19a83390e79 0x1842b442378e72) (w 0x9c1b98577004a 0x1cf43ac8ac70672 0x8dc21381c10daa 0x3541ed87350e72)) (q (w 0x1cec05f874909ee 0x15641c683930816 0x1d2c10a8748817f 0x26c1d940bf817e) (w 0x16dc1df836e8137 0x1d7206ac49f07ba 0x1241a041c180f6 0x255211bc36f06ea))) (q (q (w 0x41440941098212 0x9545dd8b74847b 0x8fe2c485bb123e 0xa62132c47d10d9) (w 0x11f4265426b8c92 0x275c4f5820084e7 0x8a41914201811e 0xdcc0148370855b)) (q (w 0xb6605180c8859f 0x6da16dc0e50ad5 0x48434841b7876e 0x8e45314127824e) (w 0x15fc1b5423985c2 0x27d401442e1911e 0xa6016823102be 0x10f421b858109d1)))) (q (q (q (w 0x11d41bd846e82bf 0x1dcc001875285c7 0x116c24a8212860f 0xce60f586a68427) (w 0x2bca1a0c07314a5 0x16b21a3c15d0952 0x43419c4393891a 0x27c36f43a781f6)) (q (w 0x251c0f943ab8dba 0x2a3c3db43cf90b2 0x2a6c26c43f38e4a 0x1d24003873c8817) (w 0x1e6c04f87aa884f 0xe1c0c785d08853 0x214a0c7c0050bea 0x93c2ae83c30892))) (q (q (w 0x25fc18f85bb0b72 0x162443483a90b2a 0x44a21dc2f11096 0x48c4b0411381fe) (w 0x12fc22f8a4c8247 0x167221ecafb097a 0x11be179831f045a 0x144c32d83c70a4d)) (q (w 0x21d41d18aa888eb 0x105c23a448d804e 0x2bdc34c891f086e 0x247a23ac627078a) (w 0x60a265c7ef04aa 0x42c08944d782b6 0x13660cd89508227 0xe3a11ec43f0479))))) (q (q (q (q (w 0x43c057438f8a22 0x14a627c85cc815f 0xd5a2b4c1931279 0xd2c0d1435789f2) (w 0x15ae06f89588347 0x10e2147c073051d 0x145403544398abe 0x8fe4d3823e8a2b)) (q (w 0x157e3c584fd0f8d 0x13d40748baf07ed 0x12a42ee43f7800e 0x27dc209457988f6) (w 0xdec230891316fa 0xd7c559437b8822 0x15342898635100e 0x1372209c65b0bd2))) (q (q (w 0x13760e1813310e2 0x1374173851d03fd 0x107c48f44dd87da 0x16961798aee883f) (w 0xce21ecc3fd07b1 0x5740ac85a78026 0x145c5a485868b77 0x170e05a80068a2f)) (q (w 0x1bd428b80d70c49 0x20e4210836108c2 0x35e00385ff0822 0x35a1b0c2250bbd) (w 0x1f442c488390652 0x56435540d78822 0x1d4059808500a2 0x1cac0928a0101a6)))) (q (q (q (w 0xc24186830b031e 0x10ec43480dd1226 0x654164802f05e2 0x16242ff84af0dc6) (w 0xa7c3af87bf0fa2 0x104427a8a1709ba 0x13f41b2809f0abe 0x46406b402f800e)) (q (w 0xa7c01780e90b66 0x13f43df875f09ba 0x157c50b84f50822 0xbe0038365013e) (w 0x13d426e83f7053d 0x157c2088365142e 0x104a028c007013e 0xb240928a0106c2))) (q (q (w 0x1d3c37e8783142e 0x1e0420f8195092a 0xdec3e885890bfe 0x10441b285c30ab2) (w 0x1b6c003809f0abe 0x167a017c02f00a2 0x2e7a028c58b0892 0xc0c0ba40b387ce)) (q (w 0xff42e040d38916 0x278206bcabb0992 0xc3c9418f8812 0xef43e64329813e) (w 0xeec1dc891e86c3 0x1cc4001872086f7 0x94412a84f28773 0xac60c882b084a3))))))))) (q (q (q (q (q (q (q (q (w 0x10fc3ce802f0f59 0x11dc240805687ef 0x104e162876680af 0x29c220fc15d08b1) (w 0xbc3f043f787ee 0x4f41b6878a8843 0xdb63f080071072 0x1341db845d1349)) (q (w 0x2bec25f87f1097a 0x10443b987d3086e 0xede07384210f76 0x4ec37a83691289) (w 0x1c2088b650d8e 0xedc24d849705ca 0x1f4c1b680e701c2 0x10843dd84110ee6))) (q (q (w 0x10843dd818b0fc2 0x18a41ac8a9485cb 0x2c6418481910ce6 0x21ac3f884e3022a) (w 0x10843dd849d0836 0x1c27f87310592 0x1f1c17286ed0fc2 0x6d42ec42e58fca)) (q (w 0x42608488da86b3 0xda6040807b0d3d 0x5321b6c12d1549 0x42c0cc83f70212) (w 0xdb43dd87e1087e 0x127450d8b6a8213 0x1f1c2af83b7869e 0xdb43d6878b0fca)))) (q (q (q (w 0x48a084c7e10212 0xb943d6436d832e 0x42608483f78f3a 0x108623084690ccd) (w 0x116609b89ab0279 0x125c1c3893f0af9 0x132a22ecb4f0936 0x8fc5c84477893a)) (q (w 0x1cd43a1848d0a96 0x105c10a874b000e 0x13f42c0834f09da 0x6ec55c8372892f) (w 0xd6c34d869d0c6e 0x172c30a8ad28997 0xdcc44f802500c2 0x125c26583bb0172))) (q (q (w 0x106420b87350e86 0xd3c27884ed04a6 0x2a7a012c4fd0b02 0xd3c27e848d0a96) (w 0xfa1ddc419082e 0xa2c5864419866a 0xf761ee84be892f 0x26c20afc61502bd)) (q (w 0x17440ff44dd95c6 0x2bec187845f047e 0x11dc4d687ef097a 0x12742c4818b135e) (w 0xc3e2ad81fe847f 0x235a271c509113d 0x112c0ff45178126 0xc74293457d9096))))) (q (q (q (q (w 0x212c0ff845f08ce 0xf1421e8699062e 0x12744d487ef08ee 0x4060808532863b) (w 0x109e3a4829f084d 0x133405f80f10e71 0x2aac39d8485032a 0x1d1c3a585890e82)) (q (w 0x1cfc3a482150b82 0x8543a5873d02a2 0x2c9457640bf8e92 0xa7c3ac848d15ee) (w 0x16e4251830d0e72 0x1d0c17b891f15e2 0x1d2c2c4873d0e6a 0x109c2578749042a))) (q (q (w 0x944cd83ba81e3 0x1d0c3fc87e70b02 0x2e42012c7490e6a 0x123401284a106be) (w 0x1d0c39c829f0eb2 0x1d2c25785590e6a 0x109c39e8749042a 0x3c43a0854b0a9a)) (q (w 0xeea012c427017e 0x1fe448c88550096 0x1d0439c829f0eb2 0x12743a18735047e) (w 0x1d2410a874b0e7a 0x1d2c39e849d123e 0x1cfa05fc749042a 0x963a680bf004a)))) (q (q (q (w 0x13ca05fc1b7070d 0x944191824b049e 0x12e41d1859a81e3 0x12c42f7415188ce) (w 0x8fe0348374842b 0xfa428f820b0b39 0x167411485648417 0xeee1d2889a853f)) (q (w 0x18ea213c0ff1375 0x59c4f5443d9286 0x12c605381930306 0x1dba25cc47d11e1) (w 0xb1c4f9400b8016 0x43c07e83388a67 0x43e254841e81fb 0x107e001809f0f31))) (q (q (w 0x5f22d9c2ed1309 0x1e7a1eac18107aa 0x16c22e1c7af005e 0xb0a2e5c9cf005e) (w 0x1e4a029c05500a6 0x98a2e6c7a3005e 0xaaa052c1e5014a 0xbd40ff85d38462)) (q (w 0x17a6425878c8bbb 0x1e82194c3290f45 0x119c15c45eb87f2 0x17be0728a1c8573) (w 0x17e652b859715ad 0x39406f86018baa 0x183604f87a08c0b 0x7ae52f88cf03d5)))))) (q (q (q (q (q (w 0x1342309c9dd12e1 0xbcc1e244d1880a 0x6ec0d1865e8c2f 0x16c20d1c0df0262) (w 0x256a23fc47f0926 0x21bc1724619821a 0x2ac41724621813e 0x18343c84625813e)) (q (w 0x7060cb81c08c1b 0x11ec2d3c0170b4d 0x169a314c4890c06 0x68426845a78036) (w 0x5bc047840e89a3 0x1132007c00f0b76 0x151c2f1440f8b1e 0x18be23689828b77))) (q (q (w 0x149617a85250b39 0x92319c3f10e3d 0x1c39146359102 0x18544de463d8e42) (w 0x9231bc63710a6 0x191617881118222 0x10ba1eec49b07b9 0x92323c48f0686)) (q (w 0xbc446a41038206 0x198e28f85a28ca7 0x68e09b81a30275 0x1492334c45f0979) (w 0x2b1c0dd466b8b0a 0x15244c385668ce3 0x1f4c00187948ce7 0x19fe11888768ceb)))) (q (q (q (w 0xc9443482270bc1 0xbf22f0c2ef0ba2 0x16c441b809513d6 0x10242df84710af2) (w 0x16c6245819b0dfe 0x1e643c983570ef5 0x1a16184879f0f1e 0x130e2618a730885)) (q (w 0x1e4a344c40514f1 0x1e3c3cc8495162e 0x1a14261468b8ef6 0x66c344868b099a) (w 0x28c3cf85b10916 0x57434281828987 0x66c05184c30952 0x1a2c3cf44c38b62))) (q (q (w 0x1a3643686888d17 0x131c34481610f35 0x110c0928180898f 0x66c2d8815d0d0a) (w 0xbf454585a68d1f 0x1a6e0c180a70152 0x1a1c111803d0b4d 0xf604780a70152)) (q (w 0xce401e85510885 0x1a1434d815b02b2 0x130c2d886ff0d1e 0xf6263819b0916) (w 0x1e3c3c98b170ef5 0x1e6401e84950f3e 0x16c4345403d8b62 0x130c34684c88987))))) (q (q (q (q (w 0xf60cd848b007a 0xeee1dd83e906e9 0x9217fc2ff0049 0xad401241bd837a) (w 0x71e0e38024856b 0x92159c2b30049 0xadc012410b8216 0xabe1578024856f)) (q (w 0x92086c10d0049 0x3dc01240fb81f6 0x3fe07f802481ef 0x92083c1070049) (w 0xb1c01242c5858a 0xbe617c8024858f 0x9217dc2fb0049 0x72401241c38386))) (q (q (w 0x7360e680248393 0x92166c29b0599 0x20ec01243038606 0x131e33280248987) (w 0x922d8c8b70049 0x1cdc01243018602 0x1a1645080248ccb 0x92345ca450049)) (q (w 0x4cc012468d9466 0x1a3e3fe80248267 0x9234dc7970049 0x2cec012469d967e) (w 0x1a9e4b680248d47 0x92359c8730049 0x114401243ed87da 0xe561ca802488a3)))) (q (q (q (w 0x92272c4e50049 0x1514012454f8a9e 0xee14d803a8a8b 0x9214dc8610049) (w 0x44c01246b7904e 0xe9e1d380248227 0x92363ca250049 0x42401240d381a6)) (q (w 0x104e20980248213 0x92299c5330049 0x18640124427884e 0x1fbc1e1844c804b) (w 0x1aa230cc5890b72 0xe8236ac12b0252 0x261c5d543a181ca 0x2ca42b28b2305a2))) (q (q (w 0x2e9448f895703fe 0x27c3d146d78b12 0xbe415b46d98f36 0x95c12d80ca85f3) (w 0x31212bc4c70342 0xbac30b40c5887e 0x14845bd8a3084b7 0x198e23386628c2f)) (q (w 0x212c0ff80510895 0x1bce0ca8ae88897 0x2bda37ac1590671 0x1c262c487ef08de) (w 0xbd40f7822d03fd 0x2bec32f470f8366 0x1c46072812f0b9e 0x2dfa172c09f05c9))))))) (q (q (q (q (q (q (w 0xea429347198366 0xbc42cf88690e57 0x1cc64d685f48e5b 0x2a3a39ac6a3108d) (w 0xad239bc3f10a82 0xd1434e47398362 0x1aa442388e68d3b 0x142454c473b8216)) (q (w 0x1aa41b6877d0d7e 0xabc35b81b1039a 0x23d2157c7ab0216 0x48c39d46b78216) (w 0x1e8404b86bf032e 0x73442386b7087e 0xad415782e70216 0x70c15a41238216))) (q (q (w 0x48e08581230e46 0x65e08182e70565 0x7360e181030569 0x52402e873903e1) (w 0x74414e854e855f 0xc7c3d083090586 0x1ea214ec277012e 0xb0c13c825f031e)) (q (w 0x131c0b381d103ea 0x6c402e855701b6 0x52454a82b3055e 0x1c0c081819d056a) (w 0x1e8c27f829d0d7e 0x65c0e687230e6a 0x2e6a091c7ab0246 0x17aa0cbc2110e56)))) (q (q (q (w 0x281c34f41cd8906 0xa76088842e84bf 0xabe22c805f0819 0x215c392802f1649) (w 0x1c6c39488b3045a 0x16242cf81ff0752 0xee2217c91f0a96 0x187c0af43b985ca)) (q (w 0x56c111824906be 0x1c94242819502e2 0xd3c27e848d063a 0xbac38d86f10e52) (w 0x191415b81c905e6 0x57e1dc82f105ce 0x112a124c2b910fd 0x1c6c394871f02be))) (q (q (w 0xbc390891f0946 0x57e1dc8aad0e4a 0xbcc5888a1709e1 0x10dc2c08417085e) (w 0x57c2da89490482 0xee4394830d0616 0xd7c246871e82bf 0x1c940178a170896)) (q (w 0x252424e84a30a9a 0x1ca40af87ef12ae 0x1c9c0afc3b90e36 0x12ac0ca80d68573) (w 0x35e3918003090a 0x1b4a067c105019d 0x35c16b80cf0572 0x33e399810f0e46))))) (q (q (q (q (w 0x10fc36982b90e65 0x214a067c723019e 0x26a422f85f5111e 0x1ca41b0887f02be) (w 0x54423b8aad0e36 0x16240678725093a 0x18cc42940d78772 0x62c0af8a03097e)) (q (w 0x11dc556871b0e52 0xee42c4849d02a2 0x1c9406b8855082e 0x1242ec40d7819e) (w 0x57e0e482b68093 0x1c7a06bc0d70e65 0x1c943938733131e 0x1b4c41883b9019e))) (q (q (w 0x2544f540d781ae 0x214c27e86368393 0x16ec0a887290e3e 0x21a4178884b08be) (w 0x11dc4d480d70b12 0xee40678725155a 0x2d0439340d78e36 0x1ccc470858901ae)) (q (w 0x33e06787250772 0x117c11689af0e61 0x62c11a832508ce 0x1624178884b10d2) (w 0x8b624789e881af 0x33e39780cf0e45 0x9d415282310ac9 0x13c588427585de)))) (q (q (q (w 0xb5e1748a748573 0x5d218ec37903fd 0x13321afc08f021a 0xfc454b43798b7e) (w 0x10be1ef85628773 0x15043398aeb00b1 0xab61568320886f 0x22743b283c305ed)) (q (w 0x261c125805888b3 0x33c50b863c8ac7 0x15344ab40cf8e5e 0x18de40686270c67) (w 0xada31ec6850f69 0x142431c45db8bb6 0x121e24385308c73 0x1af2298c4ab1069))) (q (q (w 0xf242a84645807a 0x5740ac84ad0ee2 0x18021e4c17d030a 0x18d43b8460180ce) (w 0x1c4c50084c70d66 0x104a31ac2c5111a 0x104e31a8077021a 0x33c041807d0ee1)) (q (w 0x196c44781d28c6b 0x13145d284a10946 0x2bda0e9c5410b12 0x24d45d282f7061a) (w 0x1624447854114ee 0x156403c86e3098b 0x19ce37786e5000a 0xbac13383150e11)))))) (q (q (q (q (q (w 0xdcc0148370862b 0x33c13b885903ea 0x13f41a781ff0266 0xa635886e30db6) (w 0x6c4067831515fd 0xa417382b70d1e 0xd3c24686e5000a 0xa637186db09fa)) (q (w 0x196c0ea84750a79 0x296418a83b503de 0x8b431b81b1019e 0xbcc15b868f0972) (w 0x1b9400282e705d6 0x64c088834f091a 0x125c065431589fa 0x29640ad80a90802))) (q (q (w 0x1b4425c822d02e2 0x2ab437046378326 0xa1449284090a7e 0x74431b84c7112e) (w 0x8c40fa81ef00ba 0x1418f830b08ea 0x64c08886e50da2 0x22ca23ac589046a)) (q (w 0x33c23a826f08b2 0x8d422d84350266 0xa418a884b03fe 0x162437280050222) (w 0xd3c246841b0dd2 0xa636d86e309fa 0x73e32f8667039d 0xdec2a584a30781)))) (q (q (q (w 0xa601486ec862b 0x1b841f682e70595 0x1b74003802f0ae2 0x1bb42c486730052) (w 0xc1d540298dde 0xeae36f80298052 0x16242cf83c185e2 0x7fc1d4889c88b3)) (q (w 0x152c22c84490782 0x143f7895708de 0x1b8c2c483090dca 0xf0426989568783) (w 0xfb406743c18612 0xf061e086ee88b3 0xdd41b780210091 0x1e7c04f87ae8043))) (q (q (w 0x1f8c58b87c48093 0x27c35f446f8f56 0x1344b144758d7a 0x70e0e180ce89a7) (w 0x48a2b8c3f5122d 0x8340674637858e 0x3de07b82b4841b 0x1e7c3cc89331629)) (q (w 0x1a1654d842c8ce7 0x2b32347c505000d 0x13fc003437b86f6 0x1b4627b80068d6f) (w 0xd963f18365000d 0x31203fc07f019d 0x82406740c5820a 0xb4616889be8413))))) (q (q (q (q (w 0x6140c080a30b51 0x1b4e45c87a88b53 0xe3a378c30d1389 0x7740fa438f8746) (w 0x13e428187c483bb 0x1b2c01786bc89f3 0x1ed43a247098d7e 0x285c15a85b10362)) (q (w 0x40c096806b019e 0xb1c092854f00ba 0xbc3b186908e37 0x61c38d856103f6) (w 0xb1c03a843f0a9e 0x7ee092810311ce 0x158602985b10f69 0x1dc438dc0350569))) (q (q (w 0x153c47381fb0ac2 0x4b403582c7024a 0x1c6c0a441fb8206 0x4941638187020e) (w 0x158447386ae820f 0x1ac16381030292 0x4940fd8187025a 0xc640fa454f820e)) (q (w 0x1cec0678a17168a 0x1c6e02e807b010e 0x1b0c35d898f0d7d 0x5240c681070e36) (w 0x7c0c386a70212 0x49429981b10836 0x41e2a78103058e 0x158418980a70791)))) (q (q (q (w 0x1ac33281070d96 0x5240c681fb025a 0x4942a78103030e 0xb1c54a4107858e) (w 0x7ec0c38103020e 0x4ac5084107824a 0x10b415a83131366 0x4442728665140e)) (q (w 0xd43ea41fb890a 0x1a4435e8689011e 0x61c014802f0312 0xa6094812b020e) (w 0xd401c81770e11 0xa436f86a90312 0x41c0c3812b0252 0x1fbc18c81ee8053))) (q (q (w 0x33c24a81d109fe 0x61c41e894b0586 0xd40d58028806b 0xb9c26381b10f6a) (w 0xad42d8845107ee 0x173408784c30566 0x92014c1fb0b86 0xd609586d5005e)) (q (w 0x96012802f0d51 0x5c0b184050eb9 0xb0402a84d902fa 0xb0a0bbc0a3021e) (w 0x62438481770c7a 0xd401283ab002a 0x7ec014810d01f6 0x1b02014c107030e)))))))) (q (q (q (q (q (q (w 0x1b820fdc6b10316 0x25aa160c189031a 0x14c22b43c98d1a 0x281c14283130d5e) (w 0x74c3c887b70cca 0x1ec43d9875b000e 0x17ac3dd83c90d1a 0x62c38287a10f7a)) (q (w 0x41c16081fb0756 0xfb20e9c1870052 0x74c2b78a01098e 0xeac0c587050792) (w 0x1baa014c1070052 0x41c01487b90316 0x1014314800e83a7 0x23c4eb818f07fe))) (q (q (w 0x1da160c0a7021a 0x1b2a1e4c0290d1a 0x41c37580290312 0x2543ae43ed8052) (w 0x1ed42b4805305a6 0x102438980a30a2e 0x27ac04a871c88a3 0x136420981e7021e)) (q (w 0x43e22884090586 0x131c0e386b30ee1 0x43c0e3c3130f6a 0x71a087c71308a2) (w 0xb043b841c78e26 0x104c0f38a3511ce 0x43c1d381c70586 0x5dc12b82b2821f)))) (q (q (q (w 0x8ec31e82c300a6 0x1c4c08780a3068e 0xa40e983c907da 0xeac3754029830e) (w 0x107c3d4410f820e 0x2f624580bc82ef 0xbc4e785350b59 0x13642b4803d0952)) (q (w 0x1ed424587090852 0x169c29a8392807b 0x44425c87d91492 0x4ac2458303007a) (w 0xe437a403d8f6a 0xe9c06982b702e2 0x1a6c01e848b0606 0x43c0c48187017a))) (q (q (w 0xf612187128073 0xe400c8011002a 0x5e411081728073 0x24c14585171382) (w 0x102418987b5098e 0x2544f58222817b 0x28c16985171252 0xd7c3b880770b52)) (q (w 0xb4a069c0bd0812 0x12c4053818f012a 0x8020bcc409098e 0x1364054807709ae) (w 0x1024244822105a6 0x56407d8170838f 0x5e40e380d301f7 0x5f205ec6cb017a))))) (q (q (q (q (w 0x9401a80d38146 0x3ec1af81710222 0x940b182d8806b 0x136400b40258222) (w 0x10b434841638256 0x58c3548331005e 0x125c0128175012a 0x102401a815d02b6)) (q (w 0x5ca01ac0fb06be 0x24c1458175004a 0xd7c07d80350f6a 0xafc0be40258812) (w 0x1ed4053818f02ce 0x5fa01ac2ff098e 0xcca07dc1830576 0x5640ad81630402))) (q (q (w 0xf6428b80fb0f6a 0x14fc24a85cb0152 0x167c18b89570fde 0x12141fb85c30b12) (w 0x9422d847b0912 0x2f401c8409006a 0x61c014810f0312 0x10b420c86c2804b)) (q (w 0x1c2408884850d76 0xb1406780250d7e 0x9608781890052 0xe6c1d983350a29) (w 0x1c4c067850904e6 0x2f61a5837a806b 0x2541cd8447164a 0x1bdc0678509006a)))) (q (q (q (w 0x1bf437f87130e16 0xbc37f8111090a 0x31a01ac2c50e26 0x2a407d808902ce) (w 0xea428e80350956 0xebc15b859f03fe 0xbc20486ff0222 0x1c54381801d0b12)) (q (w 0x540d687170e26 0x61c01280190022 0x62401482c5020e 0x9601c810f0316) (w 0x14c408885790d09 0xe42e08187090a 0x28c07d4035804a 0x169c19c815d0952))) (q (q (w 0x14c401a8405001e 0x61c2428111140e 0xe401480250b82 0xd62548ac8801f) (w 0xd42d3844309a1 0xffc5c140358c52 0x41c0c380350956 0x3c01c80250b82)) (q (w 0x2a3c27586c2801f 0xc3a01ac50509c6 0x12543f7891f062e 0xf3c01a83db099a) (w 0x41c0c386290d76 0x141401c86cd0b82 0x9436482c5019e 0x62400786cb0d9e)))))) (q (q (q (q (w 0x21d201ac029021e 0x4fc22d831716ce 0x31e0c383db099a 0x31c54785410d85) (w 0x1b3428280350956 0x3c36586c90d9e 0x33c01c80250b82 0x43c0c48029058a)) (q (w 0x1edc2a087b0801f 0xd62f587b8804b 0xc5c0288af70899 0x255c48f8399061a) (w 0xe8c01a87bb0a42 0x1d6c01282f707e6 0x1edc40d82790f66 0x62c00787b90f7a))) (q (q (w 0xa416280cf021e 0x33c3db82791112 0x3c3dc87bd058a 0x96087818b0052) (w 0x125c49281690f75 0xadc17c84c70606 0x15b446281b103a2 0xb1406781110efe)) (q (w 0x1e8201cc7b90e0a 0x7ec01c8791000e 0x1ee43de81070312 0x43c0c58029001e) (w 0x17ac3dd4039804a 0xe418c87ef018f 0x62c00787b90f7a 0x225c33d4039821e)))) (q (q (w 0x2a402e851701f6 0x6c458d81f50802 0xc6c15b822d0972 0x1e44225811105ce) (w 0x1eec3d080070946 0x61c01c8495006a 0x6240fd82c5019e 0x1ecc382875b020e)) (q (w 0xa400787b90f7a 0x15bc012810f0316 0x43c0c5800f0f72 0x122007c029058a) (w 0x10ac3a740258006 0xd62df84868053 0x7fa01cc49108fd 0xfb875e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,548888),(3,66527433515093),(5,67),(6,10773137257317103992836),(7,426017),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,11073994836),(16,1012666387158558897180176982034),(17,131948576833633),(18,139096677621847),(19,468425493705203782),(20,8120721449),(23,123703179010133),(24,67103500285672163697148052),(26,1139543211977056444),(28,139103053660244),(29,76170443977821176980406325),(30,1139500325721391236),(31,3800421132488487018521),(36,16980279422),(40,68725852823612),(41,104465953792135),(43,9298172444576103121020),(44,554003234286264358),(47,391835709717291015),(50,10134519934),(51,238713322386694149),(53,1335320),(54,4464607518428148318249),(58,1013428675763445908),(59,10134519928),(60,1080947481573662744),(63,84121834545192),(69,92369178460297),(70,120411020501140),(75,53330340814865),(77,8707854109071898083461),(79,16979255381),(80,544994385696727110),(82,8781505959783715446919),(87,959356890315292805),(88,1080911193595707409),(89,436895898267099168),(90,16107118697),(92,3837386691974577856580),(93,120960776315013),(94,4462657519995044427008637865156681),(95,8275485593014081778220100504617026),(96,4686035998007800537120),(97,29140346839060),(98,15101239449),(99,123153624801376),(103,1376296),(105,7010483408622471749767),(106,38387896246746154290192452),(107,38388006936217794929664025),(108,2535563671855190409825249164050436),(118,563003285440184340),(120,468430990793367584),(123,828752501658509364),(125,959356339351429228),(126,131955690741894),(127,117107988783156),(128,7969714099905612619909),(129,10268876852),(132,138548733771828),(133,117108257234996),(134,10000310324),(136,14295408692),(137,959348643239198744),(141,20605184110272963916698432820180697120),(143,572019281995833361),(145,101165338116148),(147,954847243776589908),(153,11342610484),(161,55616122220948195430154303),(162,122060555886739),(168,563017030140936269),(171,68010194893606654997430422),(175,103365704056884),(176,9445872500154771120212),(181,101166210342935),(182,846779545021481100),(187,139104328032368),(203,13429792697192867651637),(209,144295842289559089481199881114191210422294),(210,1315079681447600132),(211,15089819494550180372486),(212,8389484597),(213,121504558719036),(219,468430991934496847),(220,1315075283132653572),(221,14647043593583743614985),(222,95119098552372),(224,936832844864520327),(225,11073388584),(228,8892267504962184151185),(230,1139532216054784096),(231,1248986028123200653214962993826795935578472464),(237,1324083581899038726),(238,88859885123836129285840932),(243,95668787273862),(245,66498779238544705485586545),(246,50583239294995),(251,31434026881047496004640776),(252,391835709247488007),(255,69827377856572),(260,8560118003803140194344),(261,37783433377475084505653281),(262,8560118009300698333224),(265,77379554445016130097242205),(266,144297005506052080687230254271076388880450),(267,9334710100518767632471),(268,212947752088533837111596621844),(269,623994324093756107126853312634),(270,8214685406528861160272186181124128),(271,563003284902903825),(272,123709890871416),(273,102266259734690),(278,7859236316688711581841),(279,1842034377115516977),(282,69827176136751),(283,807168341448901064183173947460),(284,105016045478050),(285,1013429776952729720),(286,1013427024415604872),(287,3837283095438514397189),(288,463922444504342535),(290,1067474069577007252),(292,21104030009139818081420627972226121753),(296,468430990793498671),(301,1842040974185308206),(302,16979878009),(303,1135024213079392380),(304,8892407100056280301703),(306,14899962069),(309,1787975236655292420),(312,51682885181459),(313,986405427121127564),(314,4169459613795531243565),(317,508963937396793361),(318,4685968447862754230310),(327,257522661627167865631523676169),(328,83571004743704),(329,1080933736537448515),(332,1459212463857246212),(333,990909029164458036),(334,990910679573102644),(335,37783433377478385121165357),(342,4161118240),(343,123615875086331373792002073),(344,999919526551429270),(346,101166076821556),(347,103365100077108),(348,32039153918680209994088487),(350,4058752127208505663561),(354,12416524340),(355,12416393268),(357,563017030140862524),(358,101716101103669),(359,97926828689894800309157892),(360,69826370838587),(361,123710025072760),(362,1139530566720929996),(363,3959857172),(365,14499438108649850052614),(366,563000534983155748),(368,563012079385419817),(369,1567320846489067604),(370,8322211925),(379,8523726907),(381,139100906020916),(382,139100905914530),(383,12684992564),(384,1139514621251829812),(385,16980090932),(387,558512880086581315),(394,4686036001306335371334),(398,172884213875445632943427382281201384898606),(403,80273342496835),(404,16979533926),(408,887298196832829572),(412,131951194325124),(414,1008872844031688745),(415,1459208065542299652),(416,4464440867097980248089),(420,68722496970784),(424,4058752127208035393543),(427,4685981958110806876222),(428,123615100264526885496700934),(429,13503584177088541343790),(430,1687751),(432,69827377619015),(434,8456429653),(436,9297848144166682435708),(437,562979093835259945),(438,828746454008995975),(444,76473450434700800018743456),(448,1010196854899879905402200621122),(451,15053020595190753755202),(453,923326993851793540),(455,4575283467173465800748),(456,932334193106534532),(458,828746449713340468),(459,986377388634980484),(460,4686036006805034360880),(464,238718270792998917),(467,131951395651636),(471,117108928127037),(472,138554573168781),(475,55615273643698656868229193),(476,4464621033075992436809),(477,37783433377475084505653256),(480,860271100101074968),(482,1842030525603495980),(483,572019280922140745),(485,4685981958111478079561),(486,67625804152854),(488,16040648878),(489,1013422079700615318),(490,932349587209011350),(491,1004359347591618633),(494,436896997912944672),(497,32988100501521),(498,572013783632502857),(503,436899746557460497),(507,16913170556),(508,1139533859148005463),(515,8892253978219376681096),(517,1062977070039736526),(518,15089733919008555704326),(519,2576170584953502769928000296812610),(527,1139542655241158743),(528,20771459326487225480858085001590751248),(531,9298118361792853803060),(532,16980279416),(533,66525352976425),(535,4169459615997977288777),(536,50583239565331),(537,1315075283132653589),(538,51133398310982),(539,4685981958661636489263),(540,802219301633099083632540696625),(541,4686036000755170132021),(542,2109578592655568337670221215186950),(550,262472306053458114634320543810),(551,52232909922324),(552,596755107802029092931053346936),(556,12616892456),(558,1010196855158174857030407831584),(567,65978281738313),(568,9335137992517053178016),(569,15839592611),(570,139102449172496),(571,572025878663061551),(572,1044924732271468604),(582,4686036001855420047430),(595,14942245541958624911366),(604,986405429000274068),(605,77380144799408472895103136),(610,314474553079791146386464628802),(611,103915527094324),(613,11510574386814963489184223534510413179575968407570),(615,139104395534500),(617,3173159772537013551108),(618,1139500321626857493),(620,1013423728363749521),(622,18777049343627838375448626801661878278),(625,4464472393944773500953),(627,828746454143139861),(628,88859885128367218314510359),(636,7584161865),(646,2150173131189928875084352686768172),(647,468412297619251205),(651,8892267487368991350926),(652,123709353918617),(653,88255421988844984502124548),(657,67294743390343628106073905321132367893),(658,563017027187785773),(659,1639371844329504812),(660,4685981958111545188425),(663,7231862348606625349765),(664,9445746396615620690065),(665,117108995465268),(669,990899681772175508),(670,563009333156831302),(674,959370087072210996),(680,936832844864536709),(682,16108085454),(683,689131017068421206),(687,138546787590249),(689,4685968447862754123823),(692,999893686149103761),(693,29139474259987),(694,4464440855001540362265),(696,508966138500685841),(697,55616122297514336965156958),(699,97926828689898649003040838),(702,2576175536713659888930002244747324),(713,563003284903239712),(715,1819512527668027438),(716,563012079989465129),(720,68726725247029),(722,68722496839697),(725,328784215422476295),(727,1004359347591594057),(728,101166680801332),(729,68725651234869),(733,2576175538829833561149505236582446),(737,123709286236281),(738,148380394030805228115620728096892842737670),(739,14905541237437054664757),(740,1751936540138848260),(742,123709286195302),(743,1787965337157812228),(744,7315234848),(745,490925348289355796),(746,1823994134176776196),(747,3318039),(748,1842008532686258180),(749,6936714412636919857204),(750,572025875709927444),(751,8191138089631076319382),(752,68723033874464),(753,309519165997544756919495245870),(754,3099161102320341663748),(755,3252501),(756,68725651341372),(757,139103254290528),(758,3350805),(759,2150158270771006118239077379776518),(760,3252503),(761,4649056922773817229351),(762,262470492037476332793191841836),(763,1008872844031746144),(764,14905541226987667136544),(765,3219739),(767,563017029469773901),(768,2576128482901322207637952708886534),(769,123709890871443),(770,2576128482901322207637952708911110),(772,3219749),(773,3252517),(774,139103255036000),(776,3350821),(777,2576145826152753955805151369797664),(779,2535581007852476854415173825634308),(780,2576175536713659888931101622157374),(782,3350823),(783,1769972931565568044),(784,436896998315434009),(785,1783483730447679532),(786,53332153114644),(787,1819512527466643500),(789,108099036849946628),(791,105181158474429108314603596),(792,84122639843412),(793,572025879065509935),(794,657605269384003624),(795,10268360756),(796,4464440855001540378631),(797,25389877416323669033009156),(799,68726724927508),(800,6494042131851214160008),(801,9445746397716004667477),(802,1139534415010627600),(803,118761551667348),(804,3252549),(805,1580799754298769412),(806,3318085),(808,53332622778385),(809,68725651185684),(810,1639371844329504829),(811,3318087),(812,4538394495273078022217),(813,14942340130748496445506),(814,572025878663045173),(815,14610298737421724516418),(816,27381252195),(817,563012082338471996),(819,2271892347914856037619194541916176),(820,563003286044237856),(821,563017029201076269),(822,3318097),(824,119989688017884433942257673),(825,72543371064792696530477104),(826,558512881428783188),(827,3318109),(830,138548599619708),(831,38387859393793699971702821),(832,3318111),(833,80273342496875),(835,9335043388883439091857),(837,1013430876732858420),(838,12349120564),(839,544997683157966889),(840,954843394345042004),(842,32040297616812779986280454),(845,139104395993140),(846,120960574332980),(847,1134987379439861884),(848,80273342496894),(849,10268745780),(851,16979796020),(852,80273342496854),(853,80273342496870),(854,684627416702812184),(855,1008886589873487968),(858,596754805792002677650578612360),(859,544992185599828009),(860,80273342496840),(867,117110337478708),(872,544997684231725141),(873,139103321325654),(874,10134519894),(875,314474553079809162984198832194),(876,139102448975974),(883,382845004546236437),(888,69827176570927),(889,1153054010859307213),(892,2150098844208105591415719610859524),(893,2535563671855448907461402672087084),(896,15053034108739421585474),(899,4649079464411789738028),(902,2150098844208105591415721020260358),(903,38388006927186405009727526),(904,1182071540700742911100902374766373612128714758),(908,4021858611570007154696),(910,119860593524856),(918,13429792702691700809772),(923,38387564205356127261106217),(936,84122774044792),(946,33853944816841031409844268),(952,80273342496888),(954,508960090381426713),(979,648588173383704649),(986,12819202210),(992,5645361291824506896504),(1000,572025877991931983),(1011,463922444504809545),(1013,139104060350652),(1014,62126433869856),(1015,69827377741886),(1016,51682885672982),(1020,463922444504735766),(1021,572024230469492798),(1025,51682885394454),(1026,122105418752059091603234853),(1027,314470321470415540720478142508),(1028,572019281995980887),(1030,1819524075560099884),(1035,4464621033075656753200),(1038,2875675),(1039,837764099563708551),(1040,855768601864618126),(1042,1139543211977179324),(1045,1567320846489067599),(1048,101715093651496),(1049,1841985443277717510),(1056,382843355748802580),(1057,572019281996005438),(1059,84122774044758),(1060,121504424476725),(1061,69827377725500),(1062,69827377725493),(1063,7969822190145161461893),(1064,131949516382249),(1065,2271904730338006202848682145497134),(1066,572010484829143110),(1067,53330340872217),(1071,262470492258846274375257702404),(1073,117111142457365),(1075,563003286044147789),(1076,68727664902197),(1077,572010484829167686),(1082,69827377856604),(1083,4686017992406793510960),(1084,508960090515644448),(1085,62126433837088),(1087,572010485164728345),(1089,53330475188249),(1090,563003283896442905),(1091,68723033899040),(1093,4169432588350818664456),(1095,68727664943149),(1097,83015275585544),(1099,8892267488468502978696),(1102,277331515939624790701357154348),(1106,553977392339886100),(1107,139104060399804),(1108,563003285439946777),(1109,544997683828957251),(1112,68725651431484),(1113,314473646016437503046470615084),(1116,16980517089),(1118,436900846203306001),(1119,972878685320454280),(1120,4685981960860659482665),(1122,3837251556495415623705),(1123,238708374114467845),(1126,4685981954812271992857),(1129,7674638263316085088398),(1132,436900845800652817),(1135,8117526766908999114802),(1138,572010485164728352),(1139,10067542163),(1142,4685981958109867147281),(1145,855771900198150286),(1147,999903581149773966),(1148,563017031214342189),(1149,436889298781020180),(1155,4169432588350818648072),(1156,4058752127208035762198),(1157,4169432575156477370376),(1159,572024230469492830),(1160,3837386660635610390535),(1164,3837386689776091471910),(1166,4685981958661636407358),(1167,69827377872990),(1170,1071953480082833553),(1171,20605326119331164377463208779991842857),(1172,12752224443),(1173,5192853998049329595529630612971561),(1174,8121032745),(1176,563003286044237904),(1178,572025879736934494),(1180,463918595878494230),(1181,4058752127208035786790),(1189,999900284091367574),(1190,72846082459336082153635976),(1191,8117414159882596286597),(1193,139103322153113),(1195,69827377872958),(1198,4685972947612547407904),(1201,3173137230899041058820),(1202,37480722203628425615786028),(1203,572010485097603104),(1208,14905541230839514701856),(1211,62129588469840),(1213,328785314934104086),(1215,16912310332),(1217,8389484636),(1220,8707854109071898083473),(1223,455600322464023716252833472585),(1224,88859885128367218314510342),(1228,8389361723),(1229,468430992672219143),(1230,382828510462550021),(1231,3837386691975651647561),(1236,8523595835),(1238,572024229395554336),(1239,69827377455136),(1241,108312969494662),(1242,328785314934104084),(1243,3837359656632179695633),(1244,468400752277233669),(1246,88859885128365020432375848),(1248,8892262985418631422092),(1250,572024230469156911),(1251,1819512527466668073),(1254,69822209974304),(1256,4649056922773817245740),(1257,2576128491365168170659189658861612),(1259,7674638256168252850309),(1260,1085481319381696648),(1261,887266306096152584),(1262,122408425186410819356295234),(1269,8892267488468502978700),(1271,6493974569610130817159),(1283,1745043),(1284,3837314620635906121735),(1285,14905541226988136923168),(1286,40133852299281),(1287,8389492795),(1290,508963389319012425),(1292,4169459613796068098093),(1296,9445746396615688159352),(1297,6789122479188201316485),(1302,17614177713508382658974751463701684228),(1308,4169432575156477435921),(1309,563003285842878496),(1310,13429720619805472890917),(1311,139102718173331),(1313,68725986992195),(1315,139102986403949),(1316,8301967182757513920662),(1317,69825498636355),(1319,5839020054),(1322,563003285440069692),(1323,69822142816288),(1324,981897982155882520),(1328,79172890468361),(1333,139104396050596),(1338,32989308690452),(1339,572025879736934462),(1341,139104395993308),(1342,29140078297108),(1343,57179504140296),(1345,68723436593188),(1347,69827377520690),(1350,508967238012313617),(1351,508967238012370985),(1352,123153825849411),(1356,468414496172703761),(1357,119861063303365),(1361,391850002898657289),(1366,572025879535558743),(1367,391853301903335431),(1371,2109623158496576760461501847879684),(1374,139103120875733),(1376,7305658333200229924999),(1377,13154230309),(1379,463918595274121235),(1381,4058752127208774099017),(1384,572024229798330447),(1385,1324083581899038729),(1388,311992929976338370547801489474),(1389,4649011904371877331020),(1390,69825095983126),(1392,28412966872728175315566596),(1395,68726724984891),(1398,68727664771117),(1399,32988368936977),(1400,69826371084375),(1403,2576128491667288936085707345477676),(1409,84122639843448),(1411,12876304794493026664514),(1416,32038674249289998237229062),(1417,16912310325),(1418,4169459613798484222000),(1419,4685981958111276752969),(1426,262472305979671137239970709570),(1430,572004986935435337),(1440,572024229798355023),(1442,572025878663061566),(1443,25389988159855548839403526),(1451,123709353918612),(1456,105011749494832),(1458,15089828501747556081668),(1461,4685936917166730846270),(1464,53330475089945),(1468,68725584339012),(1469,1319612968828518444),(1472,3837251556495415607321),(1474,3837359658831538552840),(1477,152458630924802334858062705820768063848457),(1482,3837283095438514528281),(1484,3837206520499544596488),(1485,68726724976693),(1490,4612235519711716900941),(1499,119989097659022580941733892),(1502,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac355834f0681 0xce42858771019e 0xebc23c8331066a 0xcc435c82170d3e) (w 0x1c5c19886a90e26 0xbc38941078662 0xcc435481070d22 0x43e0288668820f)) (q (w 0x26cc53580fb0d3d 0xcc4239851d0672 0x147426d40fb89ea 0x3ec348846510ea) (w 0x29ac34f81070d5e 0x1c5c19c89b309ea 0xb9c2ed40fb8662 0x1aa09fc46514aa))) (q (q (w 0x119409f842501d2 0x33c26a88fa827f 0x1c54267806b0d72 0x41c35789b30672) (w 0x1a4409f86910662 0x41c35789b3066a 0xebc198413f8662 0x266c09d4163827e)) (q (w 0x842ec81bb096e 0x119c22f83870cbe 0x16742bd85a30172 0x147406f80e502c6) (w 0x3ec35c806b0d56 0xc9c19a81070d5e 0x33a0b1c3310d06 0x196c42b89c70266)))) (q (q (q (w 0x119c22f857b0172 0xb9c2d18ae70b3a 0x37428e8163056e 0x3ec35c806b0d56) (w 0x26cc19881070d5e 0x4ce3418327066a 0x58e067803f0d51 0x1aac09984730a16)) (q (w 0x1ae419a833900d6 0x12dc4da41338662 0x12dc1ba4169972a 0xa34103805d027a) (w 0x6bc0b480cf0a16 0x14741d785a282d3 0x5a40b1850b09b6 0xce44db801d0d56))) (q (q (w 0x1ae407d89b3066a 0x41c3578331027e 0x76198813300d6 0xcc400e825d0e29) (w 0xf434f401d8ee2 0x1aa4001871c807b 0xf41c583970722 0xb94183406b8d3e)) (q (w 0x41e172867481f7 0x1b6201ec0190079 0x67408041338652 0x4fe0ce8a228203) (w 0xb920b1c12911cd 0x66c29840c18182 0x5ce2ff82e482d3 0xe520bcc5110ec9))))) (q (q (q (q (w 0x144c429417f85e2 0x63e288889c8307 0x158a0d6c19303d5 0x15242dd41af849e) (w 0x74e2888616838f 0x8d20f5c4650841 0xd5418a41fb8b12 0x81e28f84388403)) (q (w 0x33a10dc5950435 0xa240674235850e 0x6f60de80ce8487 0x33a127c50b019d) (w 0xa0c0674257851a 0xa0614080ce84bb 0x33a043c087019d 0x20c0674085810a))) (q (q (w 0x1f603e80ce8107 0x33a141c2c9019d 0x77c0674287858a 0x7860f080ce83bf) (w 0x33a0dfc1bf019d 0x7f406741c5838a 0x78e0f180ce83fb 0x33a102c205019d)) (q (w 0x7a40f340cf8406 0x22e0f4808a83cf 0xb32044c1e90111 0x144c26541e983d2) (w 0xe441cb82d48407 0x1a7c01e838b00d6 0xbd438c81fe807b 0xa260e184de80d7)))) (q (q (q (w 0xaaa146c4fd0d71 0x10b2159c2dd10c6 0x16244248105003a 0x237a15dc03d0d42) (w 0x168c2ce845b0afe 0xacc0d884e10a3a 0xafe16385448567 0x212c35042c18576)) (q (w 0xa6c22d82c105ce 0xa6e00e82bb007a 0x1aaa144c24f0511 0x1aa4146c007051a) (w 0xa6e3b8829b0d22 0xf4178801d0565 0x6242d28a0a807b 0xaee02f86008567))) (q (q (w 0x1ab401786210d5d 0xf434886a90536 0xa343b8403d8ee2 0x2d1c09d428d8d52) (w 0x1cc007805f136a 0x1ae419386ab007e 0x7401e8289051a 0x1aa414d86ad0672)) (q (w 0xa260d0894c803b 0x32146c08f04ae 0x6fc067429b96f6 0x8d404180cc8583) (w 0x20c12f40918122 0x33406480a307ee 0xcc216425f8336 0x22406683f7006e)))))) (q (q (q (q (q (w 0x28c066825f025a 0x2a402b819b0192 0x15e1fb819b0192 0x7b625381ed0ba9) (w 0x88a12fc24f0ae9 0xb0a162c24304ba 0x102a12cc1df04b2 0xe2405a82c98a5a)) (q (w 0x1f6a166c4f5071a 0xb343c484f90592 0xb261c6838909ea 0x1e243658a611215) (w 0xb3211dc23b059b 0x262216cc7c5069e 0xb7620284810686 0x1f8a17cc64f059d))) (q (q (w 0x9e43ed87c51182 0xb7428e852d0fb6 0x1e2416c87aa85bb 0xbc40888b5685b3) (w 0xf8c17380350fc2 0xb7436582d90fb6 0xd0c21f86eb0592 0x14b4127840a806b)) (q (w 0xd601a838d0712 0xd3c37580950599 0x1f1421f82c90f12 0xecc01a87db0f56) (w 0xd3c01a87db0476 0x10fc37587890f8a 0xb2424083430f56 0x150c217423b871a)))) (q (q (q (w 0x21a4088842c859b 0xf7c2bb42d98b16 0x6ec2ec865f0c9e 0x5d216ec06900c2) (w 0x168c2d082e70222 0xb343658b250342 0x1f3c20d84af0ae2 0x1f843c482d90ede)) (q (w 0x8ec28e85350762 0x1f6c3e282c9073a 0xd62408343006a 0x5d60f180770585) (w 0x8ee3d681ff0f5d 0x1382019c0330111 0xfc1e683350436 0x86e20d801f069e))) (q (q (w 0x1b72164c4170b0d 0x1dea166c6ed0006 0x10cc15342d98006 0xc1e17682951506) (w 0x1dc2187c6090c3e 0x6140ac815b103e 0xe7c33341818302 0x159c1f48964830b)) (q (w 0xc562a085011182 0x50e2a081431239 0x2c9443a8aed031d 0x1dfc1a783e5091a) (w 0x131410080070b12 0x17ac3dd87b30eb6 0xc9e3dc85f70f72 0x1ec215ac1c30569))))) (q (q (q (q (w 0x29d2193c7bd064e 0xd641c342ed85da 0xcc62f1851f1506 0x197c000826b1411) (w 0x5e2135c51f0662 0x5fc43d43318752 0x27ba199c00f058e 0x1dc411a809300fa)) (q (w 0xd1e0c98a070ad2 0x9021a5c30d0c65 0x6f41064241893a 0x8140f080550446) (w 0x5c009801c80ab 0xe8451640138036 0x5e3f38585082e 0x6fc0498235048d))) (q (q (w 0x1fc042803c8037 0x6fe19387a0837b 0x820f0c22f070d 0x2de2010c0e3083a) (w 0x182c349420d867e 0x13f43be422f8372 0x48a123c09f0652 0x8bc39641239062)) (q (w 0xd562e9863e845f 0x2c421acc0a90025 0x8bc541435f84a6 0x18fa1bdc9d10b1a) (w 0xdea1c5c2ed02f2 0x9fc10f838b01ca 0xc84126830f0c5a 0xbc40c585e110ae)))) (q (q (q (w 0x6e29b801a843f 0x3b623288b101d9 0xc3e3d886d10f41 0x64c04982350199) (w 0x184418383c4819b 0x215c22e85e104da 0x18e211ac2f10316 0x266c4b1426d83ae)) (q (w 0x4344a782b6860f 0x57e17f815e821b 0xf7c1b983bf151d 0x26e438642ff80e6) (w 0x3c43d437b8002 0xc8a179c2e105e6 0x108a1c6c599001e 0x11a40bc433f867e))) (q (q (w 0x2e2a1c8c59f0b3a 0x20c19c406f80de 0x19342bb433980fa 0x5bc0ac803c8727) (w 0x123c04a807d0106 0x7201ec257080e 0x4600c8011002a 0x2e6a00ac1c5015d)) (q (w 0x26d200cc211031e 0x193a041c07303ee 0xea430940af8bda 0x34400641f78772) (w 0xd6406543958b9e 0x4a065c193080e 0x95c20380cb0802 0x16dc45285bc8197))))))) (q (q (q (q (q (q (w 0x2a3c383859886b3 0xd342bd806c872f 0xf52036cb410a96 0xdac0bc439b82b6) (w 0x193414c80d486d7 0x2a0c34b81b5031e 0x16241088b9b032e 0x32a06ac45f08ce)) (q (w 0x14ac2d640cb8326 0xe8600882fd073b 0xeae3c488d90d95 0xebe03e81e31581) (w 0x13c21d8c4f90f11 0x4fc00e43b98b56 0xc1400d413f86da 0x8be19d822e8037))) (q (q (w 0xdb61ff84050025 0x17ba1dfc2810c81 0xa621e4c34d06a6 0xcec11f43cf805a) (w 0x123c23e8012847f 0xf8e4e0871c87b3 0xbf2111c0110445 0x4426342fd8022)) (q (w 0xc06008830087db 0x1ed2018c0110061 0x442ef43f38022 0x1016008856887ff) (w 0x8e2205c0110d0d 0x440c042398022 0xd1e00883468303 0x152162c0110589)))) (q (q (q (w 0x3e40de40118022 0x53407a81bc80ab 0x5b411140f5829e 0x7ca07cc3bf05fa) (w 0x13ca0a6c1d5035e 0x2b74592414f83ae 0x7ce0ad822282db 0x11242518b0708d5)) (q (w 0xf2c1a78b17004e 0xb943e7876f0f12 0x1f8c3e283b10f56 0x11243218b24877f) (w 0x2c5c3dc8027092a 0x1f1427c83cb069e 0x1eac22d87cf0ede 0xefc2ca85c10f12))) (q (q (w 0x247a209c7db0fc6 0xefc20985470946 0xefe3d587e30fb6 0x3f41a281c50a5d) (w 0x281c19c812b00ee 0x71400d8404838b 0x78447686cb0037 0x10a424a854105ee)) (q (w 0x1f6c3c48b170946 0x1f8c3d587e10f8a 0x23020e2c76f0f9e 0x1cc13c83150e32) (w 0x2c5c1d884a30ede 0x1eac3e286eb0f12 0x7163f187db038a 0x7141f48a8f0035))))) (q (q (q (q (w 0x10a41d884950a82 0x1e2408f86cb162e 0x1f6c3f187e10f8a 0x2c5c3c4401b8f56) (w 0x1f6c3e2801b0942 0x167a00dc7ab0fc6 0x6c1788589077e 0xd4323401b8fc6)) (q (w 0x27429c83b2838b 0xf5405281f2813b 0x145c4eb80770ee2 0x2882052c4010152) (w 0x29aa0f0c38907fa 0x98c161826103fa 0x7418981df0156 0x93c05d83a100ee))) (q (q (w 0x2ee2148491147e 0xb1417e83111251 0x2ee3f080bb04ba 0x68c5b28069118d) (w 0x23945a08467070e 0x32a0d1c18b0b12 0x68c3f141f38c6a 0x1f3c3b780bb1476)) (q (w 0x1ee40c584450036 0x1e243d587c50dd6 0xe1c20689b48177 0x2abc25f83e507ce) (w 0x1f8c0c583dd093a 0x1eac3e7876f0f8a 0x2ec3dc86eb0f12 0xb4c55e871c8177)))) (q (q (q (w 0x68c01a84ba8347 0x16fc241819503c2 0x2ec00d87e10852 0x68e1898a48806b) (w 0x1e6c503826503e5 0x78600d86eb01d2 0xd1c30184430991 0x234c04886350152)) (q (w 0x1c72048c405019a 0x5bc01b815d0136 0x8840198089048a 0x234c04980a90512) (w 0xf416940338516 0x175415986cb03c2 0x3a407280df0f36 0x1dbc557813d01ba))) (q (q (w 0xbc43c4801b0f9e 0x1bac01a80bb032a 0x18d414640378f56 0x242044c12900ee) (w 0x8c41174091832a 0xbc431f88410556 0x5bc3cd80dd0253 0x32431a817b140e)) (q (w 0xb4c1108095080e 0x95c04480910956 0xdc0c486cb0812 0x1e2400d85590b12) (w 0x2ec0ca80350dd6 0x181409e40358fc6 0x6540194037955e 0x7240f340338812)))))) (q (q (q (q (q (w 0xfcc20282c305a6 0x10240ca84510066 0x5bc242879a8123 0x56c09c80dd01d2) (w 0xcc04789eb0446 0x24408a812b00ee 0xdc0c486cb0812 0x1eac3e7876f032a)) (q (w 0x2ec37587890036 0xce3f1803503d2 0x33404484a90809 0x1e24039805d0196) (w 0x1bac0198a610812 0x246200dc01b0176 0x6f40a440338a02 0x1f8c1e587c4806b))) (q (q (w 0xde3c487ab0fb6 0x17d2044c2790719 0x1524044830b10ce 0x162447c891f1262) (w 0x281c01a408987e2 0x41414181250322 0x20604087c0806b 0xf8a048c9d907b1)) (q (w 0x9cc01d828b080e 0x1ad205dc01b020a 0x124420540c98626 0x24604880ba8197) (w 0x88c051815b1041 0x23c049877107e6 0x20406480cb0122 0x21ac3cd8105140e)))) (q (q (q (w 0x64409287c5069e 0x127400d86510d96 0x12bc3d587890fc6 0x29c4794037806e) (w 0x26c04e81808123 0xc60ae80308137 0x66403a8055117d 0x1f1202ac43f0506)) (q (w 0x78c161830906ae 0x1eac14181491606 0x49401b87b9033e 0x5040b1409d8036) (w 0x49407a809d037a 0xdc3dc819f0506 0x1f6c3c487e30036 0xfcc12182c0813b))) (q (q (w 0x52458181e30586 0x6c04e82830322 0x36a04ec01b024a 0x48403f81591606) (w 0x27600d809d037a 0xc616980310e39 0x1e2450380810f4d 0x8f400d87e30fb6)) (q (w 0xdc3dc801b024a 0x150449540a38f36 0x1f8c28387c508de 0x1f6c0cf809f0b82) (w 0x1eac3c480a3013a 0x27e00d80370f72 0x1f8c04f845b1099 0x27e05187ab05ca))))) (q (q (q (q (w 0xb4c01883fd0991 0x146408281250686 0x27c0cf843f090a 0xc600d80370f72) (w 0x72c0a389db0081 0x79c00e82c30132 0xd3c47b80ad1606 0x12ac1ff814500e2)) (q (w 0x1ee40cf81250346 0x1f14280801b006e 0x1063d58789013a 0x9dc0208309063d) (w 0x1e6c3d582e505e2 0x26a020c09d0062 0x1c74201852d13b6 0x14041a7819f0562))) (q (q (w 0x27c3d58789013a 0x6c09280370f72 0x26e5b082e48133 0x1e2401883d70f35) (w 0x1040ab40a38f56 0x494038819f0132 0x1ee400d82770136 0x1e6c05187ab006e)) (q (w 0x1f143c4809d0062 0x1e6c17282f10356 0xc63f187ab0062 0x49450380810479) (w 0x10601b87b90036 0x204049828b0511 0x16bc0928145080a 0x6c020879b0822)))) (q (q (q (w 0x1b2c3c487c50f56 0x27c01b87b90062 0x2a428b84048083 0x1224110812505a6) (w 0xc436584090082 0xdc3dc809f033e 0x249c460401b8036 0xc613c85411012)) (q (w 0x16242348af7121d 0x1060748128806f 0x15f2040c30b02f1 0x7ec386409987ca) (w 0x2762518ad08137 0x13c204fcb6505f1 0x74449240a384a6 0x13e02782ce815b))) (q (q (w 0x16da05dc2291431 0x8da065c547093e 0x184c24f8657074a 0x1dd4466887912e2) (w 0x62c00d88ab07e2 0x6c05a80230f86 0x1841b940b58f92 0x7dc43c40db86a6)) (q (w 0x62c00d85410eea 0x4840bb87dc8243 0x13f4011829301ae 0x943d741218036) (w 0x81a012c01b0fca 0x10341e48a0f0c9e 0x198c10c824d13a2 0x22a44428235110e)))))))) (q (q (q (q (q (q (q (w 0x112401282f10bc2 0x36c0c5877510f2 0x4843ef877707e2 0x6c05a84fd0046) (w 0x6a05ac7b1004b 0x3a423640db8bd6 0x24d410c8051174a 0xbc44258589098a)) (q (w 0x25c433b80db0f76 0x6c281875b0f66 0x6a06dc7b70a82 0xe642524121818e) (w 0x171c02883190d02 0xbc453b84c5126a 0x140c05a80db0242 0x1edc3de87b30eb6))) (q (q (w 0x1b8c012c01b004a 0x1441e586de80a3 0x9437486e10dde 0x1460bb801a804b) (w 0x1f7c02880d70fb9 0xa40c5808304f2 0x6c01285090046 0x6c01480d68047)) (q (w 0x6c01180c680a3 0xe1c15082c88107 0x17c1578ab70cc2 0x26d406f87a1078e) (w 0x16241dd802900ce 0x6c3d9850900e6 0x2314025870c80cf 0x4e413c82f103f6)))) (q (q (q (w 0x23e403980290a12 0x6c3db87b30b12 0x175402781f0816b 0x167c31382a30c9a) (w 0x6c01485090b66 0x9a45cc89c4809f 0xbfc178831c818f 0xeec01480e905da)) (q (w 0x14240398589018e 0x5b402740db8036 0x2d407280df025e 0x19c06d87a1078e) (w 0x1ecc1dd88f90052 0x1cc3db8589018e 0x9aa027c01b0a12 0xc3c1e38ac707ca))) (q (q (w 0x13c2a086d70f42 0x1ecc0418589018e 0x1cc01187b70f7a 0x6c01280290a12) (w 0x222027c6e30047 0xa4178884b0966 0x19e00d85890196 0x1b843778737009d)) (q (w 0x1ba400d80250a12 0xca43e340238046 0x13e1d7801c804b 0x1b5407e808f01f1) (w 0xdb406684050256 0x20e5038339157a 0xf141b08701123d 0x212c32682070aba))))) (q (q (q (q (w 0x21a444389af03f6 0x162447c82f10b8e 0x6ec14b83948113 0x1a416886230c16) (w 0x4f409b821900c2 0x103c42140b58a82 0xc3437883df07d2 0x1be2065c503086e)) (q (w 0x33609e806100d2 0x6c061867f0555 0x45426c855481b7 0xa0418981df124a) (w 0x37c0dd840b0276 0x32c05a862301ba 0x6c25785030526 0x2ec3f640b58916))) (q (q (w 0xbdc54686bf016a 0x6c28180230f5a 0x13ba05ac7a30a82 0x1fea07cc4ed0572) (w 0x160c2bd82a7062e 0x6c28182f701f2 0xd4c16740f98a82 0x4d4090c5d501fb)) (q (w 0x3e407480e501be 0xbdc28186270c9a 0x20a07cc5410036 0x3a4487878f092a) (w 0x2ec13a80db0afe 0x1eb40c486bf01f2 0xa4c01184af0196 0x1e8c2a0801b0a06)))) (q (q (q (w 0x36a041c0b5030e 0x20c3d740b58176 0x36e17882188107 0x36e06d80e90111) (w 0x162447c834b01f1 0x6c281829301b6 0x20e3d180830f5e 0x2d206dc353029d)) (q (w 0xfa451e40b58a82 0x15ac13c8a8f10ee 0xf142eb8699023a 0x2d438682d10c4e) (w 0x150406d80730272 0x12bc01480cb0a06 0x20142b640f98036 0x37c2ea827905ee))) (q (q (w 0x12bc06580f901ca 0x140c2a080db0052 0x1e8c01187af0036 0x6a041c7a50106) (w 0xc3f240db804a 0xc458840f98b86 0x15ec15386f105a2 0x2d449d83510b06)) (q (w 0x3e42a083c70a52 0x8c08380fb01b6 0xc600d80830a06 0x2bc40dd855b06e9) (w 0x188c1e7846d0706 0x171c0fd864d0cee 0x6a41788503000e 0x1f2428f85210036)))))) (q (q (q (q (q (w 0x194c15382ab052e 0xbb425782f10c7e 0xdf41c2862e8253 0x14a456d87e68283) (w 0x10d42c18585142a 0x18fc32982a70a3e 0xc4094834f05e2 0xc60418023095e)) (q (w 0x2424206813105f1 0x36c1a7854106a2 0x1c01180fb01f2 0x39400d85030106) (w 0x2edc1b841298062 0xeec0a3c85f0cbe 0x53e00d8503000e 0x212a0abcaa314fd))) (q (q (w 0x171c044820b0a46 0x140c0ab800705e2 0x1722044c5890036 0x19bc36281ad0086) (w 0x5041fa845b05ce 0x25dc3ca898312fe 0x37c07280070112 0x6c28181570b2a)) (q (w 0x4a401184af0f92 0x53a044c0830062 0xf1c1f2848d05ba 0x28428180070b12) (w 0x13a0a0c01b069e 0x5a400a835d00ca 0x121450385c10672 0x50436785c30b2a)))) (q (q (q (w 0x6c281834f1472 0x1cc04f821a802b 0x1b3c24281a1002a 0xd3c51c81410b86) (w 0x37c09481570112 0x8c01880dd01ca 0x6c2818083000e 0xc6098809e802b)) (q (w 0x148c34b404f81ca 0x1965cd81970752 0x7fc40683a90a45 0xbc421d884b00d6) (w 0x22600a87c28107 0x255a04fc0150f51 0x177440385f504a2 0x13f410083e5091a))) (q (q (w 0x4a600d82ed069e 0x197c0728671028d 0x8041f2848d0252 0x6c563834f09fa) (w 0x107c01787dd0fbe 0x1f2c3b58023013e 0x5600d8089002a 0x5436f40238dc6)) (q (w 0x1b9400284c48113 0x1ba436882cd00f2 0x22400d80150046 0xdc200ac0150dde) (w 0x102011c13b09a6 0x17740bc40418b12 0x162443483a903f6 0x20203cc2f11096))))) (q (q (q (q (w 0x2ab43d940818752 0x17741c540898a26 0xbc442583a903f6 0x1ec204fc58910d2) (w 0x4c654881a901ae 0x161456e8b2d0af9 0x20342f08525025e 0x10ec18580790a46)) (q (w 0xbc442583a90352 0x2c03cc58910d2 0x15640208131095e 0x14400380788017) (w 0x6a400585090052 0x6c00a85590f46 0x2dc2005c7c901b6 0xa6a028c1af061a))) (q (q (w 0x3344b182e9052e 0x18453e81370f4a 0x1440c5813d00d2 0x1e63ab801b09fa) (w 0x3363d688b90f41 0x1e600a800b00f2 0x2e14011864d0531 0x215c441806f101a)) (q (w 0x62c06f80e501d2 0x6c3d284fd00a2 0x17540dd80fc8047 0x165c06dc6230c9a) (w 0x3a43d2802305d2 0x13f402880df01ca 0xd9c4ae40238036 0x18540ed899109de)))) (q (q (q (w 0x6c27e806105b6 0x3f4183813a81fb 0x215c11382a50b06 0x39401182ef055a) (w 0x13f4028818b01be 0x482011c7570036 0x203403780518c9a 0x13f41908325061a)) (q (w 0xb7c229815480df 0x187c14a89a90b22 0xc7c13f862d0bf6 0x203418f81af01fb) (w 0x1bc0c4813500a2 0x394074801b09fa 0x36c313412181be 0x6bc4e640db89fa))) (q (q (w 0x4c600d84fd01b6 0x267c0ec864b0949 0x16e42bd858f00b2 0x1442cb854d0b7a) (w 0xba40988135062e 0x6c3d284fd0242 0x8c06f80e501d2 0x486174813080b3)) (q (w 0x16d41d684550791 0x54c277836306ce 0x4ec1718ad31322 0x258c33c86150bfa) (w 0x13f420682db0b9e 0x37c07280e90036 0x4c41a983b88263 0xa942bf85830b0a))))))) (q (q (q (q (q (q (w 0xc942e882270456 0x84427e87a5055a 0x4c600d82ef041e 0x58401e84710025) (w 0x1afc3c781cd0b7e 0x1eb409881870f42 0x6c02c82ef15de 0x1e401180e901ba)) (q (w 0x1d5c00a85590016 0xd2c4d780da8047 0x3f4028880c807b 0x13f401e8189026a) (w 0x39417880410696 0xf600d809f01be 0x1f41d7826107a1 0x23c00e825f0daa))) (q (q (w 0x281c01d82570812 0x61c3d086bf0f1e 0xf411285e10b4a 0x116c020859501ae) (w 0xbc40ff851d1096 0x1e94011809f01ba 0xee00a85590016 0x4d414a85e11621)) (q (w 0xcbc53f8a8709e2 0x27c01d832b0012 0x15643d280230696 0x6c00584fd002a) (w 0xfe43dd40238f5e 0x1fe42a587108077 0x13f424e8241057a 0xf941a780a1158e)))) (q (q (q (w 0xf7408d403d8036 0x10624e818b10fe 0xeba02cc0030c89 0xfcc33e801d07a6) (w 0x15c049808f012a 0x1b3450382570812 0x10401d80590f3a 0x13f40038129141a)) (q (w 0x6c1a780a107ca 0x6c090806e8083 0x1614018893880af 0xbbc1928227054a) (w 0x1c0728ac700ae 0x6c1a780a109fa 0xdcc251818480af 0x4bc09a87f906e2))) (q (q (w 0x10401e80570312 0x28427e855907ca 0x3201ec01b069e 0xa3c2ea85830c1e) (w 0x4dc09e811900d2 0x3600d8ac709fa 0x17243268061059d 0xd7a020c6070c1e)) (q (w 0x2b2c27889390096 0x6e415485830b0a 0x6c1a780a109fa 0x2b2c1af84f08097) (w 0xaac15482f50b06 0x40348371005a 0xbb41a780a109fa 0xbd41aa402d8036))))) (q (q (q (q (w 0xb4020804b00af 0x13f4003834f05da 0x32016c01b158e 0x3e401d400d8316) (w 0x6c016800d0077 0x28c101400d807a 0x24242c084170786 0xd3c27e87f91272)) (q (w 0xc4016c01b158e 0x156401e800d01ca 0x6c27e8007069e 0x1a942ee835a801b) (w 0xbb4129861d1622 0x55c56584f109d2 0x2419780fb149e 0xd3c050800d06fe))) (q (q (w 0x13f400a85590046 0x2e02004c01b0016 0x1292006c1b30186 0x13ac1ac85b90b1e) (w 0xc5c18d8681118a 0xd4c1a6870d0b2e 0xa43d2800d136a 0x6c27e8073029a)) (q (w 0x160c4cd402391f6 0x10c201ec70d054e 0x173c16783fb1056 0x19b433b826d0a1e) (w 0x165c18d86230c9a 0xd041cf8a0d05ae 0x23ec4da802309c6 0x343d2814d007a)))) (q (q (q (w 0x13f401480730272 0x53401e82f10036 0x1cc09c80290f4a 0x1ebc00d84fd001a) (w 0x2400580150ab2 0x13f40288626801b 0x3a4039801b0052 0x552011c0df01ca)) (q (w 0x152c22984a5103a 0x164417b888305be 0xba414a89a90616 0x6cc1378b80807b) (w 0x5343d2803d0046 0x37c039801b09fa 0x24005800d0f5e 0x199c0c482ae801b))) (q (q (w 0x15641f2849d070e 0xa401f839f002e 0x28427e84e3036e 0xea011c01b069e) (w 0x12d456c84350ca6 0xfc1cf8017136a 0x28427e84e3036e 0x6c0148023069e)) (q (w 0x1c011802d009e 0x24014800d069e 0x156400d800b09fa 0x2e3718009802a) (w 0x274c2fa84b3135d 0x362c48b4108be 0x15f200ac0090dbd 0xf94425834b001a)))))) (q (q (q (q (q (w 0x1c1a78201091a 0x36178801b09fa 0x24e445880270429 0x13f4003834f0ff2) (w 0x2ef41b740178036 0x1bba011c3e708ce 0xb343728005001a 0x13f400a8009000e)) (q (w 0x2152006c01b0016 0x1bbc014c5890cd6 0x1c166800d069e 0x54004800b09fa) (w 0x80404c400d8036 0xbc400d84fd000e 0xb3400686ef005b 0x2c27e8015000e))) (q (q (w 0x2437280050036 0x142406a85b28013 0x11dc313800b8036 0x3600d8509000e) (w 0x64038814d0be9 0x6c284848d039e 0x804246865b001a 0x6c284800707ca)) (q (w 0x14f405f400d869e 0x6c00381790aee 0x561e2864f069e 0x63c34b81b70725) (w 0x2e6c0138435032e 0x6c28480070b66 0x1c40e74019869e 0x1234006806b0052)))) (q (q (q (w 0x142400383e50402 0xc7a006c34f0036 0x1962014c26704a2 0x9c352859f06b6) (w 0x6400a83c506ee 0x341a7801b0a12 0x17d44ee88bc802b 0x9c415d40198b2e)) (q (w 0x1e92013c49d0316 0xc3be403b820e 0xb943bd403d8036 0x2401e80418efa) (w 0x754186827c807b 0x1df2025c4ff0a9a 0xf43c5404f85b2 0x243be403d8012))) (q (q (w 0x18611a821e80a3 0x12bc525808901ad 0x1be233838080d3 0x1c624d81b7097d) (w 0x161a030c1a900c1 0x1634030832d065e 0x178412689d1052a 0x62c44281a910ae)) (q (w 0xf4028806905e2 0x6a414984c480c3 0x1a600d84f70ab2 0x1e0203cc7810f1a) (w 0x1784406407d8012 0x128456e87ef025e 0x6a43a7857d0a46 0x212c0ff83a90402))))) (q (q (q (q (w 0x25600d802f05e2 0xd2c16b805702f1 0xbc442581ff0752 0x26404a877e8133) (w 0x2403e878d00f2 0x186028803d00c2 0x1e65418ac31735 0xe2a03ec2f10135)) (q (w 0x7e403e409580ae 0x1f204cc58911f2 0x15f202bc1f900ae 0x4bc2c28add0fa2) (w 0x20a03ec5f906d6 0xbc4034887b026a 0x15a041c01b0a0a 0x1f202bc74f0f06))) (q (q (w 0x7ec03283a90a46 0x1624178884b10d2 0x6c01784af00ae 0x184028874f0f06) (w 0x26202bc009007a 0x20a032c74f0f06 0x1e0c02b8065095e 0xf403080510e9e)) (q (w 0x9c3bf40578012 0x14402b80891522 0x9e030803d0012 0x9e01380090f19) (w 0x2601380090db5 0x3d44238085109d 0xc9c02a85cc804f 0xf600d87a30012)))) (q (q (q (w 0x2201ac0350011 0x1b9c3f84027804e 0x146435849d0c4a 0x11416780af01dd) (w 0x1e7a022c0d10002 0x15e01a805586ca 0x1dea030c0510f25 0x6c030898f00a2)) (q (w 0x15c0048283006a 0x14016877a80a3 0xbc3ca8009025a 0x6c028803d037e) (w 0xeda016c057006a 0xa0c020803d89fa 0xb401280570012 0xde2028c01b006a))) (q (q (w 0x186c4de84950916 0xf6c1f583e10cb6 0x174043837308ea 0xf9401d812d000a) (w 0x107c02885eb0332 0xd3c27e81250286 0xa0c01282e50ef6 0xfdc00d80570012)) (q (w 0xb5201dc035005a 0x16fc24586f308e2 0xb0c1848b6a80bb 0x18c402e81e3092a) (w 0x16fc0b0803b0292 0x4940cc8143083e 0xa0c3bd84fd069e 0xb9401280570012))))))))) (q (q (q (q (q (q (q (w 0xb41fb80510bd6 0x6f2016c01b006a 0x167c22d8009028a 0xb417887af0b12) (w 0x49427380948077 0x14617881fb0012 0x14409283610285 0x1424a803b089a)) (q (w 0x11a414187a5025a 0x1df427e859f08c2 0x16243c782f10596 0x1e8c00480350f5e) (w 0xdc201dc01b005a 0x841a981eb016e 0x17741c381a7083a 0x24d4459854b0bc2))) (q (q (w 0x1df427e803b123e 0x142cf846908c2 0x1e8c3d28009025a 0x1ebc2c4878f05e2) (w 0x86016801b006a 0x12bc0c88441004d 0x241418035005a 0x113c05a850c804f)) (q (w 0x50c2b984e7077a 0x4b400280cb024a 0x150417b87a50f1e 0x6c00480cd0f52) (w 0xfdc5468475010e 0x3343d485410506 0x1e8c0048021004e 0x10401a802d0f5e)))) (q (q (q (w 0x1e3c1238021006a 0x8401a83f7005a 0xbbc00c40218036 0x134419806e8033) (w 0xa5c40188550fa2 0x117c0e3836b0b0a 0x212c0ff81510616 0x16245a28aad093a)) (q (w 0x24096800508ee 0x1ea2013c2f10042 0x155c064402d819a 0xb9c17e80970d7e) (w 0x64409281bf0042 0x281c3f580358012 0x1ea43c787ad0a56 0x13639b80248077))) (q (q (w 0x1df40df801b0042 0x2201dc03b0f5e 0xec3c787ad12a6 0x6423183ee8077) (w 0x25c4b38a5705d2 0x840968005031a 0x24200cc009037e 0xc1417e803507e6)) (q (w 0xd60048191024a 0x5640b285570295 0x100428b83f307aa 0xe7424982d50152) (w 0x11d42208035114e 0x1e9409281910032 0x14ac20d80090092 0x4ca00cc7ad0076))))) (q (q (q (q (w 0x843d480410e6e 0x106c00c81bf0092 0x230200cc7ad0076 0x122c0108279148e) (w 0x8413d8040806b 0x12401a85cc80a3 0x7201ac01b0836 0x5640b385510382)) (q (w 0x29c254817d06da 0xc1417e83f3080a 0x4940288475006a 0x106c0cf84af005a) (w 0x2400c87ad0076 0x26e403185e48033 0xdac137806b052e 0x2c233809502f2))) (q (q (w 0x140fd884b03fe 0xbc40108009025a 0x643be841b0f5e 0x1e3c32e87ae8017) (w 0x2e0df80190016 0x1df443d80670f5d 0x643d2802105e2 0x314005c00b037e)) (q (w 0x2e40ee402d8012 0x175406c861b0efa 0x3ac20e8583008e 0x9bc035870f01c6) (w 0xe4404a836b0366 0xc2c2c485950476 0x118423481fb0c32 0x143c782f11096)))) (q (q (q (w 0x1e9400c8021025a 0x2c2e18009095e 0x178a01ac01b005a 0xc2c01a82790732) (w 0x118423481fb0c32 0x1e3c2e1823b1096 0x2c25782f1005a 0x84004812d000a)) (q (w 0x642ca87a50036 0xfcc1cd82228017 0x6605484010a2e 0x4e25c822d0025) (w 0x23c1f980d30039 0x281c0ae82730126 0x2a6c29d8404805b 0xb61ec802d095a))) (q (q (w 0x1b341b480c90032 0x19440928a070322 0x6fc08287e5093a 0x6c00580030f16) (w 0xc3ee80c50012 0xd6004801b0016 0x843c5804d0fc9 0x6c0058003037e)) (q (w 0xd60048035018a 0x9c17880970d9d 0xc58981bf006a 0xee00d80210016) (w 0xc58980270f19 0x72023c01b0016 0x2a444b855100f6 0x281c01684010032)))))) (q (q (q (q (q (w 0x240ce8105024a 0x26e4022862a8093 0x8c00a809504de 0x1c1a780170052) (w 0x24096800505e2 0x5600d80210016 0x11c00a80490f85 0xc58981bf006a)) (q (w 0x5601d801b0016 0x12cc19a8a0915c1 0xb5c4cc807906f6 0xfc458a839704aa) (w 0x1c09680050f1a 0xb8413c8b13004e 0x5443d85990006 0x6c0058009037e))) (q (q (w 0x31401a82f10042 0x56410b40158012 0x29c064882100f6 0x2c18282fd07e6) (w 0x240c881250036 0xcc14280ac802f 0xe43c980190aa6 0x11d40808017073a)) (q (w 0x1e6402084410ca2 0x840c88125093a 0x543ce879f037e 0x2400d800b000e) (w 0x2c003804e802f 0x2b8438640238036 0x9b40d981b505ce 0x9dc54c8825092a)))) (q (q (q (w 0x1402c848b00ba 0x240cc8795025a 0x5401085cd02c2 0x6c2df800b000e) (w 0x8401185cd0096 0x543cc879d0f3e 0x5c00d800b000e 0x6fc13c8672802f)) (q (w 0x5400b85590042 0x13c00d800b000e 0x2c00380150f3a 0x5402840238036) (w 0x543ce8059002e 0x8c00d800b000e 0x1e7c01381be802f 0x2c00380150f2a))) (q (q (w 0x1dea011c0170036 0x5400d800b000e 0x9c00685cc804f 0x5c3ca812d000a) (w 0x8c00480210f3e 0x6c0058007002a 0x2403485cc8013 0x543cf80170046)) (q (w 0x24b400d800b000e 0x1faa004c0210036 0x1a9a005c0090606 0x24084800d8012) (w 0x4dc0f1816a802b 0xb9c06e84270642 0x3c1438459056a 0x5e00480150dda))))) (q (q (q (q (w 0xd3c09d802b0061 0x6e039803f136a 0x942af80170f16 0x1bb420d87ad001e) (w 0x5e0048773002a 0x5c00180150dbd 0xc840b581368043 0x3c012c1df0047)) (q (w 0xad4173830101ba 0x5c010828708b2 0x14ac00540218012 0xa72013c0170017) (w 0x1cc48383350922 0x12bc20d804f088a 0x8401387a90a0a 0x5400b80030dbe))) (q (q (w 0x6c42b640278012 0x44418182b7009e 0x1b4c13c80090836 0x8436f80270f42) (w 0xe00b8003002a 0x3fc12e80110ee1 0x93c363830105f6 0x1f6c1438459056a)) (q (w 0x240e187890796 0x1dc4a540118f8a 0x11640cd86c70602 0x2c5c3658495050e) (w 0x1f6c3c487c5023e 0x1ee4004848314f6 0xc3f087ab0022 0x25ea008c0030fc6)))) (q (q (q (w 0x1dbc09e8aaf09ba 0x2413c818b00e6 0x1e2420d800b0fb6 0x1f843d580150dd6) (w 0x1ee2005c0110006 0xc3f0800b0d36 0x8cc43d400b8012 0x15042508565062a)) (q (w 0x1dbc00787c5162e 0x2428383c704f2 0x2c3ed87890f56 0xc3f180030022) (w 0x2409186de8007 0x4605e81828017 0x10f200ac3a3031d 0x14cc36d40178012))) (q (q (w 0x44a010c0090386 0xad41e082c303c6 0x9e0048003050e 0xa600481c30a65) (w 0x22c41e185c50b39 0x10c48483cd0b02 0x44c3fc834f1272 0x454371829105ce)) (q (w 0x9c1438459056a 0x8400280030052 0x1b7a010c0090016 0x17a2013c0090c6e) (w 0xafc34582e708b6 0x2032014c0090006 0x43c190878d043a 0x3c173834900e2))))))) (q (q (q (q (q (q (w 0xafc3c18781125a 0x1436d80090006 0xccc008402b8042 0x212c0a8845b08be) (w 0x2ab423b849d007a 0x42c284841b0b12 0x2415f82e7058e 0xc20d8533003e)) (q (w 0x21ec29340118012 0x17d434b825b141e 0x3c451d865b070e 0x3c1da85930692) (w 0x444323808d14b2 0xd3c37285090006 0x1401080110dc6 0x4422280090056))) (q (q (w 0x8400281bf0056 0xa436d4011804e 0x12344d785f4803f 0xd3c078820107ca) (w 0x1400783490dde 0x1b8c00486e50a12 0xc008801f018a 0x14a002c0270042)) (q (w 0xa1c10282090472 0xad2008c00903c6 0x7e00482870222 0x17c407980010239) (w 0x4ec31180d10bce 0x26d41a48a57135e 0x2403987a5001e 0x1df400f80030836)))) (q (q (q (w 0x922000c0050f5e 0x1e043c68aad135e 0xc00783490e9e 0x24002801f0002) (w 0x4c045805a8043 0x68c0f280ab06ba 0x4440b8815b0446 0x240958195090a)) (q (w 0x212c19881fe8027 0x434009801c8053 0x281c0ca802905ce 0x57c0968a57135e) (w 0xc00783490222 0x1dfc3c68009090a 0x13143c340138ab2 0x7ba014c7810526))) (q (q (w 0xbac15b81b10be6 0x9e443d838d05ce 0x4c42880290f0e 0x7c00783490042) (w 0x4440018001000a 0x26bc34a40138012 0x5c3e489b90496 0x243df800f0c76)) (q (w 0xd2409d801b022e 0x1cc00789b500be 0x400980090856 0x1400f80030836) (w 0x4fa000c01f125a 0x127432886cb11ce 0xb1c35187510f12 0x408587ab0fc6))))) (q (q (q (q (w 0x10fc03a40058012 0x42c1638005037e 0x1600480010dd6 0x292009c0010f55) (w 0xb41f98019050a 0x64c088815f11ce 0x4ec1d5853f022a 0x12bc007849d155a)) (q (w 0x7c03980130006 0x2400080050f12 0x1f6a001c0010fc6 0x140403980031116) (w 0x4c1a78005003e 0xe00087c50f12 0x654242869d0301 0xfcc16988930012))) (q (q (w 0x1cc088815f038a 0x3c0028789003e 0x2400080030f72 0x130424c80148003) (w 0x167a001c9ad097a 0x302002c59b0caa 0x240d240138316 0x5e00483ec802b)) (q (w 0x1a3200cc0090b61 0x24351401f8012 0xa6004851a8043 0x40a015c009058d) (w 0x241d3402d8012 0xce00481d28063 0x3a01ac0090385 0x24143400f8012)))) (q (q (q (w 0xee00480f68073 0xad201ec00908b1 0x239c00e40098012 0xa2020c02d0ea2) (w 0xa630885d903ae 0x1a641c384610009 0x39c0708028800b 0x1456385d88053)) (q (w 0x7e401f833b066e 0x1201fc589013a 0x1601f802902e6 0xf7c37d85e3053d) (w 0x39c11f842516f2 0xbdc46080330676 0x1cc28381f5018e 0xce2c482790a82))) (q (q (w 0x166c28f8af7123d 0x10e1278010807f 0x43cc86dd0c62 0xe4004803d006a) (w 0x8401d801c808b 0x1bbc00ec039006a 0x6fc27a80c10022 0xf401a802f000e)) (q (w 0x10c00e400b8016 0xf401a86eb0fb6 0x4600780450016 0xc2416181df002d) (w 0xb9c09b81150642 0xe400480dd007a 0x1ee2008c011001e 0x33a01dc7ab0c4a)))))) (q (q (q (q (q (w 0x74093807f04b2 0xe401a80010042 0x8c36e401d83be 0xb9c17e81df003a) (w 0xe400480dd007a 0x131200ec001001e 0x1e543cd879f09ee 0x1e743c9878f0ea6)) (q (w 0x760008011003a 0xfdc013802505f9 0xf4173800105ca 0x3c01c800901ba) (w 0x3b41874023803a 0x2406e803d05ce 0x7401180110072 0xe400480dd0076))) (q (q (w 0x84c48f4025803a 0x2c42a0884b0d7e 0x17342e185c1025a 0xb9c000800b005e) (w 0x3c0088559007a 0x940118595003a 0xc418981748017 0xe4004801f002e)) (q (w 0x2c0088559007a 0x230405d838e8013 0x21ec52b82f7102e 0x2427d8279001e) (w 0xa41c3400b8a82 0x1cc4da806d0166 0x21d2008c00909fe 0x290c2c484650006)))) (q (q (q (w 0x1054234833e8007 0x129c2ea81ed136a 0x14043c440179222 0x7e0008054803b) (w 0x18344b380110ef9 0x1e9400783f70da6 0x1e3c01387a30eae 0x4600087af0f56)) (q (w 0x182c3248015002d 0xd244d786230c4e 0x13fc52b899d0022 0x1e3c00787ab0f5e) (w 0x1e8c3ab87a50002 0x202008c009004e 0xc84425826704de 0xfdc0bf832503fe))) (q (q (w 0x1b743cf802b001a 0x3600780090002 0x2437186b70dd5 0xfcc0298040802b) (w 0x66401680190292 0x3040df802f0ea2 0x7c0158021001e 0x36008800d002a)) (q (w 0x1e6c27f801b0ef5 0x3c00087530f26 0x56004800d0022 0x1c1a480030679) (w 0x541728009001e 0x4c3dc40038022 0x4400a800d0006 0x2403980048007))))) (q (q (q (w 0x1e241728589013a 0xbc3e787c50ede 0x3400a80110006 0xc01787c5003a) (w 0x7c00880150012 0x267410640038022 0xe64326851f0bc6 0xbac186880d0dae)) (q (w 0x150400582f30066 0x1ebc27d83250646 0x1e943ab87a30f56 0x3c00080270f1e) (w 0x16004800304f2 0xc27d84c50015 0x1e4c3cd879f0012 0x1400087950ea6))) (q (w 0x223c01b803e8003 0x1624191830d0616 0xb9413c800f0a82 0x1a3c3e287cf0ede) (w 0x2400180050002 0x5003e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h123 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610682 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1035,Z2047,Z3447⟩,⟨Z178,Z1214,Z2366,Z3755⟩,⟨(R u78 Z496 78),Z1544,Z2657,(R Z3997 u107 107)⟩,⟨(R u79 Z773 79),(R u37 Z1879 37),(R u57 Z2926 57),(R (R Z4107 u100 100) u115 115)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1073 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519⟩,⟨Z300,Z1296,Z2394,Z3823⟩,⟨(R u91 Z541 91),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2768,Z4023⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),(R (R Z3183 u58 58) u190 190),(R Z4124 u107 107)⟩⟩,⟨⟨Z87,(R u85 Z1110 85),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3611⟩,⟨Z383,(R u123 (R u91 Z1385 91) 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩,⟨Z606,(R Z1737 u50 50),Z2811,(R Z4043 u115 115)⟩,⟨Z923,(R u37 Z1971 37),(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z4149 u115 115)⟩⟩,⟨⟨Z150,(R u85 Z1171 85),Z2335,Z3666⟩,⟨Z463,(R u85 Z1475 85),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3931⟩,⟨(R u79 Z660 79),Z1821,Z2875,(R Z4090 u115 115)⟩,⟨Z968,Z2018,Z3357,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1039,Z2057,Z3489⟩,⟨(R Z191 u100 100),Z1221,(R u78 Z2370 78),Z3769⟩,⟨Z500,Z1553,Z2667,(R Z4004 u115 115)⟩,⟨(R u32 Z794 32),(R u101 Z1889 101),(R u57 Z3106 57),(R (R Z4111 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1078 21),(R (R Z2166 u105 105) u122 122),Z3525⟩,⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3866⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 (R u1 Z1666 1) 37),(R Z2778 u50 50),Z4028⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R Z3206 u122 122) u125 125),(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1129,(R u37 Z2278 37),Z3635⟩,⟨Z403,(R u91 Z1428 91),Z2483,Z3914⟩,⟨Z612,Z1765,Z2815,(R Z4047 u124 124)⟩,⟨(R u114 Z927 114),(R u101 Z1986 101),Z3318,(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨Z156,Z1189,Z2346,Z3690⟩,⟨Z475,(R u32 Z1501 32),Z2610,Z3936⟩,⟨(R u78 Z706 78),Z1828,(R (R Z2885 u64 64) u184 184),Z4094⟩,⟨Z989,Z2023,Z3417,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1046 21),(R u57 Z2067 57),Z3496⟩,⟨Z285,(R Z1230 u96 96),(R u78 Z2374 78),Z3811⟩,⟨(R u78 Z504 78),(R u91 (R u79 Z1591 79) 91),(R u37 (R u21 Z2710 21) 37),(R Z4011 u124 124)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1894 101),(R u57 Z3118 57),Z4115⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),Z2181,Z3555⟩,⟨(R Z349 u69 69),(R (R Z1336 u89 89) u122 122),Z2437,Z3895⟩,⟨Z567,(R u101 (R u65 Z1692 65) 101),Z2793,Z4032⟩,⟨Z883,(R u101 Z1941 101),Z3225,(R Z4134 u115 115)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1140 21),(R u37 Z2290 37),Z3642⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2487,Z3921⟩,⟨Z617,Z1774,Z2830,(R Z4080 u100 100)⟩,⟨Z936,(R u101 Z1996 101),Z3322,(R Z4157 u124 124)⟩⟩,⟨⟨Z160,Z1195,(R Z2353 u14 14),Z3743⟩,⟨(R Z482 u14 14),(R u32 Z1513 32),(R (R Z2618 u59 59) u179 179),Z3982⟩,⟨(R u78 Z720 78),(R (R Z1842 u44 44) u164 164),Z2906,(R Z4098 u124 124)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2028,Z3425,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1060 85),(R u57 Z2080 57),Z3503⟩,⟨(R u78 Z290 78),(R Z1256 u27 27),Z2385,Z3817⟩,⟨Z521,(R u32 Z1614 32),(R u101 (R u85 Z2736 85) 101),Z4017⟩,⟨(R u79 Z810 79),(R u101 Z1901 101),Z3178,Z4120⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3561⟩,⟨Z372,(R u91 Z1372 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3905⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1725,(R u114 Z2798 114),(R Z4038 u100 100)⟩,⟨(R Z906 u50 50),(R u37 Z1960 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3927⟩,⟨(R u79 (R u78 Z645 78) 79),Z1788,Z2859,(R Z4084 u107 107)⟩,⟨Z955,Z2009,Z3327,(R Z4161 u127 127)⟩⟩,⟨⟨Z164,(R u32 Z1200 32),Z2358,Z3749⟩,⟨Z489,(R u78 Z1532 78),Z2653,Z3992⟩,⟨(R u79 Z764 79),(R u37 Z1874 37),Z2911,(R Z4102 u127 127)⟩,⟨Z1022,Z2034,Z3441,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1036,Z2051,Z3473⟩,⟨Z179,Z1215,Z2367,Z3756⟩,⟨(R u78 Z497 78),(R u78 Z1545 78),Z2664,(R Z3998 u107 107)⟩,⟨(R u79 Z774 79),(R u37 Z1882 37),(R u57 Z2927 57),(R Z4108 u100 100)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521⟩,⟨(R u79 Z331 79),Z1305,Z2399,Z3824⟩,⟨(R u79 Z543 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2769,(R Z4024 u107 107)⟩,⟨Z821,(R u37 Z1908 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R (R (R Z2273 u100 100) u107 107) u124 124),Z3613⟩,⟨Z392,(R u91 (R Z1388 u89 89) 91),Z2467,(R Z3911 u115 115)⟩,⟨Z607,(R u114 Z1755 114),Z2812,Z4044⟩,⟨(R u114 Z924 114),(R u37 Z1972 37),(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4150 u115 115)⟩⟩,⟨⟨Z151,Z1180,Z2340,Z3668⟩,⟨Z469,(R u85 Z1481 85),Z2600,(R Z3933 u115 115)⟩,⟨(R u78 Z702 78),Z1822,(R (R Z2880 u64 64) u184 184),Z4091⟩,⟨(R u91 Z970 91),Z2019,Z3359,(R (R Z4166 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1040,(R Z2058 u100 100),Z3491⟩,⟨(R Z192 u100 100),Z1224,(R u78 Z2371 78),Z3773⟩,⟨Z501,(R u32 Z1557 32),(R u114 Z2686 114),Z4007⟩,⟨(R u32 Z796 32),(R u101 Z1890 101),(R u57 Z3111 57),(R Z4112 u100 100)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1079 21),(R (R Z2167 u105 105) u122 122),Z3545⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3868⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 (R u1 Z1672 1) 37),(R u114 Z2790 114),Z4029⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1915 37),(R (R Z3207 u122 122) u125 125),(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),(R u37 Z2281 37),Z3637⟩,⟨Z404,Z1434,Z2484,(R Z3915 u124 124)⟩,⟨Z613,Z1770,Z2823,Z4048⟩,⟨(R u114 Z928 114),(R u101 Z1987 101),Z3319,Z4154⟩⟩,⟨⟨Z157,(R u32 Z1190 32),Z2350,Z3692⟩,⟨Z479,(R u32 Z1504 32),Z2613,(R Z3937 u124 124)⟩,⟨(R u78 Z707 78),Z1831,Z2902,Z4095⟩,⟨Z992,Z2024,Z3418,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1048 21),(R u57 Z2070 57),Z3498⟩,⟨(R u78 Z287 78),(R Z1232 u96 96),(R u78 Z2375 78),Z3813⟩,⟨Z505,(R u91 (R u79 Z1596 79) 91),(R u37 (R u21 Z2716 21) 37),(R Z4012 u124 124)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1895 101),Z3129,(R Z4117 u115 115)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),Z2185,Z3557⟩,⟨Z353,(R (R Z1337 u89 89) u122 122),Z2439,Z3899⟩,⟨Z570,(R u101 (R u65 Z1698 65) 101),Z2794,(R Z4033 u127 127)⟩,⟨Z894,Z1957,Z3227,Z4135⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1142 21),(R u37 Z2291 37),Z3645⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),(R Z2511 u50 50),Z3922⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1775,Z2842,Z4081⟩,⟨Z942,(R u101 Z1997 101),Z3323,Z4158⟩⟩,⟨⟨Z161,(R u32 Z1196 32),(R Z2354 u14 14),Z3745⟩,⟨(R Z484 u14 14),(R u32 Z1515 32),(R (R Z2619 u59 59) u179 179),Z3984⟩,⟨(R u78 Z721 78),(R (R Z1843 u44 44) u164 164),Z2907,Z4099⟩,⟨(R (R Z1014 u28 28) u148 148),Z2029,Z3427,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1061 85),Z2117,Z3505⟩,⟨(R u78 Z291 78),Z1288,Z2387,Z3820⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1620 32),(R u101 (R u85 Z2742 85) 101),Z4020⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4121 u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602⟩,⟨Z373,(R u91 Z1373 91),(R (R Z2457 u44 44) u176 176),(R Z3906 u100 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1727,Z2799,Z4039⟩,⟨(R Z908 u50 50),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4139⟩⟩,⟨⟨Z139,(R u85 Z1167 85),Z2329,Z3661⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1462 21),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z3928 u100 100)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1791,Z2862,Z4085⟩,⟨(R Z957 u27 27),Z2011,Z3328,(R Z4162 u124 124)⟩⟩,⟨⟨Z172,Z1201,(R u78 Z2359 78),Z3752⟩,⟨(R u78 Z491 78),Z1533,Z2654,(R Z3993 u100 100)⟩,⟨(R u79 Z765 79),(R u37 Z1875 37),(R u57 Z2923 57),(R Z4103 u100 100)⟩,⟨Z1026,Z2035,Z3443,Z1026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1037,Z2052,Z3475⟩,⟨Z181,Z1218,(R u78 Z2368 78),Z3757⟩,⟨(R u78 Z498 78),(R u78 Z1546 78),Z2665,Z4000⟩,⟨(R u79 Z775 79),(R u37 Z1885 37),(R u57 Z2928 57),(R Z4109 u100 100)⟩⟩,⟨⟨(R u1 Z39 1),Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522⟩,⟨Z332,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3825⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2774 u50 50),Z4025⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z3200,(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3632⟩,⟨Z400,(R u91 Z1422 91),Z2473,Z3912⟩,⟨Z609,(R u114 Z1758 114),Z2813,Z4045⟩,⟨(R u114 Z925 114),(R u37 Z1974 37),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z4151 u115 115) u124 124)⟩⟩,⟨⟨Z152,Z1182,Z2341,Z3670⟩,⟨Z473,(R (R Z1496 u89 89) u125 125),Z2606,Z3934⟩,⟨(R u78 Z704 78),Z1824,(R (R Z2881 u64 64) u184 184),Z4092⟩,⟨(R u91 Z979 91),Z2020,Z3412,(R Z4167 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1041,(R Z2059 u100 100),Z3493⟩,⟨(R Z193 u100 100),Z1227,Z2372,Z3774⟩,⟨(R u78 Z502 78),(R u32 Z1562 32),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4008⟩,⟨(R u32 Z797 32),(R u101 Z1891 101),(R u57 Z3112 57),(R (R Z4113 u100 100) u127 127)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1080 21),(R (R Z2168 u105 105) u122 122),Z3546⟩,⟨(R u79 Z344 79),Z1325,(R (R Z2429 u107 107) u127 127),Z3870⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R u114 Z2791 114),Z4030⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1931 u166 166),(R (R Z3209 u122 122) u125 125),(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),(R u37 Z2284 37),Z3639⟩,⟨Z405,(R (R Z1446 u96 96) u124 124),Z2485,Z3916⟩,⟨Z614,Z1771,Z2824,(R Z4049 u127 127)⟩,⟨(R u114 Z929 114),(R u101 Z1988 101),Z3320,Z4155⟩⟩,⟨⟨Z158,(R u32 Z1191 32),(R Z2351 u14 14),Z3694⟩,⟨(R Z480 u14 14),Z1507,(R (R Z2615 u59 59) u179 179),Z3938⟩,⟨(R u78 Z718 78),Z1834,Z2903,Z4096⟩,⟨Z995,Z2025,Z3420,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1057 21),(R u57 Z2074 57),Z3500⟩,⟨(R u78 Z288 78),(R u57 Z1242 57),Z2382,Z3814⟩,⟨Z512,(R u32 Z1608 32),(R u37 (R u21 Z2719 21) 37),Z4014⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1896 101),Z3158,Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R Z1102 u150 150),Z2188,Z3559⟩,⟨Z370,(R (R Z1338 u89 89) u122 122),Z2444,Z3900⟩,⟨Z576,Z1712,(R u114 Z2796 114),Z4036⟩,⟨Z897,Z1958,Z3231,Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R Z2299 u173 173),Z3647⟩,⟨(R u1 Z417 1),(R u21 Z1455 21),(R u114 Z2583 114),Z3923⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1782,(R (R Z2853 u115 115) u127 127),Z4082⟩,⟨Z943,(R u101 Z1999 101),Z3325,Z4159⟩⟩,⟨⟨Z162,(R u32 Z1197 32),(R Z2355 u14 14),Z3746⟩,⟨(R u78 Z486 78),Z1518,Z2647,Z3989⟩,⟨(R u78 Z723 78),(R (R Z1844 u44 44) u164 164),Z2908,Z4100⟩,⟨(R (R Z1015 u28 28) u148 148),Z2030,Z3428,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1064 85),Z2135,Z3506⟩,⟨(R u78 Z293 78),Z1293,Z2388,Z3821⟩,⟨(R (R Z538 u15 15) u27 27),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2753,Z4021⟩,⟨(R u78 Z814 78),Z1905,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3608⟩,⟨(R Z378 u136 136),(R u123 (R u91 Z1374 91) 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1730,Z2803,(R Z4040 u107 107)⟩,⟨Z920,(R u37 Z1969 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4140 u127 127)⟩⟩,⟨⟨Z141,(R u85 Z1168 85),Z2330,Z3663⟩,⟨Z459,(R u21 Z1464 21),(R u114 (R Z2590 u113 113) 114),Z3929⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1812 u100 100) u107 107) u115 115),Z2863,Z4086⟩,⟨(R Z962 u27 27),Z2016,Z3351,Z4163⟩⟩,⟨⟨Z173,(R u32 Z1202 32),(R u78 Z2362 78),Z3753⟩,⟨(R u78 Z492 78),(R u78 Z1536 78),Z2655,(R Z3994 u100 100)⟩,⟨(R u79 Z771 79),(R u37 Z1876 37),(R u57 Z2924 57),(R (R Z4104 u100 100) u107 107)⟩,⟨Z1029,Z2045,Z3445,Z1029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1038,Z2053,Z3488⟩,⟨Z184,Z1220,Z2369,Z3765⟩,⟨Z499,(R Z1548 u96 96),Z2666,(R Z4003 u115 115)⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4110 u100 100)⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1077 21),(R (R Z2164 u105 105) u122 122),Z3524⟩,⟨(R u79 Z334 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3854⟩,⟨(R u91 Z546 91),Z1659,(R Z2776 u50 50),(R Z4027 u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R (R Z3205 u122 122) u125 125),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1128,Z2276,Z3633⟩,⟨Z401,(R u91 Z1423 91),Z2478,Z3913⟩,⟨Z611,(R Z1760 u100 100),Z2814,Z4046⟩,⟨Z926,(R Z1983 u167 167),Z3317,(R Z4152 u115 115)⟩⟩,⟨⟨Z155,(R u32 Z1187 32),Z2343,Z3689⟩,⟨Z474,Z1500,Z2607,Z3935⟩,⟨(R u78 Z705 78),Z1825,(R (R Z2884 u64 64) u184 184),Z4093⟩,⟨(R Z985 u115 115),Z2022,Z3415,(R Z985 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),(R Z2060 u100 100),Z3495⟩,⟨(R u78 Z284 78),(R Z1229 u96 96),(R u78 Z2373 78),Z3810⟩,⟨(R u78 Z503 78),(R (R Z1579 u15 15) u27 27),Z2700,Z4010⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1892 101),(R u57 Z3117 57),(R Z4114 u107 107)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1081 21),(R Z2169 u122 122),Z3553⟩,⟨(R u79 Z346 79),(R Z1335 u89 89),Z2435,Z3871⟩,⟨Z566,(R u37 (R u1 Z1678 1) 37),(R u114 Z2792 114),(R Z4031 u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z3210 u122 122),(R (R Z4132 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1133 21),(R u37 Z2287 37),Z3641⟩,⟨Z406,Z1447,Z2486,(R Z3917 u127 127)⟩,⟨Z616,Z1773,Z2829,(R Z4079 u100 100)⟩,⟨Z930,(R u101 Z1995 101),Z3321,(R Z4156 u124 124)⟩⟩,⟨⟨Z159,(R u32 Z1193 32),(R Z2352 u14 14),Z3742⟩,⟨(R Z481 u14 14),(R u32 Z1511 32),(R (R Z2616 u59 59) u179 179),(R Z3939 u127 127)⟩,⟨(R u78 Z719 78),(R (R Z1839 u44 44) u164 164),Z2904,(R Z4097 u124 124)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2026,Z3424,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3501⟩,⟨Z289,(R u57 Z1245 57),Z2383,Z3816⟩,⟨Z516,(R u32 Z1609 32),(R u37 (R u21 Z2720 21) 37),(R Z4016 u127 127)⟩,⟨(R u79 Z808 79),(R u101 Z1898 101),Z3168,Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3560⟩,⟨Z371,(R (R Z1339 u89 89) u122 122),Z2450,Z3901⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1723,(R u114 Z2797 114),Z4037⟩,⟨Z900,(R u37 Z1959 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4137⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R u101 Z2317 101),Z3649⟩,⟨(R u1 Z420 1),(R u21 Z1456 21),(R u114 Z2586 114),Z3926⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1785,(R (R Z2858 u115 115) u127 127),(R Z4083 u107 107)⟩,⟨Z946,(R u101 Z2000 101),Z3326,(R Z4160 u127 127)⟩⟩,⟨⟨Z163,(R u32 Z1199 32),Z2356,Z3747⟩,⟨Z488,(R Z1525 u14 14),Z2652,Z3991⟩,⟨(R u79 Z761 79),(R u37 Z1873 37),Z2909,(R Z4101 u127 127)⟩,⟨Z1016,Z2033,Z3430,Z1016⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1068 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517⟩,⟨(R Z296 u69 69),Z1294,Z2390,Z3822⟩,⟨(R u79 Z539 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2767,(R Z4022 u100 100)⟩,⟨(R u78 Z816 78),(R u37 Z1906 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),Z2262,Z3610⟩,⟨Z382,(R u123 (R u91 Z1377 91) 123),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3908 u107 107)⟩,⟨Z600,(R Z1735 u50 50),Z2806,Z4041⟩,⟨(R u114 Z922 114),(R u37 Z1970 37),Z3304,(R Z4148 u115 115)⟩⟩,⟨⟨Z149,(R u85 Z1169 85),Z2332,Z3665⟩,⟨Z462,(R Z1470 u157 157),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z3930 u107 107)⟩,⟨(R u79 Z656 79),Z1819,Z2872,(R Z4089 u115 115)⟩,⟨(R u91 Z967 91),Z2017,Z3352,(R Z4164 u127 127)⟩⟩,⟨⟨Z175,Z1205,(R u78 Z2365 78),Z3754⟩,⟨Z495,(R u78 Z1543 78),Z2656,Z3996⟩,⟨(R u79 Z772 79),(R u37 Z1878 37),(R u57 Z2925 57),(R Z4105 u100 100)⟩,⟨Z1033,Z2046,Z3446,Z1033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
