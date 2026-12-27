import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2564240 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 1925327) (lf 811059)) (node (lf 13490266249) (lf 101716973740197) (lf 14698569875) (lf 9445872513900345131228)) (node (lf 1319063) (lf 139100906021045) (lf 139103053717661) (lf 3309885)) (node (lf 10773132750418740527108) (lf 9445602263833815416992) (lf 8121032807) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 15906611405) (lf 1728691)) (node (lf 7674638256168252850312) (lf 34088216215574) (lf 47834326425623) (lf 141304358756543)) (node (lf 119859250954395) (lf 4362592315) (lf 1040479) (lf 3277149)) (node (lf 6912598055) (lf 14295867589) (lf 16712016041) (lf 1335403))) (node (node (node (lf 2617434119) (lf 15435915366) (lf 2617434119) (lf 2617434119)) (lf 3288719401) (lf 16040730831) (lf 16577781975)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 1761481) (lf 3187075)) (node (lf 4228128791) (lf 140200686117039) (lf 6174670880) (lf 85771570872336)) (node (lf 468400752277372936) (lf 127008023060679) (lf 13429788191944845393964) (lf 11275165736))) (node (node (lf 40133315338245) (lf 797232803100295312) (lf 5436416017) (lf 17114816731)) (node (lf 99516339626117) (lf 35738221977629) (lf 6241869909) (lf 3309861)) (node (lf 12953329821) (lf 141300197744829) (lf 61029808136231) (lf 10940022812)) (node (lf 1433773) (lf 13490512069) (lf 131407143362735) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 1679437) (lf 2056437)) (node (lf 112710479126669) (lf 6936804533563976614036) (lf 51132995624981) (lf 9335178535360133824700)) (node (lf 1220745) (lf 139101174472885) (lf 1135028616763703452) (lf 3227973)) (node (lf 12148088997) (lf 680003) (lf 66527500754985) (lf 1597475))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1695823) (lf 16712114357)) (node (lf 5570207763) (lf 12416622761) (lf 47834259308566) (lf 9445881521099197104318)) (node (lf 33537319477275) (lf 532543) (lf 140202699612375) (lf 3342691)) (node (lf 127005338443943) (lf 47834058006599) (lf 893035) (lf 16912449571))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 4362477613) (lf 13893165199) (lf 17249018041)) (node (lf 46732801122309) (lf 12819325083) (lf 2040009) (lf 3293443)) (node (lf 6375858199) (lf 139650796044462) (lf 15906709669) (lf 98965710602256)) (node (lf 128104984289447) (lf 127007486173319) (lf 1135037413930401964) (lf 139649252048936))) (node (node (lf 9740205138888510980100) (lf 483379) (lf 1728595) (lf 68727732019293)) (node (lf 1237015) (lf 68723839311901) (lf 6241820749) (lf 3309863)) (node (lf 303139) (lf 141300197744817) (lf 495453140528185382) (lf 13087506460)) (node (lf 1433763) (lf 128106595147913) (lf 7449976913) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 6241755205) (lf 2056439)) (node (lf 96216999387271) (lf 9002857884217955877012) (lf 50583239802900) (lf 69827243663423)) (node (lf 1515657) (lf 103915996946589) (lf 6376087639) (lf 3227975)) (node (lf 12148056197) (lf 1728707) (lf 7047028777) (lf 13423108168))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 6375989319) (lf 2007253)) (node (lf 12013707411) (lf 136902151184553) (lf 14967038103) (lf 141304359002305)) (node (lf 3394345040695296950284) (lf 8523358271) (lf 6376104017) (lf 3211631)) (node (lf 1035923583015338118) (lf 47833655336967) (lf 1941739) (lf 98967321215016))) (node (node (node (lf 11208351879) (lf 16913358972) (lf 11208351879) (lf 11208351879)) (lf 4362477585) (lf 1712209) (lf 8389615707)) (node (lf 12147925139) (lf 1548349) (lf 8255152219) (lf 3211529)) (node (lf 4362346525) (lf 35738221944865) (lf 1062977070576468132) (lf 116557896908816)) (node (lf 6789194545579406164104) (lf 1646665) (lf 7449927727) (lf 109963242962996))) (node (node (lf 110512261111943) (lf 12550824083) (lf 6107619411) (lf 68727664902236)) (node (lf 188423) (lf 68723570745373) (lf 6241755165) (lf 3244331)) (node (lf 1351843) (lf 141300197728433) (lf 131407143297191) (lf 126454307012636)) (node (lf 1925307) (lf 876635) (lf 60480388137040) (lf 136352327729216)))) (node (node (node (node (lf 1409359877) (lf 117661166649416) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 14027432077) (lf 2056419)) (node (lf 6493974569610265067656) (lf 4161159206) (lf 9003002017000365523092) (lf 69827176415294)) (node (lf 10404369013426366930962) (lf 9298023808194401697964) (lf 8523604055) (lf 3260747)) (node (lf 56628003282983) (lf 46734143692805) (lf 15638257833) (lf 14362632278))) (node (node (node (lf 1105927) (lf 15772336214) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 7449731087) (lf 16712130791)) (node (lf 7748434236364146507923) (lf 1531963) (lf 9076798001593970114710) (lf 141304291885248)) (node (lf 8117414157133615939724) (lf 516143) (lf 6308986960) (lf 3342703)) (node (lf 26940786663433) (lf 98530627489893313900199942) (lf 1941613) (lf 109962437656616))) (node (node (node (lf 13356032135) (lf 139654620758136) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 5436448841) (lf 8255135803)) (node (lf 12147990677) (lf 33539064504349) (lf 14832853147) (lf 3326235)) (node (lf 2214830097) (lf 35738154827808) (lf 1892455) (lf 136349106503696)) (node (lf 8560118009301034107016) (lf 468418346611163204) (lf 69826438291503) (lf 12080472116))) (node (node (lf 110512261111941) (lf 32988906012708) (lf 14698586323) (lf 141304224768237)) (node (lf 14429642899) (lf 106115557187765) (lf 105181121517887267174711324) (lf 3178801)) (node (lf 1351717) (lf 9445602264933595545776) (lf 9076843046387410583718) (lf 138548935098396)) (node (lf 4094042157) (lf 1794253) (lf 1007715) (lf 13423370312))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 1794243) (lf 679987)) (node (lf 1155085) (lf 103916265447573) (lf 8043744303020015894674) (lf 9445872513900345131196)) (node (lf 1237129) (lf 139100906021021) (lf 139103053652125) (lf 3326269)) (node (lf 99517413531813) (lf 1597507) (lf 7047274569) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 14832738445) (lf 9224480056518695862450)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 119859250946194) (lf 4362592315) (lf 69825364451415) (lf 3318163)) (node (lf 6912532487) (lf 14295801989) (lf 15638012073) (lf 1925283))) (node (node (node (lf 4764917767) (lf 15772467302) (lf 4764917767) (lf 4764917767)) (lf 4362477615) (lf 14027448463) (lf 2039929)) (node (lf 29139004465157) (lf 12819341499) (lf 2040023) (lf 3195139)) (node (lf 6375612439) (lf 105565935583406) (lf 1859683) (lf 9663963152)) (node (lf 468400752277356552) (lf 127007083520135) (lf 16980484301) (lf 15771959336))) (node (node (lf 40134925950981) (lf 1466419) (lf 5436416017) (lf 17114816699)) (node (lf 117108525670533) (lf 68723839311925) (lf 8389369947) (lf 3326245)) (node (lf 106113677893777) (lf 106115691389105) (lf 495453140528414790) (lf 92369446043676)) (node (lf 1417379) (lf 110514274869385) (lf 140203773255855) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 5436448837) (lf 2007267)) (node (lf 918828891648401540) (lf 9002857885867424759972) (lf 46734814781461) (lf 9445872510601273245884)) (node (lf 1515669) (lf 106115557073053) (lf 1135028616763637916) (lf 3260741)) (node (lf 11342749829) (lf 811075) (lf 57731273269289) (lf 1335363))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 5436465223) (lf 2072821)) (node (lf 1812127763) (lf 136901614280873) (lf 51682885550102) (lf 9445881518900173848766)) (node (lf 33537319477269) (lf 8523358271) (lf 140202699579599) (lf 3178861)) (node (lf 127004935774343) (lf 56630151028807) (lf 909419) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 16643981419) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 16040845519) (lf 9445854497302812360888)) (node (lf 10182836931262867980292) (lf 12550824091) (lf 136353804878024) (lf 3326211)) (node (lf 423372451980984334) (lf 1581121) (lf 15906414757) (lf 105562780467216)) (node (lf 97318121808009) (lf 127008023044231) (lf 1957999) (lf 105565196386356))) (node (node (lf 9731907719) (lf 417811) (lf 5839167571) (lf 68727732019261)) (node (lf 188435) (lf 33538661785629) (lf 8389369941) (lf 3326247)) (node (lf 319523) (lf 141300197744801) (lf 135805324288167) (lf 109961632350236)) (node (lf 1532079) (lf 15638012101) (lf 7449976881) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 17046683715) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 7315497029) (lf 2023651)) (node (lf 113809185431687) (lf 9002857885867424645268) (lf 46734747664404) (lf 69827243532351)) (node (lf 828750302433935496) (lf 139100905971885) (lf 8523604059) (lf 3162443)) (node (lf 6641602578041397330052) (lf 1859779) (lf 66527500509225) (lf 14227767331))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 7449731143) (lf 2007221)) (node (lf 14161191059) (lf 16711688377) (lf 16577650887) (lf 141304358969537)) (node (lf 6936696433977169445004) (lf 516155) (lf 6376103969) (lf 3244399)) (node (lf 1384489) (lf 56629748359175) (lf 1958123) (lf 105564391079976))) (node (node (node (lf 13355835527) (lf 17046683755) (lf 13355835527) (lf 13355835527)) (lf 91880723694654925561987088) (lf 5436465225) (lf 8389615675)) (node (lf 99516339626131) (lf 35738222026805) (lf 6376087635) (lf 3326217)) (node (lf 270365) (lf 35738289143856) (lf 1099005867595432100) (lf 117657408552976)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 8523735119) (lf 116560312827956))) (node (node (lf 9731907717) (lf 837768498751226002) (lf 5839151123) (lf 68727664902204)) (node (lf 5838659591) (lf 95507501207548606221221916) (lf 8389369885) (lf 3260715)) (node (lf 1368227) (lf 141300197728417) (lf 9076870068535266394310) (lf 10469859356)) (node (lf 1053944579064430754) (lf 12175328519692063703106) (lf 60480388137008) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 14832738501) (lf 2056403)) (node (lf 7674566190327676371080) (lf 4161159190) (lf 1761367) (lf 69826371108926)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 778327) (lf 3293515)) (node (lf 2751782919) (lf 11953832472922519257092) (lf 136904835915945) (lf 15435874339))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 16712130775)) (node (lf 1220629) (lf 4228358203) (lf 14430150857) (lf 141304291852480)) (node (lf 8117414157133615890572) (lf 8523341871) (lf 51683221176352) (lf 3252619)) (node (lf 26940786647049) (lf 98531217785703672605851654) (lf 8389501005) (lf 116559507521576))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 5436448841) (lf 17114833147)) (node (lf 14295474325) (lf 68723570860085) (lf 14967070875) (lf 3178789)) (node (lf 4362346525) (lf 106115691421881) (lf 61029808365639) (lf 138548129792016)) (node (lf 385069) (lf 468414498119122952) (lf 110621361574202983892762670) (lf 15772057652))) (node (node (lf 11342585993) (lf 32988906012692) (lf 14295916691) (lf 141304224768189)) (node (lf 14429642887) (lf 106115557187741) (lf 139103053766869) (lf 3326257)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 9076870068535266164902) (lf 139648446742556)) (node (lf 7315267629) (lf 1925325) (lf 1007699) (lf 14227767363))))) (node (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 1925339) (lf 67076786634802)) (node (lf 86321394720901) (lf 134702591025301) (lf 1744981) (lf 9445872513900345000124)) (node (lf 1515671) (lf 106115557138605) (lf 1135028616763703500) (lf 3350935)) (node (lf 11611218085) (lf 565315) (lf 7047274537) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 4058562945784431820814) (lf 15906480269) (lf 16980582645)) (node (lf 1204243) (lf 12953526453) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 1286173) (lf 69823350956091) (lf 69825364418639) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 1117020816129196200) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 14966972615) (lf 17249018101)) (node (lf 46731190509573) (lf 12685107379) (lf 1745097) (lf 3227907)) (node (lf 6375858209) (lf 139650863194298) (lf 13060772241828601151522) (lf 10939924496)) (node (lf 97318121824421) (lf 127008023109831) (lf 16980484269) (lf 136350717116456))) (node (node (lf 40134926016521) (lf 434227) (lf 663569) (lf 16846119099)) (node (lf 117110136348821) (lf 35738221912093) (lf 6241869853) (lf 3211559)) (node (lf 12953329809) (lf 141300197744825) (lf 495453140528414758) (lf 98966515908636)) (node (lf 1532077) (lf 14027399367) (lf 1076488969238724782) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 6241787981) (lf 2007251)) (node (lf 918828892453707908) (lf 9002857885867424759956) (lf 51132995510293) (lf 2089087)) (node (lf 1319049) (lf 139101174472877) (lf 1135028616360984732) (lf 3293509)) (node (lf 99517413499013) (lf 1614019) (lf 8121032777) (lf 1597603))) (node (node (node (lf 11074117765) (lf 15772319828) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 6376005711) (lf 16980549845)) (node (lf 5570224147) (lf 16711622837) (lf 14430134471) (lf 9408965512754617893054)) (node (lf 51129505521685) (lf 4362592303) (lf 122610177982670) (lf 3309933)) (node (lf 127005338427527) (lf 43435608825863) (lf 876643) (lf 17046683683))) (node (node (node (lf 13355786375) (lf 16644923512) (lf 13355786375) (lf 13355786375)) (lf 4362477609) (lf 14966972559) (lf 2056315)) (node (lf 10182981046450943836164) (lf 16845856923) (lf 6376104027) (lf 3350935)) (node (lf 423372451980951566) (lf 35738356260913) (lf 1099008067021586628) (lf 13087408144)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 8523735143) (lf 12080144436))) (node (node (lf 11342520455) (lf 12550840499) (lf 6107603027) (lf 68727731888189)) (node (lf 5838659603) (lf 68723570810925) (lf 6241820701) (lf 3162411)) (node (lf 417827) (lf 106115557171377) (lf 128108608413863) (lf 116558702215196)) (node (lf 1925295) (lf 13490495625) (lf 7449747505) (lf 12885778496)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 7315628109) (lf 2023635)) (node (lf 113811198713999) (lf 4228276247) (lf 50583239688212) (lf 69827176546398)) (node (lf 1269787) (lf 139100905971869) (lf 778331) (lf 3195211)) (node (lf 1368103) (lf 1613893) (lf 16712016103) (lf 14228414548))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 5302181903) (lf 16443416757)) (node (lf 10403111059) (lf 16711622825) (lf 14430036119) (lf 141304224751809)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 6376005665) (lf 3285391)) (node (lf 26940786663461) (lf 56630687948871) (lf 1925347) (lf 11274838056))) (node (node (node (lf 11208417415) (lf 17047576702) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 5436465225) (lf 8523833435)) (node (lf 117110136283283) (lf 35738222026781) (lf 4501428942933745877018) (lf 3178773)) (node (lf 270353) (lf 35738289143840) (lf 1099008066618687652) (lf 126453501706256)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 8523735087) (lf 117659824472116))) (node (node (lf 11342520453) (lf 1482805) (lf 102157552558725185994768402) (lf 68727664771132)) (node (lf 712727) (lf 95509714830349899919622172) (lf 68725718556749) (lf 3309867)) (node (lf 1466531) (lf 141300197695665) (lf 9076870068535266394278) (lf 15771861020)) (node (lf 1417261) (lf 1695949) (lf 60480119504944) (lf 139650862661696)))) (node (node (node (node (lf 4630585349) (lf 13422649416) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 15906480325) (lf 2056371)) (node (lf 7674638247921714299016) (lf 3355754518) (lf 52232641470535) (lf 141304358985967)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 8523604047) (lf 3342667)) (node (lf 6912548903) (lf 11953868503918561476612) (lf 128108608430249) (lf 15436374118))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 14027448519) (lf 17114783975)) (node (lf 29139004465171) (lf 4094124083) (lf 1761493) (lf 141304157634752)) (node (lf 4228128795) (lf 1040447) (lf 6308986912) (lf 3187075)) (node (lf 468400752277372964) (lf 98531217821735768159698950) (lf 8389500973) (lf 117659019165736))) (node (node (lf 1122313) (lf 106114751766673) (lf 663629) (lf 16980599003)) (node (lf 12147925125) (lf 68723570860061) (lf 9224371956933029675162) (lf 3195173)) (node (lf 4362346513) (lf 106115691421873) (lf 61029808365607) (lf 139647641436176)) (node (lf 483373) (lf 468418346611163144) (lf 140203773452495) (lf 136351522422836))) (node (node (lf 13490069641) (lf 29140413874196) (lf 14698602707) (lf 141304224719037)) (node (lf 117657878806662) (lf 139101174472891) (lf 139103053766813) (lf 3178813)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 11274616867)) (node (lf 4094009381) (lf 1695939) (lf 1007667) (lf 14228676692))))) (node (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 1053962173398220994) (lf 2023669)) (node (lf 95118293082253) (lf 103915996881045) (lf 51132995625029) (lf 9445872513899808129212)) (node (lf 1319061) (lf 106115557138589) (lf 995415378645057692) (lf 3178821)) (node (lf 99517145063557) (lf 581699) (lf 66527500755017) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 8707854109071898083468) (lf 2040053)) (node (lf 1543675923) (lf 136902151184565) (lf 51682885648406) (lf 9445881521099733975230)) (node (lf 18143888236565) (lf 4362592303) (lf 8523604055) (lf 3309923)) (node (lf 96218610196615) (lf 1630279) (lf 1925227) (lf 16644333688))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 3288703017) (lf 16040714439) (lf 17249018089)) (node (lf 46732801187861) (lf 12685107355) (lf 2040021) (lf 3252619)) (node (lf 6375563287) (lf 139650863194286) (lf 1892579) (lf 92368640737296)) (node (lf 101716705222823) (lf 118211393151111) (lf 15906480301) (lf 138549740404776))) (node (node (lf 9740061023700435124228) (lf 3959857203) (lf 114912791199944) (lf 2072701)) (node (lf 7822230220957683957892) (lf 68723839311917) (lf 68725718605909) (lf 3227943)) (node (lf 1335331) (lf 106115691323553) (lf 468430992672604198) (lf 105563585773596)) (node (lf 1925293) (lf 15638012103) (lf 1144045712696787118) (lf 116561118134336)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 7315529805) (lf 2007219)) (node (lf 1171471) (lf 9002839869819446395028) (lf 50583239802948) (lf 69827243663455)) (node (lf 1515681) (lf 139101174472861) (lf 1826911) (lf 3211591)) (node (lf 12148121765) (lf 1630403) (lf 8121032745) (lf 13422362659))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 7449747535) (lf 16980549813)) (node (lf 10134659219) (lf 12953526441) (lf 14967038151) (lf 141304359002361)) (node (lf 51131384602653) (lf 69823350956079) (lf 139652943790286) (lf 3342701)) (node (lf 783718705347707014) (lf 56630687899719) (lf 1007723) (lf 17046986878))) (node (node (node (lf 10134610055) (lf 16912449643) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 16040714383) (lf 8523849851)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 6241869907) (lf 3178761)) (node (lf 1318945) (lf 35738356260897) (lf 1099008067021586596) (lf 109960827043856)) (node (lf 128104447385737) (lf 8486430125394151096454) (lf 7449927759) (lf 13087703092))) (node (node (lf 13490004103) (lf 12148170899) (lf 5704933395) (lf 68726792364093)) (node (lf 5838659603) (lf 68723570810909) (lf 8389369933) (lf 3195179)) (node (lf 811043) (lf 106115557105825) (lf 127008828350631) (lf 117658213859356)) (node (lf 1532067) (lf 8560226109437932765320) (lf 7315529777) (lf 15772155968)))) (node (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14027432133) (lf 2023603)) (node (lf 113261375774854) (lf 4228177943) (lf 14295916741) (lf 69827176546366)) (node (lf 3959660571) (lf 139100905906333) (lf 6376054863) (lf 3244363)) (node (lf 3154452519) (lf 46734412161093) (lf 15638257865) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 14362173526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 7449862223) (lf 17114800375)) (node (lf 12013756563) (lf 1116998273120764072) (lf 122609976533143) (lf 141304291885304)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 6241787937) (lf 3309935)) (node (lf 22542605918217) (lf 56630687883271) (lf 2056427) (lf 13087604776))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 663631) (lf 8523833403)) (node (lf 10537312389) (lf 68723839311931) (lf 14967087323) (lf 3277077)) (node (lf 532513) (lf 35738289045536) (lf 1099008067021340836) (lf 15771762704)) (node (lf 8560118009301034123400) (lf 44535120437257) (lf 69826438291535) (lf 126455917625396))) (node (node (lf 13490004101) (lf 33538661720085) (lf 14430150867) (lf 68726725247036)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3326251)) (node (lf 1859747) (lf 7121298999747529801888) (lf 8781695141208057757862) (lf 136349911810076)) (node (lf 3288703013) (lf 1679555) (lf 59380607877168) (lf 13422362691)))) (node (node (node (node (lf 2483200005) (lf 15772221512) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 13758931085) (lf 1859763)) (node (lf 7674638256168252850316) (lf 4161060886) (lf 52232641470487) (lf 141304358953199)) (node (lf 120409073885339) (lf 1564735) (lf 778319) (lf 3162451)) (node (lf 56627600613383) (lf 14295834821) (lf 16712016073) (lf 1925155))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 14966989007) (lf 17114783959)) (node (lf 46731190509587) (lf 8254890043) (lf 16711868617) (lf 3162371)) (node (lf 2214780943) (lf 140200686117051) (lf 6308888608) (lf 3219847)) (node (lf 468396903785332744) (lf 127007486189767) (lf 7315497005) (lf 126455112319016))) (node (node (lf 40134925950983) (lf 106114751733905) (lf 663625) (lf 16980598971)) (node (lf 14295670933) (lf 35738221977645) (lf 1810525) (lf 3227941)) (node (lf 10805813393) (lf 106115691421857) (lf 56631493189671) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 468418346611146760) (lf 140203773452463) (lf 138550545711156))) (node (node (lf 110512261177481) (lf 32988905898004) (lf 14430134419) (lf 141304224653501)) (node (lf 1237141) (lf 103916399665309) (lf 139103053717709) (lf 3277117)) (node (lf 10773096719422698307588) (lf 9445602264933327044768) (lf 1908841) (lf 11275624488)) (node (lf 7315234853) (lf 1794255) (lf 811091) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x54442ec32906a9 0x21861d784a490bf 0xa26144860f0525 0xcf4307c64f0d31) (w 0x219623584a690c7 0x219e104820b0265 0x21a633885fb091d 0x21ae19f834103e5)) (q (w 0x22a436c5fb0d31 0x1824343486f883e 0xa9414646878d16 0x180414e468b860e) (w 0xebc25548718ace 0x21d6290886290e7 0x15462a8860b0aad 0x77c19d81970531))) (q (q (w 0x1b1c36d86f102fe 0x435f86c50d82 0x21de2e686968aaf 0x1a6443cc5fd0535) (w 0x21f630184a690f7 0x3d443fc2650535 0x18b432d86809103 0x221623584909107)) (q (w 0x221e06880dd0029 0x12a2444c64f0ce9 0x2236235888b81ea 0x11ac07a8527094d) (w 0x1fc415a87b2911f 0xaa415287b29123 0x131c26488169127 0x225e26287d2912b)))) (q (q (q (w 0x1ac434248998fa2 0xacc448489b8cb6 0x1acc35787f2913b 0x216c35a87f4913f) (w 0xabc3e2489f913e 0x226a448c891113a 0x1f1244ec3090c5e 0x17d2450c2a9055a)) (q (w 0x1ac43f848a38b02 0x229644f885710b2 0x229e3f284c50fcd 0x1a52454c3c10af1) (w 0x1f72455c4a50bf6 0x228645087b1056a 0x1a62456c65b0d05 0x37c3b648af8656))) (q (q (w 0x185c14648b18eca 0x22d612d81f29167 0x876110821d0531 0x1a22110c26504f9) (w 0x20fa45bc4df0b72 0x1f4231dc6370c76 0x1f7a45cc81701be 0x1ec245dc6290c4a)) (q (w 0x224e44987cb055e 0x22f63f080df1065 0xfcc37a87230e35 0x9bc14648bf83be) (w 0x22aa461c0d51183 0x1bda21ac4350872 0x44a21cc1df0d9a 0x18bc34246f7819e))))) (q (q (q (q (w 0x197c0f948ab862a 0x36406d87d2918b 0x80c0f948b19162 0x1e9c4068014918f) (w 0x23263068684901b 0x232e26084c91075 0x232c41084c31031 0x18dc357864a9197)) (q (w 0x233e155864a919b 0x23460b8817303a9 0x124a469c6550d31 0x1bd40ef48d58c06) (w 0x235e2e6869a8deb 0x476240811d09b9 0xe0246cc86d094d 0x19d246dc161061e))) (q (q (w 0x9341ac48dd89e6 0x2386126835691bf 0x238e357883f0656 0x20ca472c32b0531) (w 0x1722473c7e70d66 0xe7c2a948e9883a 0x1996332862291d7 0x14f2476c60304f5)) (q (w 0xe541ec48ef82ae 0x23ce2fe88ae91e3 0xd5a47ac51911ca 0x1a8a47bc1570662) (w 0x3d414e48f98cb6 0x23f639d86c491f7 0x153247fc0010de2 0x6cc0d74901872a)))) (q (q (q (w 0x1c1c1ce490382e6 0x24161f987130d82 0x15342a9820d0b91 0x81c10681d8920f) (w 0xc4c0f949098b92 0x24362dc85f69217 0x1c5a485c3011215 0x23f61f9800111fa)) (q (w 0x9e2150c3290541 0x1464252490f84ca 0x244e290853e9223 0xa6248ac5c30a9d) (w 0x63c145491784ca 0xc0c18b81f29233 0xc5e0c4854e8607 0x1b2a48dc231012d))) (q (q (w 0x9bc05c46cb8d9a 0x154c10388e88d9b 0xaac0c4854f03b2 0x24760ab854091d3) (w 0x16448fc173035d 0x248e0ab83569243 0x249636087070735 0x2302493c3f30e26)) (q (w 0x193c33840d381a6 0x24ae19589169253 0x1242496c65d0c45 0xa62497c4ed018e) (w 0x1502498c265067a 0x189c325493388be 0x24de25786aa926b 0x71e11381c7035d)))))) (q (q (q (q (q (w 0x70249cc66303e5 0x19ca49dc24d0b22 0x119429f493d8bd6 0x233e31488ce927f) (w 0x1b1636386c50001 0x1542363c6270a99 0x12424a0c5b902f2 0xdf24a1c27d0c06)) (q (w 0x14f24a2c22f044e 0x11f433249478a42 0x252e05d84949293 0x7ca4a6c26f0029) (w 0x16441ee494f8352 0x23fc0ef495188be 0xa340c8894c91ff 0x10741d249538512))) (q (q (w 0x23a42a785530056 0x1ee24aac6290312 0xf624abc54108be 0x1bc40ef495988be) (w 0x256e30082988de3 0x257624885fb0ce1 0x7ca38bc71707e5 0xbfc0f9495f85f2)) (q (w 0x61c4a643118622 0x19d24a6c293051a 0x258e24789618bf6 0x9f24b2c5c70a9d) (w 0x824146496791aa 0x9ce05b827292d3 0x25ae22f84650e9d 0x153a4b6c0850275)))) (q (q (q (w 0x17f434c496f8b8a 0x25ce274848e92e3 0x24bac955035d 0x1242360c6c10d7e) (w 0x25e63bc897789da 0x1afe00089250d7d 0x14f2492c2d106ed 0x16dc49c497b89da)) (q (w 0x25f6275853c9273 0x1f824bfc875107d 0x196c352498191ea 0x71e0b981c69307) (w 0x1dba4c2c46b1221 0x99414e498789da 0x262e19883549313 0x25324c6c51b107d))) (q (q (w 0x5cc0d482ab1216 0x64400a42ab8c4a 0x12a4301829c929b 0x254e3148952931f) (w 0x27a4c8c32906ad 0x17f433a4993810e 0x117c412499584f6 0x266605d8498932f)) (q (w 0x266e3de85190f91 0x264050808908cd 0x56c1ab499d82be 0x1943a4899d0eca) (w 0xf143e8893b00ba 0x23d419587d50782 0x1abc11887e1049a 0x71c3ef81af0f96))))) (q (q (q (q (w 0xab415a82b31142 0x1643218173032a 0x1abc4c087ca8463 0x6543ef87d50d6a) (w 0x98c15048a18986 0x234016828f01ea 0x1d74050809d02be 0x1f2449d805d00ca)) (q (w 0x238a04ec8f5104a 0x1943a980a1029e 0x232c3de893b00ba 0x13242618643013a) (w 0x26143f4409d8d5e 0x274471c7e7113e 0xaac48f81e1044e 0x10041d381950d6a))) (q (q (w 0xf34224843d07ea 0x5cc44384c90986 0x227a04ec38f00b2 0x282155c831130a) (w 0x19418d875b02be 0x89c49d895300ba 0x6bc3e381e103d6 0xd2c0b98887032a)) (q (w 0xe3c1d382ab12aa 0x208c2b7856d00b2 0x1124450809d107a 0x13241e68401087a) (w 0x1641c782310986 0x260204ec4c71176 0x1f543e5844511f2 0xab415983cd0fbe)))) (q (q (q (w 0x27432584c30992 0x1641c78639032a 0x27645d85710ada 0x238a118c4ed0ec5) (w 0x19449d42ab8d6a 0x22ee07481129143 0x28404c841908cd 0x2740ca892a91c7)) (q (w 0xe9c26382aa91eb 0x223e44787e68557 0x192c15984c70fd2 0x15b431c88f50556) (w 0xca448b42ab8986 0x99407a82a091eb 0x654357889f107e 0x22843ae409d813a))) (q (q (w 0x43c08887c90142 0xacc0e388250fea 0x27432588f9056a 0x111421e84490556) (w 0x18e40ca84c3079a 0x15c42b68059071e 0x2234418409d8992 0x130c41e83a7098e)) (q (w 0x9ea04ec627013a 0xa8617781c7818e 0xf72155c05d07b9 0x13241e6443d88be) (w 0xb3416586228893 0x228643a809c913f 0x24ee2de82ed0ce5 0x20fc23583a71115))))))) (q (q (q (q (q (q (w 0x17408949539066 0x130c4a9495581d2 0x260645084c712a7 0x12aa163c2c70631) (w 0x261628d831981ea 0x260435983a70fd2 0x26040ca88f49303 0x146c4be499f8986)) (q (w 0x1f4c04e89a182ae 0x267c26187d5098e 0x1acc48887e09347 0x1f4c23589a30f96) (w 0x130c4cf83a70faa 0xc144af499f898e 0x268e0c8828e92bf 0x1ae24c0c4c31301))) (q (q (w 0xd2c333861d0d5a 0x221c4a6828e934b 0xe9448348878c52 0x8bc4d28887000a) (w 0x260431484c70ade 0xf3420083f5088a 0x267c0b984c30992 0x15b42b886670c92)) (q (w 0x27431c838f00b2 0x13241e6840112ea 0x5cc26184c7133e 0x15bc2b68059071e) (w 0x24d204ec09d0cce 0x18e40b981af056a 0x6be04e856d00b2 0x11222b6c4c3104d)))) (q (q (q (w 0xe3c49b86ab088a 0x112445089528893 0x2740d7822f098e 0x2762b880590c72) (w 0x153a0d7c32906a5 0x22ba224c553083a 0x13dc33a456f8a4e 0x192627b88848ae3)) (q (w 0x257a443c5ff0ac5 0x22861bf837b04b2 0x1a0c1bd85c510d5 0x21aa49bc65b0612) (w 0x25361bd838104ba 0x1a0c30e82030515 0x13dc2484953840e 0x26062e6869492eb))) (q (q (w 0x18e42ca85470af1 0x2696043813a933f 0x257a4d3c5df03e5 0x192a4d4c30910a2) (w 0xc2c0f949ab8b2a 0x18e44d549ad85f6 0x26be22385e69357 0x159a4d8c20b0275)) (q (w 0x6742b449b38bfe 0x26de2938862936b 0x1a524dcc5f90ac5 0xe9c2be49bb8c9e) (w 0xa224dfc5cb137b 0x26cc25449c181b2 0x9c01482889367 0x27162dc85549387))))) (q (q (q (q (w 0x231a4e3c5cd1051 0xa4c13688c78452 0x1692149c381051a 0x187c14549c98afa) (w 0x18f42bc49cb8c16 0x273e23183de939b 0x2746305861f051d 0x1a924e9c6410af9)) (q (w 0x1b2c00049d5845a 0x275e03283de8d97 0x2766168831f06f5 0x268a4edc24f0eb9) (w 0xebc25449a38c66 0x277e0c8828893bb 0x3f24b4c969051d 0x1ab24f0c0050006))) (q (q (w 0x279618f89e38b96 0x279e2dc864d0d11 0x1d6a2b7c64f0add 0x93c3a849e9849e) (w 0x12c028809893d7 0x27be127874e93db 0x27c618682fd03e5 0x1d2a4f9c62b0d05)) (q (w 0xba43b849f5849e 0xba43b549f7908e 0xc7c35349f99046 0x27ee2fe864d0536) (w 0x15524fec5bb124d 0x16c434149ff8c32 0xdec14682930c3a 0x184435542938612)))) (q (q (q (w 0xbc43746118d52 0x1aae028891a8d53 0xf3a2f2c5b30bc9 0xe3c1e643cf871e) (w 0x120e1c88482879b 0x6c21d2c38d0749 0x16cc2f341b182e6 0x17262d885c88bcf)) (q (w 0x9ca0c9c1710325 0x5c446342738596 0x21be2d989ae8597 0x1702345c0d90d15) (w 0x5ac0d245c18b52 0x11d61c48474834b 0xe6a1cec3850739 0xe1c1dc439b870a))) (q (q (w 0xef61c383bc8773 0x176a1ddc3870775 0x16b42a245db8b56 0x5fe0b4817e8a8b) (w 0x24520c0c1690301 0x18c447548c78c56 0x2456315896e91d7 0x2422189c31312a5)) (q (w 0x149421a49098b62 0x246e2d489fc886b 0x24da474c62911d1 0x5a42ab49378c56) (w 0x1b2636480008aaf 0x77a000c6c30001 0x1bbc0ef46c38dda 0x77e37981de8ddb)))))) (q (q (q (q (q (w 0xfca377c71307e5 0x1c641f946f38e2a 0x1c5638d83f28e27 0x11d21f9c71d07e5) (w 0x1c942a244758e3e 0x1c6e39485448e33 0x1b0a2a2c7270a89 0x1cf437746c38e7a)) (q (w 0x11d639e84748ddf 0x236ec73f0db9 0x1cfc37640018e7e 0x1bce39f86f28ddb) (w 0x1b9a36fc73b0dbd 0x1cec38446e78e76 0x1c4639d87108e13 0x1c2a38cc73b0e31))) (q (q (w 0x1cd40ef470b8e6a 0x1c4e39a871283bf 0x1b22386c7230e19 0x1c8c38a46c98e46) (w 0x1b8e38286e28e2b 0x1baa36cc7050db1 0x1c1436946eb8e0a 0x1c0e38287028da7)) (q (w 0x5237dc7050df5 0xff400a47059012 0xe461c8801487fb 0x521c6c38d0029) (w 0x201c00a471d8f12 0xe0e1c180148e3f 0x521c7c38f0029 0xfdc00a43938726)))) (q (q (q (w 0x100e201801487ef 0x52391c7b70029 0x1ff400a47258ff2 0x1ca63f180148e4f) (w 0x5239ac8110029 0x200400a473b902a 0x1cfe40180148e7b 0x523c4c7cf0029)) (q (w 0x1da400a474d8e9a 0x4e0098406802b 0x101a3b4c78d080d 0x3c20340098012) (w 0x101e3d18768801f 0x9ca382c7a30e09 0x59c38e427382ea 0x1c7e3d0871e8e3b))) (q (q (w 0xe4a1c1c78b0705 0x5bc38d439382ee 0x15160b785448e37 0x1c8a38cc16f0e31) (w 0x1e4439247238efe 0x1c9e3ca87268e4b 0x1cd2394c7870e51 0x1ebc39d47358f56)) (q (w 0x1cf63cc873c8e77 0x1e2239fc79d0e7d 0x1d143a647698f06 0x563b080148e8b) (w 0x246a189c62f0625 0x1684474474d870a 0x1e3635889368f13 0x20323dbc3291101))))) (q (q (q (q (w 0x2134004800f0026 0xca407a829a8f9f 0x1fe6132827a8fc7 0x1ff60c4826f051d) (w 0x20063e883af0fad 0x23e435382370685 0xec436248038cb6 0x201e25384ab08e6)) (q (w 0xd5a404c5cd0fad 0x118c2fb481184a2 0xd041bf48158b1a 0x246e1ca849891d3) (w 0x26249bc4510145 0xa2a4a9c229046a 0x11b447e496f8062 0x117c1ef48fd88de))) (q (q (w 0x27f628784b8935f 0x231246ac8d504f5 0x23163438685040e 0x67e0cc819f11fd) (w 0x7ca47fc65b0d4d 0x234a500c25d04b2 0x11741f948d38a26 0x22dc2fb4a0388ae)) (q (w 0x145429e48b78a82 0x17ca503c4e5140b 0x6f2504c5a90b56 0xfca505c16b02d2) (w 0x28043ac4a0d89c2 0x176a507c7a7109a 0x1cb42e04a118e6e 0x9ac14d4a138e2a)))) (q (q (q (w 0x285e270848e942b 0x138450cc5130a79 0x28162708a049437 0x70a50ec5290f9d) (w 0x77c37f4a1f80ba 0x139450c4a2185ee 0x288e0ce85669433 0xcf4512c5210d35)) (q (w 0x3c0098728944f 0x279c34a4a298012 0x17f414c49e78be2 0x195c27488be9457) (w 0x1a6c34c85390ba6 0x66c14e4a2d91a6 0x24007873a945f 0x1ac447f4a3190aa))) (q (q (w 0x1a2426f84909467 0x28de2dc85f0946b 0x1a6251cc45d0a81 0x16ac2f84a3b866e) (w 0x122c3024a3d8b52 0x28fe09181388917 0x16a42d78673109d 0xbce37e82f29483)) (q (w 0x16bc3384a438dde 0x291e3298674948b 0x18fc35642dd85ba 0x85c10c86969493) (w 0xe241c2848e9497 0x85c10c869a949b 0x294635888ac949f 0x85c10a8a2b1495)))))))) (q (q (q (q (q (q (q (w 0x294e30085669457 0x295610b8215053d 0x291252bc2170531 0x5a40df4a458b52) (w 0x7e433b4a5982d6 0x297616b8a4694b7 0x158a52fc0430acd 0x298e2188a61886e)) (q (w 0x299618483070ef1 0xa6252fc04114bd 0x2a423a4a67863e 0x1a1223ac489099e) (w 0x1a52534c2910c3a 0x1a62535c5af0b56 0x29be1928a6d8cae 0x15ca534c62f14d1))) (q (q (w 0x114c1ee4a718782 0x29d601a838c94e7 0xb5e16b832306a9 0x296a53bc01f037d) (w 0x1af43534a5b83f6 0x29ee290860e94f3 0x26a618487ab1351 0x28a253ac17114e9)) (q (w 0x19343564a298fde 0x29fe32b869694fb 0x21a6205840f10d1 0xef4540c7110e2d) (w 0x8fc12286f49507 0x24007873c950b 0x123a543c8390026 0x23cc14d4a8988da)))) (q (q (q (w 0x2a2e1e2857c91e7 0x216a546c2690535 0x11fc25c4a8f8a42 0x147428987149523) (w 0x147428987169527 0x285e2368a16952b 0x28c642a80131461 0x2a5e2db86a310a9)) (q (w 0x2a660ba81710515 0x1d4254bc5b3152d 0x18741474a9b88c2 0x3a41d384b8953b) (w 0x2a865018540953f 0x101a551c2e706b1 0xe4c1c78175125a 0x23ce19588f2954b))) (q (q (w 0x15e42b98233123d 0x25be4b7828c954f 0x1792554c19d0379 0x22409d4aab846e) (w 0x2abe0ce85da955b 0x14fa530c3ab14c1 0x68414c4a6394c6 0x68c14e4ab1864e)) (q (w 0x10bc21585629567 0xe9c1ec4a6394c6 0x2ade28f853e956b 0x76255cc5b90ced) (w 0x2742ba4abb830e 0x2af631b809d8ae6 0xf3255fc2e30ce5 0x2b0602b8445096e))))) (q (q (q (q (w 0x14e2561c0b50245 0xfe42844ac588be 0x9404645098a1a 0x25ea012c09f0142) (w 0x23c050450d82b6 0xd140f58346958f 0xa4e3178292868b 0x14f21a3c5b90aa1)) (q (w 0x1ac44c14ac989e6 0x2b3622f853e9597 0x17da567c0d70275 0x18cc3454ad188ca) (w 0x27161ca89c495a7 0xcc456ac52111ad 0x2b6607a886495af 0xa242a782d11571))) (q (q (w 0x18cc4d181910c3e 0x8c42a04ab981ba 0x192e31c864a8463 0x1a242a5c54b0931) (w 0x2b6e146861d0c42 0x2b7606780d70e45 0x2b7e06b80730225 0x1b1e2ca85470d8d)) (q (w 0x2b8618785011135 0x18e42ca85470139 0x2b962e9869495c7 0x174c1d484350875) (w 0x58c5008380886b 0x2466182891895cf 0x2ba61738a5b06b1 0x1242575c64f0d2d)))) (q (q (q (w 0xa62576c4cd09a6 0xb2a577c16b02da 0x2bc61c0837b0592 0x2932579c5470c45) (w 0x9bc53a4a4d89d6 0x1a5a53ac289051a 0x24fa49ec353127a 0x54c29e4af582aa)) (q (w 0x256257cc51b15ef 0x2bee1c283870b1a 0x222e1c483871115 0xa4257ec32910fd) (w 0xefc2b94aff8322 0xa221dfc63d0bba 0x29c2580c2a90312 0x7142ba4b038c82))) (q (q (w 0x2c1e31987fc960b 0x19041e08547154d 0x2c2e18786869613 0x1ac4315830f0d09) (w 0x2bc65788288961b 0x2c3e0c482a30511 0x18ac32d830d0d05 0x1b7c0bf4b118b8a)) (q (w 0x2c562e186889627 0x44a58bc2a70519 0x92c1ab4b1980f6 0x2c6e0ce88f48497) (w 0xb3616682c90d4d 0x21da58ec2650c09 0xca44914b1f8656 0x235a591c24d1643)))))) (q (q (q (q (q (w 0xe1c2524b258656 0x2aac35343878712 0x18a458b4aab8d46 0x2c9e05d827a962f) (w 0x2ca613282e104f5 0x2bee57d84c10fed 0x2732464c61b1191 0x27361e185470356)) (q (w 0x1722595c5cd15d5 0x151c2a94b2d8422 0x2cc61958352965f 0xa6a570c62d15c1) (w 0x6744984b33867a 0x2cd623185f49263 0x83c2e44b3784a2 0x2cee12683529673))) (q (q (w 0x1ffa59ec24d0be9 0x14641c34b3f8986 0x2d0e17182789683 0x1fe259fc88b167d) (w 0x143c29f4b458176 0x2d260ad8354968f 0x4da5a5c51b0a79 0xd525a6c16101b2)) (q (w 0x2bec3ff4b4f82ae 0x2bee59f880b1116 0xa3a486c90d0d11 0x14ba59fc0df0c6a) (w 0x18cc147452f87f2 0x624068828e96a3 0x82c0c94b538c66 0x2d5e43e829c96ab)))) (q (q (q (w 0x2d6606780d70e4d 0x2d6e0c4826d0515 0x15ca45ac2551169 0x19041e64b5d8c7a) (w 0xfca5afc5750aee 0x22fa5b0c415099a 0x64a5b1c3350676 0xc543b34b65806a)) (q (w 0x30406486ca96cf 0x2dae275896296d3 0x35623d80d50d99 0x7ca5b6c87d0535) (w 0x1a14340820f0586 0x7c3658b6096df 0x9e433a827b0ce6 0xc401381d096e3))) (q (q (w 0x2dce35a8292804f 0x2dd632782ef11b9 0x2dde23081550a7d 0x2de6089807d0995) (w 0x5fa2e3c5c70aa9 0x1b2436f80f7145e 0x19da5bdc6f50de2 0x113c2f24b7d83fe)) (q (w 0x2df413c4b7f8472 0x1142544b7d85da 0xeea5c0c0f7053a 0x5b45a14b838856) (w 0x1ff438e4b4382d2 0x25f23fec06d00ea 0xe9c2554b8582ae 0x2e262e68564970f))))) (q (q (q (q (w 0x21925c5c4c10f1d 0x37438e4b8d8a36 0x9345054b8f81a2 0x2c243cd4b918b1e) (w 0x1df42c985890f1e 0x5ac5c44b098afe 0x18841474b8982de 0x5b40b588fa9727)) (q (w 0x5b40b5829c91f7 0x2e5e5ad88b4972b 0x6ac4858b8f14e9 0x151c0ea85530352) (w 0x3c009871c94eb 0x23ec3cb4b998012 0x2e760c789149737 0x2e7e47d84c30f2d))) (q (q (w 0x1e145d0c32915dd 0x29d25d2c2a51747 0x1df43cd80810312 0x16342c785810f1e) (w 0x18bc3cf81670afe 0x29d65d28b9f0f4a 0x8f43c2830906f1 0xc7c5d28a0b1722)) (q (w 0x29d45cf87a515de 0xc245cb837894eb 0x29d43be8ba10f0a 0x1e7c0b38aef063e) (w 0x2e8a53acba50c5e 0x29c253aca750d62 0xcf45774a718a8e 0x29d653a8b918f5a)))) (q (q (q (w 0x1842505ca0b0ef9 0xe925cbc5cb0a1e 0x186c25c4ba3883a 0x193c28c8694974b) (w 0x2ea608487fc974f 0x257a5d5c1890ef9 0x6243fe81d50352 0x59c31985991602)) (q (w 0x2e843c282a50f3e 0x1d0a3fec3cb171e 0x174032811302ca 0x5ac14e8a5901d2) (w 0x2e843c282a502da 0x1ff43be8b090e87 0xf041e5878f171e 0x14e23fecb9f0f4a))) (q (q (w 0x12542878b0987ae 0x1e4c3af84b909ee 0x2ec06f80d901d2 0x164c3a1829d14b2) (w 0x29d43d4816d02d6 0x2b125d6cb9f0f4a 0x1ea43c98baf89d6 0x2ec628784bd14ea)) (q (w 0x1e4c27585991571 0x3ec07c84bd0e3a 0x29d43d48bb10972 0x1df45d08785054a) (w 0x2e2c32087fd175a 0xa3c3a18baa8e3b 0x1a2c3af89750176 0x1ea45d08785054a))))))) (q (q (q (q (q (q (w 0x13043c7858d14ea 0x188423484770f26 0x2e7c3d2871d0c1a 0x1c76230854088ef) (w 0x2d6a23bc4771735 0x1ff6151863305f2 0xa8c2d1808103b1 0x1e143fe88b50312)) (q (w 0x2ae63cf81671742 0x143c22f84f30a71 0x1ea45c487ad0d5a 0x2e7c3d2858114ea) (w 0x18743af84770f36 0x2c3c14783070c2e 0x18cc0d38233171e 0x6245d087850546))) (q (q (w 0x2ea25c7cab90f1e 0x2e843c282a30c66 0x7441178b8e9737 0x22d415181891736) (w 0x59c5d087850ffa 0xf4c29c4b8f8f3e 0x12e424a85670a1e 0x1d7c32484f70f2e)) (q (w 0x36430b86210f26 0x15402c80bb01be 0x257c0d88b010516 0x5ac5cd81d1171e) (w 0x624151863302de 0x2e843c287fd116a 0x29d43d4879f02ce 0x1e6c5cf87a50b02)))) (q (q (q (w 0x59e55c878f08ee 0x1e6c2c487431715 0xf4e5cf87a508ee 0x13dc24a83d51715) (w 0x37c06c87930ebe 0x3d43cb83d30176 0x5ac5ca8a590ace 0x162453a87a902de)) (q (w 0x11dc3cd81670efa 0xf320b3cb9f0f4a 0x111e2ba83d3888e 0x1e0223bc06d0225) (w 0x12623a1c1671686 0x29d61cf8a598c62 0x75a55cc18b03b1 0x2042654b4384be))) (q (q (w 0x13a451c4b8f8226 0x2e6e30d84989473 0x2e625d0c40d09f1 0x16045c4479f8f3e) (w 0xaaa5c4cb9f0f4a 0xd41d242ab874e 0x153c2a68503006b 0xdf25ccc62b0d0e)) (q (w 0x8f41a6878502c2 0x2e625d4c31f05a2 0x17dc2dc86830c32 0xb443af8aef1752) (w 0x5b413e8279018e 0x12f43c9862b02d2 0x13043c7858d08be 0x2e7c3d288fb0f2e))))) (q (q (q (q (w 0x9f23c7c1670f02 0x59c3c0816902da 0x16645d48a0a9733 0x1e4c063875f15de) (w 0x5a40b68279097a 0x59c3c088fb0f2e 0x282e3c78b990afe 0x1084294852b0f3d)) (q (w 0x172c34288ad0d46 0x5ac13c856505a2 0x1e040b7816902da 0x18fc3c7857f02ce) (w 0x1eb432d88fb0f2e 0x18ac505879b1712 0x1d0e3a1816f8f52 0x9e23c7cba915dd))) (q (q (w 0x5a40b68aef13b2 0x1e6e0b081670f02 0x1df42c7878f0379 0x5ac13c879b055e) (w 0x1e04150875f02d2 0x1d0c3c2816d02ce 0x5be5cf87a502de 0x1e5a3a1c05d07bd)) (q (w 0x5bc3c988fb097a 0x5bc3588b9082df 0xd341a788b68ebf 0x1e1435d865b122e) (w 0x9e4168862b0ebe 0x5b40b5858d08be 0x1e045cf87a502d2 0x2bba0b3c16f02ce)))) (q (q (q (w 0x13ac4998b950282 0x12f43c981670f52 0x1e5c5c588fb0f2e 0xe2c2a2416791f6) (w 0x5ae1c5871882d3 0x2cb20b6c38b0e35 0x1ac4588416f884a 0x27631c809c869f)) (q (w 0x2d82212c3071699 0x18cc5ad45458b52 0x1c6e1548b528e33 0x284a3afc2a716e5) (w 0x149421a477d8b52 0x1e0631e8a78886b 0x15de2bb86130af5 0x21a22bdc26f0e35))) (q (q (w 0x146443044f589ea 0x10d622a84348c27 0x23f45b48a0d091d 0xf6c22c845300be) (w 0x1c6e0b380c907b2 0x1e1627084e907e5 0x1a1c534861b0a95 0x39418a85010d0a)) (q (w 0x1e3e0b686048a97 0xebc07782950d96 0x1294253860f0762 0x1afa14ac16715f6) (w 0x13f445546bf82ce 0xaf414c465d8cba 0x256c2b247938576 0x158a10bc219042e)))))) (q (q (q (q (q (w 0x11a448d4797875e 0x2c2a3cdc4a507b2 0x17fc248479f8d62 0x3ec07c873a8f4b) (w 0x18fc23e84b88f53 0xfcc273848e8f5b 0x21a60b386cb0d7e 0x22ae077826b0539)) (q (w 0x32a47dc21f0bb5 0x32e0b386c10daa 0x60248dc2a9171d 0x564566495b83ee) (w 0x282e11981d093b3 0x28362d9895f116a 0x155401bc16f006d 0xa244e883090746))) (q (q (w 0x37c31a8075030e 0x142c24c43a3854a 0x142e1fb8403071a 0x2632509c1531599) (w 0x146c566498d8a42 0x210c4c6887294f3 0x22d4352881f1072 0x7442be837106ba)) (q (w 0x2834285805500ae 0x185c30e81750c42 0x15ec0c4828f13a2 0x37c31a80e90206) (w 0x12f426283a3054a 0x2bbe18382f90612 0x257c4d48ac90ee9 0x1a940e8898d034e)))) (q (q (q (w 0x53c1af836f06e6 0x142c0368113141a 0x185c30e81750c42 0x18d42bd8189051e) (w 0x12f41d182a501be 0x2bbc18382f90612 0x1a7c34e862286bf 0x1d04279875a8747)) (q (w 0x37c1af8b0e8a17 0x149c19e88d886bf 0x6240e8469d81ea 0x54c0aa87408d3f) (w 0x15f42d989a6941b 0x28043a749a78c7a 0x2bbe22f8465103e 0x3c00480130e89))) (q (q (w 0xe6447e4b0b8eae 0x19bc2dd8491092a 0x134c29c4b1182ce 0x87c2fa44cf899e) (w 0x17ec57244d3842a 0x17d40fd877c95cb 0x149445f4b2d8be2 0x14f2292c1670a46)) (q (w 0x28b25a6c53f081a 0x59c0cf4a2d82ce 0x1b060b386c0833f 0x23f2000c1670001) (w 0x59c36548fd82ce 0x1b160b386c48d97 0x1bd2364c1670d91 0x59c21c46f582ce))))) (q (q (q (q (w 0x1bc60b386f08873 0x1bb2361c1670d85 0x59c0ef46ed82ce 0x201e0b3880683bf) (w 0x2a1245fc167117d 0x59c5104a8582ce 0x2d4e0b38b629443 0x2da25adc16716e1)) (q (w 0x59c5bd4b6182ce 0x2d8e22988be82cf 0x2da626384bd1075 0x2dc606780d71019) (w 0x2dce36486e90349 0x2e84389c7130e41 0x29c62cb8a708e43 0x15b25bdc6c90de9))) (q (q (w 0x2d3a2b6c64316d2 0x1ec0e84b898662 0x2e460ca81d09717 0x208c5cac4610eb5) (w 0x2e7e5b083f29733 0x1b82367c6c10d9d 0x17d25d0c17f0d92 0x146434d4ba988be)) (q (w 0x2eb636583f29757 0xd541ac83211509 0x125413b89609763 0x18042b24bb389d6) (w 0x22025dac19d053a 0x83c09d4bb7863e 0x5cc4a742118422 0x9ec00f8ba0929f)))) (q (q (q (w 0x9ec3f04ba184f2 0x2ee633a85fd0c9e 0x19040d583cb0af1 0x2ef605380ca9777) (w 0x1504248845311f9 0x1c5a5dfc3970732 0x26525e0c5170a22 0x71a5e1c4f7018e)) (q (w 0x18fc54b41c785c2 0x28c60048a31178b 0x26f25e3c3971759 0x16cc5714bc9832a) (w 0x2f3648f857c9797 0x27ca5e7c08b0265 0x153a4f9c5b10b6e 0xfec01ac54d006a))) (q (q (w 0x22fa5e8c5b50b62 0x1754444851305b6 0x2f4e21b88050b4e 0x2f4c42a863d152d) (w 0x16ec2de85390a1e 0x6542ba4bd389d6 0x2f4c4f9885097ab 0x8f45778ba90bee)) (q (w 0xd741b481f10f46 0x213440f858d103e 0x1a1c4284bd39796 0x2f5e2d884df09d6) (w 0x207a5ecc04d0799 0xf842a84bdb8b1a 0x16cc2ba8573038a 0x15da5eec5b50b62))))))))) (q (q (q (q (q (q (q (q (w 0x153c2a681c507c2 0x16c42d98bdd0c0e 0x163c3e14bdd8b6a 0x163440f8bdd17bf) (w 0x2edc41c4be18afe 0x16d42d98b0317c7 0x65448b4be58b2e 0x2ad61ca8ab497cf)) (q (w 0x6dc08980bb0441 0x99414d891701d2 0x2f945e94be980ba 0x2f8e25e8be297a7) (w 0x207a5e9cbd3105a 0x153a5f2c065098a 0x255414d4beb8b32 0x1f0c0bc82630386))) (q (q (w 0x37c1af8289051a 0xd8c31a8367047a 0xd745e987db063e 0x25565e5884d17c2) (w 0x16d42d981cd1609 0x15d402c8572839b 0xa62582c5b50b66 0x18cc1454bcb832a)) (q (w 0x7243e181bd02f2 0x15fc3ed823d032a 0x120c319862297c3 0x2c145f0857d0796) (w 0x10142d985b70016 0x1c125f0c7db0b6a 0x25bc14686230166 0x2f8431985b50b6e)))) (q (q (q (w 0x2f4c3ed835d06c6 0x18f41a440b392aa 0x2ce0f881ed0166 0x2ec06c86490ee9) (w 0x2f860b5871692df 0x7c40f6868d0691 0xf2c5e5857c97db 0x20e25e5c5b50b66)) (q (w 0x2a5c2878bcb15b2 0x2554416831f17da 0x2cc30b836904c6 0x73425a8bcc92ab) (w 0x16cc06e82890226 0x185c4e185b503da 0x9bc4aa870506ba 0xd9c5e987db0166))) (q (q (w 0xf9c1e6436786c6 0x73448f85750afa 0x1c141b380dd0512 0x2cc30b826f12aa) (w 0x7b42d98bd30fb6 0xd741b185b50802 0xd9e06e89de8167 0x15540c485a50a99)) (q (w 0x2cc2da85b10c66 0x16dc317868287cf 0xe941f349558b62 0xfec26184bd0982) (w 0xd9e1ae836306ce 0xf9e41688851071 0xf9a442c4c917a1 0x2ec06f882d09ee))))) (q (q (q (q (w 0x185c345828d0eea 0x37c4b7882c87cf 0x2f2e2878ad892df 0x181434b855d0531) (w 0x2f2c54b4bcd8c9e 0x98c235831f179a 0xd8c1f3896f051a 0xd9c41c80b31086)) (q (w 0xd741b4895510a2 0x1f0c0ce829887cf 0x98c1f3882d06be 0x20e418f896f051a) (w 0xd744aa885106ce 0xd8c1b480b31086 0x10042968a9686c7 0x18cc1b14367880a))) (q (q (w 0xf9e312868286c7 0xd9a5e5c19d122d 0x11ac30988550c6e 0x130c416881f1072) (w 0x1a8a1b3c4c70992 0x14e442a850f0c7e 0x16cc2db8ba90b9a 0x130440f8bd715de)) (q (w 0x2f8c4168bb7150e 0xfec0f887a3047a 0xd741b484050802 0xd8c3ed80b31086) (w 0x210c1b4836686c7 0x16041b146138166 0x2cc4218613109a 0xd8e23285408167)))) (q (q (q (w 0x16c41cf86310a99 0x16dc1f346138b6a 0x13b42a043e78b62 0x7025e9c159179b) (w 0x148429c4bd7833a 0x13ac5d9848e97c7 0x124413b86749767 0x2ecc493846d0ca2)) (q (w 0x14e422f845d08ae 0x1adc27586ad0a1e 0x169c2d985b71767 0x6f40be8851100a) (w 0x18ac0ce87db105a 0x181c31986310c4e 0x1f0c2c280b3047a 0x190c1f585a497db))) (q (q (w 0x191c42643eb8ab2 0x5e42a7855507d6 0x16142da85b1037a 0x14844dd43eb8f86) (w 0x2fb40ce83ea97df 0x2fba1f5c7c3047a 0x18fc2964bed8b9a 0x2fb442a86a50c22)) (q (w 0x101420085b30b6e 0xc3c283868097df 0x2fbc42889f30c56 0x16c420283fb0b6e) (w 0x2fc606387f897df 0x2fbe1f580b317dd 0x153c2aa839f0b49 0x2fce31885b50b62)))))) (q (q (q (q (q (w 0x2fcc0bc85851551 0x1f0c2ac823d17de 0x167e2cf86129553 0x22fa5f7cba71071) (w 0x167c40f4bf38b7a 0x10141fd85071752 0x16c434085cd0b0a 0x27cc18786270b6e)) (q (w 0x1f0c11e8bed10a2 0x1a922cfcaa907d6 0x167c42a8bed8c6e 0x16cc2db83eb1552) (w 0x1acc5f643eb8166 0xf9e35a83e68b3f 0x207a554c6070a9d 0x31c41684c513b2))) (q (q (w 0xb4418787750ff2 0x1844303850f0d06 0x2c2c2d886b11596 0xfec202840104be) (w 0x16dc2d980b307d6 0x26a435889548d07 0x184a4aac1ed10a2 0x20b440f86138b46)) (q (w 0x1f6a432c86510e6 0x22fc1af82691742 0x13ac271866f105a 0x219429c80ef01ee) (w 0x146c0d988050b4e 0x16ec2de85d10b9e 0x167c42685f71146 0x2c2c23285b70b66)))) (q (q (q (w 0x21961fd84050802 0x2b344ecc4c1103d 0x1ab4287815517db 0x2fd62d985b70c7e) (w 0x2c2c5fa88651071 0x8f41fd84050802 0x21342c083eb04be 0x16dc2d980b30b3e)) (q (w 0x255434187da90cb 0x228a341c86510a2 0x2c2c11e886588ca 0xfec202840104be) (w 0x1a0c42a83eb0b9a 0x10141fd850697eb 0xc3c2db85b10d02 0x213431286b507ce))) (q (q (w 0x2134263885117ea 0xebc1ec43e797ea 0x17342c18b3497eb 0x207c25f8bee966b) (w 0x219225fc5cd166a 0x215425f884d0b9a 0x100412f8b0b0d06 0x8f41f583fb080a)) (q (w 0x184c41643e787ce 0xf9c2ca884287d7 0x16d42d9809d097f 0x1a92309c3e71086) (w 0xcd40b346838c7a 0x7c43d18aee90cb 0x155401983a495df 0x16c41fd86330512))))) (q (q (q (q (w 0x2c1448f4b358b6a 0x153430381cc960b 0x7362da85b10aa2 0x2f761f38bdd1085) (w 0x1532581cb03103d 0x79c5b2c54f16ca 0x15d430385b50b62 0x153c3038b0497df)) (q (w 0x2c160ca81bd02f2 0x163c40f8bdd0f85 0x210c04e884d0b1a 0x2762d985b507ce) (w 0x15dc2b981c51551 0x207c23183d9074e 0x16cc0e6839517ba 0xf9c42185b50b62))) (q (q (w 0x1014200825f1616 0x2c120e2c09d07f6 0x16d43e185b103da 0x8f404e81c517de) (w 0xf9c42185b50b66 0x11cc302409d84ea 0x10e437a816d0d92 0x18c13c82ed05b6)) (q (w 0xcd429241c5836e 0x11cc05382950536 0x73632788050b4e 0x59c5ad83350c1d) (w 0x22243398415039a 0x99440285a704ee 0x5ac30241cd8c9e 0x155c3788473052b)))) (q (q (q (w 0x5f40e6827b05b6 0x193c0e281c302f6 0x27cc40f8851086a 0x169c0cb819b0b2e) (w 0x1f0c2bf8843100a 0xcec43241c584ca 0xa64455817b02fa 0x20142d381c5037a)) (q (w 0x71613287c30afe 0x155c37880ad0529 0x5f402f833b066a 0x70414e829902f6) (w 0x1812056c265037a 0x1bc4364816b0152 0x9e417682db0dea 0x25440db80630442))) (q (q (w 0x193c05681970336 0xf0440f89f310a2 0x2a1c320857d074e 0xfec2d9823d038a) (w 0x16d42d384050802 0x1f0c2bf8843100a 0xdb4341885504ca 0x2cc2d985b706ea)) (q (w 0x5ae04e83e71086 0x207c05686911751 0x20142d382990b2e 0x716132857f1086) (w 0x9840b2833d17d1 0x5ac0f681e70f86 0xa560748b32839b 0x19042be83a712a1))))))) (q (q (q (q (q (q (w 0x16cc34e8a870a4b 0x16d4202840107f6 0x2744218597103e 0x7363e181cd07ce) (w 0x1743378b450225 0x2bbc4a885f70a72 0x21442cb881f1582 0x269c565850f074e)) (q (w 0x73442a863d0d5a 0x79c11e826102ca 0x7b43d185b30b6e 0x210c05985b503e2) (w 0x1f0c04e857f07ce 0x1ab442a416b82d6 0x1a4606b8112839b 0x2ecc3ba80db1059))) (q (q (w 0x2b2c13d885105de 0x44c42a80bb0d4a 0x169c2d985b7038a 0x6f40be8265100a) (w 0x193c05641c58afe 0x1a0c4f9885510a2 0x207c0e2837506da 0x12c13081650b2e)) (q (w 0x15ac25f891f00aa 0x8f43e1816b032a 0x7b42d985b703ce 0x210c05988050b4e) (w 0x2b604e857f07ce 0x2b2a0b5c0ef094d 0x166405641c58c7a 0x2761f38843013a)))) (q (q (q (w 0x215431e852d0d59 0x10042d985b70d3a 0x1c12056c49b080a 0x20e225fc0d101ba) (w 0x210c056c0b3015a 0x344089456b87ce 0x9841c7816501f2 0x2f442aa85990322)) (q (w 0xf6402e83950c66 0x79c2428aef07ba 0x16d42d881ed0f46 0x2743ed82a5074e) (w 0x207c309884d0b1a 0xf9c421856b0782 0x1a0e34188548c27 0x184c432c4bd1059))) (q (q (w 0xf2c056456b8ad6 0x2b61f388430ad6 0x1d5a2b5c055123d 0x44c0e0816517ca) (w 0x15fc3e180550096 0x15cc0ca81c9123e 0x16d40f685b30afa 0x2b41f38843047a)) (q (w 0x2743ed80df054a 0x237632788dc8c27 0x215416889a90eea 0x185c31e828d0d16) (w 0xa9431a80df0c26 0x210c0f6809d0fb6 0x193c2b8461387ce 0x21422b8c2d11352))))) (q (q (q (q (w 0x124432484df0d12 0x11ac2b8828d0176 0x1a2c42a88390eea 0x181c30b863d0c82) (w 0xa942d881ed0b6e 0x18bc28386888c93 0x10141fd85b710a2 0x130459a49f38b62)) (q (w 0xa944f9896f1072 0x8f42bf81bd02f2 0x6542b981c90f86 0x184c41686490afa) (w 0x16d42d983e71086 0x2743ed80d9015a 0xdc42b8868292df 0x16dc06c877512de))) (q (q (w 0x2743ed80b303da 0x20b41f388430b66 0xdbc14440b38c26 0x6f40bc80b30226) (w 0x154025857f0f86 0x15cc0ca81c9123e 0x1f6c15286490afa 0x16d40f685b3013a)) (q (w 0x2b41f38843047a 0x2142025c613105a 0x16c418b409d85d2 0x25c414c40ad8b6a) (w 0x72606c87748167 0x2b218bc143053d 0x128c14f40ad8c66 0xf9e19487ee86df)))) (q (q (q (w 0x55c309c4eb0a81 0xb4c16f84388c93 0x247e43688608d07 0x23924b7c6330fb5) (w 0x1a24b8c19d14a6 0x3dc4d940698d9e 0x56c0e443b7876e 0x1b3e06787048393)) (q (w 0x12c3f7823d06ad 0x27ce0ab87ee9367 0x12c4f983e71365 0xf9e36f86f08097) (w 0x26ce32884e70ce1 0xa624f9c0f510e5 0xd5a529c19d14a6 0x185c1454aa9829e))) (q (q (w 0xdbc0594ac18c0e 0xdbe0ce832b12e2 0x19ca577c4390e71 0x131c4424b058c9e) (w 0x5843ba48858c4e 0x2cce18387749617 0x22142ca83671085 0x21521b3c8850c8e)) (q (w 0xcc459546478a42 0x2d16168827a910b 0x9e25adc0ad0f85 0x175c34a4bb384ce) (w 0x139c5444bdd8a3a 0x2f963648a8489cf 0x1b125f7c4ed0ee9 0xa745fbc6f10336)))))) (q (q (q (q (q (w 0x29c63208a7097f3 0x210a5fdc62b0d11 0x17543784bfd833a 0x3006327898097ff) (w 0x300e0c486330aa9 0x30162fa81fb0be1 0x1502603c4150be1 0x90c45f4c0989d2)) (q (w 0x1552605c2df05a6 0xe542da85b10c56 0x300e1ca8c02981b 0x17c2372c6ed0dc9) (w 0x1bb62dd8671081a 0x692607c6411085 0x1bb445f46e58dca 0xcbc19286f49823))) (q (q (w 0x149c07a88f29827 0x1c1413189a28a4f 0xf741d78842982b 0xfa41f18550982f) (w 0x1d42bd870487c7 0x50c1aa43e980da 0x21342c98b5a9833 0x21525adc57f06ce)) (q (w 0x11843ab4c1b8d3a 0x307e06c891a983b 0x2604610c5f90ac9 0x10bc45f4c238b9a) (w 0xa5c5c389a6984b 0x7c43d181e7032a 0x21f43f14b878b6a 0x1fbc3f1c51b01ea)))) (q (q (q (w 0x6745c38842984f 0x3d45ab887d0536 0x30a660d8b878a36 0x20b45c6c0f51719) (w 0x309c61487c306be 0x2e1c3e14c278fb6 0x3d45ab4b879836 0x269c2328c169853)) (q (w 0x2045ec8757103e 0x6540e8805d00f6 0x7c43d181e71852 0x126c02585b50802) (w 0x1f8c3f782af1836 0x99413c8179170e 0x14b430847a3984e 0x2f6620284010b66))) (q (q (w 0xb441778b0b06ed 0x2f6435888510f46 0x1f8c3f78bb7055e 0x309c60d849b0096) (w 0x2c4c37847a3970e 0xede0d183b69617 0x2e1e10d82230ac9 0x2d3a3d1c51b0f45)) (q (w 0x305e3f78bd98652 0xd4c48b81b504f1 0x12f401583a49837 0xdda613c3fb0226) (w 0x12c0a781591666 0x25ea49fc93f054a 0x20b43ba8b3382a6 0xddc25e83071857))))) (q (q (q (q (w 0x12c49f875702ca 0x30b615287a31072 0xccc19c814117f1 0x99440285a70182) (w 0x1f0c3d1883910ca 0x1e8c41c8bed0fb6 0x15f25f6c31f185a 0x18fc3568843096e)) (q (w 0xa5414e8855033a 0x16cc2db80e90ad6 0x12de3e185b503da 0x9e40be817b17d9) (w 0x30b43ed82650ff2 0x15ae3e18c17063e 0xddc4d48c0316d5 0x20b449f875702ca))) (q (q (w 0x16d42d881ed06be 0x15ac157831f0096 0x13b4416493f982e 0x1d5a4d4c53d0eea) (w 0x207c5f6c07b16ee 0x53c260811317f3 0x59458c4c038176 0x130440f84610eae)) (q (w 0x2ec1578c030a7e 0x65403a81d09633 0x3ec07c829d0e0a 0x5e458c804b01d2) (w 0x20e413287f904f2 0x305c2b582af0f46 0x305a2b5c93f0fb6 0x1494421493f985a)))) (q (q (q (w 0x16d42d98195033a 0x19d2292c7a31072 0x21544aa8b1989d6 0x255614c80b30bfa) (w 0xf2c0b284bf0225 0x194320857d0eae 0x674292884300ba 0x16d42d98955032a)) (q (w 0x130440f82a50ad6 0x20b43d18839182e 0x25563d18839097a 0x3e414d84bf1829) (w 0x20e44aa80e901f6 0x305c152856b0f46 0x42434f49558f86 0x25ec3ba469f8096))) (q (q (w 0x1d5a601c14f02c2 0x2344bd89ed02b2 0x36425f869f0eea 0x79c1f4811301ba) (w 0x300c152804b07f6 0x1a8a416c35f105a 0x61c14484b106c2 0xd2425f87050c7e)) (q (w 0x255441680fb01f2 0x16cc2db82a5127e 0x1e8c41c81f103da 0x10f440f493f982e) (w 0x19042be83a70782 0x9e40ca8843036e 0x16cc13289171796 0x10f63d188390b6a)))))))) (q (q (q (q (q (q (q (w 0x10f24aac4c1184d 0x24fc3ed87c30ad6 0x13045fc81d0887b 0x245c13c819502f2) (w 0x1e8c41c804b04ca 0xabc49f87db0ad6 0x26a221ecc17087a 0x15ae06f80d90392)) (q (w 0x7e411f84eb1441 0x169c1ab897b0a7a 0x6e4491493f8f86 0x248e19487c30a4a) (w 0x248c3c98157127d 0x207c4328329087a 0x248e3d188390982 0x10f4168856b1601))) (q (q (w 0x28d22b5c7db1246 0x16c42db860d08d2 0x1e8c26088389247 0x1a2426f8ac4927f) (w 0xb442d885b70c56 0x15ac21e82e310a2 0x15ac49f881e8ad7 0x364615456b8fde)) (q (w 0x14940df49a981be 0x300c51ac11300ba 0xa9414481790f86 0x130440f843d05a2) (w 0x1e8c41c856b1352 0x26a63d1883910ca 0x20b64d4882d0ad5 0x3e425f89df0e09)))) (q (q (q (w 0x20e4152882d01f6 0x15ac21e82d10f46 0x215419d86c2905b 0x214417a86b10dfa) (w 0x214237ec34b0b4e 0x1dd428382ef17f6 0x16c420283fb0b6e 0x8042fb49a985a2)) (q (w 0x13b437e824713bf 0xdf415d845f0a72 0x10f4168804b063e 0x1bf65d7856b1806) (w 0xe9c38d848d1611 0x6dc320857d0442 0x2f2c0ca85251086 0x24fc40f86fd122e))) (q (q (w 0x20142da85a70b66 0x20b43ed87a31072 0x1e8c41c87c310ca 0xa6c18f84b68dfb) (w 0x2fbc29c44b781d2 0x1d5c3828461019e 0x5e40e8807b00da 0x12c05d80270442)) (q (w 0x9c5f68112804f 0x245c0ca84c1103e 0x12c6018377063e 0xb443d182af1072) (w 0x1bf441687db087a 0x1e8c41c88650ad6 0xc7c6018376804f 0x10f4168804b0536))))) (q (q (q (q (w 0x3a42b586fd055e 0x20b43ed802704ca 0x9e3d1883910ca 0x141c1aa86890139) (w 0x72414182850eea 0x10141fd85b701b2 0x191a04ec4850b62 0x11fc13786230c7e)) (q (w 0x1e8c41c85b50b6e 0x303424a4283804e 0xa6c14c8041177a 0x1f6c40282630502) (w 0x49426f801715fe 0x1f6c31786890a0e 0x12141fd85b70b62 0x2ff414c4281880a))) (q (q (w 0x188c25c82630796 0x1e8c41c85b50b6e 0x2852142c0270a1e 0x123c1cc80cb177a) (w 0x20142348923087b 0x1a24283812509be 0x16dc2d887db0c5e 0x15ae202848507f6)) (q (w 0x6fc30183d5091d 0x5e40ce89710532 0x190414888551086 0x15ac14286170c7e) (w 0xa0c14087050072 0x16dc317868909be 0x27449f881f0b62 0x1f6c3d188390652)))) (q (q (q (w 0x181c29081cc8503 0x16cc2db82830686 0x9c28781f103da 0x14940328756839b) (w 0x98c09d8299010a 0x16d42db8623021e 0x15ae3108afe821f 0x15ac087861715fd)) (q (w 0x27449f881f12de 0x121420285050652 0x1fbc3ed828107f6 0x10f4248409d8f86) (w 0x674607410f900a 0x180c2348299050a 0x1c1401c896f021e 0x207c09281cd013a))) (q (q (w 0x1e8c41c8329127e 0x1f6c140885109d6 0x2d2204ec7c30fde 0x214404e877505d2) (w 0x1fbc19487c30502 0x43c0208298813b 0x19d44b085fd10f2 0x14cc3ba831510a2)) (q (w 0x9c168835502b6 0x44a087c3290fb6 0x149402e81b91552 0x736194893f103e) (w 0x9ac02f806317c9 0xa640df81bd04d2 0x169c1448179039a 0xca449f881f100a)))))) (q (q (q (q (q (w 0x13b45df84948503 0x12fc0e487750072 0x27414080bb01b2 0x1f6c49f881f021e) (w 0x1fbc3e188050b4e 0x43e31084b8813b 0x92a0e4c0d70d9d 0x180c497424b82ba)) (q (w 0xf2c2be4281838e 0x73442181c90c82 0xca448b8bcb032a 0x9d41408775056e) (w 0x16d42d987ef013a 0xd9c3e187a31072 0x1c1402684b8813b 0xa3414186170c42))) (q (q (w 0x36408989c30c66 0x1e8c41c8161060e 0x73615280270a1e 0x53c0b28c1d0a81) (w 0x16cc2db8a488507 0x9c28787a31072 0x10f60138647050b 0x15ae25f88c10e09)) (q (w 0x169c24a8153177d 0x28d22dbc4ed100a 0x15ac01c85b70176 0x18cc59a81790322) (w 0x207c14182a5090a 0x15ae3ba84ed127e 0x15c41b08bc510a9 0x7343ba843d0ad6)))) (q (q (q (w 0x143c3d1883903da 0x73604e87c3004e 0x19041b28521152d 0x207c292884317d2) (w 0xc7c49f89171796 0x9c28787a31072 0x1f6c3e18161087a 0x9ea04ec09d039a)) (q (w 0x1dd4063843d9352 0x7343ed8265013a 0x1e8c41c8865090a 0x21541a18284813b) (w 0x9c0f881ed0a42 0xfa61f48112839b 0x734157816101b2 0xc7c5f34525813a))) (q (q (w 0xb440bc837703a2 0x1b4132827b0442 0xabc02580bb0392 0x73c2aa456b82c2) (w 0xe9c25c860717a2 0x1c14230847f07ba 0x1d403d806d0eae 0x15ac4aa811300ba)) (q (w 0x130440f85250fb6 0x20e42da85b102c2 0x1214013850f0f46 0x73e04e81cd055e) (w 0x1a7c5df89ed1419 0x20142d384c1103e 0xabc3d188390096 0x13b405d8495013a))))) (q (q (q (q (w 0x12fc01c81cd0eea 0x79c1fd80dd011a 0xfa20f3c107039e 0x79c260881f0506) (w 0x73415787a31072 0x73c3ba84ed013a 0x1214132843c813b 0x1dd404e87db018e)) (q (w 0x1e8c41c8865039e 0x1b142dd8716813b 0x12dc0cd867104d6 0x169c3e1829f10f2) (w 0x147c28a80e9100a 0x13ac142831f002e 0x73442a86b110a2 0x9c28785211462))) (q (q (w 0x27407d80f90e0a 0xfec20087a31072 0x72409b41cf880a 0xdac1b081f11586) (w 0x3e4382850f1462 0x10141fd840101f6 0x148442a8285039a 0x9c3d18839013a)) (q (w 0x119405087568393 0x1dd40a9854108a2 0x14140e780750392 0x25c025848509d6) (w 0x2144142836b03da 0x1c142878a310d62 0xfec20080fb01f2 0x9c2908855080a)))) (q (q (q (w 0x1e8c41c809d039a 0x9e3d1883910ca 0x2761b3884d17be 0x27620e4c7e31071) (w 0x1b120e6c02716b6 0x13040e441cf8192 0x210c5dd8b5e83cf 0x6540f3881f0b0e)) (q (w 0xca40e687db122e 0x10042d9809d0392 0x2134013857f0b6a 0x163c013409d86ce) (w 0x307a0e4c367109a 0x15ac5c741cd86ce 0x12140b081cd0fb6 0x7243e182af06ce))) (q (q (w 0x2b204ec09d0fde 0x7243e180270afe 0x1dd449787da815b 0x20e404e80ad08d6) (w 0x164c5818842813b 0x21342da85b30b12 0x2b6013857f06ce 0xd9c42684c117b5)) (q (w 0x129a04ec09d004e 0x11ac04e80e90a36 0x12c1548aba839b 0x1c1403a80270afe) (w 0x1f0c04e80fb01f2 0x79e0e68839015a 0x2740f6c0e915f9 0x2ae20f3c1e70fb6))))))) (q (q (q (q (q (q (w 0x1d40f387ef055e 0x3ec07c87c30e0a 0x2740e68839015a 0xfac013857f0096) (w 0x21345ed81c90f86 0x17d2013c02706ce 0x10b42fa404b8866 0x3dc365409d886e)) (q (w 0x72621989ba815b 0x2d9a0e6cb830949 0x193434a41e78612 0x194c33941f18d12) (w 0xa1611e837c8507 0x6fa1b3c32b0d2d 0xdae0ce8bd712b6 0x7021f4c1f90bed))) (q (q (w 0x1bfa1f5c1bf12b6 0x7e40efc2f503be 0x10062ad860487f7 0x101612385c10be1) (w 0x181221ec24d1411 0x196c58642bf857e 0x10cc20285f4896f 0x12fe00c8a76880b)) (q (w 0x149600c801f0385 0x156e2d785ad0c09 0x10ae21584330be1 0x8822b5c6571475) (w 0x175434d457182fa 0x9940bd85568b4f 0x195c15d86988aaf 0xea41d78be08b63)))) (q (q (q (w 0x16d60b486048b67 0x16de12382410de1 0x1bc2323c2db1765 0xf7a34cc323065a) (w 0x18ac44d469f836e 0x15c606485708d9f 0x19c237ec4130ced 0xa9414446ff8bfa)) (q (w 0x1c6e20985f68e0b 0xfca3abc02d16a9 0x159238dca030e36 0x1740e04775833e) (w 0x5ec175827e8f47 0x1f6e07784a88f87 0xa6c0ce86930f1d 0x13ac2484693853a))) (q (q (w 0x1a3c2e685b48f1f 0x1a3e0778a148b6b 0x17da3f7c5c50325 0x9c4354805849a) (w 0x7ce01381f2903f 0xc0a3c4c0270f11 0x9c1884303804e 0x20b601389068623)) (q (w 0x26b241cc02712bd 0x9c3c64843804e 0xb2e01382ca8f1b 0x242a426c02713e1) (w 0x9c4504851804e 0x26013800890ab 0x2312432c0271299 0x9c500486b804e))))) (q (q (q (q (w 0x3e013800e9143 0x2bc2009c0270025 0x9c57348c1804e 0x241e0138b6e918b) (w 0x253a45ac0271169 0x9a43024027804e 0xafe13482be9217 0x602491ca45109d)) (q (w 0x9042fb493f83fe 0x6f24a6c5f10bb6 0x194c485494f927e 0x255600487689217) (w 0x2cb24adc3270de9 0x1c5439b819d11f6 0xec0e048fb909e 0xbce36182f292bf))) (q (q (w 0x207a4b7c333117d 0xdfc1c08971860a 0x20e440f837a9353 0x26a64d4825504b6) (w 0x25524d6c65305e5 0x207a4aac013001e 0x27661bd838104b6 0x27b60ba817116a1)) (q (w 0x27c600480130e45 0x280640f88b506fd 0x1ac44ec830d05fa 0x22d440f8378942b) (w 0xc243fe8a99069e 0x28c615786b10c5e 0x19da459c6071165 0x17f413c4a3585c6)))) (q (q (q (w 0x29de2cc8b2e9477 0x9e45d081f706a5 0xb4c16f86f4952f 0x2ae617487629553) (w 0x184251dca3b0ce9 0xb441aa4abb8b96 0x18cc0c48a7695cf 0xbec1858a0095e3)) (q (w 0xabc50a49d993b2 0x2bfe5a2837a9403 0x23fc4c1844b0a59 0x2c2627e8a289607) (w 0x24009800f0029 0x2cbe209839a961b 0x28fa4f8c00f13e1 0x13b43bd4a3f819e))) (q (q (w 0xc9c1218356966b 0x2d4610d81a4968b 0x1ff42d188b503b1 0x1b40e84b558312) (w 0xe645e34b5b834e 0x249e1c2892696bf 0xec4254803b07b5 0x2dbe0ff85f696cf)) (q (w 0xf62373c6e70e2d 0x9942ad440d881a 0x111e22385789707 0x26ba01bc0370aa1) (w 0x2efe00c8bb38042 0x88c179c20105e5 0x278e28789e2978b 0x192a5e3cb5f0925)))))) (q (q (q (q (q (w 0x61448a464b8b36 0x2f6e0ae871c97a3 0x2702477c51b11dd 0x17344dc49c1862a) (w 0x2f7e2e281f29373 0x7ca5f2c4ed15f1 0x214438c89cb122a 0x1c660ea81d9044e)) (q (w 0x172248ac16306ed 0x153a107c20f083a 0xc441444be99746 0x1b145e0431181b2) (w 0xc04184880297db 0xc0614786170512 0x1c660c488d10e31 0x2e8a401c1f70be5))) (q (q (w 0xce2a9854f0066 0x15921f6c3ed0f11 0x2fca5d1c5d10342 0x172c51b4bef8b76) (w 0x233631288cc946f 0x2fce3b2830f0f95 0x20b25fcc4d316e5 0x9b40f94bfb874a)) (q (w 0x300e26b850697fb 0x2c3e58789cb0065 0xd1a606c5cb0aed 0x8c46a4c0f872a) (w 0x305e05d8994982b 0x22fa0d8c2270361 0x2c4c34c42278ba6 0x7360e685388d33)))) (q (q (q (w 0xe0249ac5a11269 0x2762589c1611086 0x68c5bd49d982c2 0x30361d38c0c96f7) (w 0x27320aec15d1021 0xc844ad49cd8b46 0x22361d7888c8643 0x2b8a4adc1fd03bd)) (q (w 0x2bec5e3486f90de 0x307615a864a978f 0x2c2260fc5a11199 0x17345134b098a06) (w 0x30ae26487b8984f 0x129a2abc17d0aad 0x8a44354c2d81ea 0x30c602983cc985f))) (q (q (w 0x207a619c46113ad 0x30de3538c35869e 0x1a9261cc30f1135 0x1d84426881f0bbe) (w 0x196c186830f0ee2 0x30f649787629877 0x23fa61fc31f1795 0x310632d86a50896)) (q (w 0x2d7a1e9c3d3154d 0x81c40f4b5f870a 0x58446d88ad06f6 0x172c5134c43861e) (w 0x311e1048192988b 0x14e203bc0770d21 0x1fbc2a9469188ae 0x15e23f7c62b0a9a))))) (q (q (q (q (w 0x163c3dc4c4980aa 0x234445a81d69897 0x313e2c787c8989b 0x30d442685df0389) (w 0x23fc26b8b0298a3 0x18ac31e8c351136 0x1e4404088d089af 0x2c0e2c787b091a3)) (q (w 0x2f4445a802703a5 0x314e2a387fd0312 0x1efa468c2af11a1 0x9c6264c558b1e) (w 0x179262bc2af0102 0x170c4564c59845a 0x24007872498b7 0x16043eb4c5d8026))) (q (q (w 0xa8c0c48b0e98bf 0x2d94104854e961f 0x30360ca8c0c98c3 0x2aa22f2c5e51305) (w 0x17541134c638d92 0x197e32f8bde844f 0x2f7e2e185030d01 0x1a1a632c55704f1)) (q (w 0x197e18186850cbe 0x1fba2f2cc410bc9 0x16445d44c67874a 0x1a6a635c24d18d3) (w 0x90c5544c6d8662 0x31c60bd827898df 0x48a4b6c0d712d9 0x36c5ac4c7389b6)))) (q (q (q (w 0x1eb629487ac96b3 0x10f22a5c6330a95 0x18ac5ef443d8b1e 0x23f61c488fc97bf) (w 0x1afa065cafb0195 0x16245eb46bf870a 0x1a657d806897af 0x2d525decafb1779)) (q (w 0xa8c4d44b558546 0x276615789d89353 0x315a61dc6b11875 0x148457a4c578b3a) (w 0x197e315865e98eb 0x310a1c5c38b0b65 0x16a45f745b38d62 0x310e2cc8c5297df))) (q (q (w 0x85a587c633161d 0xe1438d42178342 0x1c6e47e8868870b 0x34a434c80f11f5) (w 0x2b6a069c62f062a 0x394144862f0a02 0xbbc5e148fb862a 0xe2e2d6838a95b7)) (q (w 0xe125e1c2a31885 0x16a458843859412 0xc5406c88b29413 0x310e0ad83589623) (w 0x2eb622d80631759 0xf6a340c41b0d01 0x2eb62c883d9175a 0x2f32577caef0bb5)))))))))) (q (q (q (w 0x177455e4c5382b6 0x10e263bc5470b2a 0x212263cc2490486 0x312a63dc7c90b12) (w 0x303434d4c4b8b1a 0x303628c89110166 0x2e82477c4df11dd 0x2a220eec1dd05a6)) (q (w 0x160440d4a898736 0x13ec27f89f098fb 0x3206628889a98ff 0x21ae1be825910d5) (w 0x343b085010e4d 0x280a641c011000e 0x73629c81cd08e2 0x31be1aa8c6f06ad))) (q (q (w 0x38c09d4c859826 0x165c4754c87810a 0x10fc0504c898a8e 0x7fc0fb85f69917) (w 0xdec6178380991b 0x323e11481f2985f 0x192a5f5c54717d5 0x2c32648c2b10d6a)) (q (w 0x304a27dc4fb09fe 0xb9437a4c138492 0x304c1ac4c9385aa 0x195426a4c1386aa) (w 0x1bd2291c52308e2 0x2aa264ac2d905d6 0x304e6428c1303b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,515044718053547161499015979150),(19,1040433780048076967),(25,73753035303672658330419349),(26,73753182904654543158083784),(27,76170886807767536089759877),(37,468418347013824560),(52,2656412220204165152772),(59,7416419867934143463557),(78,57180980633648),(86,15089828501747421822980),(89,69825297104934),(101,1918587496001439842308),(105,1139511872942481555),(106,959366236768223379),(135,9076798001593164652694),(142,9224371956933029240979),(174,4362584081),(179,17614035677211269466238532514847277060),(180,27112816739),(181,51682885648403),(182,27381252195),(183,16913375373),(191,1315075283132653572),(192,1315079681447600132),(201,810742502202318980),(207,2150190453584585897409895756611588),(210,10847144907794660253702),(215,4362567728),(216,126455716831366),(226,9408979019154983493822),(227,382841706011574301),(228,572025878461669447),(230,67797240113035619367955423057488134150),(231,119989023840511190087385094),(238,163427732407193452979226296326),(239,307041168638452088749129302044),(243,1139514621720789020),(246,10133970997),(248,626471413061253009550160543838),(249,102266259734690),(263,138554371514557),(264,8744747577974843482260),(267,57181517258799),(270,3355828239),(272,3557064724),(275,314470321581096005162735452204),(280,6198808617042892357664),(293,35738288988177),(313,12081062043),(320,46733606690845),(321,68726724984891),(322,9445602264933595349041),(324,846777897163456660),(329,633901771793477300343650123924),(330,10134478898),(336,562996686222671901),(341,896291649373208649),(351,53881573187643),(355,9298023808193998979227),(357,105015844151461),(358,9445881518899099820187),(363,68723839295520),(366,68725651234845),(377,269902967459890680502558244892),(384,5192928284428424274104244937982100),(385,1139514621251829917),(392,6789217066326187851933),(393,9445872477612233072813),(395,52230963380257),(396,6308945990),(400,1819512527936544812),(418,17047224511),(419,127556503502957),(423,140204712665261),(431,117110941851817),(433,6174277649),(435,69827176546369),(437,88255422218534613013299204),(439,4685941425714160476201),(449,80273342496835),(450,15053011587991498956848),(451,6308945987),(453,3652860698394811244615),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(461,1459208065542299652),(462,1459212463857246212),(465,77682892848727232232439986),(466,954875284611965060),(475,57181517570055),(476,12027664488512367419398),(477,12027736546106405347334),(478,12027736550504854511622),(479,9408884439714182586569),(486,963883583378350214),(487,1035941177416278150),(489,4990064567963310287404148496597126),(497,1062960026334036105),(499,1319612968828518444),(500,486445939729866797),(501,88255421988844984502124548),(502,76171514132194375289446569),(505,15053020595190753755202),(507,923326993851793540),(509,307041168638452088749330645020),(510,932334193106534532),(512,4501505510174121058354),(513,986377388634980484),(514,901257829137447992368564854825),(515,119860593524899),(518,3837341644433029382212),(530,990898033041580186),(533,59380607868999),(538,69824827482185),(540,1842030525603495980),(542,66527634661417),(547,609136625549358436973267959942),(548,1099005867595505828),(570,1751951388109856789),(571,6789163015433138372743),(577,981902380739747986),(581,4501446953482488004629),(603,1148557007965921437),(607,468396903785209861),(615,6107586640),(617,57179973738535),(619,633902378470208083829892546722),(627,68725584339012),(634,68725181653069),(637,9335047913926496059420),(644,138553297895580),(645,1134992877668769808),(646,51682751291421),(657,572007736318550042),(658,468400752277233669),(659,8523538497),(663,139652943691981),(674,15053034108739421585474),(677,1153060607123431581),(680,129757942939812),(683,2576128482901506729126833940480006),(685,7181320242),(693,8523595835),(694,16710811732),(695,69827377684545),(696,46732801286149),(699,1071984270166769830),(701,12148088979),(719,9408965514403885097150),(723,69825297104943),(728,69825297096763),(729,77078356151918331220476061),(730,14905541229739265114162),(731,1783483730447704105),(736,1639378441399271468),(739,9003029034199143522468),(740,138554371571884),(749,13503584176538181550126),(754,77380661434359820144066734),(755,139654017433774),(775,69827377741886),(776,1153061708313116862),(777,68725181644832),(797,136905774579798),(803,68723436593188),(804,68725181644865),(805,9445854496202427924649),(814,1153060607526084765),(815,9445872497402972487837),(818,74357940935341590908985522),(832,77380587633871627314897093),(833,15089914069593136472110),(835,1153060608667254972),(837,1098984424098644125),(839,5838979091),(840,6308986959),(841,123315119501573945978855446),(844,32038932580268223836233732),(846,1040471),(847,31435023117832311015792677),(852,108313439240333),(853,13825794191),(863,2804229396311381688324),(864,1751936540138848260),(865,1751958533056086060),(866,1787965337157812228),(867,136905037242564),(868,1823994134176776196),(869,1842008532686258180),(870,7748447747163028619411),(871,1148557007965921468),(873,3350793),(876,3350811),(878,3219749),(879,3252517),(881,3350821),(882,262474118076930293647676858374),(883,10884056434532395089986),(885,3350823),(886,563017031013433421),(887,14352044320389790793794),(888,1783483730447679532),(889,14499618272979467206722),(890,1819512527466643500),(891,6789122481387224588424),(893,3350833),(894,563000536124137532),(895,68726725247027),(897,3350845),(898,869298094323564692),(900,3252549),(901,3285317),(902,3318085),(904,3252551),(905,12876304794493026664514),(906,14942340130748496445506),(907,14610298737421724516418),(908,9335097437577800917128),(909,20771337580030681127413450389388836868),(910,50582434086929),(911,80273342496875),(912,20605184100368234344513846969725632540),(913,756685010740740136),(914,900800198816596040),(915,954843394345042004),(916,864771401797632064),(922,1134987379439861884),(925,1143994578694602878),(926,963850593599782998),(927,1035908187637710950),(929,617050328923709508),(930,657604719426961424),(934,37782953658532082641051652),(939,98967322140813),(943,76473745438468247414636692),(948,810728206269186100),(954,149741855825782718108185127149784916967428),(958,37480722203628425615786028),(960,631425591586668718407416283326),(962,15053020596840490975298),(964,9298280533713791295624),(966,77078355922229802220929184),(967,68725181661204),(969,4094124070),(971,4058752127208774099017),(973,40545916528959928319303275651009159238),(975,9408979018054733668509),(977,617050326775963686),(978,54432000286740),(980,1144032512986611838),(982,1148538315932745878),(987,5839003701),(993,238715522013962260),(999,1117012568181407864),(1005,47834259308563),(1009,712769),(1015,76473118397796776538341508),(1020,4026966036),(1022,106115422920873),(1024,8486403092793753395252),(1025,495455339618344997),(1026,486445939729899561),(1027,119989355976491107170304004),(1028,1035926878865449012),(1030,1116972980930379896),(1032,35738288914449),(1034,544994933439070225),(1039,1148524020670759074),(1046,9298258019017209512132),(1052,869298644079460514),(1057,869298643609600157),(1062,1139516821281816738),(1064,1139514621721690274),(1066,633883637795502616463772221585),(1070,4362567712),(1071,4362567709),(1072,463922444504809545),(1073,8523849822),(1074,633902376256405123706014400657),(1075,6383316631413488566420),(1076,41873237757875475241801892409981083687),(1077,42540427918928269018182463084981125265),(1078,69825297276990),(1079,1144051210053542062),(1080,468430990793293846),(1081,463922444504735766),(1082,1040509),(1083,69827176489022),(1084,8254898198),(1085,69825297104918),(1086,51682885394454),(1087,4161183766),(1088,5838979125),(1089,9445881522748330311893),(1090,69827377815617),(1091,495453140528291910),(1092,69827377725500),(1093,712771),(1094,56630687998025),(1095,954868682642350144),(1096,101712879157288),(1097,101709120962600),(1098,16710795336),(1099,110512998875188),(1100,98961684234292),(1101,9408979022452780179644),(1102,1148557007965921461),(1103,9076897086833086128283),(1104,869296994543485073),(1105,544996034964226096),(1106,1157494381789249600),(1107,105558754000960),(1108,74357498236005668642955430),(1109,5838782483),(1110,9445881522748867313852),(1111,69827176415297),(1112,81919253839900),(1113,1112492474403037332),(1114,869296994543542434),(1115,626473226744986175302556581920),(1116,900801844728102964),(1117,828750302299619351),(1118,1143996227424780340),(1119,262470492037476332793191841836),(1120,633883637721715640168799756436),(1121,9002970478057333629075),(1122,633883637721724649017456173201),(1123,1139538264241840292),(1124,1153060607593439420),(1125,8053768264),(1126,1148557009912398008),(1127,9445854497302006636713),(1128,1044941227764768840),(1129,8523571262),(1130,382843355748802580),(1131,69825901346878),(1132,572008835561537558),(1133,9445872482560236716189),(1134,69827377463325),(1135,35738154770464),(1136,35738288988192),(1137,62267059200504391397392520),(1138,69823350849574),(1139,9482747966750613733440),(1140,77380661164109754017374368),(1141,1044959372659728548),(1142,45633759518740),(1143,14831771713),(1144,887266306565939270),(1145,69825297129494),(1146,4362510374),(1147,8523358256),(1148,9445881522749001547998),(1149,1139527816062607517),(1150,32039670540121858879045636),(1151,9445881522749001416894),(1152,1099008067021586501),(1153,95668719894569),(1154,262470492258846274375257702404),(1155,633901773896676362166604251298),(1156,76171071437359852419358856),(1157,68726054076475),(1158,626473226745130336671731679280),(1159,4026966052),(1160,69824827506758),(1161,8523481120),(1162,58337681405931764137042065),(1163,4161183782),(1164,9002880403865561612461),(1165,614082944839132730715687534740),(1166,6174670913),(1167,4685936917166730846270),(1168,109413085282471),(1169,16912310364),(1170,7121298997547969544253),(1171,32039854985043498058162180),(1172,69827377856604),(1173,69823350874150),(1174,76473634987712128990462130),(1175,46734747541533),(1176,69825901010985),(1177,6174613536),(1178,1153058410314793129),(1179,6493974569610130817105),(1180,1148555905367113890),(1181,68727664451629),(1182,4686036011750219300924),(1183,1315111018065862660),(1184,127556503052325),(1185,414377898519330836),(1186,9445602263833211363488),(1187,8523579424),(1188,74357940935341591244529842),(1189,81919790981188),(1190,906210193905181372408134221865),(1191,722989930008403560089340133380),(1192,40136872370184),(1193,7047444454062500708488),(1194,981897982156111924),(1195,900812290625175584),(1196,57179504164932),(1197,307041168638452088749129244700),(1198,563009333223923732),(1199,3837138962656239214599),(1200,68725651431484),(1201,563000536661000252),(1202,9003056067342383816868),(1203,382843355278901268),(1204,9002839869819446468756),(1205,13422952529),(1206,8117414157133615865989),(1207,262470492037476332793527386156),(1208,9408708777335999340706),(1209,46734747738180),(1210,562996688168656916),(1211,46734747344916),(1212,9297861642866909659156),(1213,51682751021085),(1214,68725785665568),(1215,139652339048534),(1216,69827176489054),(1217,9445881522749001547966),(1218,712774),(1219,963856088406081621),(1220,3557081110),(1221,69823350931488),(1222,17047404639),(1223,47833453740054),(1224,4362469408),(1225,62870636653085369849487502),(1226,563000534983155732),(1227,139651399532625),(1228,9003002017000365522965),(1229,1144031964371345448),(1230,62267059200502742129950856),(1231,136904701427878),(1232,68725315903553),(1233,828761849185075333),(1234,66497856833787026402869393),(1235,631419243840446821342454792354),(1236,77380661164108104280064160),(1237,1153058410180960440),(1238,2535605765745018684318307206922268),(1239,57179504148488),(1240,66497856833789775383339156),(1241,68726725238869),(1242,495453140528185385),(1243,8523849815),(1244,572024779621326918),(1245,69827377872990),(1246,9076870067985174544455),(1247,9076838540034976899143),(1248,1139511872942538909),(1249,846777897163235461),(1250,1099002564899086405),(1251,1035944471051493460),(1252,5030646720144626139966433471561894),(1253,1022420481855627428),(1254,1148544912062750855),(1255,468414497984487432),(1256,1022418282630906004),(1257,8781690634858913120422),(1258,77380661420849018577494191),(1259,3837283095438514528273),(1260,9445881489758484709533),(1261,1143993478645424169),(1262,463918595878494230),(1263,468418345805676589),(1264,14362534021),(1265,9408965512751395758175),(1266,9408965512753543241791),(1267,5132053810960900509426757543903312),(1268,1134986279256465449),(1269,954842291477291049),(1270,101167217795220),(1271,900799095143538729),(1272,981897982156013608),(1273,56631157776457),(1274,864770297587703849),(1275,9298194926832661831741),(1276,9298059818841827450941),(1277,9445881518899099295766),(1278,9076766473646993752159),(1279,1130537662727880868),(1280,9408978994411810865312),(1281,1837526928123895874),(1282,6107602976),(1283,6107168797),(1284,2535571097077574703578763847958534),(1285,72240106916522971331068040),(1286,10470162465),(1287,9150454357554480742416),(1288,14905536726140107472942),(1289,6308831261),(1290,77078355922229801415622816),(1291,6107603012),(1292,69825095532573),(1293,69825095966752),(1294,77078171589914098054824056),(1295,617050326775963684),(1296,307041168527758110209454997532),(1297,468430992672604201),(1298,8523726910),(1299,1040494),(1300,981897982156210240),(1301,8523227183),(1302,2576128491364983712220153991512108),(1303,27490542338055),(1304,1148557006153883817),(1305,9408979023552426025150),(1306,563009333223759925),(1307,131407545172048),(1308,5704884256),(1309,563000534983155748),(1310,7181500496),(1311,544759510679549847462585999500),(1312,16912310332),(1313,144294678971646624732480153884450944811036),(1314,8389484636),(1315,68725651243067),(1316,9408965508355497582782),(1317,69827176046639),(1318,8389304387),(1319,69825296998447),(1320,9408979022453853921468),(1321,468430990793490473),(1322,3288719382),(1323,27491079413798),(1324,990909030104334484),(1325,68725651152941),(1326,68725651284027),(1327,468430992672219143),(1328,3837386691975651647561),(1329,468430992672677920),(1330,869298644079050780),(1331,12818202662),(1332,77380587498732848476881044),(1333,8523702366),(1334,69825297104955),(1335,69825297129531),(1336,130857387614409),(1337,468417796855349256),(1338,990909030104375444),(1339,1099005315826131108),(1340,5839069216),(1341,8523849790),(1342,9408947493956987895931),(1343,69826370846779),(1344,12064648055249806393410),(1345,2150187984959095415146879673450502),(1346,14905446628855839596585),(1347,981902380337037398),(1348,97926385999568826144456708),(1349,74357719596934553157623974),(1350,4161232918),(1351,139654889177183),(1352,9076798001593164415123),(1353,14942434715137905098818),(1354,14610393321811133169730),(1355,1338799984786681399450123550998534),(1356,1098981675520925859),(1357,954842291477553225),(1358,9261364504478491115668),(1359,9076798001593969074199),(1360,15053020596291070607392),(1361,562985690770808864),(1362,42041825443638678169279933591151755396),(1363,74357498236005667501834374),(1364,14905446628856040955950),(1365,77380661420849021262217422),(1366,66498484090639526938181777),(1367,110621361574187586971574311),(1368,56629211316271),(1369,56628204453895),(1370,896324634722041929),(1371,5369356320),(1372,6198808639032118452264),(1373,1153061707239112815),(1374,9408961004756541432034),(1375,563017030878896181),(1376,1112492474403037348),(1377,119859250946199),(1378,6308986953),(1379,7674638256168252801039),(1380,68725785231389),(1381,9408979023553499766974),(1382,6308831264),(1383,8117414157133615825029),(1384,59380607614993),(1385,106115020243101),(1386,8523669566),(1387,8523669569),(1388,6308946005),(1389,68725181423645),(1390,756691059061342248),(1391,6789122481387224572037),(1392,1148557007496159389),(1393,16712057063),(1394,69825297277007),(1395,103908211408928),(1396,563000535318634528),(1397,69827377872958),(1398,52232909922324),(1399,311994441502579288907440308268),(1400,127006747828393),(1401,9224480056519031406770),(1402,770065),(1403,6308986909),(1404,6174728221),(1405,67),(1406,4362510358),(1407,633883637795502604911584362516),(1408,103366241099924),(1409,810740300024455220),(1410,69827377856572),(1411,828761848581095571),(1412,9335047910077265846336),(1413,32038674249289998237212676),(1414,981897982155915292),(1415,70125519857961785946972329),(1416,1139546507760279709),(1417,77378373727307819205804189),(1418,9335178535359059959996),(1419,9187347846801680384148),(1420,68727664713788),(1421,56629211340841),(1422,67076786634805),(1423,69827176489025),(1424,532528),(1425,532521),(1426,69825901346881),(1427,81917643235378),(1428,35737684910100),(1429,69827377815614),(1430,307042379040141845761037533250),(1431,1459226207484157956),(1432,69823350931504),(1433,6308929565),(1434,1144000075715551317),(1435,495453138514878481),(1436,138554371571901),(1437,35738289143849),(1438,495453138984640553),(1439,959367887847833764),(1440,8523538499),(1441,70124818809616195329859720),(1442,4362461216),(1443,14965932064),(1444,35738289143837),(1445,6174728224),(1446,6308864032),(1447,4362584124),(1448,10847144917140509089798),(1449,314468809833471633322033012780),(1450,7416460411876467294344),(1451,51682885287958),(1452,86321663098964),(1453,6789194548878142374023),(1454,9408911461862038323398),(1455,262470492295739760873408970758),(1456,15089819494550180372486),(1457,2150158271677700514482395692777516),(1458,73753182904654541010337960),(1459,3837314625584044212231),(1460,14295171158),(1461,68725181546556),(1462,51682885484566),(1463,468418344933236773),(1464,1116979029250982008),(1465,252559716987521837668862312452),(1466,69827377405981),(1467,6308831249),(1468,614082944839146236566096216209),(1469,2150190453584585906418744278794244),(1470,563000534513369133),(1471,16040902799),(1472,47834259144711),(1473,7181320245),(1474,68725785665601),(1475,468430992672546863),(1476,8523358268),(1477,6789194545579406164113),(1478,712789),(1479,614082944839146241514569646228),(1480,6789194545579271716903),(1481,9002961468658854166676),(1482,1134986279256727625),(1483,1153061705090981983),(1484,1135017066924834897),(1485,9261364524271848161428),(1486,1139538264241643693),(1487,2150158272886700134584118252052486),(1488,163426221028544491710826299398),(1489,57181517660207),(1490,9261373532570748764310),(1491,69827377872983),(1492,60480119447600),(1493,69826371051582),(1494,17614096554155175573891340048665821190),(1495,68725785665609),(1496,14905446628855973748768),(1497,468414494830297093),(1498,495453140527947798),(1499,12818505781),(1500,9371756706103030153236),(1501,8560329705974398263431),(1502,1918587497101152796676),(1503,57179503763461),(1504,14610298740171107565634),(1505,9335092938925975871650),(1506,2251617368972795316747496375877660),(1507,2150158272886847717547753259286534),(1508,9076870067985173766183),(1509,56629010014249),(1510,46734613151773),(1511,4138077076589425978151056727736452),(1512,1139538264241578153),(1513,46734613127185),(1514,9076870068535266394151),(1515,544992182982221832),(1516,532540),(1517,50582434357265),(1518,69827176489039),(1519,1153060609606656157),(1520,32040297801484556246286402),(1521,8523579472),(1522,5839167517),(1523,11207688245),(1524,604184865207686417045010022532),(1525,1099008066954010788),(1526,262472003526792244403747471364),(1527,37782953658532082238308398),(1528,46733271146525),(1529,9334903780586948034588),(1530,3837386685927331012676),(1531,2150098843603384418182525842767876),(1532,2109623162728739484342333489594372),(1533,623995532835135331207757758596),(1534,815249950523097250),(1535,14610393324560650289196),(1536,69827377815646),(1537,1004424227167240348),(1538,60480119504941),(1539,495453139857178701),(1540,46734613520416),(1541,2150158270771006118245676865724465),(1542,8560329651539982041150),(1543,127554355568709),(1544,170161456418732482824153409256714609737772),(1545,14905541226988472541216),(1546,3136216737647807332357),(1547,671105070129446965),(1548,427877702889340951),(1549,2398355985748044693545),(1550,1153058410180960425),(1551,1148557009912004777),(1552,554003234286264358),(1553,572014334193680422),(1554,2251609936497483573855380341899308),(1555,1040487),(1556,6308945958),(1557,136900472537128),(1558,6308946002),(1559,5192923329947298464132501670740128),(1560,963883583378350223),(1561,468414497984684049),(1562,1148557006153965730),(1563,633902378470293669816944828578),(1564,9408979022452780179613),(1565,77078356160925530810269724),(1566,6198808617043026681896),(1567,105010273099817),(1568,9445881522749001294014),(1569,35738154827805),(1570,1958015),(1571,851279296895164548),(1572,74357498236005667501695111),(1573,109962438058089),(1574,70124818818631641123307656),(1575,1144006672785547369),(1576,9408979015304142626978),(1577,46734613422109),(1578,1035920281392980070),(1579,8523301091694270054569),(1580,131407076245681),(1581,9445881522748867059900),(1582,981897982156275784),(1583,1035926878462746676),(1584,73753182904654541614383272),(1585,2150098845719558045365482201071620),(1586,21103644531929747772438322035992707078),(1587,5132024102214232180264296217116804),(1588,60478038868009),(1589,60478039007273),(1590,69826371108929),(1591,14905446628856108064800),(1592,270245118056177705),(1593,122608030015634),(1594,1040401),(1595,140204444541135),(1596,1842030526073356337),(1597,9371981909726180876393),(1598,1035937873579024456),(1599,9335047913926496157736),(1600,77078356151939224357576866),(1601,1139532212699037724),(1603,66498779238544706290983045),(1604,127007888842916),(1605,67405252188283597323616392),(1606,57179973722149),(1607,860289795288826018),(1608,9335174031760170688681),(1609,14905446628856040898589),(1610,14905446626656480772125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564240,get4 s2564240 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564240 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243616883511219 0x1fe2325c2b10c95 0x21b46064c8585be 0x1142554c0d8a32) (w 0x2cb264bc0f7053a 0x16342f84c07980e 0x29d62348a749933 0x2b9a0b3c17b02cd)) (q (w 0x9940b34ae7863e 0x474009416795f6 0xfd41fc852c823b 0x327623884a69937) (w 0x1b0464fc6d50199 0x16fc5ff4ca195f6 0x16dc22d85f70bea 0x3cc40345bf8e2e))) (q (q (w 0x7c13c40f38d8a 0x11cc0b54bff9942 0xcec0cb891682d7 0x15f4227805a9947) (w 0x201c2df405b8792 0x52652c4a708e2 0x86c21c4b299652 0x22ac347816b0d26)) (q (w 0x9942ab847301de 0x1a4e11087f903fa 0x1a4c517c0f7145d 0x1b242da469384ca) (w 0xa6c347819b093e 0xcd43c98a7f0b62 0x994110817d0d26 0x2f406186c8893f)))) (q (q (q (w 0x30d462045b5992a 0x1a4e0ce8b568d1f 0x1a4a64ac3390dc9 0xebc3dc469381ea) (w 0x329e07a84ab0d26 0x1d563aa84611035 0x188a26bcc5109ad 0xac449a4ca988f2)) (q (w 0x7840f283428563 0x88451785b49957 0x15f2656c2651946 0x6b62f081ad0792) (w 0x1e8a1e4c58d18f9 0x101c1c845e1847a 0x16442c2881a8f47 0x1ee42c187be98fb))) (q (q (w 0xfec2924c7d98fa 0x16c40b583fb9942 0x222c28c8ca3195a 0x2ec22d8c265145e) (w 0x13c42a04bb19926 0xd5a657c459195b 0x2ec41938cb1847e 0xcf407a88d89763)) (q (w 0x32c61978cb091b3 0x3192659c1530ef5 0x994517816b066a 0x28bc536855698cb) (w 0x9940b58c6504f2 0x54c3b04a6d94d6 0x32d60a9876698cb 0x184465bc50f15ed))))) (q (q (q (q (w 0x9265cc3410bc6 0x11443a388a1012a 0x14f429c814f02b2 0xc344268cb91336) (w 0x1ecc63f876305fa 0x140426f849b0efe 0x1934457402589fe 0xbf629e84df0d0a)) (q (w 0x260c30a89990ff1 0x2ec13f430d8c5a 0x94c23c81f70932 0x172c2f185f313e2) (w 0x280c1cf86fb061a 0x2b3427284650f72 0x1ed4316853d0a7e 0x1ecc3bf8c350f82))) (q (q (w 0x220c2e185b90426 0x2f44018ba0861b 0x1fe41db85cb04f2 0xc34287861104ca) (w 0x160401288830b72 0x31443b187b10f7e 0x21341878309186a 0x1ed43bf87b30f92)) (q (w 0x30c365402585a2 0x5ac13287f9145e 0x2e0c53a881c861b 0x1fe418680bb1406) (w 0x2b34168830d9116 0x13fe29e84e50a7e 0x2b3427f8b8d1131 0x28bc0be8ca089ff)))) (q (q (q (w 0x5ac13287f904f2 0x13fc5f982d1171a 0x1bee26287e489ff 0x13fe56684ff0612) (w 0x28bc0ce88ab1941 0x18f43b8480384ca 0x200a455c30f1876 0x200e0ce87f9097e)) (q (w 0x13fa0f3c1e717e5 0x2d2a012c0250a36 0x9601284ff89be 0x1ecc18781530ec5) (w 0x2e1c37a48af804a 0x7342fc86591796 0xc341f8847109aa 0x49c096853908be))) (q (q (w 0x1b2c364817b0ff2 0x222c0b580010e1e 0x994517827902fa 0x200c45541278b1e) (w 0x18420e6c2d1171a 0x172c10c85db187e 0x14d439b85f10bee 0x49c364850f0a2e)) (q (w 0x28bc3fc888b017a 0x163c132827902fa 0xc360b58ca0824f 0x5f409383f18a36) (w 0x9943fc8279145e 0x220c2dc82d1171a 0x19660a981e6824f 0xc3c6594127824e)))))) (q (q (q (q (q (w 0x732093c1270fea 0x140465a858f02a6 0x49c2808cb30cb2 0x2be2012c8af004a) (w 0x2b8444d876309be 0x49e31687b30f92 0x17dc3b885350d25 0xdf4620823d0c7a)) (q (w 0x54c27d8c83186a 0x140445685b9171a 0x53c316865b0d0a 0x49c5a5858f196a) (w 0x196c342850109be 0x20920e6c0250c5a 0x146c56684fb898a 0x276c568875c8cb3))) (q (q (w 0x1a4c5db886a8d27 0x1a4e3d786870b72 0x18b434985011965 0x152c6594693829e) (w 0x1fd432c86930fc2 0x9409381cd189e 0x2e3445340258d3a 0x26042fd8860824f)) (q (w 0x1a4e26287b8839b 0x9dc2d84803959a 0x29ac5a08a6d093e 0x308a13bc5190b1e) (w 0x2a643c1449f833a 0x237c28d88028b63 0x940ab82d1004a 0x196c47786849007)))) (q (q (q (w 0x14f2435c62d0f92 0x16e426f85f3172e 0x196432d88ad0d0a 0x9343168357063e) (w 0x200c012886b02ae 0x151c1df8c7e8cb3 0x312c32d8c550d0a 0x15fc2c78c4f0b02)) (q (w 0x1966401862d0cb2 0x55c28c862d05f9 0x9601288030cb2 0xc8217ec0df0931) (w 0xc861ac83550492 0x3ca32cc45d1959 0x13e2076c80701da 0x1ac08940f38e26))) (q (q (w 0xe1c0b580ac89f3 0x11742788538815b 0x1c4e5358852870f 0xb96172824506b1) (w 0x25441ec80630739 0x76c3be480388be 0x200c1d7894d0bb6 0x1bbc37987070e62)) (q (w 0x2bec22f8b2d0b56 0x49c35884fa83b7 0x9434e8acd024f 0x21ae15288fa8e63) (w 0x1dac43582770fa1 0x1cc213bcb8d0cce 0x131462547318a36 0x220e0a9873090d7))))) (q (q (q (q (w 0x1ac43e4899b11b1 0x222e012849b0f66 0x1e6c301827b1179 0x4b40ed83a9094a) (w 0x137c1c384e5025e 0x1cca455c45f0a72 0x26bc4a68063100e 0x12640ed8395082a)) (q (w 0xea423484710942 0x14e426f879b075e 0x105606d8c2d08be 0x2e3433388ab0ef6) (w 0x2d4a399cafb0c5a 0x26bc01181c3048e 0x11cc43686cb00c6 0x15ac65248ab87e6))) (q (q (w 0x26bc1ec80630942 0x2bec23880f30822 0x151c2d248af88be 0x5e446fc5550aa2) (w 0x17dc0e183950b72 0xf44127806513ae 0x15ac07685be91df 0x3cc20889af00c6)) (q (w 0x117c29c843515f6 0x199c5c686b10e26 0x3b40a088d281db 0x10d40a988af094e) (w 0x1c4c22f85390e66 0x222c3988b8d0cce 0x1ac44c680250d62 0x1c1a076c0250936)))) (q (q (q (w 0x18c02f85bf8d82 0x12944a8880308e6 0xe1c27281db0752 0x1d9a0edc45f0a72) (w 0x2bec34681db082a 0x1aec3338b8d0c5a 0x3b444580250c86 0x131413b40ed8a36)) (q (w 0x1ac444184fb0d26 0x2e3445380ed004a 0x963f1886b01da 0x3b639084711859) (w 0x53c1578a151965 0x97c0e841db98ca 0x1e4423280810e8a 0x1c006817102e6))) (q (q (w 0x1fe213bc2af0022 0x2132096c12f025a 0x2841c0837f046a 0xabc12f807b02ca) (w 0xe1e5ff87f8825f 0x1c541908b451925 0x13965df8ca0882b 0x1a4e5c68157114d)) (q (w 0x176c22f8c070a71 0xea40d286eb0e72 0x11410d8471075e 0x129c43e84ab0536) (w 0x199c46c80f516ae 0x1bae0128afb0366 0x1194093812f0e9d 0x236426287e50f22))))))) (q (q (q (q (q (q (w 0x94375853f08a2 0x3b2093c1530fc6 0x2d34262881d08ae 0x2e34333853f0a7a) (w 0x2b840ed40ed95f6 0x3b446c869309f6 0x3b63758025024e 0x5c40b98b8b0e89)) (q (w 0x49e0088007001a 0xe72097c3ff1339 0x76e1ee83d9003a 0x1b4400084730fb5) (w 0xf641ee801d00ce 0x657d83af076e 0x26721dbc0bd0ff1 0x3b2349c5e30472))) (q (q (w 0x2aa419040ed8a36 0x196420a43218e2a 0x5fe00f817e8da3 0x8ea1c3c265070d) (w 0x168c38c46eb8bc6 0x135c26283c88e43 0x135e35880ed0936 0x9426b858d11a1)) (q (w 0x13ea012c0ed0afe 0x94076858d11b2 0x1cc62c6882489af 0x126c012898d09ad) (w 0x942c686fa804b 0x2092012c7e301da 0x1f42076c8490b0e 0x21ca26bc7d70b0e)))) (q (q (q (w 0xd641a98141028a 0x77613381dc8df7 0xc9619282d506a9 0x3282399c67f18c1) (w 0x1b0c37c4739814e 0x141626c85048df3 0x15923edc45f1479 0x16b62d685ab0b12)) (q (w 0x19ca401c8ed0921 0x65c5fb486b97de 0x222e08b82c09107 0x229e2ba89210ae5) (w 0x22be3f380250fd1 0x1f52468c0970131 0x1c9a46cc7d3171a 0x2722476c025171a))) (q (q (w 0xdea490c3a70b96 0x174c34d49998596 0x1104233499b8a3a 0xe7c2d185509393) (w 0x160e2c18bf4873f 0x275e2ee83c516b9 0x22c24edc5bd1741 0x1aea535c7d5171a)) (q (w 0x1a1e34386890cb6 0x9860f281eb04c1 0xd5a536c2ed18e1 0x26b43384a5594aa) (w 0x2e343f449ad8cee 0x2a6623188ee94eb 0x1cbe21c872f0b81 0x7325a0c6af1839))))) (q (q (q (q (w 0x19445f741cd8a32 0x13cc16e86751697 0x2d2e3298b4a9707 0x24225c5c84306f5) (w 0x5dc2bc402b8056 0x1e6432083c102e6 0x14ac29489548783 0x1f5401288d89213)) (q (w 0x5dc0b989d2972f 0x5cc437899e93a7 0x131c393486f83d2 0x130c3cc8b8d176f) (w 0x3400380110f4e 0x17c460783d8977f 0x15e41d3817108be 0x5dc32085750b96))) (q (q (w 0x1c392858d02e6 0x2fce3ce8011001a 0x5dc0b9800d088d 0x18f429387ae888f) (w 0x1ca45f98799088e 0x4400680070f3a 0x22c431a8290888f 0xb4417182e90f06)) (q (w 0x1c393817102ea 0x3062293c00d0022 0x12a432686ad063e 0x1eac4b08675094a) (w 0x18f42be83a711da 0x1c00680110e76 0x2fce0b981770f3a 0x2fd623884cd0949)))) (q (q (q (w 0x1dfa206c4110819 0x1c545428bf78b32 0x76a542c7a10f16 0xd4c54282830bde) (w 0x1c5c3848b8d0a4e 0xe9c5fa878b081a 0x1e7439d863d0afa 0x1eac2bf817302ee)) (q (w 0x1c008800d11da 0x5042554bff8f42 0xc8c5428359028a 0x2fcc5fa840d17fe) (w 0x18f42be83a7088a 0x1e740bb81730e76 0x3447687ab0a4e 0x15fc5c680070022))) (q (q (w 0x111c392856f0852 0x4439488ed0f56 0x1eba222c00d000e 0xf342be863d0ade) (w 0x1e6447687ab088a 0x1e74394817702e6 0x1116008800d000e 0x1c5f9c4bd0e4d)) (q (w 0x1ca25fac00d0022 0x4400680070652 0x17dc4e283d897ff 0x18ac391824d08be) (w 0x3400380110b32 0x301e2bf817702e2 0x1ca2607c1571599 0x1c944e983a7180e)))))) (q (q (q (q (q (w 0x301e008800d000e 0xd5c2a084f51509 0x55c28a851f14ba 0x303c60387ab09d6) (w 0x1ca42228bf517fe 0x3400387250f3a 0x2fda222c4470022 0x1c94394845f167a)) (q (w 0x172c2bf8011000e 0x1e742238445001a 0x2e346448726888b 0x1c00885970782) (w 0xf063ce8171001a 0x13143934445888a 0x1c0088447971a 0x17b437d4a85801a))) (q (q (w 0x10dc377870703b6 0x19442068797094a 0x19cc33b85f90bf6 0x2e341d787a10f16) (w 0x3447687ab0b0e 0x12922f6c0070022 0x17e42ff86750a62 0x15541ca83d90ac6)) (q (w 0x5c429385ed0b72 0x2e34393863102ee 0x3447687ab0b0e 0x17a41d780070022) (w 0x16e42aa839507b2 0x5dc0b886310bda 0x2e343938527075e 0x1c9447687ab0b0e)))) (q (q (q (w 0x1ca45df8445150a 0x149e00680070022 0x15fc2c388eb0f21 0x1cf22f6c17702e2) (w 0x34003801117ea 0x1bee5f9873c8ce7 0x1c394885f0029 0x1e5e1688011001a)) (q (w 0x8414e8a5f1779 0x2dac24885fd0bf2 0x1eac27589610cea 0x6743cb8125062a) (w 0xb4415487230b12 0x5c40ba8291051e 0x2efc2938673088a 0x4400680070f06))) (q (q (w 0x1e5c08585b091d7 0x1e0c319878301b2 0x1e5c31988ea8f2f 0x11f420347978f06) (w 0x111458d872291d7 0x4400680070e52 0x2c562818b14950b 0x1d1458dc32902b9)) (q (w 0x340038b2902be 0x2243a24b298022 0x48c194813902ba 0x1eac3b085031652) (w 0x1fe416882e305c2 0x3400383f903de 0x68c47a415d8022 0x1e843c58aa90d92))))) (q (q (q (q (w 0x1ec04488d083df 0x8f4128874502be 0x1d8454283f503d2 0x19cc3948265038e) (w 0x1c5df85270f2e 0x7bc0d78011001a 0x2ac40ae80c10192 0x149c3cb867304ca)) (q (w 0x443948bbf088a 0xf3a0aec00d000e 0x3420387ad0982 0x1c5ec8728838f) (w 0x228a0f7c011001a 0x17345018a3906a2 0x234c45f87a10f16 0xb7c21c878b0656))) (q (q (w 0x11143398ab105a6 0x149c0f787a104ca 0x1c0088729177e 0x73a1e7c797001a) (w 0x175c51341cf8182 0x3a40e387af079e 0x1e5c2ac832910fe 0x149c39e815d088a)) (q (w 0x3400380110e52 0x116445f415d977e 0x1e140ab8a050a82 0x1c943d084390f16) (w 0x2ac40ae84290982 0x9940f782d305be 0x149c39e86730f2e 0x443948bbf088a)))) (q (q (q (w 0x12420aec00d000e 0x22fa0e3c0c108de 0x1e2c2ff846d170e 0x161c1ee41ef8f42) (w 0xebc2648790879f 0x101e07a846b0952 0x17403d89cf0e89 0x111600680070022)) (q (w 0x1c20384c30e79 0x445db800d0022 0x1e42203c00d000e 0x2fbc2f844a98976) (w 0x21cc2b0847104ee 0x1dfc28d8319094e 0xccc19c87ab033a 0x3d44408025053a))) (q (q (w 0x1c9c2f68bf50f32 0x2034132815d0f16 0x340088007080e 0x14e40a2854084ef) (w 0x281409e84d48977 0x280c0f786510a2a 0x2df421c84bb09ea 0x7be260873c827b)) (q (w 0x440038277171a 0x13ac09e44d5801a 0x160413287a10f16 0x5209ec3390666) (w 0x124435888db018e 0x1944268873b0f56 0x157c47e8b1d0caa 0xf3c1cc839716be)))))))) (q (q (q (q (q (q (q (w 0x744231805d088a 0x1e840b98171024e 0x3c4075891704ee 0x1dfc15782650536) (w 0x135439285871796 0x440038407101a 0x23e200ac15d001a 0x143c2e5863f0d62)) (q (w 0x31d45bb8ba90e76 0x57400680070022 0xf642458a08824f 0x15742b089db1696) (w 0x49c3d585f5102a 0x8f412f874508c6 0x3ac07881a1002a 0x2f2c14d89170efe))) (q (q (w 0x1cf4132815d0f16 0x1c942c38277171a 0x1c203880d09aa 0x9da00ac00d0022) (w 0x54203880d027a 0x49e003800d0022 0x49c3d586b10bc9 0xc7c19e873b0c7e)) (q (w 0x9dc5c6873d002a 0x7a400680070022 0x1c9a00ac55902ba 0x3400380110952) (w 0x12441688960824f 0x27b431980bb0b62 0xa9459f879509d6 0x5d40b8878302ba)))) (q (q (q (w 0x2584248413d8f56 0x4f600a813c83d3 0x1e0c184862f0b61 0x574152813d04ef) (w 0x1a4200ac0150f06 0x49e00a812709d6 0x49c3cc83b50631 0x49e00a851f002a)) (q (w 0x49c3d588ed03dd 0x1c00680110f22 0x49c26487a6824f 0x173c4da41278f22) (w 0x162c00a83ab027b 0x24d43bf41ef824e 0x57431b86b303de 0x8f42e788a283df))) (q (q (w 0x101e0b9817103a2 0x174203813d0e45 0x7bc4068587079e 0x114c00680070022) (w 0x4f600a81270756 0x161c2b185f917b9 0x1ebc2eb81270756 0x1e620f7c015027a)) (q (w 0x1e9c3d784c3039a 0x4f6093813d03de 0x49c1d585cf0ad1 0x2034391819d0b12) (w 0x5409e82b3055e 0x57400680070022 0x5dc0b88448802b 0x2a92093c54f0b92))))) (q (q (q (q (w 0x442be83c511d6 0x5dc0b9800d000e 0x7be1a5815c827b 0x21bc4cf8c770799) (w 0x1cfa1e6c173001a 0x1c00883cd002a 0xf3e24d83d1001a 0x5dc0b881e3024d)) (q (w 0xf7c4e2894c824f 0x166439180631156 0x1c544038737024e 0xea41d884ef0e2e) (w 0x1e7423884ab0a72 0x5c43338873094e 0x117c3d0878b02ee 0x16345c687270c62))) (q (q (w 0x4400383cf101a 0x23b43d54127801a 0x441e7880d024e 0x1e9a093c00d000e) (w 0x1c00888ed079a 0x18120f1c49b001a 0xe2c3fc82650cda 0x2b4c3cd87690942)) (q (w 0x1d842728b590c62 0x137c27984ef09c6 0x16345c687270a72 0x78c3d583cf101a) (w 0x3dc07780150f3a 0x1c0ba8011024e 0x1e1c22f83d1001a 0x1c37d80ef83de)))) (q (q (q (w 0x1552093c00d0022 0x78e2e183a711e2 0x1e74320813d13a6 0x1ebc4f385cd0b96) (w 0x1d84315830f1136 0x137c27584ed0f56 0x5dc0b881270a72 0x1cf40f7878708be)) (q (w 0x34008800701de 0x1be412941278b1a 0x49c26187a684a7 0x4400380ef0e7a) (w 0x12f439e40ef801a 0x146c0068011000e 0xcd453f412781de 0x15f40f1813c879b))) (q (q (w 0x172c2e6879d0c82 0x130c406858d165a 0x1cf444d87af0a3a 0x1eac1878b8d0c56) (w 0x13a427684eb0ec2 0x1c00884df099a 0x5dc0b98171001a 0x7bc3c3845f0f16)) (q (w 0x49e093879501de 0x1da209ecb5f07b1 0x50c3b08ad310fe 0x5d400884bb02a6) (w 0x117c2a0800d000e 0x49c07781ef0f0e 0x3654083b8800f 0x463c182a504ed)))))) (q (q (q (q (q (w 0x1c3c880150781 0x9d41538276800f 0x107c20b80a281df 0xa9459f4127874a) (w 0x25d20b9c17102ea 0x24f20bac4f712c2 0x22fa0bbc64f0656 0x28e4502851f151a)) (q (w 0x2b3428784b901d2 0xe441c783830e3e 0x90c124863f000e 0x31720f1c15706ae) (w 0xff40f181ef8982 0x2fcc003840307ee 0x9de566872483c7 0x2a820f1c32903c5))) (q (q (w 0x16ec33842a7940a 0x55c26082768783 0x78e0f1873b0a42 0x15e42b982330bcd) (w 0x9de2c2849e8467 0xf3e1bd82cb0701 0x19042be81950165 0x235c34d873f0b96)) (q (w 0xcf41c783930a42 0x117c0f74407800e 0x1c1fb83fd0806 0x1cd425b8b0c83df) (w 0x14e426f84eb09da 0x7bc28781e31452 0xfdc1fe84070e76 0x11165f980070806)))) (q (q (q (w 0x12ec51984eb0e69 0x269c2d24449863e 0x20b431181890cc6 0x18cc3c68969051e) (w 0x98c13281950ed2 0x1c9c224829b053e 0x12f407f81050202 0xe341c981ef0982)) (q (w 0x100c1fe81e31452 0x12e407484c307ee 0x1c1c8838f088a 0x406203873b0c7e) (w 0xff40808447150d 0x3174003840307ee 0x1c1fb83fd0806 0x155410489b083c7))) (q (q (w 0x2e3454341ef8422 0x100c1fb83fd0202 0x692203cbb7000e 0x14e20d2c3a90dce) (w 0x1116271845f0a22 0x40454388ed0e6a 0x1c20183f707fa 0x111e0f18407101a)) (q (w 0x2fbc12084d30379 0x18142cc82bd0e46 0xebc24e838b0e7e 0x1554384817903b6) (w 0x145c5e08631105a 0x19c429c85b90b76 0xe0c38f83930cea 0x16345c68727071a))))) (q (q (q (q (w 0x40454388ed0e6a 0x1c20183f707fa 0x117c2238407101a 0x2d6452c438383c6) (w 0xe0c26f84f3161a 0x2e343938391071a 0x40454388ed0e6a 0x1c20183f707fa)) (q (w 0x14e21c1c407101a 0x111e22f83938a36 0xff40808a8703c6 0x78e003840307ee) (w 0x296c10c83511359 0x112633585f10bee 0x296217ec63505f9 0x2e3439381e309be))) (q (q (w 0xfdc1fe8101150e 0x1c1c683910806 0x19b417e8769164e 0xe0c2fe81e309be) (w 0x23b439a8b8d0e4e 0x4045438407101a 0xe341fe83f70722 0x32a2080c0070806)) (q (w 0x1a7442c41e38cc2 0x7841a0831a85fb 0x37439e431b8586 0x1ac39e438381a2) (w 0x1d439e438d80e6 0x297c4ee43f780da 0xe7c5d0882501da 0x3b642481b31026)))) (q (q (q (w 0x16ec29c8b6717d9 0x1554627845f072a 0x214c6448547104a 0xe7e31885b91026) (w 0x67c2b383af09f5 0x1f241cf884918f6 0x17ec2fc881310a6 0x19dc0ff81790cea)) (q (w 0x17e42fe80ec833f 0x7fc0bc86750bf6 0x2f40cf86770b72 0x28ec13a8bb90186) (w 0xbbc16e8adb1066 0x18c45f540ed89e6 0x30c05e819f01da 0x19dc5dc81790b72))) (q (q (w 0xbbc16e88331476 0x3b613a84f315b6 0xa320cfc4eb10b5 0xe7e317861d0cf6) (w 0x1c521fec4c71065 0x13bc2a044038752 0xff442c440788b2 0x127e0ce89888917)) (q (w 0x110e05184430131 0x96442144a982c6 0x13560ce829c89a3 0x20ca272c51b10e5) (w 0x312455344fb897a 0x2bc05a81328a4f 0x4ec26c8122815f 0x157616d888289b3))))))) (q (q (q (q (q (q (w 0xbc617885bd0ced 0x20fa2afc4f30e39 0x4ea2b1c4fb0fc6 0x1d72163c135058e) (w 0x15a603d898d16ee 0x325c17682db1929 0x243c440887316ae 0x6cc429898d04ca)) (q (w 0x20940bc80e9107e 0x216c1af87e1098a 0x16263fa883f004a 0x20942c485690225) (w 0x1dec06d8161098a 0xabc1af87e101da 0x13ec41f802510b6 0x158c3fa848b1066))) (q (q (w 0x14e426289968ad3 0x1dec104813b09be 0x9d407687570326 0x2bda2c4c02510b6) (w 0x1a2c2d8c77b09e6 0x1ac39d80d5016e 0x13144128b770eba 0x1fd42c487e10c6a)) (q (w 0x1f8205bc02510b6 0x2dc08982a50b12 0x15a42b187f5131a 0x13ec41f848b1066) (w 0x3560ac855e816f 0x8841328a2f07e1 0x44c15287e101da 0x5e405b80170052)))) (q (q (q (w 0x15a43e485630fea 0x122c419802510b6 0x1dea014c4fb107e 0x216c45e80db01da) (w 0x20cc27d883f004a 0x26342c440b78916 0x13ec41f80b70ad2 0x13ec4f0848b1066)) (q (w 0xc1c35b837a81db 0xc7c2d883f1854a 0x1f844c6887d0536 0x158c3fa864301da) (w 0x122c419802510b6 0xa407484fb107e 0x26345644029816e 0xa40a781610ef6))) (q (q (w 0x13ec41f802510b6 0x158c3fa848b1066 0x2de205839c8053 0xe3a076c3091671) (w 0x1502018c0310162 0x1bd2058c4eb09ea 0x8e404b438f9526 0x3ec07c87688473)) (q (w 0x131c26188d88917 0x2a5432a898089f7 0x157e38787110de6 0x162c404845f1679) (w 0x107401545638fae 0xae0c5854f0aa6 0x15a63528c5906f1 0x2c4a2c4c2691105))))) (q (q (q (q (w 0x1f722c5c16111d2 0x91c2fb45e589f6 0x189c4d545ed8b22 0x19ae0aa85408cab) (w 0x1f4205cc2710171 0x1484566466d8b1a 0x31b233dc7e10ce7 0x113c11c46e78a42)) (q (w 0x1bce0ab87ca8473 0x150237cc1530a81 0x220c14e46fb82b6 0x2d7a38fc60308de) (w 0xd1c33b47258756 0x1bee22f86fa868f 0x25ea39fca5f1565 0x8449347458a42))) (q (q (w 0x1e1e27686f88ec3 0x1e2e2e58a711011 0x2e5a347c63f0d1d 0x1e4627d87dd0982) (w 0x1e5e358863f186d 0x1a22347c6b10d1d 0x143c26f86ad15ce 0x1e7632d853f0a82)) (q (w 0x1a023d0c15711c1 0xfd42974681883a 0xe6400f84928a5f 0xe5c4b941818302) (w 0x204e21983d8900f 0xf641ef803f0779 0x14742298538905b 0x19c45e289ba90df)))) (q (q (q (w 0x193c30788890576 0x1f8418f8ad49157 0x1e0c42189d906f6 0x114400048bd855e) (w 0x3543a4825f0142 0x1f545cb84d70fbe 0x121425e84c51132 0x2c0d9812501ce)) (q (w 0x6ac3eb80510006 0x15403681130bca 0x13045354051855e 0x11bc236872491a3) (w 0x1e9424884950ace 0x202428e8b2c8e4b 0x28543f0845f1846 0x13ac27484e10fbe))) (q (q (w 0x23443e884d70e4a 0x58408980bb1162 0x1e0c3ec87cd0eca 0x65403682af0072) (w 0x17940d587d700aa 0x1f7c358867a89af 0x1f5233dc7d101aa 0xf44260889917ca)) (q (w 0x53c0b287490cf6 0x1f4a26bc4d700a2 0x1504276867b897a 0x54c3c887d108c2) (w 0x130406a87d08e4b 0x5943a487250fbe 0x2b243ef405180a2 0x1443ea8b970a36)))))) (q (q (q (q (q (w 0x22f2028c5e502a6 0x135c028876502c2 0x1460d381ab0fae 0x236c18f8a7b0fbd) (w 0x22f43f0825506fe 0x584157878313b2 0x244375899c89af 0x13ac33d87d48dd7)) (q (w 0x5545bb85410a36 0x1adc1a086eb0e92 0x117c2f286430cce 0x2024512467b8fa2) (w 0xddc3f0831f0dd7 0x19ec3ef81e70d62 0x168c3b281610696 0xabc0f58255189a))) (q (q (w 0x1f5c26b805100da 0x1ac43ef467b8eca 0x150429084eb0fc2 0x1f52392c45f159a) (w 0x44c25e80e909ca 0x55439287d31162 0xabc1bb825f0e92 0x1f5c26b816100da)) (q (w 0x1d943c1867b1086 0x1bac3f044e58fa2 0xda40e88185103e 0x1b415784e5063e) (w 0x1e0c3eb84d700a2 0x13043ea44d78eca 0x135c272c897171a 0x151c2cc8bba89af)))) (q (q (q (w 0x135c5c687d50cf7 0x1c960aa8a788dd7 0x97c33d87490faa 0xabc036805103ae) (w 0x1bac44b87d10b32 0x31143f044d789ae 0x1f441e189cd0aee 0x17942bf8c5f0b1a)) (q (w 0x13143e8457780a2 0x1f7c06a88988dd7 0x1d243ea8b97171a 0x17940eb825f0cf6) (w 0x135c028806d055e 0x2e5c06a87de80a3 0x1462cc80508f4b 0x6cc3d2845f0001))) (q (q (w 0x1443eb857709ae 0x1f4c37585e50faa 0x39a028c7d5171a 0x2c07d8113097a) (w 0x1b415780510006 0xd8a028c4d7024a 0x126c5cb87df09e6 0x13b438e40e78bca)) (q (w 0x12f426087d30fa2 0x5943a480e70faa 0x14626b8051029e 0x22fa073c4f30a81) (w 0x148450944d78a2a 0x17960fc83568aef 0x117c595899b1659 0x234c3eb87cd1012))))) (q (q (q (q (w 0x1c763308aaa8dd7 0x1a9c483823711f1 0x114c55b47a58cb6 0x234611a8096917b) (w 0x12be25784b30d59 0x2f4211bc2370bcd 0xe92259c5470b32 0x1daa017c02f083e)) (q (w 0x276a1d2c7d101b2 0x19d433b85f90e7e 0x9942c087f9017a 0x814647441f85de) (w 0x120433242058586 0x11f623e892c8587 0x1206319818f0b8d 0x78e2ee81e3001d))) (q (q (w 0x1eec2e3cb8d0f79 0x199612689f48bcf 0x1f5441e82a10edd 0xa843b548e1904e) (w 0x2082150c8171046 0x23a662587c50b22 0x20bc475cb8d1075 0xd4c2f5869691db)) (q (w 0xd4e171864f157e 0x263a179c2bb05e5 0x22fa01ec03f007a 0x402192c325195e) (w 0x18cc0c8828d04de 0x1c40f48f18512 0x249e3188af2920f 0x14f429f84e316c5)))) (q (q (q (w 0x2d4414e492d969a 0x1894648493d8536 0x230e31a88c2929b 0x1d7a018c1710061) (w 0x1c5e140ef81de 0x25860af896c8ebf 0x1cba312c6251681 0x16a4179472f8b52)) (q (w 0x19f633e873285e7 0xc02399c65b1629 0xc9c52a43018c5e 0xe261c4871e92d3) (w 0x1122368c15b0da1 0x6cc54c4449947a 0x23be2c888ee8e3f 0x28c04d822b012d))) (q (q (w 0x8ae2c787c68137 0x28ea4b6c08116a9 0xe542468a351282 0x844163494185c6) (w 0x29143b0416f82de 0x4023b0c48f0922 0x2f8430249738012 0x6245f4455b8ab6)) (q (w 0x25d62a3863315e2 0xbb458281ff121d 0x267e22c8c08931f 0x14e24d5ca570379) (w 0xa6a2f4c9bb0bd2 0x22a24d6c2bd0576 0x22a632085470b2e 0x4e24d8c0dd0e09))))))))) (q (q (q (q (q (q (q (q (w 0x944144139810e 0x1cbc2f849cd971a 0x72621881c893a7 0x14fa1e0c4110781) (w 0x11940aa84118a36 0x1aa412c837693b3 0x63c24c890703e6 0x1c14310826d0276)) (q (w 0xc1c152868b02c2 0x290a072c63501ca 0x19c44d682010b76 0x943dd46a98cea) (w 0x108436349db8f8e 0x27b61d383da93bb 0x27d606e80d10e69 0x25e605d80d912f1))) (q (q (w 0xb1a512c5cb0d35 0x1b1c2a7802f030a 0x5be2a3862702de 0x1de4411851b1425) (w 0xb1e5c68831098a 0x88201ec03b0079 0x1cd2363c90f0b6a 0x1cd2514c07300d6)) (q (w 0x20f2521c0fb01f2 0x111a52ac4bd0fc6 0xb1c3d580e509be 0x131441184bd107a) (w 0x211a072ca550fe6 0x6542e58911137a 0xa645d5886d123e 0x216c1f88519063e)))) (q (q (q (w 0x185c131861f01ca 0x1fcc163868b02c2 0x1314411863514aa 0x39625e883d098e) (w 0xb1e19487a10f8d 0x20c45c684c11079 0x147c36843f181ca 0x1b461f888228c6b)) (q (w 0xe424a851f16bd 0x1cd423784ed0a1a 0x36406e89790ef2 0xb442bd8b010176) (w 0x55c1948a0506aa 0xb1c0728831109e 0x4da163c7f30da2 0x137c5cc80d902be))) (q (q (w 0x143429e853f0ef2 0x2882368c0e51062 0xd544d6873583f2 0xca40ab835712d2) (w 0x24463048a9c8f43 0x1be2306c60d1725 0x2994276891f88be 0x20c41f88823058e)) (q (w 0x624154828901ca 0x54c499882292d3 0x25a406c877909da 0x25a61f880e51062) (w 0x1244236846f16bd 0x2a3c29c4979892a 0x2ec0898a291732 0x216c427886f12f2))))) (q (q (q (q (w 0x20f407d80390016 0x3944188823171a 0x3642768778937b 0x295607288310226) (w 0x27a621989e91751 0x1b8c388836b0779 0xe644f487850e2e 0x13a45cc8c3307ba)) (q (w 0x2e34407884f09c2 0x174514875b1046 0x9d426089bd14aa 0x2c4b4822b0f8e) (w 0x2e3441e80fb0072 0x266a1b5c0e51062 0x91447b46e38656 0x21b40cb8807117e))) (q (q (w 0x203c4278a6f0166 0x208c290832b11a6 0x39441889690f8e 0xdac15287f30dc6) (w 0x2e3441e84c110b6 0x2e521b5c0e51062 0x10bc5af80a51452 0x213c02e83dd07b6)) (q (w 0x32c417283248dc7 0xc96286815b0a3a 0x65c5ec873511ed 0xc945478a6f0166) (w 0x9d4407884f11a6 0x39441889690f8e 0x216c1f888230656 0xfc619e887a864b)))) (q (q (q (w 0x10cc541473581d2 0x6740cd88070dc6 0x289c46980b310da 0x2e34407884f067a) (w 0x1cd408984c11046 0xc943f982a5151e 0x3944188b8d107a 0xdac4fa885b0456)) (q (w 0x482192c9690f8e 0x1b344788ad305f2 0x28a44fa826f08fe 0x18cc477875b00d6) (w 0x1744a883a70f5a 0x2e3441e89690f8e 0x48622f80e51062 0x3642a081530ef1))) (q (q (w 0x117c090811314aa 0x4861928643058e 0x3141eb8883037d 0x2bb450b8181017e) (w 0x1bc438a86df08da 0x2ec416a8453047e 0x15044cf835705ca 0x1434276815b1692)) (q (w 0x2ef20c0c80f109e 0x28844d687930082 0x124411f82450732 0x14c41aa8357091e) (w 0x18c1ef42e58a6a 0x3c438b8b5f0d8a 0x1e8428a851f01d6 0x604407884f05ca)))))) (q (q (q (q (q (w 0x1f1c09082a50fe6 0x25a4115880704ea 0x52a172c0e51062 0x8f408a8451158e) (w 0xb441ab86d10a7e 0x92c3ad8bd902ae 0x12e21b5c9690f8e 0x11a45af806313da)) (q (w 0x143c172851f11fa 0xdac4cf80eb01e2 0x213c0ab87a1140a 0xf445c6883d0c7e) (w 0x48415287f30302 0x25a43e3822b064a 0x44413a80e51062 0xa944d141218242))) (q (q (w 0x1d6c039836b0fe6 0x27d452183d116ee 0x98c5c6883d01f6 0x20c409080e90536) (w 0x147c38b418181ca 0x1b1440381810a2a 0x5c0cd860304d6 0x3a4521829f0536)) (q (w 0x20f4407884f0242 0x20c44b487c7171a 0x21a40de412181ca 0x117c12385ed03fe) (w 0x145428f899f117e 0x213c19c8333028a 0xc943e3868d101e 0x39441889690456)))) (q (q (q (w 0x9b445041818242 0x1de45328ad306ee 0x1d6c1528acd02a6 0x6041948b770fe6) (w 0x4863d58121063e 0x4840c0c4c11045 0x3944188b8d107a 0x48426188568243)) (q (w 0x3944188b8d107a 0x13045cc85408243 0x5940a78b8d107a 0x20c40b0877909da) (w 0x39609082c701ca 0x14f444481291155 0x48628c84e30a46 0x1e943b2850f1425))) (q (q (w 0x1f4435887831872 0x24243cb41298f22 0x7fe32d87830842 0x7fc45686f903cd) (w 0x1f4409484df08be 0x18fc1a587910d62 0x2d2c28f86908253 0x19aa0ffc6750cee)) (q (w 0xaf414d422b88ca 0x50c28a867117de 0x14e40a284490a3e 0xb1e3e681ff0a82) (w 0xb9629c89e30be9 0x22c2192c4c10fa1 0xdae29c879b09e6 0x6662e881990ac9))))) (q (q (q (q (w 0x22fa1ebc3a914e5 0x108c09945238a3e 0xcac5a44423826e 0x24a417986748acb) (w 0x1b744a742f38c9e 0xef42be870f032a 0xf64031805f074e 0xef622f8559135e)) (q (w 0x1af22e8c4c511b1 0x22c409d46918cb6 0x2c42918b848d9b 0x148e0ab8a0505ae) (w 0x19c2368c4530a7d 0x103e2778539081e 0x2dda36ec6f70ed1 0x1b8e0b287490a42))) (q (q (w 0x17fc14e8a9f0acd 0x1e722b3c60308d2 0x20142e585b902ae 0x18ac3e8845f1752) (w 0x1bde31f824d0f22 0x13ac37cc45f1239 0x1f8437b87df0e1f 0x22fa37bc7cb064a)) (q (w 0xe5c299877d14ba 0x175410083bd145a 0x201432085470b96 0xc9422f85631752) (w 0x2cc44cd88d306ae 0x1f2c12686f70656 0x2e3446c87cd0fb2 0x1f743d88b030fa6)))) (q (q (q (w 0x117c5f1432589f6 0x1d5c5678192872f 0xef42dc83950aaa 0x22fc0fa82470bda) (w 0x17542e986410a8e 0x15ac4f387d70b96 0x13a4270853304ee 0x18ac0f3839709be)) (q (w 0x1f643b288750fbe 0x1f4c5c688d90f9a 0xd2c27d87dd1606 0x1ec419286e308be) (w 0x17c1f542778aee 0x1f3436f86c50336 0x9de13b8672877b 0x26ec19d86ed071d))) (q (q (w 0x13ac32789290b7a 0x1e2c3ef8aeb079a 0x1f6413b87d10f22 0x2c0c46c87d30f9a) (w 0xa9a13bc4fb0fba 0xce415d8439028a 0x1f6433a86710402 0x1e443ef84eb0f9a)) (q (w 0x1c242db42018fa2 0x1d84010809d0736 0x19443298491091e 0x54c163438f8bf6) (w 0x1ec412085ef0a82 0xb1e3c887df09d6 0xe6e00e80230385 0x14d41cd8a050e99))))))) (q (q (q (q (q (q (w 0x19c428f82c70bea 0x1f7c27587d9071e 0x1ec458187d10f22 0x1f5a163c4fb0fba) (w 0xfae0ca819d1152 0xb1c35f85eb12bd 0x9ac248848f0042 0x80414c829f0c06)) (q (w 0x2c0c3ec838f0ce2 0x1f7c27584fb0fba 0x1ec43e883eb0f22 0x257409584488403) (w 0x13d42dd86710cee 0x1d82058c4eb0162 0x4ae4d986710bf6 0x1b84377870d1511))) (q (q (w 0x6f400d893f0db6 0x115c09585ef0382 0xfac05882010a72 0x1f443c887df09d6) (w 0x1ec458187cd0fb2 0x14e2058c4fb0fba 0x4ae22f84eb0a2a 0x50c0a988790d51)) (q (w 0x15043e687d90976 0x14e4095851f0a72 0x17b2095c45f09d6 0x18ac09442018b7a) (w 0x4a409587de8253 0xd2c13b87e10162 0x2c63e988d9064a 0x1cdc0ed83af0bb5)))) (q (q (q (w 0x14445e087150e12 0x2abc3c941298a2e 0x22fc38a82830e6e 0x4ac1d4836a8257) (w 0x4a429c84df09c6 0x1f642fb85f10432 0x80431884850f9a 0x5ac2df412988be)) (q (w 0x145c0ed803d00c6 0x1b3201ec3a907ae 0xe542aa8757188e 0x18c40089af0a8e) (w 0x1c241de81db002e 0x138c27987170eca 0x2b3429c814f09be 0xf41e887d902d6))) (q (q (w 0x4ae3e687b108be 0x65c5d48223053d 0x128c4858bef0482 0x1c240ed849d0716) (w 0xf409585111782 0x1f343ec81290b72 0x117c31887b1090a 0xf42778392807b)) (q (w 0x226425e87d508be 0x174201ec0b1090a 0x8045a94129897a 0x4a43e8845f0ba6) (w 0x2e9c090860f081e 0x193c3ea856f0a32 0x1f343ec803d097a 0x2e5a01ec0b10f62))))) (q (q (q (q (w 0x4a627d87dd097a 0x4a43ef8b030079 0xf627d87dd0162 0x2c63c888750fbd) (w 0x151c2b98ab50a99 0x4a62e588090c82 0x1a5c095c5fb100d 0x18ac0948b2d0433)) (q (w 0x234c25e87d30f9a 0x1baa094c45f0fbe 0x4a42cc88090432 0x21bc3e9803d0cda) (w 0x1f7405887d1097a 0x8662dc887509f6 0x255414c826308f9 0x15d42e183c5032a))) (q (q (w 0x166431581290ae6 0x172c40486410a8e 0x864336845f1932 0x21bc01e88750fbe) (w 0x13ec3ee80b10fa2 0x19b43ee4219867a 0x7ec397427789f6 0x228c1e68c990676)) (q (w 0x1f5c163c8090dd6 0x13ac13b84e90b32 0x12f401e82190fa6 0x1f4422f84fb0fba) (w 0x156416343258162 0xb1e22f84fb0fba 0x29dc018814f026d 0xe5423e8913023e)))) (q (q (q (w 0x9c1ec89550606 0x15d41d383c50352 0x2cb42e185cb0ae6 0x12cc19e899b0252) (w 0x1f5c320867b0a8e 0x1f343c1862b058e 0x9dc3ef84e109d2 0x1f4c27584ed0eca)) (q (w 0x12f401e821909be 0xc9405887d108be 0x2d4c1f48b04804f 0xcec21a840f17de) (w 0x117c3078121066a 0x1f443e687d90cda 0x1f742b7864f0a32 0x1f745cb87df09f6))) (q (q (w 0x2c401387d509f6 0x115c28b8538804f 0x44c02e83d68063 0x2c61d484ab01d2) (w 0x58426287d10cda 0x13cc3e987651162 0xf4157803109d6 0x1f7424d8b970fbe)) (q (w 0x1f2a08fc51709f6 0x1f4208fc11f0fc6 0x1f7c275889714f2 0x13ec3ee849b172e) (w 0x6cc43e893c8243 0x14cc38a86e9007a 0x1f7c27184ef0242 0x13ec3ee849b172e)))))) (q (q (q (q (q (w 0x3d43e6811f0fb2 0x2b2094c3b1075e 0x12ac1ec83dd003a 0x13bc1f9858d0252) (w 0x126c5cb87df09c6 0x1f343ec84fb0fba 0x48429b8533023e 0x1f7c2758898803b)) (q (w 0x13ec3ee849b172e 0xc9c5f7401d803a 0x7600e8446815b 0x1f442628ad90fa5) (w 0x9da00ec51b003a 0x2804379411f89ca 0x14e40a784eb0fbe 0xf43c1845f159a))) (q (q (w 0x1f443e980270fc2 0x743ea84bd09ca 0x139449987d08243 0x28043ef84eb0253) (w 0x1f8401e878302c2 0x1f5425e87d3004e 0x279459b4219803a 0x2741c242779022)) (q (w 0xe64033823d0da6 0x14c1ec83dd133a 0xe422f83a7078e 0x19e0758bc680a7) (w 0x1b2c4d780190925 0x1e84075878516be 0x11fc3b480390a3e 0x4843e687d908d2)))) (q (q (q (w 0x12f43e984e109d6 0x2d7a163c01d0faa 0x29428f87a101e2 0xe9c02983d90ed2) (w 0x1f6424582c70972 0x9c3f0863f0366 0x19b43b281210a1e 0x1f4422f84fb0fba)) (q (w 0x12f43e984e109d6 0x1d2403d801d0faa 0x1a4c3564053807a 0x214181825712a6) (w 0x1d2403d805312c2 0x13ac3ef865b04ee 0x19b422f854109be 0x18fc01e87830fa2))) (q (q (w 0x48428780270fc2 0x743ea84bd0fa6 0x1f743b282190f96 0x2ba4291405389f6) (w 0x14c3c887df09d6 0x2d143e987cd0fb2 0x12f43b282190f96 0x1d22029c01d0faa)) (q (w 0x1f2c029815f1636 0x4a2029c7650432 0x12f43e9805309da 0x1bcc029c01d0faa) (w 0x21424586dc8253 0x1d243b2825f0952 0x14cc0a7822b02a6 0x743ea812100a6))))) (q (q (q (q (w 0xf40948051055e 0xd0449281fe8433 0x97c4ce80970426 0x8ac0a987490eca) (w 0x139409085330f9a 0x28043ef8051055e 0x1f84029814f0252 0x8643c1803d004e)) (q (w 0x1da41d38a90812f 0x17403a83dd0916 0x1f440948051012e 0x18fc01e811f09ca) (w 0x1f5428780270fc2 0x4840298535003a 0x9e1ff871c803b 0x17c42fa81fb04a5))) (q (q (w 0xbac2178b52807b 0x102c3fc886d0d2a 0x24bc24a85fb08da 0x1462768539018e) (w 0x25fa029cb330edd 0x1ad407280978d66 0x594152879910aa 0x28420c808c823f)) (q (w 0x81411a808d92a6 0x232090c839060a 0x14f2046c1e104b2 0x13b43598129931a) (w 0x1dbc0a980df104e 0x219409441fb81b2 0xe3409082a503f6 0x13b43cc816501a2)))) (q (q (q (w 0x3740a980df104e 0x47e08f80d90ede 0x48618486b506f5 0x2d3429f81f91849) (w 0x1b9c52788d30ad6 0xcc40ab83571316 0x7ee0cb89aa8253 0x720ffc8390039)) (q (w 0xc2400e42058ffa 0x18f433086a68433 0x95e61a856884a7 0x2d4a13bc4ed1061) (w 0x2872163c86d15ca 0x26fc2fa43098a56 0x26e44c0432587b2 0x9ae1358588864f))) (q (q (w 0xcc641e8b8d1061 0x20ca013c529004d 0x103c5a9436b8d3a 0xe16327898f0c1e) (w 0x17640d08a2b0449 0x1fe21c5c33b043a 0xb6c523438f85b6 0x26b410d895a8733)) (q (w 0x1afa1dec29d0536 0x11bc20980230072 0x1e3c4ae84950202 0x2ec06780d70442) (w 0x86c5bd43c789d6 0x86e132887f053a 0xb3a1ebc42d0a81 0xfa60f989071272)))))))) (q (q (q (q (q (q (w 0x13ac49485210bd1 0xc2c26c813287d7 0x6360c689b08817 0x10be27584f30ed9) (w 0x2daa224c9cd1069 0xfb44ba448b872a 0xfb62ca854715e2 0x258a161c2c30025)) (q (w 0x1acc325449d9282 0x106620c89c88947 0x12ce3b68b8d0edd 0x20fa26ccb770ea1) (w 0x141409944e5971a 0xff426184e489eb 0x13ee2888c9c87fb 0xfb2251c6270945))) (q (q (w 0x19142cd85470056 0x3dc1d884aa87db 0xec6271853881ef 0x15b2282c2e317b1) (w 0x26dc1fe45118fc6 0x253441888270946 0x131c26185110fce 0x148e43a83fc8a23)) (q (w 0x128c242894d0662 0x1edc00e44a38a22 0xb8c24e89948ac7 0x2684288449d89d6) (w 0x15a422387e48ad3 0x144427584c90946 0x199c2a3802a888f 0x5bc24589dc8057)))) (q (q (q (w 0x166c015854717f6 0x199c242826511c2 0x7417189950176 0x57c31384eb0fd2) (w 0x9944708bdb0ea6 0x199c15a8485003a 0xfb2015c7e909d6 0x233c33382b5090a)) (q (w 0x232c015859b0c72 0x128c2888643088e 0x15ec1fb402b8992 0x232a0b7cb8d0e32) (w 0x128c3f486430df2 0x89a1f6c511171a 0x2e2451382d305be 0x741f684e909c2))) (q (q (w 0x20dc3f483fd02de 0xac1988b8d0c4a 0x12142cd8afb056a 0xae26184a30a22) (w 0x21920b7c0fb0201 0x9ac14f422782ca 0x306a135cafb0536 0xbb42ae43ed84ca)) (q (w 0x63c4b2444795f6 0x128e5c687e68917 0x130c26385118fd2 0x15a62908af68abb) (w 0x20c42c4c6b50ca9 0x166e2ae82b3098e 0x166c24285890661 0x16262ae84c30566))))) (q (q (q (q (w 0xacc32a86b30a45 0x21944b888548a47 0x1624291855c8b37 0x30406484468a47) (w 0x199c2638bfa8abb 0x16262ca85470c4e 0xe8e2ef8bfd0745 0x16fe31c83d31579)) (q (w 0xe8a2b1c5630a45 0x131c35c84830916 0xfe42b182ad0caa 0xf4c00580030b12) (w 0x57401586390992 0x189c33385230696 0x2e57185950a8e 0x148c0158c6b0f79))) (q (q (w 0x190c4658ae30b96 0x1fba005c4c30016 0x23341568c670d02 0xcc4001865b0d5e) (w 0x165426484c70b7e 0x2c01586270a8e 0x289c1fe400b8986 0x2e57185cb0016)) (q (w 0x2fba015c5010edd 0x243d1415d84d2 0x1ecc55c87c68013 0x1fa4174876e84d3) (w 0x4c0078972855b 0x177429588f88027 0x2600780088747 0x16f437f400f8586)))) (q (q (q (w 0x2fba161c29b04d6 0x140c00943d38ba6 0xb4c37243fd89fa 0xc1e183801c8907) (w 0x1eea245c5bb03b5 0x21846154523898e 0x2c3df846b0a36 0x130c3de446b8a46)) (q (w 0x1acc432446b88d6 0x158e11e8ba88a47 0x17ec05e8b811741 0xbbc5be86750ff2) (w 0x2be22c4c4f304ca 0x13044ab459589e6 0x16fe2e3815309da 0x1f143de859513b5))) (q (q (w 0x1eec25e85bf08d6 0x9744c945bf8b7e 0x113c220874702be 0x14ac40f88f90456) (w 0x140c27e89f11882 0x18fc358877f09be 0x110625b8ae10bce 0x10ea227c4610cd5)) (q (w 0x50c43f43ab8756 0x14e421dc5410976 0x1ee427ec45f096f 0x12f43dd84eb0982) (w 0xa6a281c4410f8e 0x12ec13185c78286 0x117c56985390a82 0x140c00e84c10f72)))))) (q (q (q (q (w 0x1f1c25e87bb09d6 0x13043dc45038882 0x16fc28187628ba3 0x329c0d245038f92) (w 0x13143e087b50f72 0xa6c2fd8339081e 0x129c27d84ab16ae 0x3d43dd887d192e)) (q (w 0x11043e38b8d0a36 0x16fc3b185030f7a 0x18245cd41a58f92 0x110623f8722881f) (w 0x4a2281c5210349 0x2e344ed41298a42 0x1ecc134885e8b7f 0x55c3d942698ec6))) (q (q (w 0x36606c801c8bb3 0x722edc2e31329 0x18244ff426f84de 0x175452585f48bd3) (w 0x213c012882a8bd7 0x31a40a782848bdb 0x23fc2e5850f159a 0x1e5462886b11306)) (q (w 0x1e5461a46258c7a 0xdac5c680250c4a 0x1d42312cb8d004a 0x1e5450081650e4a) (w 0x199c31285bf004a 0x2e34012836b171a 0x18960a9876c86d7 0x2c3a152c2a50039)))) (q (q (q (w 0x116c1ef46278b32 0x874112445b8782 0x60e0c1801c843b 0x72112c68b0039) (w 0xa3c00e428b8516 0xa36146801c851f 0x7217cc2f90039 0x37c00e4305860a)) (q (w 0xa46148801c81bf 0x72144c2890039 0x38400e46338c66 0x346068801c81c3) (w 0x7206ec0dd0039 0x18bc00e46298c52 0xa8e151801c8c5f 0x72154c2a90039))) (q (w 0x9d418e4187830e 0x9b6136801c863b 0x7217fc2ff0039 0x63c00e41898312) (w 0x6460c8801c831f 0x64a15bc275056d 0x19384ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31435871731116695655612432),(3,163),(4,981900731069595794),(5,2040039),(6,2150158273188931589491075288940550),(7,4990076945549834728880645088960690),(8,139101174259764),(9,14631420108),(10,1335399),(14,1474612),(18,139102516093015),(19,9445881518899636953303),(20,139649050722388),(21,9335047914476721061916),(23,116561655931021),(24,6174728271),(25,73753035303672658330419349),(26,73753182904654543158083784),(27,76170886807767536089759877),(30,2231327531125035324546893402669072),(37,468418347013824560),(40,38387305905893201368490013),(41,963856088473190485),(45,609136323133350497794323972231),(51,2150158272886847717547753460629510),(52,2656412220204165152772),(59,7416419867934143463557),(70,3914977999496187675971710406951044),(75,9482747967854621990998),(77,62871743399174749788635270),(78,57180980633648),(86,309517956370694817696692297786),(87,6936696433976968110220),(88,455610296950509198192025395273),(89,69825297104934),(91,1459212464192790532),(92,7748474768760792842387),(101,1918587496001439842308),(104,10000425012),(105,1139511872942481555),(106,68724375920657),(108,10537312308),(110,10000310324),(111,14295408692),(112,86321663090740),(114,16912916604),(115,68724845707293),(118,1067465274826399925),(119,9335174003719268466836),(121,2515281262251981731506388558430236),(123,51682885574663),(128,9798992004),(135,9076798001593164652694),(142,75566055071188231870718099),(143,75263528346768457698779222),(144,76473745438473196693528736),(147,524947030216791854562606645380),(148,69826102444097),(149,67625669992521),(150,51130847731741),(151,66196068114250286947745928),(156,66497856833787026402918545),(158,17614380537603814786565167115988516870),(174,37782953658532082238251054),(179,2150150837085292667578302660231172),(180,27112816739),(181,6308945939),(182,27381252195),(183,118207634620548),(185,117110941851811),(186,562996686692261908),(187,69827377504316),(191,1315075283132653589),(192,138552894521416),(193,95119098552372),(195,92919806599220),(196,11342749748),(198,869298094323638405),(199,11611185204),(200,11074052148),(201,774711505958502453),(204,468430992672415785),(207,1144052852273684565),(210,106114147401768),(214,9076838540037728886919),(215,4362567728),(216,126455716831366),(226,9408979019154983493822),(227,50583239565331),(228,69827377619015),(230,69825901289545),(231,14647097636781151133702),(237,97926828689898649003040838),(238,19949674366112481381859334),(239,307041168638452088749129302044),(241,42374132442593672772134381995492262023),(243,1139514613868953628),(244,563000536660934676),(246,10133970997),(247,604183051597523993776805355668),(248,626471413061253009550160543838),(249,102266259734690),(253,468401852191678500),(255,869298643609600052),(256,562993938785738793),(258,106115422822452),(263,138554371514557),(264,8744747577974843482260),(267,57181517258799),(268,139101174472756),(269,2150190453584585937943940529537028),(270,4058562946884010631206),(272,3557064724),(274,1098984423897145396),(275,77380661164111953577394321),(277,753681),(280,6198808617042892357664),(281,76775866388575340004491462),(283,139654017433791),(284,16040190086),(293,35738288988177),(297,9445881510652762874046),(299,348491518001475304880884050677520588538018),(304,102816216842384),(308,1135012670489198632),(309,3910988990995329368068),(310,12550823988),(311,12013690932),(313,12081062043),(315,1135023662652170269),(320,46733606690845),(321,68726724984891),(322,9445602264933595349041),(324,846777896022474804),(325,9002857885867223318580),(326,9002857885867223187508),(327,9002839868169239298100),(328,9002857882567748780084),(329,633901771793477300343650123924),(330,10134478898),(336,76170148956014583069712434),(337,106115288604724),(338,12953526324),(339,15053020596290735063072),(340,12416524340),(341,896291649373208649),(342,7896071240446439505981),(344,1153058410314866857),(347,1116998273120665653),(351,53881573187643),(353,37782842987066041464700932),(355,314468809981099632956199682092),(357,105015844151461),(358,9445881518899099820187),(363,68723839295520),(366,68725651234845),(370,631424986975923679897051594800),(376,68725651120157),(377,314474552304838721562902642716),(380,106115557187636),(382,139654620708951),(383,103916399468596),(384,633902378470167534939766292628),(385,1139514621251829917),(386,106115557072948),(387,106115556941876),(388,9408956492909435781240),(390,28412966872730374338822148),(392,6789217066326187851933),(393,9445872477612233072813),(395,52230963380257),(396,6308945990),(397,9408974489714014150812),(398,9298010295745312423989),(400,2150158270771006118245676328796192),(402,4990044759106894365655393764933680),(403,572014334193680454),(408,138552828133500),(418,17047224511),(419,8560172045896539406396),(423,140204712665261),(425,572025876515373109),(431,117110941851817),(433,6174277649),(435,69827176546369),(437,9335092938921948667977),(439,4685941425714160476201),(449,963869836059918422),(450,314474552821482678460743172149),(451,3099323249499784232966),(452,262468981064588178354757353476),(453,69825900986415),(454,963850594338021462),(455,68723436593172),(456,950348591616016516),(457,6174728272),(459,8523579465),(460,68725651234869),(461,468412297619251205),(462,1459212463857246212),(463,9482766002593493065876),(465,77380661434359820211380431),(466,900801843922632732),(469,33249260492063837212188686),(472,68725785714768),(475,32988905840659),(476,12027664488512367419398),(477,12027736546106405347334),(478,307041168638452084350478680086),(479,9408884439714182586569),(480,68727664648261),(483,5792948744214458990645),(484,126457259958377),(486,8523726907),(487,77378373745327715944538272),(489,314474553006017673191443873838),(491,52232976982048),(497,1062960026334036105),(499,1319612968828518444),(500,631407757643117854173751951514),(501,8523849813),(502,292768064666509353),(504,8523595798),(505,15053020595190753755202),(507,963863238788849750),(509,11327819770381442570396462113670363487287195615238),(510,139103053660317),(512,4501505510174121058354),(513,1002763471676183598563062243394),(514,901257829137447992368564854825),(515,68724644716576),(517,477901076598062978133166014604),(518,468425493705203782),(519,1130524467044843668),(520,5839126560),(522,262470492037476332793661489181),(524,131405666910349),(527,309521583627832057894642450461),(529,7564011834922329391252),(530,990898033041580186),(533,59380607868999),(535,116558702551133),(538,69824827482185),(540,1842030525603495980),(541,52232976990261),(542,66527634661417),(544,7933050303584452771880),(545,7637744768020833730696),(546,68725584355401),(547,309517048606306346713332465668),(548,1139537163924217958),(551,6174613521),(557,4612235514761699729416),(565,16711483432),(570,1751951388109856789),(571,6789163015433138372743),(574,76473634987712128990503090),(576,1017926228882399405),(577,17614339910880350967769306588158156806),(581,802222928410648003911128522822),(590,1044903838731477045),(591,56628405936150),(593,116561118158912),(596,62569032400989367489888392),(599,9408965508355027689662),(601,117661972529180),(603,6174670901),(605,6174670911),(607,468396903785209861),(615,6107586640),(616,7121294490099111927953),(617,57179973738535),(618,56628204609558),(619,262472003194750851079660224556),(620,954842292148666441),(626,139652339056725),(627,68725584339012),(634,5111714453698180642838333906649228),(636,6789122477538799657095),(637,6107619350),(638,6174613557),(639,14831771680),(641,106114147147816),(642,8389140533),(644,138553297895580),(645,1134992877668769808),(646,51682751291421),(648,117661972824128),(657,631424682789104941212454092945),(658,468400752277233669),(659,74357498236005667501834391),(663,17047478477),(674,15053034108739421585474),(677,1153060607123431581),(680,129757942939812),(683,2576128482901506729126833940480006),(685,302088200514816231442559287346),(686,309517049491786097645614063637),(687,98834371703928847843557442),(689,97314161885257),(690,69823350931485),(691,74357129228999522687541286),(692,8523579421),(693,8523595835),(694,16710811732),(695,69827377684545),(696,46732801286149),(699,8523423773),(701,12148088979),(705,463918595744276548),(708,4612077867882409951261),(709,77380661164109754017267869),(714,8389320733),(717,633902376256387107658237477009),(719,9408965514403885097150),(723,69825297104943),(726,544994385696464934),(728,1144000075715813470),(729,77078356151918331220476061),(730,262463237855265752723526688774),(731,1783483730447704105),(735,756672915240050728),(736,1639378441399271468),(739,52230963478561),(740,138554371571884),(744,118208774864936),(748,105564390883361),(749,563000535318700052),(752,797212457570738214),(754,292768064733552672),(755,117661972627496),(756,138004548583588),(757,572024229865324591),(758,558512881428783188),(774,950360688592978068),(775,69827377741886),(776,1153061708313116862),(777,68725181644832),(786,116558702215201),(787,69823288403058128653295785),(788,16712114228),(791,16980549684),(793,2007092),(794,3911137635073478107165),(797,136905774579798),(803,68723436593188),(804,68725181644865),(812,5167644701),(814,1153060607526084765),(815,9445872497402972487837),(818,105562780344361),(825,8523423776),(830,77682819007700592556933288),(833,15089914069593136472110),(835,76473708774693921453768892),(839,9408979006508989161634),(840,1157565308813115584),(844,32038932580268223836233732),(846,1040471),(847,31435023117832311015792677),(853,13825794191),(863,2804229396311381688324),(864,1751936540138848260),(865,1751958533056086060),(866,1787965337157812228),(867,32038969428721474224758790),(868,1823994134176776196),(869,1842008532686258180),(871,1148557007965921468),(872,51682348703776),(876,3350811),(882,262474118076930293647676858374),(887,14352044320389790793794),(888,1783483730447679532),(890,1819512527466643500),(892,6174613569),(893,50582434357277),(894,563000536124137532),(897,3350845),(898,869298094323564692),(900,3252549),(901,3285317),(902,3318085),(903,68725181587521),(904,3252551),(905,17046528094),(906,14942340130748496445506),(907,14610298737421724516418),(909,20771337580030681127413450389388836868),(911,9150683996048519929873),(912,9334957825989352431752),(915,954843394345042004),(916,864771401797632064),(919,4575283464424686731308),(920,1144024264971591785),(921,9408979022451773505693),(924,3099179117818564100100),(925,1143994578694602878),(926,963850593599782998),(927,468430992672440327),(929,617050328923709508),(930,69824692879389),(938,1035937875122503761),(939,98967322140813),(943,1139537712271237289),(954,149741855825782718108185127149784916967428),(960,631425591586668718407416283326),(962,15053020596840490975298),(963,5704908829),(964,9298280533713791295624),(966,77078355922229802220929184),(969,4094124070),(971,77078356178955873983930530),(975,9408979018054733668509),(978,633902378470275654318923940002),(980,1144032512986611838),(982,1148538315932745878),(987,5839003701),(993,238715522013962260),(999,1117012568181407864),(1005,7181500489),(1009,712769),(1020,4026966036),(1025,414377898989232148),(1027,46734747738185),(1030,1116972980930379896),(1033,4095645602710534299716),(1034,544994933439070225),(1039,1148524020670759074),(1046,807168341448901064183173947460),(1057,869298643609600157),(1062,1139516821281816738),(1064,1139514621721690274),(1066,633883637795502616463772221585),(1070,4362567712),(1073,8523849822),(1075,6383316631413488566420),(1077,309521885379608565241174507566),(1078,69825297276990),(1079,69825163026505),(1080,468430990793293846),(1081,463922444504735766),(1082,1040509),(1083,69827176489022),(1087,4161183766),(1088,5838979125),(1089,262463237744544753136515039236),(1090,69827377815617),(1091,495453140528291910),(1092,69827377725500),(1093,4501284810151336230941),(1094,56630687998025),(1095,954868682642350144),(1096,101712879157288),(1097,101709120962600),(1098,16710795336),(1101,9408979022452780179644),(1102,1148557007965921461),(1103,9076897086833086128283),(1104,869296994543485073),(1105,544996034964226096),(1106,1157494381789249600),(1107,74357719601440902301991080),(1111,9335016377178527531072),(1112,81919253839900),(1113,1112492474403037332),(1114,869296994543542434),(1115,626473226744986175302556581920),(1116,900801844728102964),(1117,828750302299619351),(1118,5302198304),(1119,262470492037476332793191841836),(1120,633883637721715640168799756436),(1121,959370087072440467),(1122,633883637721724649017456173201),(1123,1139538264241840292),(1124,1153060607593439420),(1125,8053768264),(1128,113262516625542),(1129,8523571262),(1130,382843355748802580),(1131,69825901346878),(1133,9445872482560236716189),(1134,69827377463325),(1135,74962403890174455469899940),(1136,76170222797047273213313074),(1137,62267059200504391397392520),(1138,69823350849574),(1139,9482747966750613733440),(1140,136352864993385),(1141,136353804124245),(1142,136353804877944),(1143,74962403583863701855608849),(1144,846777897163325574),(1145,69825297129494),(1146,4362510374),(1148,9445881522749001547998),(1149,1139527816062607517),(1151,9445881522749001416894),(1152,1099008067021586501),(1153,95668719894569),(1154,262470492258846274375257702404),(1155,140200686117036),(1157,68726054076475),(1158,5132068673496107339699262071480353),(1159,4026966052),(1160,1130504673687797908),(1161,8523481120),(1162,58337681405931764137042065),(1163,4161183782),(1164,9002880403865561612461),(1165,614082944839132730715687534740),(1166,6174670913),(1167,6174613533),(1168,5030646718633210493919930423828551),(1169,16912310364),(1170,7121298997547969544253),(1171,9224480049370997866674),(1172,69827377856604),(1173,69823350874150),(1174,2535563672157237586459696556245024),(1175,46734747541533),(1176,69825901010985),(1177,6174613536),(1178,1153058410314793129),(1179,6493974569610130817105),(1180,1148555905367113890),(1181,68727664451629),(1183,1315111018065862660),(1185,414377898519330836),(1186,9445602263833211363488),(1187,8523579424),(1188,74357940935341591244529842),(1189,81919790981188),(1192,40136872370184),(1193,7047444454062500708488),(1196,57179504164932),(1197,307041168638452088749129244700),(1198,563009333223923732),(1200,990895282651799685),(1201,563000536661000252),(1203,382843355278901268),(1205,13422952529),(1206,905329640121639074),(1207,262470492037476332793527386156),(1211,46734747344916),(1212,32039928803546089866297350),(1213,51682751021085),(1214,68725785665568),(1215,139652339048534),(1216,69827176489054),(1217,9445881522749001547966),(1218,712774),(1219,963856088406081621),(1220,3557081110),(1222,17047404639),(1224,4362469408),(1227,139651399532625),(1228,633883637721724649018462871712),(1229,8523472958),(1230,62267059200502742129950856),(1231,46734412161056),(1234,66497856833787026402869393),(1235,631419243840446821342454792354),(1236,77380661164108104280064160),(1238,4094124054),(1239,57179504148488),(1241,68726725238869),(1242,495453140528185385),(1243,8523849815),(1245,69827377872990),(1248,1139511872942538909),(1249,846777897163235461),(1250,1099002564899086405),(1251,1035944471051493460),(1253,1022420481855627428),(1254,1139537157682937943),(1255,468414497984487432),(1256,1022418282630906004),(1257,307042379040096807564398149676),(1258,77380661420849018577494191),(1259,9408884439714182652111),(1260,712721),(1263,468418345805676589),(1264,14362534021),(1269,954842291477291049),(1271,900799095143538729),(1273,56631157776457),(1275,9298194926832661831741),(1276,9298059818841827450941),(1277,9445881518899099295766),(1278,9076766473646993752159),(1281,1837526928123895874),(1282,6107602976),(1283,6107168797),(1284,2535571097077574703578763847958534),(1285,72240106916522971331068040),(1286,10470162465),(1287,9150454357554480742416),(1288,14905536726140107472942),(1290,77078355922229801415622816),(1292,69825095532573),(1293,69825095966752),(1295,617050326775963684),(1296,307041168527758110209454997532),(1297,468430992672604201),(1298,131400163115070),(1299,1040494),(1303,47832111587335),(1304,1148557006153883817),(1305,9408979023552426025150),(1306,563009333223759925),(1307,131407545172048),(1308,5704884256),(1309,563000534983155748),(1310,7181500496),(1311,544759510679549847462585999500),(1312,16912310332),(1313,1135025313731870844),(1314,8389484636),(1315,68725651243067),(1316,9408965508355497582782),(1318,8389304387),(1320,9408979022453853921468),(1321,468430990793490473),(1325,68725651152941),(1326,68725651284027),(1328,3837386691975651647561),(1329,468430992672677920),(1331,12818202662),(1332,77380587498732848476881044),(1334,562979093835259945),(1335,69825297129531),(1338,117660629770304),(1342,9408947493956987895931),(1343,69826370846779),(1349,74357719596934553157623974),(1353,14942434715137905098818),(1355,1338799984786681399450123550998534),(1357,954842291477553225),(1361,562985690770808864),(1366,66498484090639526938181777),(1368,56629211316271),(1371,5369356320),(1373,1153061707239112815),(1376,1112492474403037348),(1377,119859250946199),(1378,6308986953),(1381,9408979023553499766974),(1382,6308831264),(1384,59380607614993),(1385,106115020243101),(1387,8523669569),(1389,68725181423645),(1390,756691059061342248),(1391,6789122481387224572037),(1392,1148557007496159389),(1398,52232909922324),(1399,311994441502579288907440308268),(1402,770065),(1404,6174728221),(1405,67),(1406,4362510358),(1407,633883637795502604911584362516),(1408,103366241099924),(1410,69827377856572),(1411,828761848581095571),(1412,9335047910077265846336),(1413,32038674249289998237212676),(1415,70125519857961785946972329),(1416,1139546507760279709),(1419,9187347846801680384148),(1420,68727664713788),(1421,532497),(1423,69827176489025),(1424,532528),(1425,532521),(1426,69825901346881),(1427,81917643235378),(1429,69827377815614),(1430,307042379040141845761037533250),(1431,1459226207484157956),(1432,69823350931504),(1433,6308929565),(1434,1144000075715551317),(1435,495453138514878481),(1436,138554371571901),(1437,35738289143849),(1441,70124818809616195329859720),(1442,4362461216),(1443,14965932064),(1444,35738289143837),(1445,4612240021110173220910),(1447,4362584124),(1449,314468809833471633322033012780),(1450,7416460411876467294344),(1451,51682885287958),(1452,86321663098964),(1453,6789194548878142374023),(1454,9408911461862038323398),(1455,262470492295739760873408970758),(1456,15089819494550180372486),(1458,73753182904654541010337960),(1460,14295171158),(1461,68725181546556),(1462,51682885484566),(1463,468418344933236773),(1464,1116979029250982008),(1465,252559716987521837668862312452),(1466,69827377405981),(1467,6308831249),(1468,614082944839146236566096216209),(1470,563000534513369133),(1471,16040902799),(1473,37782953604482289237344285),(1477,633883637795502612615481524381),(1478,712789),(1479,614082944839146241514569646228),(1480,6789194545579271716903),(1486,1139538264241643693),(1487,2150158272886700134584118252052486),(1489,57181517660207),(1490,9261373532570748764310),(1491,69827377872983),(1492,60480119447600),(1494,17614096554155175573891340048665821190),(1495,68725785665609),(1497,468414494830297093),(1498,495453140527947798),(1508,9076870067985173766183),(1509,56629010014249),(1510,46734613151773),(1511,4138077076589425978151056727736452),(1513,46734613127185),(1514,9076870068535266394151),(1515,544992182982221832),(1516,532540),(1519,1153060609606656157),(1521,8523579472),(1523,11207688245),(1527,37782953658532082238308398),(1528,46733271146525),(1532,2109623162728739484342333489594372),(1536,69827377815646),(1537,1004424227167240348),(1538,60480119504941),(1541,2150158270771006118245676865724465),(1542,1044962115666501694),(1543,6308831297),(1544,170161456418732482824153409256714609737772),(1545,14905541226988472541216),(1546,3136216737647807332357),(1547,671105070129446965),(1551,1148557009912004777),(1552,554003234286264358),(1553,572014334193680422),(1555,1040487),(1556,6308945958),(1559,5192923329947298464132501670740128),(1560,963883583378350223),(1562,1148557006153965730),(1564,9408979022452780179613),(1566,6198808617043026681896),(1567,105010273099817),(1568,9445881522749001294014),(1569,35738154827805),(1576,9408979015304142626978),(1577,46734613422109),(1579,8523301091694270054569),(1581,9445881522748867059900),(1585,2150098845719558045365482201071620),(1588,60478038868009),(1591,14905446628856108064800),(1593,122608030015634),(1594,1040401),(1596,1842030526073356337),(1598,126457260343401),(1600,77078356151939224357576866),(1602,35737685041172),(1603,66498779238544706290983045),(1605,67405252188283597323616392),(1606,57179973722149),(1610,262474118261451777580300820486),(1611,51682885386247),(1612,544996035299770441),(1613,14967029965),(1615,14315051718961883398148),(1616,3099179116718851145732),(1617,69822545518633),(1621,12886466733),(1623,42336096878621),(1625,139648446742561),(1627,14966030365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564240 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72143c2870039 0x1e2400e4315862a 0x9ce13a82728c73 0x72322c78d0039) (w 0xc4c00e464b9386 0x1946428801c8627 0x7232ac8550039 0x274400e466b9396)) (q (w 0xa4e149801c8cdb 0x7233dcb070039 0x29a400e4681913a 0x1a4e58b801c8d17) (w 0x7234acb010039 0x3bc00e46979182 0x1096212801c81df 0x722bdc57b0039))) (q (q (w 0x246c00e465d8cba 0xd7e1af801c8d53 0x722a5c54b0039 0x2b4c00e46b99582) (w 0x1b4e5aa801c8d9b 0x7236ec9a90039 0x28c400e46df9166 0xc46188801c8dc3)) (q (w 0x72180c3010039 0x23ec00e46e39382 0x1ba613a8b648dcf 0x72375c75f0039) (w 0x2c3c00e46ed973a 0x1bde588801c8de7 0x72069c0d30039 0x9d433e46ff8e42)))) (q (q (q (w 0x5ce0b9801c8cfb 0x72382c7050039 0xe7c00e40ed81da 0x1c66461801c873f) (w 0x7238ec2750ead 0x9d447044818902 0x1c86478801c84eb 0x72072c0e50039)) (q (w 0x183400e47239222 0xe0e1c1801c8c1b 0x7208fc11f0039 0x63400e41218242) (w 0x1c964b6801c831b 0x722cdc59b0039 0x189c00e47359232 0x11d40548c9e803b))) (q (q (w 0x20bc00588288153 0x3ac0be844688eb 0x21fc48b87f90442 0x163c12781c28c4f) (w 0x1d2610288b48e6f 0xec14e474d86ee 0x242c24486748eaf 0x1b2c441816d0ca6)) (q (w 0x3240608a6d0336 0x99448b8bcb0ff2 0xdfc2f0811282db 0xf741d686c88bc3) (w 0x194c5a585ef0dea 0x1bd22f7c6750cee 0x1d7e36483330672 0x9fe0648c1504fd))))) (q (q (q (q (w 0x182c0ca89210aa1 0x5e42dc85f507ba 0x118c38f81c1072a 0x1944e78737102a) (w 0x16341e88643049e 0x2f241ee44638366 0x1a44308460b8382 0x1622348c63d0d5a)) (q (w 0x9b4311458995f6 0xbfc14847618cc6 0x9b40f942ff84da 0x16f41f3893e8ecb) (w 0x1da6174867487cf 0x1df634e84c1104d 0x294c18f8abb1369 0x166e152859a8f07))) (q (q (w 0xa72205c1e50815 0x4020cdc19b01e2 0xfbc0898057016a 0x1e264c6860e87df) (w 0x1e2e2c986430e3d 0xd123c6c02d0115 0x20f4373854b06ca 0x2a5c16f86e4868b)) (q (w 0xac41e41dd83ba 0x2062015c2e305c2 0xd9627984c5123e 0x8643b7854b907a) (w 0x5941bb478f860e 0x39c3b7479184b2 0x1ac40a78161107a 0x2062073c37906ee)))) (q (q (q (w 0x167c41d84c508c6 0x1d4c23280e7045a 0x9b440f81f30f22 0xa3436f818f0c3a) (w 0x18c43cc878f0512 0xd7c3de82a501be 0x1942c781c281cf 0xa240bc824f1032)) (q (w 0x93e3f482a501be 0xc7c04687890689 0x5941c680910f22 0x13145b4824f0ea6) (w 0x63c136873d03e6 0xa2414687190322 0xa9406f86310f32 0x39c41f835f0f7a))) (q (q (w 0x222441f40e78fd2 0x1fa43c780e6849f 0x1504230875281cf 0x1dba1a2c14f02ca) (w 0x8f416880d91886 0x18e40ec866b0cda 0x16842bd818907ee 0x167e41d82b50cce)) (q (w 0x168641d84c7104d 0x243a31cc4eb1469 0x1e260648b4f0d32 0x20dc2ed86390b7a) (w 0x13ac2cf82e30366 0x20fa2cfc7e90b42 0x62437145db983e 0x2c56b88348c73)))))) (q (q (q (q (q (w 0x20ec15a85db1076 0x167e2cf883d0fd2 0x167c15a80971269 0x1ad449a40979076) (w 0xad42cf8097107a 0x235c41a40979076 0x18dc4c682b58016 0x20ec04b863b067a)) (q (w 0xcf415a883a812f 0x143c29d42b58a42 0x13b42308c3511fe 0x1dbc3a9856d1196) (w 0x53c3cc816102ca 0x20ec41f86af0c76 0x167e12689908a77 0x14ec04b87bd0fd2))) (q (q (w 0x14ee41e82b5029e 0x131c3a9842f06c5 0x20ec0a7816102ca 0x167e2cf87bc8bb7) (w 0x176c3f4814f012e 0x13ac2b6453b8a76 0x2c8c3de456d9076 0xa3231dc0970bb7)) (q (w 0x7ca357c31501b2 0xe04189822904c2 0x1ad40908219023e 0x14ec04b879901de) (w 0x20ec31d87e90566 0x20f42b6836281df 0x47c3a9815901de 0x47e31d87e91076)))) (q (q (q (w 0x1acc41f856d0ad1 0x20f431d87e91076 0x1c1413683cf01de 0xacc29d811f0d26) (w 0x47e41d863b0fd2 0xb4441e831b049d 0x8a60ac83628243 0x14ec09086550ea6)) (q (w 0x15b441d81250566 0x1e640ff80ef107a 0x48631d87e9023e 0x20f4327856d0ce9) (w 0x209a077c83f01de 0x1acc077424f81ce 0x20ec08f82d10242 0x31a2077c63b0fd2))) (q (q (w 0x9d435a837f047a 0x20d42e684850566 0x1fa429d88cb0016 0x3bc13281250c76) (w 0x20ec2d080970f7a 0x20fc3598afe823f 0x1fa4159853b023e 0x3bc06382650c76)) (q (w 0x3bc61f883b0b42 0x2c41a80970f7a 0x25fc41e40ef9076 0xacc3cc88db0b16) (w 0x3bc3b7863b0fd2 0x24c43de411f9076 0x25c41d800b106a 0x232c03281c08243))))) (q (q (q (q (w 0x20d43de819d0b0a 0x25c08f823d0016 0x134429140979076 0x48441f80970ea6) (w 0xacc29d8799023e 0x1dbc41d863b0fd2 0x21d441e409781de 0x25c359883f0d6a)) (q (w 0x25e31d87e91076 0x20fc35989990b15 0x3641368705056a 0x25c3148225060e) (w 0x1fa415980ef0ede 0x1e6441d853b0c76 0x241c0c78704812f 0x13cc1778a3a81df))) (q (q (w 0x20645d98ca0823f 0x1ec03e848511d2 0x8ac020875316f2 0x174110891710fe) (w 0x29405784df0226 0x47c3b7840b0276 0x82c1c086b1107a 0xc7c32181790596)) (q (w 0x25c077833f120e 0x20642c989ae815f 0x328426280190042 0x8842ae80eb104e) (w 0x28ec48b887f0336 0x1ef404b8265106e 0x220c2238a46823f 0x5f448b887f01d6)))) (q (q (q (w 0x1ffc41b87bd023e 0x1ec1158752823f 0x96c48b819503a2 0x241c0fa831f023e) (w 0x194c160411f824a 0x134c37a812185b6 0x2b3448b851f0e2a 0x1ffc41b88190b1a)) (q (w 0x55423284c504ca 0x209c04381150ea6 0x138c277813b026e 0xc7c08f84df09d6) (w 0x3bc04b890703ea 0xd3c41e40af815e 0x2be48380af022b 0x47e132834f04e9))) (q (q (w 0x220c41e81170241 0x3ac363817d186a 0x245c43f819b032e 0x1ffc3cc88370f7a) (w 0x99448381f5063e 0x54c2798932822f 0x45c50a854a8243 0x3bc057876f023e)) (q (w 0x452057c9070f32 0x36c3b787f905de 0x2bc05d890701be 0x189c61a883c81df) (w 0xc7c3cc88370f7a 0x96c1fb81d0822b 0x5e448b8195022a 0xc7c08f8221019e))))))) (q (q (q (q (q (q (w 0x3bc05780bb120e 0xa6c0a3813084c3 0x228405186030106 0x11943a98977071a) (w 0x54c2a0897b08a2 0x364068876f09da 0x2ec077882704c2 0xcfc18f8799015e)) (q (w 0xc2c08b876e8107 0x1e641a0808303fe 0x3543a940af920e 0x245c0ca81d100f6) (w 0x20f405784c51032 0x2134104876f023e 0x20c0ff830b06ba 0x1e6418f89070682))) (q (q (w 0x31c1b288268107 0x7fc42187f90ede 0x245a057c79905a2 0x1002077c21f0446) (w 0x1c545778b4b099e 0x16f437a85bb0866 0x47e275822a822f 0x1bd438681170916)) (q (w 0x17d4102826501de 0x1ffc41b88150b7a 0x20f2098c4650572 0x20642628827023e) (w 0x97c45a87530262 0x20c0578377047a 0x20fc3cc8a15107a 0x1e6439240af812e)))) (q (q (q (w 0x2df4329821a823f 0x13ac58c80c10192 0x1314089882701d2 0x47c13287f90176) (w 0x20dc62b8081106a 0x21fa08fc2d10ffe 0x3a42a08539028a 0x190c4138b8f09d6)) (q (w 0x194c5854131812e 0x26220a3c67516fa 0x29405383f71722 0x1c2c1d681da8413) (w 0x33436a86d70dde 0x138c2778209070e 0x7c0988485028e 0x9e40928b2702f2))) (q (q (w 0x20dc132831d0ff2 0x117c16881b30ffe 0x33641e811f1032 0x47c066835f0995) (w 0x7ac109825506ee 0x25c32180af03c2 0x20c3cc8a15107a 0x2d0c3a940af907e)) (q (w 0x3a44c4822b032a 0x9d427583c7171e 0x1c942628265104e 0x15fc2c688190102) (w 0x1e6450a883d015e 0x2be41f80970c86 0x15443a9871d0135 0x17cc2fa85b908ca))))) (q (q (q (q (w 0xf0c1f283e10b96 0x151c29383bf0aea 0x67441a863d0b2e 0x44c0748989032a) (w 0x8f43de80970b1e 0x15e42dc83e28137 0x2b4431e85970a8e 0x1d4c0ca883502f2)) (q (w 0x1f40e08bd70386 0xf441e3809b00ba 0x199c3de82750b1e 0x8f404b848504ca) (w 0xb6c28a8bee80fb 0x17dc04e8b4b1632 0x31a422f80ef0a72 0x1ffc11e807d1032))) (q (q (w 0x1ef4275858f107e 0x12ea03ec097015e 0x5b41098b4b08ae 0xb444218b190cee) (w 0x13ac13a807d06ee 0x1ffc3cc8837090a 0x994333883f0106 0x254203ec0af0f7a)) (q (w 0x26e04e84310376 0x163c12080ef0be9 0x150c2d286e8819b 0xc2c2ad86050ab2) (w 0x19d43b784e30152 0x190c3ff8b4b1706 0x9e40be88270c62 0x16e43de809705a2)))) (q (q (q (w 0x6ec025411f8b76 0x15541ca89af07b2 0x2a433486050a86 0x26c5668539025a) (w 0x209c31885b9023e 0x5f40bc858f0ff2 0x33413282d104f2 0x25c3de881908be)) (q (w 0x26e1ce89ae8097 0x1bd40dd84ef0e1a 0x12c14185f70cee 0x131440c845f019a) (w 0xddc168827902fa 0x29b42c78083106e 0x209c04b87bd04ca 0x45c386848a8097))) (q (q (w 0x1d4c45082b90dea 0x1ffc3cc88370f16 0x17dc2fa88270c62 0x29b4066858f047a) (w 0x131440c845f04ca 0x20fc03e88270096 0x12e04b80af0f7a 0x6744c480e90bc1)) (q (w 0x31443fc88350176 0x20f4358837b05a2 0x20c3cc858f0096 0x25c05787bd107e) (w 0x209c28f80528097 0x13cc33b8b8301ce 0x864109876f107a 0x1ffc16881ff060e)))))) (q (q (q (q (q (w 0x1f63cc804b0696 0x15c146826d134d 0x20d439086330a8e 0x1740ca819d0226) (w 0x5e410181c3037a 0x15e1bb8705047a 0x163c04180bb00fa 0x1ef441f87990096)) (q (w 0x15a03ec097015e 0x1ef43cc858f0106 0x25dc1274057812e 0x20f427986750bf6) (w 0xb4418382190ede 0x20f202bc34b00ae 0x2a616882191632 0x7a41e08a090e35))) (q (q (w 0x20f404e839b12ba 0xdec1bb86b1047a 0x12542fd846f0152 0x209c02984ed12ee) (w 0xe0c06f876f0072 0x20dc03e805701b2 0x12c2c780830ffe 0x2bc3de8097107e)) (q (w 0x14e21581da8097 0x2f6202bc15701cd 0x39c06f869505a2 0x15c42e80e680fb) (w 0x1d4c07484f880af 0x1cf4194824b0536 0xa3438c819104c6 0x1ef402b82d10512)))) (q (q (q (w 0x39c06f863300fa 0x1a54168885c80af 0x15c0a780e701be 0x39c02b814f0b3e) (w 0x15c1e884ca80af 0xa3203ec0970c86 0xab441e408384de 0x15ec1fb86ff01b2)) (q (w 0x20642ed82d10d2a 0x1dba03ec34b00fa 0x53c0a8811301b2 0x15ec1fb807d10ba) (w 0x74411e81ae813b 0xfdc04e80fd00aa 0x15603e81890af6 0x1543de83291675))) (q (q (w 0x251c025405580fa 0x3643b784ed02a6 0x15c413864316f2 0x1543f48165012e) (w 0x27629083f080fb 0x59403e80e90096 0x44a03ec0550fd2 0x1cf4265806f052a)) (q (w 0x98c13787050322 0x190c06c8225060e 0x12c04b80570c66 0x8a2037c0550fd2) (w 0x2be3b780a989da 0x1d4c02b882700de 0x2bc413406f80fa 0x58403e875300ae))))) (q (q (q (q (w 0x15602a87e900de 0x9e425f817b0ebd 0x15202bc2650ff2 0x11e4004406f854a) (w 0x146c41d400988f6 0xed444384a480fb 0x1f12057c5170b9e 0xfc36540e788d6)) (q (w 0x1ecc43a81a4822f 0x15aa08fc7e30b7e 0x12f43de41318a42 0xee2073c0e7023e) (w 0x10ac22f845d0abe 0x47e2c085cd0be2 0x1a2410c830f1879 0x17ec022811f0b72))) (q (q (w 0x308c4c083270c9a 0x1f0423587c50b02 0x11607387bb0f6a 0x18ac0228b250f65) (w 0x1eec6008b8d0f8e 0x6942ec404581ce 0x2b342e84045808a 0x1eec5c687bd008a)) (q (w 0x13dc3b4404581ce 0x51e19785a6823f 0x4ea0a8c2850bed 0x1ee2070c08501c2) (w 0x5b607387bb175e 0x7c432685d30ab5 0x7dc48741af8d12 0x3bc45f81f903b7)))) (q (q (q (w 0x16e42f885f70ba6 0x1d8c270830f035e 0x117c403892f0a72 0x1ed43e081a50ad6) (w 0x6be13280e70f76 0x77437280a71909 0x51c537832b0082 0x51e13288f311ca)) (q (w 0x243c3c4824916dd 0x2b3422f890d0ff2 0x1f040a387c90cb6 0x1eec3dc88e90f6a) (w 0x5b43e3862b01ce 0x51e02287bf0016 0xb1c11081fd11a9 0x14e427484870912))) (q (q (w 0x6940d7846d08be 0x1ed43e081470f66 0x39c3dd87b911d2 0x18ac02287bf0016) (w 0x8ca0a3c16d0f8e 0xf2c0f98549035a 0x1c84136818f0d12 0x36411286e3073e)) (q (w 0x14e461784ed0ec6 0xa94566845f029e 0x151c3bf8c810432 0x1eec3dc85e70c82) (w 0x18ac02287bf01ce 0x1ee2022c16d0f8e 0x51c02287b3181e 0x39c26085e6808b)))))))) (q (q (q (q (q (q (q (w 0x2daa022c045028f 0x17c41a885b91202 0x23a422f8ba90a82 0x1ee42a3849d0c66) (w 0x1eec3e384eb0016 0x1f220b6c5cb01ce 0x6b6494867114fa 0x15341ca88e912b1)) (q (w 0x127431981ad0b72 0x15d41d388a7045e 0x143c3d9816d0ae6 0x1ee43208547008a) (w 0x1f1c275800b0982 0x11428180e70f76 0x16e4204803482db 0x23a422f8c99165a))) (q (q (w 0x1ed40d285130a3a 0x39c3e287b9008a 0x11201ac62b0cce 0x19f432841ad8a42) (w 0x117c2f885b90d0e 0x1f242ef87a511d2 0x1dfc2e58035035a 0x19042a380450a1e)) (q (w 0x18ac00584c10f72 0x8bc453403582da 0x143c3e481a50d22 0x151c2ba800b008a) (w 0x190402280350a42 0xae4324872e806b 0x102420b848103e6 0x39c3dd877f08ce)))) (q (q (q (w 0x1ee422f81a50f66 0x224333826882db 0x1cac40384270b82 0x1b0c4a48469001e) (w 0x7cc15c826d0ec2 0x16e43e08555031e 0x2ea4124824302da 0x2cdc3a3845f0be2)) (q (w 0x1ee40d287b30b96 0x177c2ee80e70f76 0x1904260857f0f92 0x3e01a877f0a8e) (w 0x3c1ca8743024d 0x1d1c5d4823d08be 0x15fc0d287b3166e 0x39c26087b9006a))) (q (q (w 0xbc051400f8b96 0x3c0c880730aaa 0x90c0b685b9047a 0x117c2f88ba90492) (w 0x1ecc2e58b370e8e 0x177407387b9034a 0xd42bf87c90bbe 0x8c2007c5470982)) (q (w 0x117c007814f02be 0x15fc2e58b370e8e 0x1eec26087b9006a 0x3e0d287b301ce) (w 0x57c3b18a050c69 0x1eec3da87c1029e 0x8d4097412781ce 0x7cc088826f0246))))) (q (q (q (q (w 0x15241448291026e 0x1a2406c82110572 0x1f1c3b18a210cb6 0x13b4168823d0492) (w 0x15041aa835709d6 0x1f243bf87c1168a 0x1eec0d287b3024e 0xd422f804501ce)) (q (w 0x55c18f84c10f72 0x1ecc3e4850f0d22 0x4be022800b034a 0x3c0978b1b0e8d) (w 0x1eca007c1a50f66 0xc82097c1a51636 0x16e45a285f1086e 0x11a4344890d100e))) (q (q (w 0xb8c25c87c70c36 0x2bb43fc83cb05a2 0x1f0405d80ff15ba 0x1d8c320850f0f6a) (w 0x117c07387bb0502 0x1ac07d811282db 0x2b7c22084b8835f 0x6bc0f681130556)) (q (w 0x1904287812702da 0x39c3dd82810ec6 0xadc097874708be 0xd42bf8045001e) (w 0x1ecc00584c10f72 0xc7c5a7400f834a 0x18ac3e382e30f02 0x143c00786090c66)))) (q (q (q (w 0x1ecc3e4800b008a 0x302c1ab400f834a 0x147c0ab8b4f133e 0x6b400740358a2a) (w 0x17ac2698c20801f 0x17941aa41278b9a 0x1ecc38787c6825f 0x13043dc81ad034a)) (q (w 0x1ee20b6c0e70f76 0x6943d984c10df2 0x158409e41dd835a 0xa6c14c80eb01e2) (w 0x4bc01a82f7057a 0x172c356831f06aa 0x13b43c28b2d0e06 0x774270853309d2))) (q (q (w 0x199c32d8c7d08be 0x143c3da87c102da 0x18fc00787bf008a 0x6b40d287b30f92) (w 0x39c3dd84c10f72 0x112007c0450a3e 0x3e00787bd0a36 0xd648b804110fd)) (q (w 0x1424017841b09e9 0x1ecc26f891c8083 0x117c007868d034a 0x137c1cb40458f72) (w 0x3c02287c90f72 0x252c148400f828e 0x39e157800e808b 0x164c007857f0de5)))))) (q (q (q (q (q (w 0x61c144413d902e 0xccc44041478546 0x41608284b882db 0x190c477860708c5) (w 0x22f426b41a58366 0x6408b41ad925a 0x32a08bc3df07b2 0xf7c1ec8019007e)) (q (w 0x32e49c82e4807f 0x300a0eec32b06a5 0x11d20f6c7970b66 0x1564005885709d6) (w 0x10bc13b877883e3 0x80e272883283ef 0x826419849d0fe9 0x1d4a020c0410275))) (q (q (w 0x3a108c751171a 0x190c04b42238312 0x8c60bd890e844b 0x20642c9805f135d) (w 0x209c1ce86c1098a 0x9ec06380bd0186 0x1cac39682670e1a 0x1dbc11885c10e5e)) (q (w 0x20ec3ff8667061e 0xcdc397405f844a 0x17c528883f0cce 0x17e118862b0b72) (w 0x104c01d83df1031 0x17c02b84c508ba 0x2f2c14e80bd104e 0x9943fc8bf1033a)))) (q (q (q (w 0x3144109876f0892 0x2944168884d061e 0x1e643ff88370b72 0x15a01dc58f0c56) (w 0x6745e580bd0336 0x1ffc41b82650ff2 0xc3c3b782d10b1e 0x15e3cc8c510892)) (q (w 0x206422f834502a1 0x1ac43cc8c35098a 0x226c26f8a510b72 0x17e2c780570c5a) (w 0x94c2e587750891 0x108460185070c22 0x18ac61a8a511136 0x17fc237817d05b2))) (q (q (w 0x25dc3e189431006 0x1ffc41b876f09da 0x209c02b86b10f32 0x77a05ec58f00be) (w 0x11240cc819d0f26 0x124462085ff0c7a 0x18ac44d84df07fa 0x1fe4110811502f6)) (q (w 0x1ac433381b3106e 0x163c02f882700ae 0x2f605e81250696 0x67422f875700d1) (w 0x11242fb8bd715a2 0x31041be863d047a 0x1ac43cc8c350076 0x304064858f00ae))))) (q (q (q (q (w 0x31c3b7816104ca 0xff402f8827017a 0x209c05e80c70ede 0xee02b86cf00be) (w 0x3a02bc06f0fd1 0x644382405f83b2 0x864146406981ba 0x18cc14640bd8c5e)) (q (w 0x1a042108a508187 0x1bd208ac62f0432 0x2fc36482dd05e2 0x1d7406a877a817f) (w 0xc1c2178889104a 0xa94325807305a2 0x84c06285ee82a3 0x1dec16881ff02ea))) (q (q (w 0x296c31986cd051a 0x1ebc052826f09d6 0x1cec419882510a6 0x17443a82a515f6) (w 0x54625e81510212 0x1b342878617021d 0x354230877b0a72 0x20cc412875d09d6)) (q (w 0x544035804d10ea 0x2cba06ac4bd0206 0x7a45b586770042 0x1c2440b872105a2) (w 0x4042db84bd01a2 0xb744f7806b00e6 0xa9440e876b09e6 0x3e423f89fc821f)))) (q (q (q (w 0x25440808539074e 0x174035807308be 0x28342a041518c7e 0x43c0a8819992d6) (w 0x43c25e81f6821f 0x63c483410f8cce 0xc1c1bb828902a3 0x354086810f01b2)) (q (w 0x130411e800f054a 0x18cc14740d580de 0x5e415280d104de 0x19dc32983e6821b) (w 0x12f4520842f0cea 0x5c32582d1060e 0x402087c667054a 0x7040cb810f021a))) (q (q (w 0x436007805d0386 0x190425c81090c19 0x150429e87550a1e 0x43e026806b01f6) (w 0x70606c83070e09 0x1ac2178a0d021d 0x1304152810d097a 0x70c0bc81c117ae)) (q (w 0x1bc06a805d001e 0x344137828e81ab 0x3c2c780d4821b 0x43e182818c81ab) (w 0xe920c6c4c100dd 0x32dc45841c382a6 0x76606c80df085e 0x143c29e8baf0385))))))) (q (q (q (q (q (q (w 0x37c217818d03b2 0x288c40d41c381b2 0x18fc25c83a70796 0x147c4bc41d9904a) (w 0xe407d81d9175e 0x12442ff84690b52 0x257403783eb0202 0x34406e80bb0b1e)) (q (w 0x76606c80df085e 0x364217891f102d 0x70c0ec80df1162 0x15020e1c18d001e) (w 0x7660a781651536 0x5c22f84bb0585 0x3a407c80fb0e4e 0x20ac15281d90226))) (q (q (w 0x3ec05a872683b3 0x5840e081130322 0x76426f81f7084a 0x3c15284bd102e) (w 0x16e446f41d98cce 0xb444b18677072a 0x190c31981910e0a 0x3e407d810109d6)) (q (w 0x7a60ec82a50226 0x594112c96b0a81 0x13ac0f48231829e 0xfac41241d983b2) (w 0x6340e181d883d3 0x1d3a06ac06f01aa 0x22a0c6c76b17a6 0x137c344813b0b86)))) (q (q (q (w 0x13425c850f0a72 0x25ac08080fb0226 0xe7c3108191031e 0x1abc37186f70526) (w 0xa9406c816101a6 0x22e00882190c5e 0x14e427684630e81 0x44c02684b90a1e)) (q (w 0x9bc0c8810101f6 0xa2436f818d0c42 0x22c10c82a5017a 0x6943a040d392d6) (w 0x143c0c6853909da 0x354072808b001e 0x1cda0c8c96b00de 0x1d72032c74100ca))) (q (q (w 0x15044bc815910de 0x63451e806509da 0x12e20d2c96b02f2 0x18842d283cb0322) (w 0x19ac35c828b0066 0x40401c80fb034a 0xa9405d80dd01a2 0x121410c862f001e)) (q (w 0x1bc06a80e50116 0x2f3403241918c86 0x34c0c68179029e 0xa944b581910512) (w 0x3940458219001e 0x1daa032c06f01aa 0x22e4cb845f0ad2 0x32ca069c1af0e41))))) (q (q (q (q (w 0x22c2a085390a42 0x34413780bc8117 0x174c03340bd854a 0x289c19e886d07e2) (w 0x1dac3b9877b0a42 0xe404584e109da 0x1a408081af0176 0x35407280bd0432)) (q (w 0x1940b2806f054a 0xd24048808c80cf 0x22e0b2800300d6 0xb41bb895303e5) (w 0x404450864b021e 0x1abc37181af04da 0x1940b2806701b2 0x864317806f054a))) (q (q (w 0x35407280bd0022 0x364152872080cb 0x44c4f58a1e80cf 0x5e403380fb035e) (w 0x1b9c06c81610dc6 0x19e10c800f054a 0x12f440b85770ed9 0x19403384bd1066)) (q (w 0x4f403780d501ca 0x3540728219097a 0x1df4419406780de 0x19e0378067097a) (w 0x19c260858f00c9 0x7b2032c06f001e 0x194340865b022a 0x3943178011097a)))) (q (q (q (w 0x4603782a501aa 0xb3c08980b502dd 0x22d40e5826d0cc6 0x51c0c1881f06ee) (w 0x36418381610382 0x1ab2032c007054a 0x12c40ff83711416 0x1d40a3881f0e46)) (q (w 0x3ec080810f030e 0x1b7431f82a501f2 0x19ec0804067800e 0x19c089806d00ea) (w 0x1c3a64067854a 0x18cc3108734811b 0x60c0e880590972 0x18fc48386a106d2))) (q (q (w 0xa1c1b88b5a80b3 0x1b402c808d03fe 0x374068810101f6 0x1c15286dd00ce) (w 0x19e00386d280b3 0x19a046c14f0449 0x1640b2808d0102 0x1b840728065085e)) (q (w 0x166008806f06be 0x1092032c1e9102d 0x36418381610d2e 0x137c15286b703ee) (w 0x40407d847680cf 0x2f410c82a5028e 0x289c37589c6811b 0x743b840919066)))))) (q (q (q (q (q (w 0x1dec290833d11ae 0x7610c809109da 0x24640b84ed0ed5 0xa9426086390039) (w 0x76321835f00ce 0x662033c4c10462 0x81404540b581b2 0xa9405a825f06ee)) (q (w 0x37408080d90432 0x271c5d4408b817a 0x22c04640b59066 0x19e00e84c100ce) (w 0xe02045c0070e91 0x6b2046c2a50462 0x16ec2de80651966 0x222433a86770ca6))) (q (q (w 0xb440ff82131246 0x22c0c481c1011a 0x74003835f15f6 0x19c07286430d6e) (w 0x4402c80070e4a 0x13b42b4401180de 0x14bc6398bce803b 0x1884136804d0972)) (q (w 0x1abc0698113031e 0x1ddc06c81c10dee 0x3ec31982a5003a 0x20bc03480bd101a) (w 0x1dda02cc859097a 0x20bc02c8161003a 0x440378859097a 0xdec13682ca80b3)))) (q (q (q (w 0x5840e086cd0702 0x744174065854a 0x1adc0328777097a 0x344041401d90b2) (w 0x1bc02c801c80cb 0x23743bb401d8022 0xb4410c80e5060e 0x76008801d10b2)) (q (w 0x16607c80fb1019 0x72033c0d9035d 0x1dda00ec06f0986 0x39426183070242) (w 0x4403788cb0432 0x36448f87768107 0x117c0ac85408117 0x31cc211408d9196))) (q (q (w 0x44c02684b90612 0x1d64046877702c2 0x9b440f81f30f22 0x1c14146818f0c42) (w 0x1643d3863f0116 0xa943198065101a 0x1bc26188cb00d2 0x1360418011003a)) (q (w 0x137c275868101c9 0x130c25e882f009a 0x460378011003a 0xa3200ec5190c1d) (w 0x30a026c6090c3a 0x2e340084069854a 0x7cc4ea837880df 0x283429e4083903e))))) (q (q (q (q (w 0x1d3a045c66703ee 0x283456684c515ea 0x241c0f987910116 0x5c4034826d031e) (w 0x143c045c2a50e0a 0x1b7c0c789070d5a 0x23638282a5009a 0x4cc43388a10f19)) (q (w 0x1a8464d8c7306ee 0x102a05ec3cf02e2 0x2f435689070416 0x1b7c008849b02c2) (w 0x9b438282a5009a 0x2b2a05ec06904de 0x2f404640c3986a 0x1c140b880c301ca))) (q (q (w 0x22a046c2a50dbe 0xddc07281610a36 0x7cc041822d0d62 0x5c4152804d0dbe) (w 0x1a413680110e0a 0x544382818f011a 0x1a7401440698e0a 0x1a43828011171a)) (q (w 0x4424d84ca8053 0x22e28d89f280d3 0x142a046c1730f29 0x146c05ec53d13b2) (w 0x53c0b28219060e 0xc14046881f06fe 0x44014806f054a 0x4450680bc8187)))) (q (q (q (w 0xbe44508219060e 0x30c11686110a1e 0x1bc046881f03fe 0x2e0a05ec029060a) (w 0xc627986770062 0x86407284f30451 0x30c444875c8187 0x86407282d109e6)) (q (w 0xec41e98b048187 0x7423289bb066a 0x30c3bd87410a32 0xc1c168801115f6) (w 0x7fc109821901ca 0x30e01480bd000e 0x16c2068caf90ef5 0x86407283070c1e))) (q (q (w 0x26340b28655063e 0x4424d8007054a 0x2f605e80290186 0x62433d8b5b01f9) (w 0x126c152835f0d52 0x1acc1b983710022 0xa405e800703fe 0xccc2fd886a8187)) (q (w 0x2db405884a709f6 0x131428d80f50ed6 0x2e342c780310eda 0xa94061800f15f6) (w 0x864072830705a2 0x7fc109801106e6 0xc601480bd000e 0x1acc01885950eed))))))))) (q (q (q (q (q (q (q (q (w 0x86407283070022 0x1ada018c029017a 0x86401880bd098e 0x26dc06840b18052) (w 0x39418380b1085e 0x4401880290432 0x2e342ca88b08053 0x2c65c688328063)) (q (w 0xc601480310021 0xc407281070c89 0x2f60148015054a 0x2e3401480df0ef9) (w 0xa406f80bd0162 0x37c03440bd8022 0x20ca034c029017a 0x73445c40c3839a))) (q (q (w 0x3460148011017a 0x56432281f71265 0x239c083859b0ea2 0x22e403480d11066) (w 0x364152834b1162 0x2f400a802901be 0x3a00ac011171a 0x1914419406980da)) (q (w 0x23401880e50efa 0xa406f806f054a 0xe4a018c029020e 0x20a41b5845f03ee) (w 0x5423a80311172 0xa406c80df00de 0x135400740118022 0x130c04b401584ca)))) (q (q (q (w 0x52014c643171a 0x18dc061401581ea 0x11d426482b1102e 0xa432184c3012e) (w 0x239c0e688948063 0xd2c26180970062 0xc6321802908ea 0x11d401880150021)) (q (w 0x190c26180970052 0xbbc2798676802b 0x5626380148063 0x2eb2036c1d5001d) (w 0x262422a80b70942 0x1b0422380cd0e0e 0x994517817d02ce 0x1be16d847108e6))) (q (q (w 0x8422d840307b5 0x7ec65086f500c6 0xe1c16d806f0442 0x2bec2fd847308e2) (w 0x9945368a2f0b26 0x23615d8a7e80df 0xd405bc01f0e71 0x4a061c87f017b)) (q (w 0x2ada068c5290a56 0xb7c34188bf1406 0x17a434440d382ae 0x3f602788d081ab) (w 0x2b7a083cb8d0bd9 0x18fc013410f82be 0x45631e83a2804f 0x1aba090c6330e69))))) (q (q (q (q (w 0x196c3cb41338c5e 0x51e0058690827b 0x59a0a8c63d03c5 0x2bec3af416782fa) (w 0x5c61e380d882df 0x3a0b9c25b001d 0x97c007418384aa 0x6362cc800e8313)) (q (w 0x3a0c7c5a3001d 0xa8c00741918b3a 0x1ee03d800e8333 0x3a03fc07f001d) (w 0x1d400740818102 0x1c6038800e80eb 0x3a0c3c187001d 0x6a400741a5834e))) (q (q (w 0x6a60d5800e834f 0x3a0c2c185001d 0x1e4007418b8316 0x6ae154800e80f3) (w 0x3a0e0c1d3001d 0x75c00741c383a2 0x64e0d98192801f 0x24b20d9c1b3056d)) (q (w 0x50419981490672 0x9945e5898914da 0x88c2a941cb833a 0x39c2c541cd8c66) (w 0x74e318855483a3 0x1faa0eac1951851 0x27a005c00b002a 0x64a023c0a3008e)))) (q (q (q (w 0x6342bc402d805a 0x75e0648b72813f 0xdf41fe822d0cbd 0x76618789831882) (w 0x40205cc11b0171 0x2922038c07900e2 0x288c2e5860114ce 0x318a03cc19d136a)) (q (w 0x61c14441e381d6 0x6c403640dd81ba 0x1ec089418780be 0xfbc13883e88363) (w 0x8c010822083d3 0x1fe416d81668043 0x12fc11040238442 0x1ca20b7c16f02fa))) (q (q (w 0x7b644980dd00ca 0x262090c1990241 0x228c11e80a10832 0x31ba0ffc5cb16fe) (w 0x281456687150292 0x8160ab88bd133e 0x13b434483030ecd 0x1d4080420b89be)) (q (w 0x83402f421980d2 0x1aac04c4207840e 0x88c37140998886 0x8963ed881c841b) (w 0xfca0d8c0bb0361 0x81457e422d98f2 0xb4c069420595f6 0xd545588a39140a)))))) (q (q (q (q (q (w 0x2bec10283291036 0x55c1e4822504ca 0x3cc2b0840c840b 0x1a0c2a285150be2) (w 0x22f4566854105c2 0x2bec47a815717b2 0x20a422f82651562 0xf241128205102e)) (q (w 0x123408b40f38cce 0x6c4d741178182 0x8ce3658b5f0463 0x8841de80f101d6) (w 0x13b43c281170ff2 0x2bec2a08a05117a 0xfca125c45f04ca 0x13a408b8c050b9e))) (q (q (w 0xccc25d821b09c2 0x9fc22f8afb0282 0xeaa10dc7f90182 0x14e43c2824f8b9e) (w 0xd409f814316c2 0x2bec3fc821b10fe 0x7e44ef421b88be 0xccc19c81de83f3)) (q (w 0x1384119878484ab 0x8cc08b89668467 0x1384127878516be 0x4fc0a180eb0a72) (w 0x7e412a887f006a 0x2bec12581530436 0x1fac3f2813f88be 0x89433380f30fce)))) (q (q (q (w 0x141441840f38792 0x10ec5d74205840a 0x1f9410dc4eb08be 0x3cc10287f30fce) (w 0x84118822081e7 0x88c0e142058192 0x2d7c276848e8463 0x1e4c075860305ee)) (q (w 0x8c40ca829f0532 0x1c04080803900d2 0xb4438a80dd00ca 0x281445e812f047a) (w 0x2c845ec8329133e 0x8940d58afb02ae 0x196072862f0792 0x192119c7230d45))) (q (q (w 0x298c45f40658e1e 0x65414c87930c02 0x8f412483550462 0xca451c8a05168a) (w 0x89457d81571642 0x2c6c3a7807b0792 0x196032881b0356 0x22fc27884ef1441)) (q (w 0x1ec11881950f26 0x90c12884cd0ea2 0x2b342a0823d0492 0x55c5908bd9117a) (w 0xf2411281ab15f6 0x3cc032881708be 0x13b4106876680cb 0x19c0f6420d8356))))) (q (q (q (q (w 0x54c3a581e70ece 0x8342a0822b029e 0x19e22f81ab0c5e 0x1ec0ff80d90465) (w 0x54c3a582230ece 0x1504115850f029e 0x1af407284eb175e 0x1fac0d5864300ce)) (q (w 0x14443f2863f08be 0x19607980650fce 0x4a02ac1ab00a9 0x11c05080890126) (w 0x2ac439f80be808f 0x19e06285fd0bf2 0x5840b9890706f5 0x1ac407381d1061e))) (q (q (w 0x2fe3b9813e8127 0x4f2062c1950381 0x14ac12b40f3800e 0x2fc5f882d101e6) (w 0xf24073863f0696 0x24c32d86b10022 0x2e8c21c40bf800e 0xa9c2ff82d905d6)) (q (w 0x244497815317e2 0x2bec05f881d0ed6 0x1c04980110792 0x54c12540bf80ca) (w 0x2fc420881b0ee2 0xf24003834b0126 0x208a05fc0650022 0x2fc4278847027e)))) (q (q (q (w 0x19400883c90696 0x3c40d18870817f 0x60c06541a38766 0x32e1bb823d02e6) (w 0x40425d8085126d 0x44c07480f910fe 0x1d3c0c4807b035e 0x13ac0b881610456)) (q (w 0x4456d80e70ed6 0x19400880bf0436 0x2b3428780f2817f 0x1e54049876d02a6) (w 0x5c603280bf102e 0x24e40d7c5cb1491 0x8f40b981831752 0x6411041c186ee))) (q (q (w 0x6601089af0036 0x2940ca82190385 0x5e405b8ca11312 0xb441b8890f0ff2) (w 0xe3c378401b81ce 0x3ac0d086c51942 0x241c43f891703ea 0x143c26c4021863e)) (q (w 0x841bb81c10312 0x4940b081a30036 0x39c3fd882b0f2a 0x19400c81711062) (w 0x2fc40b88290b0e 0x1db40fb841e8037 0x2e2a052c8310ff6 0x7440d181830042))))))) (q (q (q (q (q (q (w 0x29409281610036 0x39c0b888310032 0x1fec415879500ca 0x2fc41488170b0e) (w 0x261a00dc0650022 0x39c025834502c2 0x1943468b8d1032 0x22c40b40218036)) (q (w 0x6c0108829104e 0x2ada010c4c10037 0x8b41ac406588ae 0x31bc196832301a6) (w 0x2bec51c80650e2a 0x5c60ab80bf940a 0x840d0cb8d106e 0x209a0e0c0210a22))) (q (q (w 0x840e087e70f6e 0x74629480128383 0x7040f6cb8d00a9 0x19c0ba41f58042) (w 0x19e27b811f05d2 0x153c1ca861f0089 0x1162dc86330aa2 0xc4403681a5030d)) (q (w 0xd1a08fc0810356 0x47a0bac963072a 0x70400d818f0446 0x1d9208fc1f50f2a) (w 0x19ac14588310dda 0x6941ac82d105d2 0x17c0368187047a 0x1e540c782230c66)))) (q (q (q (w 0x7040d5801b0102 0x1f9c08f876d02b6 0x2a43a9411f83ea 0x584054c1650ede) (w 0x1a345c680210096 0x24920e0c11f01ce 0x5e40c2890f120e 0x2f7c00941f580be)) (q (w 0x1ac432d868f004e 0x254009420d800e 0x86600386611272 0x17a118c1891229) (w 0x112119c18900fe 0x58c0fa404585a2 0x1fe0c7818900fe 0x1fc0fac9d90ea1))) (q (q (w 0x70400d811f01ce 0x60c0bc805e80ff 0x926168884d121e 0xdec44d814f09fd) (w 0x1ac404080e70492 0x1fc052862b186a 0x20a40038021104e 0x70400d818f023e)) (q (w 0xb641db86c48037 0x281c010c8bf0e2e 0x1fe0a980650cb2 0x6e08f801b0021) (w 0x39c007851b03a9 0x8940b840a58102 0x15e41e58238823f 0x26720e0c6ab0aea))))) (q (q (q (q (w 0x1d9c3a581d580f6 0x86c125815302aa 0x926112811f0fca 0x196c31581a70415) (w 0x172c3f985b90aea 0x2ea410d84b70bee 0x8f408f87e508be 0x275c31e81c10492)) (q (w 0x6c003818d0a8e 0xd40978482823f 0xca45908bd9042a 0x1f92097c8f502ae) (w 0x47c2c6881d02e2 0x47c28881a1023f 0x29d40d0811f8982 0x24e4257411f823e))) (q (q (w 0x210c073837702e6 0x18f42ba8573034e 0x172c2b141a182c2 0x1ac462881c506f2) (w 0x6422f8bf8838b 0x504125421595f6 0x926132829d122e 0x1d3a127c18d0035)) (q (w 0x1dac0488229044e 0x163461a81c4844f 0x1d6c0c481d4838b 0x92c25b815503ee) (w 0x89422f834b0382 0x18f42a389d70b1a 0x47c07381c5049e 0x141a0e0c0070036)))) (q (q (q (w 0x320462d852907fa 0x1c628862b027a 0x89a08ac6b1022a 0x1ac462880e70126) (w 0x6c00381c11046 0x614062413d823e 0xc7c483891702e6 0x61610d813c818b)) (q (w 0x210c065823112d5 0x39c31e81a10bbe 0x3140c6854702c2 0x32e27580e7031a) (w 0x210c118822b0e9d 0x31407381a10bbe 0x32c2bf854701ce 0x199c27581850542))) (q (q (w 0x47c00d8007027a 0x12a062c4c104ca 0x1a3407380930152 0x47c0038b8d0662) (w 0x58413a40a9818a 0x39c5c682650096 0x1a3406280a90cce 0x19fc14440a9823e)) (q (w 0x151c111854f0066 0x2ce414440c58c5e 0x153c2a98033083a 0x151c0c682230c66) (w 0x231c0e883008197 0x88c06289d70066 0x3163178547031a 0x39208fc26d0515)))))) (q (q (q (q (q (w 0x6c0d584c1018a 0xf5c20a413d8152 0x28e457d84ed0a1a 0x14a41a18252830b) (w 0x172400981e103ca 0x153c0e689d7083a 0x151c0c682230c66 0x199c35e80a90036)) (q (w 0x7b209ec643027a 0xa2209ec13d0152 0x154c019841d01da 0x63411186330a9e) (w 0x4f2019c1990a8e 0x1c2054c0a90022 0x1724090820704de 0x18cc2a78553083a))) (q (q (w 0x6440cc85470446 0x6c2ac812e80e3 0x3b605487e71056 0x133428f84ef0459) (w 0x2b342a083590646 0x4860ab845f169e 0x3b209ec4c1102d 0x28ca0ccc01b022a)) (q (w 0x241c2328159168e 0x2940c481730ea2 0x209c1b588170322 0x1c049876d0332) (w 0x3b4054801b0c7a 0x1c441ce882c8127 0x138c052c7170e12 0x55425b8065080e)))) (q (q (q (w 0x6662c6801908be 0x8c2052c45f0149 0x2ec168811301fa 0x70c0bc8221121e) (w 0x294214899d0d56 0x13bc3a8818900f6 0x58425b819909c6 0x39c3fd882b0ab2)) (q (w 0x117c24d80931062 0x130440b858d0032 0x296054801b01da 0x117c05281f7096d) (w 0x2a404984c1102e 0x3dc0b58b72814b 0x220428d8c290672 0x156407bc58d0032))) (q (q (w 0x3f6054801b0ff6 0x6a44c48b591175 0x2d640f44199832a 0xf840f988430202) (w 0x60c0c583c307ca 0x3c036857902e6 0x64404085470332 0x1db40b080fd102e)) (q (w 0x20c405288270b12 0x18f400380e70126 0x24e07680a90036 0x130404981ab0189) (w 0xb9c0d640a58036 0x2f645a282d7080e 0x205c05280e502ae 0x24c3fd882b0982))))) (q (q (q (q (w 0xcc00d40c58152 0x2a404980c50fce 0x3143f380a500e2 0xce054801b0126) (w 0x24c3f180110fcd 0xcc05488270152 0xcc21e81708067 0xe9c5d286a680e3)) (q (w 0x127c3c1831f01d2 0x1fa2049c63f1796 0x199c09f403b8076 0x2962c787eb0fda) (w 0x294054c4c10fc9 0xcc0388b8d0076 0x194502800c814b 0x26d4021813f0282))) (q (q (w 0x2b2c00985cb0812 0x24c2d6831f0a56 0x199c0ce8bcb093e 0x9c2c78afb0c7e) (w 0x365c6803b0d62 0x143c599820d0ee1 0xec052800d01e6 0x360198071171a)) (q (w 0x22fc5b0817b0441 0x28e4502853d0f0a 0xce40a0814900ca 0x2f2c24f85ad0666) (w 0x9940cd8afb033a 0x86c260881a804f 0xcc0068027108e 0x340138834801b)))) (q (q (q (w 0x2ab2006c033171a 0x123434f402782be 0x10e13287f904f2 0x4743d683cb0201) (w 0x28fc01340938026 0x24c052c3f90112 0x3160d9874b021e 0x1ac43cf8a3711f1)) (q (w 0x163c31e8643018a 0x4543b340c58cb6 0x3a406240ed801a 0x1b1438b842901da) (w 0x77c15c89ad01d6 0x13a402182d103f2 0x12dc06684df09c2 0x117c124814f02aa))) (q (q (w 0x343ed82050496 0x163c0cd807115f6 0x1f92062c03304ca 0x314076c4c1022a) (w 0x1afa062c071001a 0x12dc51c817d08be 0x54c1108495038e 0x9940cd80c709da)) (q (w 0x4c330809281fb 0x1c5c21480a50127 0xae452180eb0d8a 0x9540ef896110fe) (w 0x13a402182d103f2 0x3343ad84df09c2 0x117c1248155096e 0x66c57d82050496)))))))) (q (q (q (q (q (w 0x58442782650b1e 0x6043f980fd0ef2 0x3401980fd018a 0x117438d40a580e2) (w 0x66c10d84b708ae 0x29142b8826515f6 0x294062c4eb038e 0xce410e40a58066)) (q (w 0x9940cb80ef0482 0xafc24383d8819b 0x1cac38b8169080a 0x3ac36086c50d92) (w 0x13840fc81df135a 0x117c12484b70086 0x15c457d85590fb6 0x3f4132858f0336))) (q (q (w 0x3b40c04043819a 0x1c4019800d0086 0x14ac29480130812 0x3601980c5014a) (w 0x65c43f81e307d9 0x9940cd88f50652 0x20dc0b8803a80e3 0x2960198b8d001a)) (q (w 0x3405280c50661 0x2c8c019400d8066 0x6f40bc82fe814b 0x3160ca822f03e6) (w 0x9ac24980eb007d 0x292403183d5063e 0x4440bc81ff037e 0x12e431081330522)))) (q (q (q (w 0x67431f85670c5e 0x196c2c78079074e 0x6ba01fc15f01b2 0x67414f8bb5063e) (w 0x91c01f866480c7 0x3641488179037a 0x1fb431781e70ece 0x18fc25c8621033a)) (q (w 0x1f9422f8079074e 0x196c03180e90982 0x1e1c008858f0fd6 0x4426087e508be) (w 0x79c3998766807f 0x344599862f0022 0x39401f80638a1e 0xfe00680a50066))) (q (q (w 0x1c5459682411421 0x19451c8a05116e 0x31454583fc80cb 0x16e40a386891956) (w 0x18fc5d485f70b96 0x1e622f862f0cb6 0x292427485cb13a5 0x31618f83330976)) (q (w 0x79c58480e10125 0x82c29c40938ece 0xa4414f85490286 0x15f43108195045e) (w 0xf144eb81470972 0x91c06280930bba 0x1ccc03280790482 0x151c38f874b02be))))) (q (q (q (q (w 0x2bec003868d0c86 0x1fb4019858f0cb6 0x18fc317803f0ab2 0x1d9c06c80e503ce) (w 0x3400880a508be 0x3400880a50fca 0x91c062826a80cb 0x1c2a380790482)) (q (w 0x1fb4019858f0cb6 0x36407281e7007e 0x2943f2845f0ece 0x5c074800d0022) (w 0x19407c80fb0202 0x117c05440178982 0x54c032c541007f 0x44052801709da))) (q (q (w 0x3940528063001a 0x28140564017801a 0x10b4353864d0ce2 0x14f42a0831f0a1e) (w 0x2934126863f06ae 0xc5a031c4eb14ba 0x19203cc5390976 0x190c00886bd00c6)) (q (w 0x13ac3338033001a 0x5743384063802e 0x147c4fd829b09a6 0x50c28a80790976) (w 0x27144d940658a72 0x18fc032407989ce 0xfc275858f15f6 0x190c00886bd02ae)))) (w 0x5c3338033001a 0x3f80c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31435871731116695655612432),(3,163),(4,117112150016204),(5,16710942784),(6,1148534461332889653),(7,8560118009300832550952),(8,1581108),(9,14631420108),(10,2040001),(11,9408807868068311015509),(12,57179504025605),(13,1148544363044741160),(14,69827377684542),(16,144294678971646624732074257953136798908420),(17,309517049565537041295142453266),(18,139102516093015),(19,8117490733720443977873),(20,2039893),(21,66801047699485813583093813),(22,774709855079800873),(23,116561655931021),(24,68726724927517),(25,140201960611880),(26,4161183751),(27,76170886807767536089759877),(29,631425892489386011879748837417),(30,2231327531125035324546893402669072),(31,9408839394920875630677),(32,5111692167150437792732466264572044),(33,4685543664146420974388761338486825),(34,70123748560647611488903220),(35,539804727765020336780639010951),(37,7896075759441578803286),(38,1130506872912248884),(40,38387305905893201368490013),(41,802217790291357126808402755657),(42,117653515960360),(43,117653516058676),(44,1117010915222388856),(45,609136323133350497794323972231),(47,8560118009300698333224),(51,309517050192951541224790564893),(52,9195020328),(54,8560118003803140194344),(55,20771641868170937930747362685458128924),(56,3911007016939516403716),(58,9195003944),(59,7416419867934143463557),(60,9003029011654389751893),(61,9731907624),(62,136353804124255),(63,262463237560086321247270518788),(64,13490004008),(65,42540468498610614810766361070618902690),(69,6912925769),(70,69826370838587),(72,954873082635067464),(75,14362280022),(76,6494006103054195196040),(77,97926828689896449777926148),(78,1040406),(79,9076838540037124833320),(82,140201960611905),(84,118210385477696),(87,57181517570127),(88,139652204838999),(89,69825297104934),(90,76775276002623160232517680),(91,3099219652964123844614),(92,7748474770410060284051),(94,25389729846883475748216853),(95,477428294107963424),(97,3099332256699643035669),(101,76170849986356776333115432),(102,3557154857),(104,140202699579596),(105,2150158270166174269051089235386414),(106,76473561164703737054724260),(108,10537312308),(110,846777893941313576),(111,14295408692),(114,16912449588),(115,12953526312),(119,7449518127),(121,1148557008100319425),(123,36573769570986873468657704),(126,46732801286173),(128,9798992004),(130,9076798001593970114745),(131,68177841971287),(134,1098979475155214388),(138,9408979015305619210433),(139,8295763047532366175352370523185173),(143,9002857887516893413428),(144,4612163440124493307964),(147,572014334193565743),(148,69826102444097),(149,67625669992521),(150,51130847731741),(151,477437639956799528),(152,1040443),(156,66497856833787026402918545),(158,118211727753288),(159,307041170114380780675462070325),(168,5172618635912188359347474317852807),(179,262469584605138265085242023954),(181,6308945939),(182,5838954549),(183,2150192928557785636018736511205382),(184,58279821058101),(185,106114751766568),(186,8560027909265772159036),(187,69827377504316),(191,1315075283132653589),(194,3911115114326494806045),(195,70126183868674899044253736),(196,106114751537192),(197,11074052136),(198,15638257704),(199,15638011944),(200,128108608430120),(201,774709854475821097),(205,3355779079),(207,1144052852273684565),(209,57181517455367),(210,96218475716648),(211,127005338427432),(212,127004801294376),(213,12415565864),(214,2535563666717071398193865270067232),(216,6789122477538597470229),(225,6789194543930004275240),(227,50583239565331),(228,69827377619015),(229,37782843036611686357704745),(231,14647097636781151133702),(233,1062973771169169572),(235,16949381114498092921570285866442702854),(236,5192928284428497930479447842226333),(237,32988906004525),(238,69827377504309),(239,307041168638452088749129302044),(243,1139514613868953628),(247,604183051597523993776805355668),(248,1135034113918435421),(249,102266259734690),(250,116557896933460),(252,57179973853229),(253,468401852191678500),(256,562993938785738793),(257,139652339761278),(260,76775349789647836401344565),(262,9408979014755863240861),(263,138554371514557),(264,117661972430864),(266,257522358473222617757667966982),(267,57181517258799),(268,9408969993260071264399),(272,3557064724),(273,11073388584),(274,13422649448),(276,6174253073),(277,753681),(278,262470492037476332793661702193),(280,58337681405931762861875240),(281,70125113998062017532010536),(283,139654017433791),(284,16040190086),(292,307041170114299709284495564838),(293,307041170114299709284495564832),(309,3910988990995329368068),(313,12013756469),(324,846777896022474804),(358,9445881518899099820187),(363,68723839295520),(377,314474552304838721562902642716),(382,139654620708951),(390,28412966872730374338822148),(392,6789185535631103860788),(393,9445872477611964604468),(394,139100905775156),(396,6308945990),(402,4990044759106894365655393764933680),(408,138552828133500),(418,7896075746792631353417),(435,69827176546369),(439,4685941425714160476201),(450,314474552821482678460743172149),(452,262468981064588178354757353476),(453,69825900986415),(455,68723436593172),(456,950348591616016516),(459,8523579465),(460,68725651234869),(462,1459212463857246212),(472,68725785714768),(477,12027736546106405347334),(484,126457259958377),(486,8523726907),(501,8523849813),(502,292768064666509353),(504,8523595798),(509,11327819770381442570396462113670363487287195615238),(515,68724644716576),(519,1130524467044843668),(520,5839126560),(533,59380607868999),(535,116558702551133),(538,69824827482185),(540,1842030525603495980),(541,52232976990261),(546,68725584355401),(551,6174613521),(570,116556286443604),(574,76473634987712128990503090),(591,56628405936150),(593,116561118158912),(596,62569032400989367489888392),(601,117661972529180),(603,6174670901),(607,468396903785209861),(618,56628204609558),(637,6107619350),(638,6174613557),(642,8389140533),(648,117661972824128),(658,468400752277233669),(683,2576128482901506729126833940480006),(690,69823350931485),(692,8523579421),(693,8523595835),(695,69827377684545),(696,46732801286149),(699,8523423773),(705,463918595744276548),(708,562997785734217757),(709,77380661164109754017267869),(714,8389320733),(730,262463237855265752723526688774),(739,52230963478561),(740,138554371571884),(757,572024229865324591),(773,40878588655868438485289975538365308936),(775,69827377741886),(777,68725181644832),(786,116558702215201),(793,2007092),(803,68723436593188),(808,1139514621251829812),(812,5167644701),(814,1153060607525888052),(822,1022418281489924148),(825,8523423776),(835,76473708774693921453768892),(837,77380587498732847335899188),(844,32038932580268223836233732),(846,1040471),(853,13825794191),(865,1751958533056086060),(866,1787965337157812228),(867,32038969428721474224758790),(872,51682348703776),(876,3350811),(881,1139511871801630772),(882,262474118076930293647676858374),(888,1783483730447679532),(890,1819512527466643500),(892,6174613569),(893,50582434357277),(894,563000536124137532),(897,3350845),(900,3252549),(904,3252551),(905,17046528094),(906,14942340130748496445506),(911,9150683996048519929873),(920,1144024264971591785),(925,1143994578694602878),(930,69824692879389),(962,15053020596840490975298),(980,1144032512986611838),(999,1117012568181407864),(1005,7181500489),(1009,712769),(1020,4026966036),(1030,1116972980930379896),(1033,4095645602710534299716),(1057,869298643609600157),(1073,8523849822),(1079,69825163026505),(1081,463922444504735766),(1082,1040509),(1083,69827176489022),(1087,4161183766),(1088,5838979125),(1089,262463237744544753136515039236),(1090,69827377815617),(1092,69827377725500),(1093,4501284810151336230941),(1094,56630687998025),(1095,954868682642350144),(1096,101712879157288),(1097,101709120962600),(1103,9076897086833086128283),(1104,869296994543485073),(1106,1157494381789249600),(1111,9335016377178527531072),(1119,262470492037476332793191841836),(1122,633883637721724649017456173201),(1124,1153060607593439420),(1125,8053768264),(1129,8523571262),(1137,62267059200504391397392520),(1138,69823350849574),(1141,136353804124245),(1142,136353804877944),(1153,95668719894569),(1154,262470492258846274375257702404),(1155,140200686117036),(1159,4026966052),(1161,8523481120),(1163,4161183782),(1167,6174613533),(1171,9224480049370997866674),(1172,69827377856604),(1173,69823350874150),(1176,69825901010985),(1180,1148555905367113890),(1181,68727664451629),(1186,9445602263833211363488),(1192,40136872370184),(1197,307041168638452088749129244700),(1200,990895282651799685),(1205,13422952529),(1207,262470492037476332793527386156),(1214,68725785665568),(1218,712774),(1220,3557081110),(1222,17047404639),(1229,8523472958),(1230,62267059200502742129950856),(1234,66497856833787026402869393),(1235,631419243840446821342454792354),(1239,57179504148488),(1251,1035944471051493460),(1254,1139537157682937943),(1264,14362534021),(1275,9298194926832661831741),(1276,9298059818841827450941),(1281,1837526928123895874),(1287,9150454357554480742416),(1292,69825095532573),(1293,69825095966752),(1296,307041168527758110209454997532),(1298,131400163115070),(1299,1040494),(1303,47832111587335),(1308,5704884256),(1309,563000534983155748),(1312,16912310332),(1314,8389484636),(1326,68725651284027),(1328,3837386691975651647561),(1334,562979093835259945),(1353,14942434715137905098818),(1361,562985690770808864),(1368,56629211316271),(1377,119859250946199),(1378,6308986953),(1382,6308831264),(1392,1148557007496159389),(1402,770065),(1405,67),(1423,69827176489025),(1424,532528),(1425,532521),(1426,69825901346881),(1429,69827377815614),(1430,307042379040141845761037533250),(1432,69823350931504),(1434,1144000075715551317),(1444,35738289143837),(1449,314468809833471633322033012780),(1451,51682885287958),(1454,9408911461862038323398),(1456,15089819494550180372486),(1460,14295171158),(1462,51682885484566),(1464,1116979029250982008),(1466,69827377405981),(1467,6308831249),(1470,563000534513369133),(1478,712789),(1487,2150158272886700134584118252052486),(1491,69827377872983),(1492,60480119447600),(1495,68725785665609),(1509,56629010014249),(1514,9076870068535266394151),(1516,532540),(1519,1153060609606656157),(1521,8523579472),(1523,11207688245),(1527,37782953658532082238308398),(1538,60480119504941),(1542,1044962115666501694),(1544,170161456418732482824153409256714609737772),(1545,14905541226988472541216),(1547,671105070129446965),(1555,1040487),(1556,6308945958),(1559,5192923329947298464132501670740128),(1560,963883583378350223),(1564,9408979022452780179613),(1577,46734613422109),(1585,2150098845719558045365482201071620),(1588,60478038868009),(1593,122608030015634),(1594,1040401),(1600,77078356151939224357576866),(1603,66498779238544706290983045),(1605,67405252188283597323616392),(1606,57179973722149),(1610,262474118261451777580300820486),(1611,51682885386247),(1613,14967029965),(1616,3099179116718851145732),(1617,69822545518633),(1623,42336096878621),(1625,139648446742561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564240 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x25f45d781570151 0x3401f850f0022 0xce43784017802e 0x15a01fc26b0666) (w 0x2e3400b800d014a 0x5e20381ac801b 0x3405280f30fcd 0x54c5ef876c80c7)) (q (w 0x34358865b159a 0x3405287e7027a 0x18e03180d10a1e 0x19613281fb0d8d) (w 0x243c05b81b71311 0x172c337860b0ff2 0x117c2c78c690bee 0x22fc21589508127))) (q (q (w 0x8841c7866f0376 0x163c1328a6d0ff2 0x26a054c4ef09c6 0x262401f81b90e12) (w 0x24c0548ca101d6 0x66c00c807f0a8e 0x13bc066826514da 0x20a42c7845f096e)) (q (w 0x1fec41588170396 0x18c418863f0982 0x2943f380110066 0x3ac0b74063801a) (w 0x66c5e5849f033a 0x7d4413407f84ca 0x1db2049c063001a 0x59c31e86c703b2)))) (q (q (q (w 0x127c18f816b1052 0x220428d80cd02da 0x1fec415800701ea 0x209c0198265145e) (w 0x5943588063001a 0x20c405287e70126 0x19bc2154093801a 0x280c48783bb096e)) (q (w 0x10e40b3806f0e22 0xc640b584a70de2 0x5b42ca84fb093e 0x163c07a851b019a) (w 0x1be1328a6d145e 0x1fec03188270126 0x24e00680331056 0xcc0088b230fcd))) (q (q (w 0x29b2006c093001a 0x914551403384ca 0x24c11f80168127 0x5e0ab8b2105ae) (w 0x238a049c4bd0019 0x124471409b82c6 0x36c0134049809e 0x29629087f4809f)) (q (w 0x2b3429080bf1065 0x24c56680a50126 0x4fc42440a58fb6 0x92c41940a99066) (w 0x19cc1a5809310a6 0x52c0558118815b 0x23e18f808f029a 0x20ca052c0ad0149))))) (q (q (q (q (w 0x117c33980930c26 0x2cd441940a5814a 0x19cc04985410157 0x35c39d40ad88be) (w 0x33c05c40bf819e 0x4040f9847f01f2 0x28c4b08095010e 0x62418780470142)) (q (w 0x24c4898824812b 0x24c29088248173 0x8c404780a0818b 0x1f94073830f0312) (w 0x13ac411813102e2 0x57c36c80c50a7a 0x2e44b58a0300f6 0x209450d881d08ce))) (q (q (w 0x1f92047c1250126 0x13ac4118c13012a 0x57c062853d09be 0x2e4228896b00f6) (w 0x23c1ff84290e2a 0x209450d8a39103a 0x15a2047c0070126 0x23c04ac76b0122)) (q (w 0x2bec0528817104a 0x304c3f2408f8126 0x57c38a80a30312 0x25ac22b807b0112) (w 0x286c062853f08a2 0x205c3fb881d104a 0x23c2048093014a 0x1daa047c0ad0113)))) (q (q (q (w 0x23c40b88250e8a 0x1fe2044c0930112 0x4a2047c22112b6 0x14cc21d40a19056) (w 0x3ac10a40a38a6a 0xe4124813f10fe 0x1ea418f8113017e 0x1d7403d89610462)) (q (w 0x39c429814f02aa 0x13ac42d830f09be 0x117c29c80930fea 0xd9a051c0a302ae) (w 0x222052c5af0b56 0xcf44cd40ad82ae 0x8840fe82f48173 0x2fe38181170ff2))) (q (q (w 0x34619d80ef0d35 0xd407581d7011d 0xfc407785d70166 0x1e142b58a27067a) (w 0x1c4c05fc56b017e 0x24c29b853309d6 0x2240518afb024a 0xd45cf40d7815a)) (q (w 0xfac19e808f11a6 0x344076c45901c3 0x49429085390ad6 0x1f6c051886f15f6) (w 0x28e056808901ae 0x15ac06880b901c1 0x2074092853309d2 0x38205cc093104a)))))) (q (q (q (q (q (w 0x2074092845d08ae 0x34429c8093104a 0x55c05c80c50ad6 0x24c57d80a3104a) (w 0x3a40d840a38112 0x5541f8808f0ea2 0x15ac415814f10c6 0x14843f380e701a2)) (q (w 0x20cc092808902ae 0x32ca051c0930146 0x28c29080b98126 0x1dcc05f40c58112) (w 0x4b429b8533085e 0x2e40568afb0122 0x3b2048c0890146 0x34429c876b08a6))) (q (q (w 0x31438980510ad6 0x2e40488afb0126 0x189404480a3015a 0x1cc2028c0890146) (w 0x29409440898126 0x172c5ea80b28123 0x151c2908a27067a 0x2242bf83c90c82)) (q (w 0x2340ef405180a2 0x23604a88248113 0xbc0f7802d01a9 0x18ac344813b0c32) (w 0x9f40bd82f4805b 0x214c038409584f6 0x1442b88afb0126 0x2a2048cafb0122)))) (q (q (q (w 0x24c02882250086 0x10e04884e909d6 0x38424684531025 0x13ac5138131011e) (w 0x494051cca309d2 0x14457d82250086 0x3b425b40438122 0x13f2048c86f0262)) (q (w 0x15c403840438086 0x4c42e980e08153 0x13a405480ad944e 0x207404988251946) (w 0x318a054cafb024a 0x328c19583ed006a 0x12dc22e80ac8173 0x71c05c8ca3024a))) (q (q (w 0x207404988250152 0x1440218afb0ae2 0x15c457d80708087 0x1dcc05184ed0ee6) (w 0x2bec04980ab09da 0x1dea038c04300a2 0x29405c40a381fa 0x328c2b480908153)) (q (w 0x1f6c2b881c70152 0x2bec04980710146 0x10c046804300a2 0x90c06940438126) (w 0xd5c1aa82d31096 0x130c27484e102ae 0x20ba038c32915f6 0x1c6038808d897a))))) (q (q (q (q (w 0x1c2048c18d0a9d 0x2da441740718986 0x1f9c27587f28147 0x2b60cf88328153) (w 0x2fe18581630271 0x21417d8c730269 0x38c0028163190e 0x3162268c8a800b)) (q (w 0x3c08981a916e1 0x258403d818900b2 0x31d43ac40d182c2 0xc3c448818d01a2) (w 0x1ddc3158c3910b2 0x1c43f8808d09da 0x309c42240d189be 0x18ac61c885901a2))) (q (q (w 0x215c04684ed0eee 0x34603887f109be 0x5cc041833f06f5 0x229431f858b0cb6) (w 0x215c187889110b2 0x20e00387f102c2 0xc4818a250af9 0xe45b080948007)) (q (w 0x7ac15c80030202 0x13b457d847f0246 0x190419e82650a42 0x1c0c0388931108a) (w 0x7cc4a2857c8007 0x188c44f844b0cf2 0xf143c28003020a 0x171423e80130852)))) (q (q (q (w 0x4dc01682730b86 0x12144258afb0216 0x19042608161061e 0x216449888450a8e) (w 0x13b43bb862b1872 0x137c03887f110ae 0x5ec0de4039800e 0x174c2be88bf032a)) (q (w 0x1a6c15c85cb0baa 0x1644425823d141e 0x16e5f3805a812b 0x267411b86ab0af9) (w 0x1d6404a837700b6 0x42407f8c750796 0x13a42708afb16e2 0x13042908161061e))) (q (q (w 0x21142a38641067a 0x216424d88cb1262 0x13b43bb862b1872 0x137c03887f110ae) (w 0x16e068808d0072 0x12b400184290f09 0x19e423e86230026 0x4dc01682730b86)) (q (w 0x151c01c8c2f00b6 0x130449888450c82 0xc3c242884b15f6 0x18ac61c885902c2) (w 0x34404684ed0eee 0x137c03887f110ae 0x112c0824003800e 0xb632083c50ae6))))))) (q (q (q (q (q (q (w 0x126c00184eb0145 0xbb437840038986 0x1c0f9403985b6 0x1c6003893880b7) (w 0x1942046c0071085 0x1c4504095800e 0x34600383908147 0x269a069c0071189)) (q (w 0x1c18840d5800e 0x1e0038c8081af 0x20843bb8003123d 0xc5f140e18982) (w 0x216441080e388be 0x2ebc2e3854081db 0x305a079c26508be 0x1ec118811305a2))) (q (q (w 0x3cc18f822b0eb2 0xc44887f102c2 0x38434680831042 0x70a079c4bd105e) (w 0x1d640c480850132 0x40c02c818b0456 0x1fc40b0800301e6 0x215a042c0e11122)) (q (w 0x26607087f1041a 0x2ebc2a081451795 0x12f4417809908be 0x208404288450006) (w 0xc37c408581da 0x130404288210133 0x3c407586c4810b 0x38e071885881db)))) (q (q (q (w 0xf2c0d48547013d 0x113c3ac409f8c82 0x27c5b8811300f6 0x58444880850006) (w 0x27e07088210fe2 0x177c017808d0081 0x6340c58b5d006e 0x40c02c84b50a8e)) (q (w 0x20c333809f01fe 0x58425e80e30d1a 0x208404280e10fe2 0x212017c8210132) (w 0x220c14c4037822a 0x9f4248817d08de 0x1061cc826516fa 0x3240608883122d))) (q (q (w 0x9945be83990082 0x20bc425880b0006 0xe22020c857005e 0x124413e817d01da) (w 0x73a02cc6f104ca 0x2df437880590336 0x104199833904ca 0xbc425880b0006)) (q (w 0x38c01b8857105e 0x1be43f88821097a 0xe26088210006 0xa017c2e10ac9) (w 0xde03e80038986 0x1062a386310121 0x20ea02cc1790b72 0x208422f80030822))))) (q (q (q (q (w 0x1ddc57082fc80fb 0x20ec3f8807d02a6 0x1314001885711da 0x12203ec00311da) (w 0x11ec06886ad0bc6 0x10fc02340498c2a 0x11e423d80d10012 0xd844d28906808f)) (q (w 0x208443988448107 0x3a042c0031076 0x8c404681a7031a 0x2ddc3ac400f8312) (w 0x13cc3bb800f0123 0x21c048400f958a 0xd04483808d0276 0x58406d84df001e))) (q (q (w 0x3e56284f30eee 0x214007807b0121 0x3e43a88591042 0xdc0078baf105d) (w 0x224403e87f11042 0x20bc00188ea801f 0x3e0078037898a 0x13bc49d843516a5)) (q (w 0x193c3078ac50762 0x22fa042c45f0a32 0x1c449d821302da 0x12a435680870c9a) (w 0x24631e84290bba 0x9c09b827302a1 0x15f42ef8239011a 0x24447186ab1862)))) (q (q (q (w 0x24606d81610c7a 0xdb41ba82cd026d 0x58431e80910146 0xb1406a409181b6) (w 0x30c449380bf026e 0x238c33084db0d56 0x151c02380c50a5a 0x11e0028c9b0c7a)) (q (w 0x9cc08d81511019 0xdd403881370d4a 0x96412e80a306da 0x24464d8005008e) (w 0xc41d884b1016 0x584318863d0a8e 0xd6c4d2400581b6 0x4440024071920e))) (q (q (w 0x36c57a875900e2 0x7c4279877702c2 0x2b141d884df09de 0x211404288590a36) (w 0x212c405826509aa 0x117c001883b0cce 0x202c04240059042 0x20ec42c88211096)) (q (w 0x6545ab40718006 0x2fc04682190476 0x198c5078ac306ee 0xfd41ff85dd0d5a) (w 0x13cc3bb816109be 0x146c57a8759158a 0x216001883b0c7a 0x198426e82730c45)))))) (q (q (q (q (q (w 0x122004c7cf0012 0x23424c840f04b2 0x214004804f0742 0x2bd43ac863113c2) (w 0x2114038863d0a8e 0x20bc06d8113093e 0x13cc3bb816109d6 0x1428d8ac509be)) (q (w 0x26001883b1042 0xcfc041808d01a5 0x2bd43ac80090682 0x584275882f01b6) (w 0x2b1426f84f30eee 0xc41d88210a36 0x227a004c071000a 0x172409b81d3092e))) (q (q (w 0x974051808d0326 0x2bd43ac804704b2 0x199c4f085470c62 0x58406d883b0a36) (w 0x240018c9b0c7a 0x14089849f108a 0x20bc06d84df00e2 0x13cc3bb816109d6)) (q (w 0x20ec410851b158a 0xe544d740058006 0x1cc080847b0932 0x18c457a875900d6) (w 0xc41d851b0b22 0x1ddc06d800500ba 0x137c27584f3105e 0x1fc4410851b158a)))) (q (q (q (w 0xc41d800f00fa 0x3d441d4005806e 0x26a002c0050006 0x16c561823507fe) (w 0x8c404381130592 0x260b0807b0312 0xc41d87e30009 0x3e5c6882e800b)) (q (w 0xde13c85b504f9 0x12023c0150fcd 0x131c00240498992 0x5600a87e4809f) (w 0x54023888d0015 0x13c0028003012e 0x12400180970fc6 0x1601a86e48007))) (q (q (w 0x161c07782171751 0x10c419400b8006 0x943b740158006 0x2bec03740478ef2) (w 0x212404988348093 0x216c049883c809f 0x1ae2d58ba680bb 0x1be3fa80930fd1)) (q (w 0x1c641b809310a5 0x1c52039c8af0fe5 0x32bc50c8a930da2 0xb7c0ed8b3080f7) (w 0x191c05e829a80fb 0xf62041c265066a 0x21622c84ef0dfa 0x21e487817f0ff1))))) (q (q (q (q (w 0x1619580051255 0x205a046cafb0251 0x20da048c819171a 0x341014099820e) (w 0x206404988248137 0x1dec049876e813f 0x1b0c36d80868147 0x3042043c3cd0112)) (q (w 0x4ba044c5610bf6 0xc2ac87e300e2 0x9e405b827a817b 0x1a6c25e898c816f) (w 0x2dc1698005043e 0x1f44728035014a 0x12142ac887f005e 0x2f4195868d04ca))) (q (q (w 0x1c26f8344800b 0x18b425e883f0096 0xc002806f01ce 0xc402c8a3a800f) (w 0x1c02e84f305de 0x12a003c003013e 0xbe0738161097a 0xbc05184c5000d)) (q (w 0x1e001800500de 0xc60018afb01ed 0x1c01288230ab2 0x325c18640358006) (w 0x99413d8279003e 0x1762c4851b00b3 0x3d44408c951311 0xbb4132851b192e)))) (q (q (q (w 0x1214003805d05b6 0x1f6a003c0350ab2 0xc003881d0b1a 0xd634e8007898a) (w 0x1fa202ec875000d 0x1601a8005097a 0x14845bb80090ea5 0x1404187813b026e)) (q (w 0xd40038819107a 0x58406d80e700ba 0x11a002c4bd000a 0x1740018005097a) (w 0x15dc0034005898a 0x12f401a8819000a 0x15bc4474005898a 0x1e001800d0412))) (q (q (w 0x1c41f81dd0fd1 0x1e0018005001a 0x1a004c1290405 0x2640044007831a) (w 0x3457d8511000e 0x142003c003000a 0x1400380098982 0x26c00140078006)) (q (w 0x190c2654035800a 0xd2023c003000a 0x6a403640518d3a 0x33c13e810102f2) (w 0x99408980770176 0x1c040819101ce 0x8cc108405d808e 0x13b413e822902f2)))))))) (q (q (q (q (q (q (q (w 0x6440738265018e 0x1444138047000e 0x3a404e4047800a 0x11c259816100ba) (w 0x240038005006a 0x206a002c003000a 0x22c003c0050062 0x13ec19c80888063)) (q (w 0x22044c284a71852 0x2bec0b6851b01ea 0xc41e480af103a 0xc60018007000a) (w 0x16448785311919 0xf240188b7d05da 0x99424280050b12 0x22c41140318006))) (q (q (w 0xc01280070062 0xd34076887e800f 0x16e422f80190bee 0xb4c01586f10d12) (w 0x2ac441b8afb05a2 0x18b4001858704ca 0x30a015c83f0cb6 0x7c41b84850d32)) (q (w 0xac132827b121e 0x140278505107a 0xc60038003013e 0x7c01886991691) (w 0x994015827b121e 0x14027809f106e 0x1c282883d0006 0x7c16f8bd8803f)))) (q (q (q (w 0x1b1a00fc0070fd2 0x147c0d18021191a 0x6428a800b0cb2 0x1dbc0a78acd08be) (w 0x7c073802f0096 0x20dc027809f0b0e 0xc0028afb000e 0x2e34e8007898a)) (q (w 0x1fa200fc875000d 0x2c0038837011a 0x9941c580868043 0x56403d402b8b9a) (w 0x1bd401e802b005f 0x173422f83cd180a 0x161c132838b15f6 0x2064010834b0006))) (q (q (w 0x1441a8837000e 0x1e262800b003e 0x14003801b0161 0x20fa005c69d0006) (w 0x1441a801b184e 0x1600180070016 0xc0028009097a 0x5405087e6800b)) (q (w 0x2bec25e84c10086 0x222a003c0030126 0x3ac2ab865705b2 0xcf40cd829b00ca) (w 0x260028afb04ca 0x1c002858f0005 0x3ac1fd80b6800f 0x21d4098808f10fe))))) (q (q (q (q (w 0x994004833d0336 0x20ac005c0051946 0x1c1a580150086 0x12f400180930982) (w 0x1e00280030b1e 0x2e57d81290015 0xa00acb230009 0x121400a800700e6)) (q (w 0x264242800a8037 0xfea005c003000e 0x59c4878221006e 0x146c19c801f82d6) (w 0x1457d888102da 0x99400180070132 0x20f401d883e8043 0x1c0cd800b0042))) (q (q (w 0x9942428003000a 0x15ac00f400b8696 0x26457d8a2f0a32 0x328c1328003000e) (w 0x2c00d401f800a 0x22fc38480528017 0x2bec16d80390cde 0x1c241ce83248037)) (q (w 0x262401f8195036a 0x138c00d890f016e 0x117c00c84b709de 0x13142a38819019a) (w 0x18f4132819b090a 0x20dc019807f009e 0xc0028875107e 0x13f440c4019800e)))) (q (q (q (w 0x1c00c84c509e6 0x6e041838e8033 0x13ec25581c90709 0x8c36284bf052e) (w 0x1ac00d816b0de2 0x328c5ba801d0a32 0x994517803315f6 0x124002401b800a)) (q (w 0x6624280190006 0x2c00c84c50449 0x280c0fc890e8017 0x29c5b085571106) (w 0x245c43f88d3011e 0x5419e80090262 0x20dc1328afb0336 0x20fc65188270ae2))) (q (q (w 0x14003800b001a 0x209c41f83eb0006 0xc003800b001a 0x2e42928220800f) (w 0x5ac00f8167049a 0x328c28c801b0ad6 0x1c5c688331056 0x2c006800515f6)) (q (w 0x14001858f0006 0x121459188ae8007 0x394008802500aa 0x25a002c003097a) (w 0x131c3f840078fc6 0x4425e8005000e 0xbc01e40058006 0x49c1e68c050dea)))))) (q (q (q (q (q (w 0x152003c45f0b9a 0x21d400240098006 0x10410785528017 0x143338633031a) (w 0x1f9200ac0030446 0x15426280198fc6 0x6e00184bd0022 0x2141ee80611209)) (q (w 0xebc05785830002 0x1faa000c45f15f6 0x6c22280010242 0x2bec24283c91482) (w 0x12f41688055098a 0x143338011002a 0x37c111866d0512 0x1fc2000c0030356))) (q (q (w 0x15400080158fc6 0x60018011097a 0x1bc0388afb002d 0x14262809f0022) (w 0x4400c40178006 0x2c0008017098a 0xea44b740198006 0x12ac5b6819709de)) (q (w 0x3d428d8b57158a 0x117c100844515f6 0x131400c8593044a 0x2c0008017000a) (w 0xc00880148003 0x6263800116d2 0x160ba80451251 0x440b89f902e9)))) (q (q (q (w 0x40403a81868017 0x5e00181aa802b 0x69404a811f00b5 0x1a402f806d0626) (w 0x69c04a40198006 0x5403a80dd00da 0xc08680190202 0x13c416a822c8033)) (q (w 0x15045d483550a26 0xcac0ad869b1336 0x205c3b689c708be 0x61200dcafb1056) (w 0x7e3b5801d82b6 0x173443b812b1659 0x1dc2010c45f1336 0x234c00f8021003a))) (q (q (w 0x400d80a50656 0x2ac37d401d95f6 0x400e809f0ef6 0x208422f8c52803b) (w 0x63400e882f0eee 0x1b8c26080190afe 0x88c000863301ca 0xd2c35d8009002e)) (q (w 0xc002401d8006 0x13c033877a800b 0x291405a8005003f 0x42178afb0792) (w 0x1437d8776800b 0x69406b842f0016 0x1a402f806d047a 0x88c319810d002a))))) (q (q (q (q (w 0xc00086670196 0x2fbc2fc8a60800b 0x297433a8677158a 0x2b404f804f00f2) (w 0x84c16881771066 0x36406b866d0512 0x199c57d80010c66 0x2c7c4fb400b8006)) (q (w 0x56333864f1112 0x10bc00a801f1065 0x2bec00082250016 0x216444288448017) (w 0x32c002857f0016 0x88c000801d0cce 0xc00480170982 0x13ac37c8820800b))) (q (q (w 0x4031882f01ca 0x314c3bb400b8006 0x441782230dc6 0x2084005800308be) (w 0x4260800500c6 0x165918009002e 0x23242a4802d0025 0x18cc343868b004e)) (q (w 0x151c32e831501b2 0x4403740098006 0xc02b400b8006 0x1c1798b2a8027) (w 0x32c32787eb0bd6 0x224c3f680e50152 0x1f94000858d08be 0x1c3f540158006)))) (q (q (q (w 0x64371818d0ece 0x13043f2858d002a 0x2bec31982231126 0x1e00180110fda) (w 0x2c3f383eb01c9 0x17343f540158006 0x16e402685f10012 0x1d9c343868501b2)) (q (w 0x18cc26f84ed03ce 0x3400886bb0fce 0x541cb80030002 0x1f9422f871f0e96) (w 0x1aec003858f0982 0x3400586330022 0xc00280130002 0x1c00887f0800f))) (q (q (w 0x2732002c003000a 0x1e195836f181a 0x15fc0c6818f0035 0xcc45c680190dc6) (w 0x88c24d80010c66 0x2c42b780030356 0x2882004c001001a 0x2cc42b5845f03f2)) (q (w 0x65c2cb815b0122 0x2734059800706ae 0x41c592858f049a 0x42b7832b0662) (w 0x2c400185190936 0xd2c00286bb0012 0x40078001001a 0x442514007800a))))))) (q (w 0x1c00280030002 0x130c04580968007 0x132440b864308ea 0xc01480010006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h15 h27 h28 h44 h48 h56 h58 h59 h64 h76 h91 h108 h114 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2564240 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨(R u76 Z187 76),Z1316,(R u121 Z2109 121),Z3205⟩,⟨(R u108 (R u76 Z598 76) 108),Z1533,Z2374,Z3603⟩,⟨(R Z908 u50 50),Z1658,(R u56 Z2652 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4111,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨Z404,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2185,Z3247⟩,⟨(R (R Z668 u69 69) u79 79),(R u27 Z1554 27),(R u48 (R u15 Z2392 15) 48),Z3746⟩,⟨(R u27 Z954 27),(R u114 Z1755 114),(R u114 Z2688 114),Z4007⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1189 56),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨Z469,(R Z1470 u157 157),(R u108 (R u76 Z2258 76) 108),Z3318⟩,⟨(R u15 Z730 15),Z1588,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3896⟩,⟨(R (R Z1014 u28 28) u148 148),Z1799,(R Z2778 u50 50),Z4028⟩⟩,⟨⟨Z154,(R Z1231 u120 120),(R u48 Z2029 48),(R u121 Z3143 121)⟩,⟨Z502,Z1512,(R u48 Z2330 48),Z3495⟩,⟨(R u76 Z815 76),Z1636,Z2613,Z3942⟩,⟨(R u85 Z1060 85),(R u108 Z1846 108),Z2851,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),Z1905,(R u121 Z2931 121)⟩,⟨Z288,Z1335,Z2124,Z3209⟩,⟨(R u108 (R u76 Z606 76) 108),Z1539,(R Z2378 u112 112),Z3635⟩,⟨(R u114 Z924 114),(R u37 (R u1 Z1677 1) 37),Z2656,Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z1958,(R u121 Z2976 121)⟩,⟨(R u1 Z415 1),(R u76 Z1434 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261⟩,⟨Z674,(R u27 (R u15 Z1559 15) 27),Z2420,Z3774⟩,⟨Z969,Z1770,(R u37 (R u21 Z2710 21) 37),Z4013⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1197 56),(R u101 Z1997 101),(R u108 Z3097 108)⟩,⟨Z479,(R u85 Z1487 85),(R u108 (R u76 Z2269 76) 108),Z3325⟩,⟨(R u15 Z743 15),(R (R Z1605 u79 79) u91 91),(R u114 Z2580 114),Z3901⟩,⟨Z1022,Z1810,(R Z2803 u120 120),Z4033⟩⟩,⟨⟨(R Z163 u12 12),(R u57 (R u27 Z1248 27) 57),Z2064,Z3166⟩,⟨Z512,Z1516,(R u48 Z2340 48),Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1641,(R (R Z2619 u59 59) u179 179),Z3948⟩,⟨(R u85 Z1065 85),Z1854,(R u56 Z2862 56),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨Z332,Z1339,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨(R u108 (R u76 Z611 76) 108),Z1543,(R u48 Z2383 48),Z3645⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1703 65) 101),(R u56 Z2666 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z440 65),Z1438,(R u108 Z2203 108),Z3294⟩,⟨(R Z693 u142 142),(R u15 Z1563 15),(R u48 Z2437 48),Z3820⟩,⟨(R Z988 u91 91),Z1774,(R u101 (R u85 Z2736 85) 101),Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1202 56),Z2011,(R u57 Z3111 57)⟩,⟨(R u76 Z488 76),Z1500,(R u37 Z2284 37),Z3352⟩,⟨(R u15 Z780 15),Z1620,(R u114 Z2590 114),Z3907⟩,⟨Z1036,Z1818,(R u56 Z2813 56),Z4038⟩⟩,⟨⟨Z177,(R u121 Z1280 121),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1520,(R u48 Z2344 48),Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1647,Z2639,Z3954⟩,⟨(R u85 Z1073 85),(R u37 Z1885 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨Z400,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2168,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z643 u5 5),Z1548,(R u48 Z2388 48),Z3666⟩,⟨Z943,Z1727,(R u114 Z2677 114),Z3998⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u85 Z1171 85),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨Z455,Z1447,Z2222,(R (R Z3314 u112 112) u120 120)⟩,⟨Z721,(R u27 (R u15 Z1570 15) 27),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3825⟩,⟨Z995,Z1787,Z2753,Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R u48 Z2022 48),(R u57 Z3124 57)⟩,⟨(R u76 Z497 76),Z1506,(R u101 Z2311 101),Z3449⟩,⟨(R u48 Z792 48),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3915⟩,⟨Z1041,(R (R Z1839 u44 44) u164 164),Z2824,Z4044⟩⟩,⟨⟨Z183,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2096 121),Z3186⟩,⟨(R u76 Z542 76),Z1527,Z2354,Z3545⟩,⟨Z883,Z1654,Z2644,Z3959⟩,⟨(R u21 Z1078 21),(R u101 Z1891 101),(R u57 Z2923 57),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨Z247,Z1326,Z2112,Z3206⟩,⟨(R u108 (R u76 Z600 76) 108),Z1536,Z2375,Z3604⟩,⟨Z920,Z1659,(R u56 Z2653 56),Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1940 101),(R u121 Z2945 121)⟩,⟨Z405,Z1431,Z2188,Z3258⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2394,Z3756⟩,⟨(R u27 Z956 27),(R u114 Z1758 114),(R u114 Z2689 114),Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1191 56),(R u101 Z1988 101),Z3052⟩,⟨Z476,(R u85 Z1475 85),(R u108 (R u76 Z2259 76) 108),Z3319⟩,⟨(R u15 Z731 15),(R (R Z1600 u79 79) u91 91),Z2488,Z3898⟩,⟨(R (R Z1015 u28 28) u148 148),Z1801,(R u114 Z2796 114),Z4029⟩⟩,⟨⟨Z157,Z1235,(R u56 Z2030 56),(R u121 Z3144 121)⟩,⟨Z503,Z1513,(R u48 Z2332 48),Z3496⟩,⟨Z817,Z1637,(R (R Z2615 u59 59) u179 179),Z3943⟩,⟨(R u85 Z1061 85),Z1848,Z2852,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R u121 Z2932 121)⟩,⟨(R Z296 u69 69),Z1336,Z2126,Z3210⟩,⟨(R u108 (R u76 Z607 76) 108),Z1540,(R Z2379 u112 112),Z3637⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1678 1) 37),Z2657,Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u37 Z1959 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u1 Z417 1),Z1435,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262⟩,⟨Z683,(R u27 Z1560 27),Z2425,Z3810⟩,⟨Z972,Z1771,(R u37 (R u21 Z2716 21) 37),Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R u101 Z1998 101),Z3100⟩,⟨(R Z480 u12 12),(R u85 Z1490 85),(R (R u108 Z2270 108) u112 112),Z3327⟩,⟨(R (R u15 Z748 15) u143 143),Z1606,(R u114 Z2586 114),Z3903⟩,⟨Z1027,Z1811,Z2806,Z4035⟩⟩,⟨⟨(R u76 Z172 76),(R u57 (R u27 Z1251 27) 57),(R u57 Z2067 57),Z3167⟩,⟨(R u27 (R u15 Z524 15) 27),Z1517,(R u48 Z2341 48),Z3506⟩,⟨(R u21 (R u1 Z842 1) 21),Z1642,Z2629,Z3949⟩,⟨(R u85 Z1066 85),(R u108 Z1858 108),(R u56 Z2863 56),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4101,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨Z333,Z1340,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227⟩,⟨(R u76 Z612 76),Z1544,(R u48 Z2385 48),Z3661⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),Z2667,Z3995⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4123,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u65 Z441 65),(R u76 Z1439 76),(R u108 Z2204 108),Z3297⟩,⟨Z718,(R u27 (R u15 Z1565 15) 27),(R u48 Z2439 48),Z3821⟩,⟨Z989,Z1775,(R u101 (R u85 Z2742 85) 101),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1203,(R u48 Z2016 48),(R u57 Z3112 57)⟩,⟨Z491,Z1501,(R u37 Z2287 37),Z3359⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2591 114),Z3908⟩,⟨Z1037,Z1819,(R u56 Z2814 56),Z4039⟩⟩,⟨⟨(R u76 Z178 76),(R Z1282 u91 91),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1521,(R u48 Z2345 48),Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),Z1648,Z2641,Z3955⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨Z401,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z650,Z1550,(R u48 (R u15 Z2389 15) 48),Z3668⟩,⟨(R u27 Z944 27),(R Z1735 u50 50),Z2682,Z4003⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R Z1983 u167 167),(R u121 Z3028 121)⟩,⟨Z459,(R u21 Z1449 21),(R u108 Z2251 108),(R (R Z3315 u112 112) u120 120)⟩,⟨Z723,(R u27 Z1571 27),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3854⟩,⟨Z1001,Z1788,(R u56 Z2767 56),Z4023⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,Z1219,(R u56 Z2023 56),(R u121 Z3132 121)⟩,⟨(R u76 Z498 76),Z1507,(R u101 Z2317 101),Z3488⟩,⟨(R u48 Z793 48),Z1633,Z2606,Z3916⟩,⟨(R u21 Z1044 21),(R (R Z1842 u44 44) u164 164),Z2832,Z4045⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z3188⟩,⟨(R u76 Z547 76),Z1529,Z2361,Z3551⟩,⟨Z894,Z1655,Z2645,Z3960⟩,⟨(R u21 Z1080 21),(R u101 Z1892 101),(R u57 Z2924 57),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z284,Z1330,Z2117,Z3207⟩,⟨(R u108 (R u76 Z601 76) 108),Z1537,(R Z2376 u112 112),Z3613⟩,⟨(R u114 Z922 114),(R u37 (R u1 Z1666 1) 37),(R u56 Z2654 56),Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1154 u151 151),(R u101 Z1941 101),(R u121 Z2973 121)⟩,⟨Z406,(R u76 Z1432 76),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259⟩,⟨Z671,Z1557,Z2399,Z3769⟩,⟨Z959,Z1760,(R Z2698 u120 120),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u101 Z1995 101),(R u108 Z3090 108)⟩,⟨Z477,(R u85 Z1478 85),(R u108 (R u76 Z2264 76) 108),Z3321⟩,⟨(R u15 Z734 15),(R (R Z1602 u79 79) u91 91),(R Z2511 u50 50),Z3899⟩,⟨Z1016,Z1808,(R u114 Z2797 114),Z4031⟩⟩,⟨⟨Z160,(R u57 (R u27 Z1239 27) 57),(R u56 (R u48 Z2031 48) 56),(R u121 Z3150 121)⟩,⟨Z504,Z1514,(R u48 Z2333 48),Z3500⟩,⟨(R u76 Z820 76),Z1639,(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨(R u85 Z1062 85),(R u108 Z1849 108),(R Z2855 u120 120),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R u121 Z2933 121)⟩,⟨(R Z298 u69 69),Z1337,Z2135,Z3211⟩,⟨(R u108 (R u76 Z609 76) 108),Z1541,(R Z2381 u112 112),Z3639⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),(R u56 Z2664 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2978 121)⟩,⟨(R u1 Z421 1),(R u76 Z1436 76),(R u108 Z2198 108),Z3263⟩,⟨Z684,(R u15 Z1561 15),(R (R Z2430 u79 79) u112 112),Z3816⟩,⟨Z981,Z1772,(R u37 (R u21 Z2719 21) 37),Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1200 56),(R u101 Z1999 101),Z3105⟩,⟨(R Z481 u12 12),(R u85 Z1493 85),(R u37 Z2278 37),Z3328⟩,⟨(R (R u15 Z749 15) u143 143),Z1608,(R u114 Z2588 114),Z3905⟩,⟨Z1028,Z1813,(R u56 Z2811 56),Z4036⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1268 121),(R u57 Z2070 57),Z3168⟩,⟨(R u15 Z525 15),Z1518,(R u48 Z2342 48),Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1643,Z2630,Z3950⟩,⟨(R u85 Z1068 85),(R u108 Z1859 108),(R u56 Z2869 56),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨Z336,(R u27 Z1353 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z618,Z1545,(R u48 (R u15 Z2386 15) 48),Z3663⟩,⟨Z936,Z1712,(R u114 Z2675 114),Z3996⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R u121 Z2982 121)⟩,⟨(R u65 Z443 65),(R u76 Z1440 76),(R u108 Z2205 108),Z3303⟩,⟨Z719,(R u27 Z1566 27),(R u48 Z2444 48),Z3823⟩,⟨Z990,Z1782,(R u101 (R u85 Z2745 85) 101),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,(R u56 Z2017 56),(R u57 Z3117 57)⟩,⟨Z495,Z1503,(R Z2299 u173 173),Z3412⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2592 114),Z3911⟩,⟨Z1039,Z1822,(R u56 Z2815 56),Z4040⟩⟩,⟨⟨(R u76 Z181 76),Z1288,Z2086,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1524,Z2346,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1650,Z2642,Z3956⟩,⟨Z1076,(R u101 Z1889 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨Z402,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2181,Z3239⟩,⟨Z651,Z1551,(R u48 Z2390 48),Z3670⟩,⟨(R u27 Z945 27),(R Z1737 u50 50),Z2683,Z4004⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨Z465,(R u21 Z1452 21),(R u108 (R u76 Z2253 76) 108),(R (R Z3316 u112 112) u120 120)⟩,⟨(R u15 Z727 15),(R u27 (R u15 Z1572 15) 27),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3866⟩,⟨(R (R Z1011 u28 28) u148 148),Z1791,(R u56 Z2768 56),Z4024⟩⟩,⟨⟨Z141,Z1222,(R u56 (R u48 Z2025 48) 56),(R u121 Z3137 121)⟩,⟨(R u76 Z499 76),Z1510,Z2325,Z3489⟩,⟨(R u48 Z797 48),Z1634,Z2607,Z3917⟩,⟨(R u21 Z1046 21),(R (R Z1843 u44 44) u164 164),Z2849,Z4047⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3197⟩,⟨(R (R Z564 u79 79) u91 91),Z1530,Z2365,Z3598⟩,⟨Z897,Z1656,Z2646,Z3981⟩,⟨(R u21 Z1081 21),(R u101 Z1894 101),(R u57 Z2925 57),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121)⟩,⟨Z287,Z1331,Z2122,Z3208⟩,⟨(R u108 (R u76 Z604 76) 108),Z1538,(R Z2377 u112 112),Z3632⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),Z2655,Z3988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z1957,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u1 Z408 1),Z1433,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260⟩,⟨Z672,(R u27 Z1558 27),(R u15 Z2401 15),Z3773⟩,⟨Z968,Z1765,Z2700,Z4012⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1195 56),(R u101 Z1996 101),(R u108 Z3095 108)⟩,⟨Z478,(R u85 Z1481 85),(R u108 (R u76 Z2265 76) 108),Z3322⟩,⟨(R u15 Z737 15),(R (R Z1604 u79 79) u91 91),(R u121 (R u114 Z2516 114) 121),Z3900⟩,⟨Z1020,Z1809,(R u114 Z2798 114),Z4032⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1242 57),(R (R Z2058 u112 112) u120 120),Z3158⟩,⟨Z510,Z1515,Z2335,Z3501⟩,⟨Z830,Z1640,(R (R Z2618 u59 59) u179 179),Z3946⟩,⟨(R u85 Z1064 85),(R u108 Z1852 108),(R Z2856 u120 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R u121 Z2934 121)⟩,⟨Z300,Z1338,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u108 (R u76 Z610 76) 108),Z1542,Z2382,Z3644⟩,⟨(R u114 Z927 114),(R u101 (R u65 Z1698 65) 101),(R u56 Z2665 56),Z3993⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2979 121)⟩,⟨(R u65 Z434 65),(R u76 Z1437 76),(R u108 Z2201 108),Z3291⟩,⟨Z687,Z1562,(R (R Z2432 u79 79) u112 112),Z3817⟩,⟨(R Z983 u91 91),Z1773,(R u37 (R u21 Z2720 21) 37),Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1201 56),(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨(R u76 Z486 76),Z1496,(R u37 Z2281 37),Z3351⟩,⟨Z777,Z1609,(R u114 Z2589 114),Z3906⟩,⟨Z1031,Z1814,(R u56 Z2812 56),Z4037⟩⟩,⟨⟨(R u76 Z176 76),(R u121 Z1271 121),(R u57 Z2074 57),Z3178⟩,⟨(R u27 Z528 27),Z1519,(R u48 Z2343 48),Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1646,Z2636,Z3951⟩,⟨(R u85 Z1069 85),Z1867,(R u56 Z2875 56),Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4103,Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u27 Z1358 27),(R u108 Z2145 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z621 15),Z1546,(R u48 Z2387 48),Z3665⟩,⟨(R u27 Z941 27),Z1723,(R u114 Z2676 114),Z3997⟩⟩,⟨⟨⟨Z87,Z4127,Z87,Z87⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u121 Z3026 121)⟩,⟨(R u65 Z449 65),(R Z1442 u91 91),Z2214,(R (R Z3311 u112 112) u120 120)⟩,⟨Z720,(R u15 Z1569 15),(R u48 Z2450 48),Z3824⟩,⟨Z992,Z1785,(R u101 (R u85 Z2746 85) 101),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R u56 (R u48 Z2019 48) 56),(R u57 Z3118 57)⟩,⟨(R u76 Z496 76),Z1504,(R u101 Z2304 101),Z3417⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2593 114),Z3913⟩,⟨Z1040,Z1831,Z2823,Z4043⟩⟩,⟨⟨(R u76 Z182 76),Z1305,(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),Z1525,Z2348,Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),Z1653,Z2643,Z3958⟩,⟨(R u21 Z1077 21),(R u101 Z1890 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨Z403,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2183,Z3242⟩,⟨Z654,Z1553,(R u48 (R u15 Z2391 15) 48),Z3697⟩,⟨Z946,(R u114 Z1752 114),(R u114 Z2687 114),Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨Z466,(R u21 Z1456 21),(R u108 Z2257 108),Z3317⟩,⟨(R u15 Z729 15),Z1583,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3868⟩,⟨(R (R Z1013 u28 28) u148 148),Z1797,(R u56 Z2769 56),Z4027⟩⟩,⟨⟨Z151,Z1225,(R u56 (R u48 Z2028 48) 56),(R u121 Z3138 121)⟩,⟨(R u76 Z501 76),Z1511,Z2329,Z3491⟩,⟨(R u76 Z814 76),Z1635,Z2610,Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z1844 u44 44) u164 164),Z2850,Z4048⟩⟩,⟨⟨Z186,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3199⟩,⟨(R u108 (R u76 Z595 76) 108),Z1532,Z2372,Z3602⟩,⟨(R Z906 u50 50),Z1657,Z2647,Z3982⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z2926 57),Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
