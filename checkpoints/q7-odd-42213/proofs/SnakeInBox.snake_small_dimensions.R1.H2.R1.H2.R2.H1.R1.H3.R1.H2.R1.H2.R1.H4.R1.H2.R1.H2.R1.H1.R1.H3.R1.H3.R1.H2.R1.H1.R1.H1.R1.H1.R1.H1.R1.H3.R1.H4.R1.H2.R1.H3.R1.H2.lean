import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2573052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277179) (lf 57349) (lf 57349)) (lf 6912598055) (lf 1597507) (lf 53332689952801)) (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 12147990677) (lf 138553901154406) (lf 12147990677) (lf 12147990677)) (lf 29140413874196) (lf 53331750363153) (lf 1859763)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 16846135515) (lf 3178773))) (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 57727649128485) (lf 13758931077) (lf 1013431976714698912)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 1925327) (lf 15906480301)) (node (lf 12416376981) (lf 9002857885867424645268) (lf 15101206673) (lf 114248139091603012690067514)) (node (lf 2214830097) (lf 139100905906333) (lf 68725987057741) (lf 3244331))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 127008023060679) (lf 57731273252903)) (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 14832738501) (lf 140203773452463)) (node (lf 972865490509791368) (lf 8254890043) (lf 6174572564) (lf 1139548161054703836)) (node (lf 15100813457) (lf 8523341883) (lf 1135030266232520860) (lf 3211591))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 468418346611163204) (lf 1908841)) (node (node (lf 12013756563) (lf 15772221512) (lf 12013756563) (lf 12013756563)) (lf 12953460881) (lf 14027448519) (lf 811059)) (node (lf 1286173) (lf 68723839311931) (lf 9076798002144061472918) (lf 1148555360443547838)) (node (lf 10773132750418740527108) (lf 292768064666468384) (lf 69825364418639) (lf 3162467)))) (node (node (node (node (lf 548883) (lf 9663963152) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 811075) (lf 53332622934048)) (node (node (lf 11342585993) (lf 15771959336) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 630851) (lf 1007723)) (node (node (lf 1237015) (lf 17046683755) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 14027448521) (lf 16980549813)) (node (lf 4228128795) (lf 103916399665309) (lf 14698569883) (lf 3326229))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 56630151028807) (lf 13060772241828601151522)) (node (node (lf 113809185431687) (lf 109964048269376) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 1679437) (lf 1957999)) (node (lf 14563942551) (lf 4161159206) (lf 745555) (lf 17114816731)) (node (lf 6509830161) (lf 9298010295745849426076) (lf 6241755165) (lf 3178801))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 118211393151111) (lf 61029808136231)) (node (node (lf 7674638256168252833928) (lf 876611) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 14832738445) (lf 16040730801)) (node (lf 972878685320413320) (lf 12819341499) (lf 51682885648406) (lf 9335178535360133824700)) (node (lf 303139) (lf 1040447) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 468418346611146760) (lf 7047028777)) (node (node (lf 29139004465171) (lf 126458199326806) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 16040714439) (lf 2056437)) (node (lf 51129505521685) (lf 35738221977645) (lf 14564384969) (lf 3162371)) (node (lf 99517145063557) (lf 106115691421873) (lf 123710025195735) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1859779) (lf 123710025212113)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 745539) (lf 2056427)) (node (lf 5838659591) (lf 134702591025301) (lf 14027432137) (lf 16577781975)) (node (lf 4228079639) (lf 106115557138589) (lf 6510321755) (lf 3227941))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 56630687948871) (lf 1099008067021586596)) (node (node (lf 1187857) (lf 12885778496) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 6241755205) (lf 13503584176538449985582)) (node (lf 10805747849) (lf 34088216215574) (lf 14698569875) (lf 2072701)) (node (lf 53330676293661) (lf 69823350956091) (lf 123709890977949) (lf 3277117))) (node (node (node (lf 4764917767) (lf 548899) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 8486430125394151096454) (lf 495453140528185382)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 5436465223) (lf 1071986469257216176)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 122610110881943) (lf 69827176546398)) (node (lf 1351843) (lf 105565935583406) (lf 69825498701911) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 119311039013063) (lf 15638257833)) (node (node (lf 1946329093) (lf 139652339056726) (lf 1946329093) (lf 1946329093)) (lf 12550840499) (lf 16040714383) (lf 2056439)) (node (lf 88521223397525) (lf 68723839311917) (lf 6376104027) (lf 3252619)) (node (lf 12148121765) (lf 106115691323553) (lf 140202833862863) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 11953832472922519257092) (lf 123709890896033)) (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 1794253) (lf 1941709)) (node (lf 14429642887) (lf 9002857885867424759972) (lf 14027432081) (lf 8389615675)) (node (lf 6375858191) (lf 139101174472861) (lf 6241869853) (lf 3211559))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 128104984289445) (lf 98531217821735768159698950) (lf 1099008067021340836)) (node (node (lf 2951623176328392572936) (lf 13422362691) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416622097) (lf 7315496973) (lf 17114718415)) (node (lf 14563942537) (lf 12953526441) (lf 6174687300) (lf 68727664902204)) (node (lf 15100813469) (lf 4362592303) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 13355786375) (lf 13422362659) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 7449731143) (lf 1007715)) (node (lf 102265051635858) (lf 9224227824150620029082) (lf 9076798002144061571270) (lf 572024230268092478)) (node (lf 1351717) (lf 35738356162593) (lf 8523620447) (lf 3178845))) (node (node (node (lf 110510650499207) (lf 105564391079976) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 114912455598217) (lf 1908937)) (node (node (lf 10537312403) (lf 138553498501216) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 44535523123217) (lf 2056419)) (node (lf 121508719763613) (lf 68723570810909) (lf 8255168603) (lf 3350935)) (node (lf 3154452519) (lf 869299194305118368) (lf 1144037465621479630) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3309947) (lf 155653) (lf 155653)) (lf 6912532487) (lf 565315) (lf 53332555735073)) (node (node (lf 110510650499205) (lf 123156577386536) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 12147925125) (lf 139653412798566) (lf 12147925125) (lf 12147925125)) (lf 270245118056103956) (lf 12396576851988690042896) (lf 1728691)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 14832853147) (lf 3227925))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 216195324652584968) (lf 918844288368394372) (lf 1013431976446263456)) (node (node (lf 1171471) (lf 139650057355316) (lf 1171471) (lf 1171471)) (lf 11879702671) (lf 1794243) (lf 16980484301)) (node (lf 14563860629) (lf 4228276247) (lf 8265082710607389065360) (lf 17114833147)) (node (lf 4362346525) (lf 7084401006900703232156) (lf 53332555702301) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 139648446742556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 118210990497927) (lf 61029808365639)) (node (node (lf 7674638247921714299016) (lf 15033983072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215841098488869093392) (lf 15906480325) (lf 9372022478413690945710)) (node (lf 972878685320429716) (lf 4228341787) (lf 1761367) (lf 1139548161054703804)) (node (lf 15101075617) (lf 8523341883) (lf 1135028616763637916) (lf 3227975))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 360328107062231048) (lf 7047274569)) (node (node (lf 14161240211) (lf 138551887888456) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 14966989007) (lf 679987)) (node (lf 51129237069837) (lf 33539064504349) (lf 9076798001593970114710) (lf 1148555359906676926)) (node (lf 99517413531813) (lf 35738289045536) (lf 6376054863) (lf 3228003)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1614019) (lf 436900847076114464)) (node (node (lf 13490069641) (lf 138549740404776) (lf 13490069641) (lf 13490069641)) (lf 3288719399) (lf 745549) (lf 1941739)) (node (node (lf 188435) (lf 17047576702) (lf 188435) (lf 188435)) (lf 103916265447589) (lf 15101206735) (lf 2007221)) (node (lf 4228128791) (lf 139100906021045) (lf 16846119067) (lf 3326235))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 56630687899719) (lf 1892579)) (node (node (lf 95667176464518) (lf 117660629778496) (lf 95667176464518) (lf 95667176464518)) (lf 16040452263) (lf 5436448837) (lf 69826438291535)) (node (lf 12416376969) (lf 4161159190) (lf 679955) (lf 17114816699)) (node (lf 6510092321) (lf 1564735) (lf 8389369885) (lf 3244337))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 127007486173319) (lf 495453140528414790)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 15906480269) (lf 15638077617)) (node (lf 1269787) (lf 12685107355) (lf 47834259308566) (lf 1139544861982818492)) (node (lf 319523) (lf 8523341871) (lf 69825498701915) (lf 3195211))) (node (node (node (lf 40134925950983) (lf 1335403) (lf 40134925950983) (lf 40134925950983)) (lf 7315267629) (lf 114912455614661) (lf 1621353597059530792)) (node (node (lf 1946329107) (lf 14362173526) (lf 1946329107) (lf 1946329107)) (lf 3557187603) (lf 13893165199) (lf 2007267)) (node (lf 51131384602653) (lf 35738221977629) (lf 15101272265) (lf 3187075)) (node (lf 12148088997) (lf 106115691421857) (lf 140202833862875) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 1613893) (lf 123710025212065)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 12175328519692063703106) (lf 1941613)) (node (lf 712727) (lf 103915996881045) (lf 114912724066449) (lf 2056315)) (node (lf 6375858203) (lf 139101174472885) (lf 68725987057755) (lf 3260709))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 56630687883271) (lf 1062977070576468132)) (node (node (lf 44533509398543) (lf 15772155968) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 7315497029) (lf 17114718439)) (node (lf 14563942549) (lf 106115288703145) (lf 981902380672499858) (lf 68727731888189)) (node (lf 53330676293649) (lf 4362592303) (lf 139103053766813) (lf 3326269))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 6376005711) (lf 130857723101360)) (node (lf 102814874558611) (lf 16845889723) (lf 119311441649815) (lf 69827176546366)) (node (lf 1368227) (lf 139650796044462) (lf 6510338135) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 17046683683) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 128107668906183) (lf 15638257865)) (node (node (lf 3557007381) (lf 126458870415456) (lf 3557007381) (lf 3557007381)) (lf 12148170899) (lf 8781650092566125265038) (lf 2023651)) (node (lf 88521223397517) (lf 68723839311901) (lf 6241869907) (lf 3260675)) (node (lf 12148056197) (lf 106115557105825) (lf 140202699612375) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 57727112241189) (lf 13758963909) (lf 1013431976714764496)) (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 1925325) (lf 1941677)) (node (lf 117657878806662) (lf 9002857885867424759956) (lf 15101206729) (lf 8523833435)) (node (lf 423372451980984342) (lf 103915996946589) (lf 6510321741) (lf 3309863))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 118211393167559) (lf 1892455)) (node (node (lf 2951695242168969052172) (lf 13423370312) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416605737) (lf 14027432133) (lf 17114718383)) (node (lf 14564139169) (lf 105565532881064) (lf 6174687252) (lf 68727664771132)) (node (lf 123705863938193) (lf 69823350956079) (lf 139103053652125) (lf 3260741))) (node (node (node (lf 10134610055) (lf 13423108168) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 14161191059) (lf 123158724870216) (lf 14161191059) (lf 14161191059)) (lf 11879686289) (lf 5302181903) (lf 1007699)) (node (lf 119857237680274) (lf 1548349) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 29140078370853) (lf 35738221944865) (lf 69825364451415) (lf 3277149))) (node (node (node (lf 11342520455) (lf 11274838056) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 8560262142083443769540) (lf 1908905)) (node (node (lf 12147925139) (lf 139653010145376) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 53331750412305) (lf 2056403)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 4501428942933745877018) (lf 3178761)) (node (lf 2751782919) (lf 869299194305052832) (lf 1843297) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3342715) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 581699) (lf 53332622934096)) (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 8560262142083443753096) (lf 909419)) (node (node (lf 99516339626117) (lf 16912449643) (lf 99516339626117) (lf 99516339626117)) (lf 32988905898004) (lf 12396644407632502292496) (lf 9224480056518695862450)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 14967070931) (lf 3277077))) (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 5301985295) (lf 12885450816) (lf 5301985295) (lf 5301985295)) (lf 16040468655) (lf 1925339) (lf 16980484269)) (node (lf 10805764233) (lf 3422871575) (lf 1728595) (lf 16980599003)) (node (lf 6509830173) (lf 9298023808194401697964) (lf 68725987057693) (lf 3309867))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 127007083520135) (lf 61029808365607)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215908654132681342992) (lf 13758931085) (lf 16040960209)) (node (lf 972878684649324680) (lf 8254906427) (lf 52232641372183) (lf 1139548161054572732)) (node (lf 1008911880453062800) (lf 516143) (lf 1135030266232406172) (lf 3293511))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 468414498119122952) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 16040730831) (lf 67076786634802)) (node (lf 51131384569883) (lf 68723570860085) (lf 123709622509769) (lf 1148553160883421374)) (node (lf 95119098552453) (lf 35738154827808) (lf 8523604055) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 1630403) (lf 53332622835744)) (node (node (lf 13490266249) (lf 139649252048936) (lf 13490266249) (lf 13490266249)) (lf 4228259887) (lf 647235) (lf 1958123)) (node (node (lf 5838659603) (lf 139654889193596) (lf 5838659603) (lf 5838659603)) (lf 103916265447573) (lf 123709085573265) (lf 17114783975)) (node (lf 6375612439) (lf 139100906021021) (lf 9224371956933029675162) (lf 3178789))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 47833655336967) (lf 15906660549)) (node (node (lf 113261375783055) (lf 123158187999296) (lf 113261375783055) (lf 113261375783055)) (lf 12819226767) (lf 6241787981) (lf 69826438291503)) (node (lf 14563860617) (lf 3355754518) (lf 14698602707) (lf 16846119099)) (node (lf 35736342732817) (lf 4362592315) (lf 105181121531399715726917660) (lf 3178813))) (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (lf 876591) (lf 127008023044231) (lf 495453140528414758)) (node (node (lf 1543675923) (lf 1597547) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 8707854109071898083468) (lf 130857723298000)) (node (lf 1946378259) (lf 16845873339) (lf 51682885550102) (lf 2089087)) (node (lf 417827) (lf 140200686117051) (lf 6510338139) (lf 3244363))) (node (node (node (lf 22541129293829) (lf 1925283) (lf 22541129293829) (lf 22541129293829)) (lf 4094009381) (lf 119310502125765) (lf 1908967)) (node (node (lf 3556941843) (lf 15772336214) (lf 3556941843) (lf 3556941843)) (lf 483379) (lf 16040845519) (lf 2007251)) (node (lf 51131384569877) (lf 68723839311925) (lf 123159866687688) (lf 3195139)) (node (lf 11342749829) (lf 106115691389105) (lf 123710025162959) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 5167980613) (lf 123710025179297)) (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 1695949) (lf 1639370194860736556)) (node (lf 5838659591) (lf 134702322458773) (lf 15101206733) (lf 8523849851)) (node (lf 6375530511) (lf 106115557073053) (lf 53332555816989) (lf 3309861))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 101716705222821) (lf 98530627489893313900199942) (lf 1099005867595432100)) (node (node (lf 26940249612297) (lf 138551351017536) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 5167947789) (lf 16040911055)) (node (lf 14563844233) (lf 12953526453) (lf 6241804309) (lf 68726792364093)) (node (lf 10805813393) (lf 532543) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 3025491222364862709779) (lf 17046683715) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686313) (lf 7449747535) (lf 130857454665904)) (node (lf 120407060603027) (lf 12550824091) (lf 135804653068487) (lf 69827176415294)) (node (lf 1466531) (lf 1581121) (lf 69825498701903) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 17046986878) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12685025453) (lf 128106595147913) (lf 15638257833)) (node (node (lf 3556941829) (lf 15033262176) (lf 3556941829) (lf 3556941829)) (lf 12550824083) (lf 1712209) (lf 2023635)) (node (lf 103914654638235) (lf 33538661785629) (lf 8255152219) (lf 3293443)) (node (lf 6641602578041397330052) (lf 7121298999747529801888) (lf 140202699579599) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 112713432342661) (lf 8302034753247350751392)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 4058562945784431820814) (lf 1695939) (lf 16980484301)) (node (lf 10805764245) (lf 9002839869819446395028) (lf 123709085524113) (lf 8523833403)) (node (lf 423372451980984334) (lf 139100905971885) (lf 8389402717) (lf 3162411))) (node (node (node (lf 11074183301) (lf 10469859356) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 127007486189767) (lf 61029942616135)) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 26941055115281) (lf 14832771277) (lf 16040714415)) (node (lf 14564139145) (lf 4228358203) (lf 5503483924) (lf 563017030879117372)) (node (lf 123708011454621) (lf 8523358271) (lf 1135030266232520908) (lf 3293509))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 57729796874311) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 7449862223) (lf 1007667)) (node (lf 119859250954395) (lf 35738222026805) (lf 9076798002144061571222) (lf 1148555360443678942)) (node (lf 29139809902597) (lf 35738289143856) (lf 6376087639) (lf 3342685))) (node (node (node (lf 13490004103) (lf 13087604776) (lf 13490004103) (lf 13490004103)) (lf 11611185293) (lf 7969930299079227113608) (lf 15638012073)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 32988906012708) (lf 53331750395977) (lf 2056371)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 14967087323) (lf 3326217)) (node (lf 6912548903) (lf 869299194036617376) (lf 53332690051153) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 85771570872336) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 680003) (lf 436900847076114464)) (node (node (lf 13490004101) (lf 11275165736) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488437388) (lf 647245) (lf 876643)) (node (node (lf 810733704834072708) (lf 16913358972) (lf 810733704834072708) (lf 810733704834072708)) (lf 101716973740197) (lf 123709085573321) (lf 2072821)) (node (lf 2214813719) (lf 139101174472891) (lf 14967070875) (lf 3293461))) (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 47834058006599) (lf 1859683)) (node (node (lf 9961593105863934074886) (lf 13087801408) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 1053962173398220994) (lf 15906480301)) (node (lf 12416458903) (lf 4228177943) (lf 712787) (lf 16980598971)) (node (lf 4362346513) (lf 9298023808194401632412) (lf 8389369933) (lf 3326251))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 7674638256168252850312) (lf 15436636262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 15906611405) (lf 16040960177)) (node (lf 972878685320429704) (lf 4501284810151336230938) (lf 51682885648454) (lf 1139548160517701820)) (node (lf 1335331) (lf 8523341871) (lf 1826911) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 468418346611163144) (lf 57731273269289)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 434227) (lf 14966972615) (lf 2023669)) (node (lf 33537319477269) (lf 68723570860061) (lf 15101272279) (lf 9408965512754617893054)) (node (lf 11611218085) (lf 106115691421881) (lf 8523604047) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 1728707) (lf 53332488618016)) (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719375) (lf 745551) (lf 1925347)) (node (lf 188423) (lf 101716973625493) (lf 123709085556937) (lf 17114783959)) (node (lf 6375858209) (lf 106115557138605) (lf 1810525) (lf 3195173))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 101716168335525) (lf 56629748359175) (lf 1099008067021586628)) (node (node (lf 113261375774854) (lf 126456722931776) (lf 113261375774854) (lf 113261375774854)) (lf 16040583343) (lf 7315529805) (lf 13503516619794991923246)) (node (lf 14564139159) (lf 4161060886) (lf 14430134419) (lf 9372081034554964132026)) (node (lf 53328528777233) (lf 4362592315) (lf 139103322218715) (lf 3244349))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 7896134315035445444742) (lf 468430992672604198)) (node (node (lf 3422724115) (lf 1925315) (lf 3422724115) (lf 3422724115)) (lf 11879702673) (lf 1695823) (lf 130857723297968)) (node (lf 3959660571) (lf 12819325107) (lf 423386199232135190) (lf 69827243532351)) (node (lf 811043) (lf 140200686117039) (lf 53332690001999) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 16912449571) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 110514274869385) (lf 15638257865)) (node (node (lf 29139004465157) (lf 138552827412566) (lf 29139004465157) (lf 29139004465157)) (lf 417811) (lf 14966972559) (lf 2007219)) (node (lf 3394471143134332141580) (lf 35738221912093) (lf 1794139) (lf 3227907)) (node (lf 99517413499013) (lf 106115691389089) (lf 140202833862871) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 109960827043856) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 4899512325) (lf 123709890961617)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 1679555) (lf 2072813)) (node (lf 14429642899) (lf 6936804533563976614036) (lf 123709085556881) (lf 8389615707)) (node (lf 6375858199) (lf 139101174472877) (lf 8389369947) (lf 3326245))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (lf 97318121808009) (lf 98531217785703672605851654) (lf 1099008066618687652)) (node (node (lf 44533509529617) (lf 139650862661696) (lf 44533509529617) (lf 44533509529617)) (lf 26941189333009) (lf 7315628109) (lf 16040911023)) (node (lf 14564139157) (lf 12416622761) (lf 6241689621) (lf 68727664902236)) (node (lf 12953329821) (lf 8523358271) (lf 123709890863261) (lf 3178821))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 6375989319) (lf 129757943038128)) (node (lf 120409073885339) (lf 16845856923) (lf 122609976533143) (lf 69826371108926)) (node (lf 1859747) (lf 35738356260913) (lf 6510338127) (lf 3293521))) (node (node (node (lf 9731907719) (lf 98967321215016) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 10182836931262867980292) (lf 15772418144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 837768498751226002) (lf 53331750412361) (lf 2023603)) (node (lf 103914386186381) (lf 68723570810925) (lf 6376087635) (lf 3326211)) (node (lf 1368103) (lf 869299194305118384) (lf 1008928926708973774) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 9664552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128487) (lf 13490495621) (lf 1013431976714764448)) (node (node (lf 918828892453732493) (lf 15772057652) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 1794255) (lf 16980484269)) (node (lf 10134659209) (lf 9002857884217955877012) (lf 14027399313) (lf 8255135803)) (node (lf 1318945) (lf 139100905971869) (lf 6510321693) (lf 3195179))) (node (node (node (lf 13221666949) (lf 15771861020) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 113812943986823) (lf 61029942616103)) (node (node (lf 6493974569610265067656) (lf 14362894422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 15906513101) (lf 140203773452495)) (node (lf 828750302433935496) (lf 4094124083) (lf 50583038361620) (lf 68726725247036)) (node (lf 12953329809) (lf 516155) (lf 1008927827197264028) (lf 3342661))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 12013723795) (lf 13422649416) (lf 12013723795) (lf 12013723795)) (lf 11879653521) (lf 4058707078566841466894) (lf 811091)) (node (lf 119859250946194) (lf 35738222026781) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (lf 10773096719422698307588) (lf 35738289143840) (lf 8523604059) (lf 3318163))) (node (node (node (lf 9731907717) (lf 109962437656616) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 10537312389) (lf 15772467302) (lf 10537312389) (lf 10537312389)) (lf 32988906012692) (lf 53331750395921) (lf 1859795)) (node (lf 8117414157133615939732) (lf 95509714830349899919622172) (lf 14832853203) (lf 3211535)) (node (lf 56627600613383) (lf 869298094524989600) (lf 53332690051105) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf7a390c6890e41 0x24460d1890f876a 0x151a489c42b0a8d 0xc8248ac4310b9e) (w 0x7a418bc3170dde 0x1c543aa4917820a 0x152248dc3c91233 0x1b6c29c491d8a4e)) (q (w 0xf3c131491f8e6e 0x1b6c3aa4921879a 0x2496262809c9247 0x1d1e3a586e90e8d) (w 0x1d2e1c883350635 0x249e38785f50ab1 0x24a632786e10659 0x18e2495c5d91235))) (q (q (w 0xca2319c6330dd6 0x77c12783c703f2 0x1dac3b8878d0f42 0x18e600587690ede) (w 0x24b637a86fb0eb9 0x562497c6970e81 0x57a0b8c17101b2 0x24c60be81850696)) (q (w 0x1d54499c6dd0655 0x24de3718548926b 0x44c49cc2e70655 0x24f6293853a9277) (w 0x1cea49fc70f0ab9 0x44c2a549418e2a 0x17942a449438a4e 0x15824a2c5270226)))) (q (q (q (w 0x10ec2adc55b0dea 0xa9c10945618bda 0x252634b88a0928f 0x21e24a5c6f10e81) (w 0x1d124a6c337066a 0x1ffc3e5494f8e46 0x254e384894e92a3 0x149c2a349558726)) (q (w 0x236c2b488e692af 0x159c2b588d892b3 0x110c033495992b2 0x21e433e88a892b7) (w 0x257e34b862e92bb 0x157a4b0c4410cb5 0x15ac45649638882 0x15ac47d49659152))) (q (q (w 0x1c8c3a1496791ca 0x25ae221855a92d3 0x25aa4b6c3b70ea9 0x1bdc18d496f8bde) (w 0x25ce168826292e3 0x25d641783391055 0xa5614c82950651 0x189214cc2dd07fd)) (q (w 0x15ac41c49778a36 0xb9c1804979906a 0x25f634b874692f7 0x2534447833910ed) (w 0x1e943ef87d092ff 0x98a4c0c24f0926 0xbcc18d49838d76 0x261e16e83f6930b))))) (q (q (q (q (w 0x1b3a4c4c443003d 0x263634b898b8d76 0x263e38483930e89 0x1e9e12787790f4d) (w 0x151a4c8c0650485 0x1c243a249939246 0x1c9c1314995873e 0x120425d8482932f)) (q (w 0x266e13982629333 0x16ec4cec69d0e8d 0x22640e1888e933f 0x262620689889343) (w 0x268e47381c31155 0x22b24d2c2dd048d 0x90a4d3c1b9036e 0x14f24d4c1d103a6))) (q (q (w 0x17a44b549ab8a4e 0x1c6e38d875492d7 0x16324d6c6970d99 0x16d430d49af8e4a) (w 0x26ce34b86ce9363 0x93a4dac6e30a79 0x160c30f47a58f4a 0x26e62dc8994936f)) (q (w 0x139c2be84c1094d 0x16324ddc6230c4a 0x5224dec53102aa 0x27060db89bf8202) (w 0x270e33f82dd0489 0x27160db839907fd 0x5024e3c5a50e75 0x22c0a349c98116)))) (q (q (q (w 0x12ec25f862e9397 0x13d434c86d0939b 0x27461db8328939f 0x274e153829f07e9) (w 0x1c124eac0ff0291 0x1444242472d8e5a 0x276637182fe93af 0x18224edc3b50651)) (q (w 0x25443f849dd8356 0x277e35789518926 0x27444f0c6dd12d9 0x27961de83e293c7) (w 0x1c8c3ae49e78356 0x27ae089832c93d3 0x1dba4f6c29f0da9 0x2c3d089ef8ff6))) (q (q (w 0x27ce209862e93e3 0x27d60e98215041d 0x27de1c5839d04c5 0x1f324fcc3bd1231) (w 0x27be249800b13de 0xbf24fdc02d044d 0x17442a349fd85ce 0x2806351862e93ff)) (q (w 0xca2501c35b0635 0x7c418c4a0585ce 0xe341d08262940f 0x28260f586308743) (w 0x1dda505c2a9015d 0xbcc07247778ef2 0x28360d5860e8ef3 0x194507c1d3041d)))))) (q (q (q (q (q (w 0x284e0d583e29423 0x10624f9c9f30a71 0x1f2450ac76b0f6e 0x3f44c24a178926) (w 0x286e2e389f89433 0x281250ec7150e6d 0x3cc29d4a1f876e 0xca2511c59f1443)) (q (w 0x289e1738a258792 0x1b8c29c4a2983ee 0x138435084a69457 0x28b620686d50d9e) (w 0x28be36a82790d99 0x28c614f8231041d 0x1b52519c72b04c5 0x13d43074a3589c2))) (q (q (w 0x28e63498736946f 0x1dbe3b8876f0015 0x1dc634981d90c65 0xc0451dc6e30a75) (w 0x28fe2ec8608947b 0x1cb2520c109065d 0x1e9c3fc4a438a5a 0x291e2598736948b)) (q (w 0x1f243b587eb0d29 0x39c2a04a498926 0x293610482629497 0xfd24f8c9f1049d) (w 0x1e841274a4f833e 0x294637083288f43 0x294e29d86db0e6d 0x98a3e6c7cd0925)))) (q (q (q (w 0xe241314a558706 0x22cc4178a578736 0x296e36d873a94b3 0xb4c1314a5d8a72) (w 0x297e34b863085a7 0xbda530c9b50601 0x2440c242f781c2 0x2996352863094c7)) (q (w 0x14e2533c6dd0ea9 0x1da40054a698b36 0x167c29d476b8ed6 0x1da2536c84114d7) (w 0x18223b4c00b142a 0x1a445194a158b3e 0x29be2e386089467 0xcba538c4130a71))) (q (q (w 0x1c8c3af4a73876a 0x28c60e98a3094eb 0x291253bc52713fd 0x1d5414d86af0762) (w 0xb9c1964a458ea2 0x29ee1de83de94f3 0xf8a53ec5d311e1 0x171c2ae4a7f876a)) (q (w 0x174c3064a818212 0xbfc36e873a9507 0x2a1e2e3893e950b 0x2232544c1090659) (w 0x302545c8810ba2 0x2240634a8d80fe 0x2a461da8a04951f 0xde4549c0f305fd))))) (q (q (q (q (w 0x2a5e073853a952b 0x2a661ab83550e09 0x522546c0911519 0xde44174a9b811a) (w 0x29561c78a54953b 0xc7254fc27b074d 0xb7c5474aa183e6 0x2a8e1da83dc951f)) (q (w 0x25b2552c4e10c39 0x16ac39d4aa78bca 0x12fc3674aa986f2 0x1b7c3254aab8daa) (w 0x16ac49e4aad8a96 0x2ac62d5853a955f 0x1562559c6c104c5 0x17a42ac4ab58bda))) (q (q (w 0x9cc18b4ab78a5a 0x18542af4ab987fe 0x241c52a46158ac6 0xe541314abb8726) (w 0x104c31b4abd870a 0x1aac3568980957f 0x2b0e36f864e9583 0x51a562c62b0cad)) (q (w 0xcc18e4ac780ae 0x246a564c1030292 0xb341fe4acb8bca 0x16d42878624959b) (w 0x2b4622c8538959f 0x2b4e28585ed0c45 0x2b562f485b10c3d 0x243256bc08713a9)))) (q (q (q (w 0x50a56cc8ef0bca 0x2a7a56dc1470062 0x2a7e18e831b0692 0xff256ec101062d) (w 0x2b0c2a54adf853e 0x2b8e2d5894095c3 0x2b960188033062d 0x2b9e334866511b9)) (q (w 0x83a574c6930c6d 0x1d0a107c2a700c2 0x19b43674aeb8d2e 0x266e150899a95db) (w 0x266a577c0590cb5 0xffc18d832105e2 0x197c37c875e8643 0x1c0418c4af18e1a))) (q (q (w 0x1c0418e4af38dd6 0x1c4432f4af58dd6 0x2be6152875e95ef 0x28257dc4bf0c49) (w 0x1ddc0054afd8996 0x2bfe38686568eef 0x1b4a580c5e90ab5 0x2c0e16683fd055e)) (q (w 0x196a582c5ef0ab5 0x2c1e315866d0e22 0x2a82584c07108d1 0x7cc18b4aa18e16) (w 0x2c3633c86d69617 0x1b4a587c25b074d 0x17bc49f4b118d32 0x3c006811a9627))))))) (q (q (q (q (q (q (w 0x2c563898748801f 0x1d7a58bc27f0e8d 0x19cc2414b199466 0x17405f4b1b8a36) (w 0x171c30f40bf80ae 0xe5c1c38262963b 0x2c863838742963f 0xea2591c0f31561)) (q (w 0x195212dc25104b6 0x1c543a94b258c56 0x2c6e2228b1a964f 0x28ca553c715154d) (w 0x2ca63b287610d76 0x2cae48083731075 0xffa596c3ab0ec1 0x18da597c38f05b2))) (q (q (w 0x2cce3a08b318df2 0xc8437e868b0e85 0xc861c983f90636 0x1d8e3b186f10ec9) (w 0x282a3b2c03b1249 0x74c107492580ba 0x1cbe348872e841f 0x1152361c68d0d85)) (q (w 0x10342284455881a 0x113e206844e88a3 0x108a299c40f0a65 0x15942b044238816) (w 0x84e0e982128ac3 0x114a108c1d30421 0x7440fa4453881a 0x251e0e9894683eb)))) (q (q (q (w 0x266a17bc35505ed 0x4043a5435583a2 0x1a5634186948e97 0x1062102c1cb0409) (w 0x101421a44198806 0x10e62028438886b 0x1ac221bc405086d 0x1a1435746b18d0a)) (q (w 0x18a634386288d5f 0x7820efc1c903bd 0x15944b741e18392 0x266e19a89c092df) (w 0x29924e0c84f14b1 0x6d45464a0b8e0e 0x29960898a7294b3 0x26ea546c7071665))) (q (q (w 0x95c51649bb8816 0x2b063428ac0945b 0x2a31cc1c90c71 0x1db400547758eea) (w 0x2e3b9800a8edb 0x93a3b9c79d049d 0x1e8c127479d8f3e 0x1e7e3e48492849f)) (q (w 0x124a3d1c7cb0925 0x1f4424947c98f9e 0x124e3e984928f97 0x18a23e7c7e30c51) (w 0x1f9431447d18fce 0x18a63f086288fa7 0x1c823f0c8010e41 0x200c39047e3900a))))) (q (q (q (q (w 0x1dce3fe87728e43 0x18a23cfc7fd0f3d 0x1ffc3c746298ffa 0x1db63ff876c8f1f) (w 0x1e8a3cec7ff0f39 0x1fec3c147a38ffe 0x1e463fd87908f07 0x1f0a3dcc7fb0f71)) (q (w 0x1fec3e747c38ff6 0x1e4e3fa87928f9f 0x2a3ddc7f50f75 0x1fd4127400b8fea) (w 0x1f263fa87c8849f 0x1ef23c3c7df0f0d 0x1f7c3e247bd8fbe 0x1f5e3ef87d68f8b))) (q (q (w 0x1f2a3bac7df0ee9 0x1ed43cb47cb8fbe 0x1e2e3da878a8f2f 0x1e223bec7b50ef9) (w 0x1ed43d947898f6a 0x1ed6467801e8f67 0x7a24ec49d003d 0x102c00f440f881e)) (q (w 0x1f7e429801e8817 0x7a3f2c8cd003d 0x103400f44018802 0x1046208801e881b) (w 0x7a24bc497003d 0x21f400f44a38946 0x1fd645d801e8fcf 0x7a3fdc8a7003d)))) (q (q (q (w 0x235c00f47fd91a6 0x200645f801e8fff 0x7a401c8c7003d 0x224c00f48059186) (w 0x205640a801e90a7 0x129a00fc833003d 0x215c253401d803a 0x4e00984a69067)) (q (w 0x20ca00cc019094d 0x21b43da44a790da 0xbde0ea82f68f6b 0x1f923efc1c70fbd) (w 0x215420047e590d6 0x10460eb84108803 0x1f4a3e8c1cf0fa1 0x73c31447d3839e))) (q (q (w 0x1f3e0e787ce8c53 0x1fd23f3c8470fcd 0x213c3fd47f590b6 0x1ff643887fc8ff7) (w 0x20023ffc8750ffd 0x219c401480190be 0x201643188049007 0x2052419c84b10a5)) (q (w 0x20a400f480b9016 0x20563708300803f 0x2c6a429c3b51275 0xdb4420485780fa) (w 0xba44f8487d86d6 0xbfc0ee889385d6 0x107c24248a7860a 0xcaa45dc6790a36)))))) (q (q (q (q (q (w 0xe8a45fc3b50226 0x1d0436b872705aa 0x19ec38386970e8e 0xbc434d83a68747) (w 0x2bd418b831d0c62 0x230e33d81eb0e16 0x231e34c85150d99 0x23362f585f10031)) (q (w 0xbfa467c3c91275 0xbcc18e48d385ce 0x19fc24148d783d6 0xdac53d4b1b8a36) (w 0x2254215889a9667 0x2cde35986ce966b 0xabc1e84b398cea 0x2cee39189e90ec2))) (q (q (w 0x2cf62f185dd0f95 0x2cfe1b683731059 0x17c45a0c50b0c35 0x2d161b989109687) (w 0x28ca5a3c36b1221 0x1d7c32b869b0412 0x18ac38686b31672 0xf3c1fe4b498cf6)) (q (w 0x2d36172832a9697 0x27ba5a7c03d0631 0xbfa4f7c52b0a52 0x9e44cb4b51936a) (w 0x1d824cbc7470e8a 0xb2c1314b538e46 0xeac1fa42cb85ae 0x1c6e2e5871a85af)))) (q (q (q (w 0x18225aac6fb0abd 0x7241124b578b9a 0x110432f4b598396 0x2d76259854096b7) (w 0x14f25afc2ef0655 0x164429c4b6181ce 0x2d962e5860896c7 0x1c3c5a94b678b22)) (q (w 0x2d5e2c88b5696d3 0x1ec25b5c7270e89 0x2d921c0c381049e 0x7f432745958b2a) (w 0xf242ec875696cb 0x171c084893496db 0x249a5b7c5590abe 0x743fd4b718876))) (q (q (w 0x3225b9c0130032 0x1b741944b758122 0x2de6084855c96ef 0x1ffa5bdc1fb0659) (w 0x2df648580130032 0x20e04880830191 0x1d245bfc58f0a75 0xf0e1e187549703)) (q (w 0x1a0c34487391209 0x1eb63d6837c9707 0x1cdc34483410ee6 0xeac1fd4b858e7e) (w 0x2e263448736970f 0x1cea5c5c2ed0dc9 0x2e3e1b38b8d8e32 0x1d4a5c8c70f0ecd))))) (q (q (q (q (w 0x14e25c9c28d0522 0x1d5a5cac4070806 0xca25cbc28d0522 0x2e4a5ccc53b0dc6) (w 0x2dde146828b16ee 0xb143d4c7730f51 0x2e6e3cf87d4858b 0xaac4fb4b9d8a06)) (q (w 0x193a5cfc1d30d1a 0xa2c1974ba18dc2 0xa341944ba3851a 0x2e263418b88974b) (w 0x2e9e0e581c9044d 0x2e325d4c2690e7d 0x1443274bab86c2 0x2ebe3598900975b))) (q (q (w 0x2ec626b84dd0c95 0x2ece1c983911081 0x1eaa5d6c04f1759 0xeac1944bb58ede) (w 0x2ee635986d4976f 0x2eee384839312d1 0x2ef634486850ea1 0x2efe1d8871d0ea9)) (q (w 0x241445889551211 0x2f0e35987629783 0x19cc5e2c4410ca9 0xec41ef4bc78d66) (w 0x2f2e020840a9793 0x2f361b083af07bd 0x2ea25e7c029044d 0x176448c4ba984d6)))) (q (q (q (w 0xe4c4388aba97a3 0x1c3c359865c9577 0x2f2e0e88bca97a7 0x2dca5eac5c70ab5) (w 0x10945ea4b739166 0x2f5e389876697ab 0xf8a5ecc5d50ea9 0x1c743a94bdb8772)) (q (w 0x2f7e35c89e897bb 0xe745f0c69f12d1 0x742064be38e12 0x12ac257891e97cb) (w 0x2fa61388a4897cf 0x2f225f5c7f90d5d 0xaec3d24bc986c2 0x644004bed856a))) (q (q (w 0x2fbe476801d0026 0x1acc2b186ff0ca9 0x1d9a5f8c6730882 0x2fc432a820f0df2) (w 0x110438886b317a6 0x2f4e5df8980841f 0x1d225f8c5290a71 0x27841954bf38e4e)) (q (w 0x2fd64908b2893c3 0xb6416689211631 0x2fde0fe82269633 0x83a5fcc7f70d5d) (w 0x1acc555420f8ce6 0x1c9c3a14bfb8ce6 0x2ffe2ec890c97fb 0x1f2a600c0191795)))))))) (q (q (q (q (q (q (q (w 0x2d8a601c5d50b96 0x745be4b638a52 0x1aa43ab4b7d9216 0x301e2ce8608980b) (w 0x1822604c4ff0c1d 0xb341314c0b8b4a 0x1d744854c0d85b2 0x74418c4c0f8d22)) (q (w 0x1a346074c1183aa 0x2f8e5f18920981f 0x158a609c6fd0639 0x196a60ac109084a) (w 0xc5a60bc5630dfe 0xe446084c198722 0x110c5f24c1b9052 0x10742424be58876))) (q (q (w 0x307e220855a983b 0x283a4f0c3b713c1 0x308632d86550556 0x1e603c851f0905) (w 0x308e241803508f5 0x8925a7cb4f0635 0x29042ad4c2583fa 0x30a6297840e984f)) (q (w 0x612615c7150ea1 0x1aec3af4c2d812a 0x118426b860c985f 0xae45ed4c3189ee) (w 0x2ec65d8860c97b7 0x1fb2619c0530869 0x30d634a84190f7a 0x30de29d82710056)))) (q (q (q (w 0x9023d4c7a90585 0x8041944c398426 0x80c1964c3b8766 0x1354268864a987b) (w 0x10942304bb19762 0x100c23088b8987f 0xbc0624c41880a 0x1acc368402f818e)) (q (w 0x175c3064c438cea 0x311e349873e988b 0x2f1a624c5f30ab1 0xdb439c4bc78e1e) (w 0x313627484509897 0x1702627c0dd02bd 0x21fa2e0c5c50932 0x6c450a45c58116))) (q (q (w 0x314e283862298a3 0x115262ac0a3018d 0x3c0834c5789ce 0x21c0818148801f) (w 0x24841c78ab898b3 0xc8638483209573 0x23a309c6130e89 0x50c0a38107002a)) (q (w 0x1acc58c4c5b95b6 0x1642284c5d8e1a 0x15742af85ed18bf 0x318e349863298c3) (w 0x145400c8013011d 0x15c5774c658a42 0x319e34c86d695df 0x19415586530421))))) (q (q (q (q (w 0x194e03e840e8423 0x1f9a634c70b0e95 0x24644454c6b80fe 0x2cbc49083f898db) (w 0x31c6089891c98df 0xc5c318835b188d 0x1c2c55081f30e02 0x21fc3318884988f)) (q (w 0x311e0818c4698e7 0x31d60a180550291 0x20aa63bcaf50c69 0x1bcc31a4c798732) (w 0x174c3024c7b8dce 0x244e561891298fb 0x18c2561c35b1281 0x2a0a63fc69b03e2))) (q (q (w 0x18ac3184a838356 0x320e07e87e69903 0x1f32642c4f50da5 0xe3c5034c878f22) (w 0x32264aa888a940f 0x320a645c51b0dad 0x2ea41f24c83820a 0x146c3114c8d86e2)) (q (w 0x14ea648c565191f 0xca22bbc5710aee 0xa62649c1cb039a 0xd441aa4c958666) (w 0x1c1264bc3ff07f2 0x70c30f4c998c56 0x32762ce8b949937 0x118e31084f508c5)))) (q (q (q (w 0x314264fc5e50a9d 0x16ac5ca4ca18ba2 0x329635d87629947 0x101c1cc8a231061) (w 0x23442c1858b0e8a 0xbcc0f98400994f 0x1002654c31b062e 0xe4c65480fb0206)) (q (w 0x23446538891066a 0x2242653c8d10e0e 0x32746534ca98e16 0x32ae0d28608994f) (w 0x10144a14cad8ba6 0x159c658c8bd195f 0x23040e1861f1967 0x329e2c38583194e))) (q (q (w 0x32d628d85650c35 0x1f8265bc70711a1 0x32dc4974cb9849e 0x32ee46885830b16) (w 0x157265ec5210c41 0xcac45e81090ace 0xb9c65fc3b5117e 0x329c45285870b12)) (q (w 0x204a654cca90dce 0x2fb41f181a70a42 0x2b243c3833710f6 0x14f465980f70c3a) (w 0xb9417682e71122 0x5540dc8cbf0802 0x21442038b451062 0x100c00480051192)))))) (q (q (q (q (q (w 0xed42c185870b12 0x32a465388a51976 0x22e43318c408f0f 0x22f438888c50a36) (w 0x32cc30e84f5195e 0x161c65188310372 0xdcc5714ac98b06 0x1e1a651c1b91062)) (q (w 0x24e23c3ccbb1592 0x2302564c109076a 0x32ec3c38ca7993a 0x32a60f9831e8f0f) (w 0x1afc65dc43d0ca9 0x7ac18b4cbf8e1a 0x1acc3ae4cc1866e 0xd7c4184cc38e1a))) (q (q (w 0x30c063879d02e6 0x204c05380890efe 0x123430684f50166 0xacc00388c910a2) (w 0xa3c05183df04d2 0xed41f1814b033a 0xd045c540b38356 0xb04053877f0f3a)) (q (w 0x9a414780b310f6 0x12341ef83e3033a 0x1c4648851080e 0x6ac1da814b0812) (w 0x1b941458cb8800f 0x22441738a0506ba 0x32742c788d112a6 0xf7c1ad8269172a)))) (q (q (q (w 0x1c2ec88d507c6 0x214420383b50356 0x230424884091192 0x246446a4007914a) (w 0x24ba053c5c70bde 0x13d430e40b38de2 0x198c48c85c71882 0x231446883b71946)) (q (w 0x1c3c38880b311aa 0x2ce45c85670dce 0x24c2147c5ed1549 0x10040ad80130132) (w 0x1c4c64c448d9196 0x3842ae85c70eaa 0xa3c228848d01ba 0x1232070c56716de))) (q (q (w 0x2c4c2ac80dd051e 0x29c65b477f8bde 0xa3c24680dd0aba 0x1dfc46a8b6f01c2) (w 0x29e05983b50ace 0x184c59987091121 0x2344589855d11aa 0x2d141a5835701ba)) (q (w 0x6e4418815d02b6 0x2cc2b380a7033e 0x3860dc815a814f 0x12342f6850b0c39) (w 0x159c053852f01c2 0x29e201840716c2 0xa3e2f685070c39 0x10040ad80ff0919))))) (q (q (q (q (w 0x2f12147c567051e 0x69c4f2477f8e22 0x22c43d88130582 0x2c4c0a088d5011a) (w 0xa3c06c80e301ba 0x184a06cc0a70ace 0x143c468861b0e0e 0x158446a801d1946)) (q (w 0x3741a583571626 0x6e4070815d01c6 0x232c2b380a701b2 0x101c2028c9e814f) (w 0x10142a540d98226 0x19a443d428f880e 0x1014034808508ca 0x29c65846138806))) (q (q (w 0x1e3c388a5000e 0x1a5c053c7070e81 0x195a4a9c7231263 0x17c43b14aa5845a) (w 0x3742ae4b6f8d72 0x1c3c31180e101c6 0x38e65788bd0bde 0x142c00e80130801)) (q (w 0x327e2c78b949933 0x107c23e4007800e 0x32de38588d69947 0x56a65cc6131171) (w 0x21c65c4cc5836e 0x331e2008cc50282 0x100c202866908c9 0x332e388855e9993)))) (q (q (q (w 0x333645c80711991 0x1c44220862b1841 0x199445c88c5199f 0x334643d86610cd2) (w 0x15b42a385c70c41 0x334e2038405117a 0x1a5c66ac3990e8d 0x167c468883119af)) (q (w 0x334c2b388c1193a 0x13d40388813037e 0x115c334846108ca 0x334e5ca8403080a) (w 0x22e466cc5691961 0x1a42314cd399a6 0x70c08485c7027e 0x22f42b6854b0a8e))) (q (q (w 0x22e42018407080a 0x336e16e89c488c7 0x32742cf88d11062 0x336423185671182) (w 0x101c5ca853d01ce 0x334c43d83390806 0x334e046814488c7 0x100466280870291)) (q (w 0x33762cf8b9499b3 0x70c0db88c11062 0x100466c8cb899bf 0x32e60a1814901ba) (w 0x111c46a86bf0cbd 0x374388848d0792 0x12342a588bc891b 0x7dc0fe88c50c56))))))) (q (q (q (q (q (q (w 0x1014084832b065a 0x1c444b1448d880e 0x10242028b6492c7 0x33862f7861e99b3) (w 0x338e38383990e89 0x327451188d11062 0x1c4c2038ce11182 0x1c142978cc699c3)) (q (w 0x235438a88d10e0e 0x2314315871119c2 0x32bc45e8cd119b2 0xb9c3728713091a) (w 0xce444882f710f6 0x10242038cb9066a 0x1e1c64f8cdf08c6 0x100c2038b61000e))) (q (q (w 0xbde28a8c98800f 0xc5a246cc97062d 0x12023c3c1eb0666 0xe5c3a14c978882) (w 0x326635287070e46 0x102420387130dc9 0x32e63c881de995f 0x157a663c50d0c45)) (q (w 0x50a668c55d09ce 0x16d44ce4cdf8386 0x3396044813e99c3 0xf7a66cc66719b1) (w 0xb041f14ce786da 0xbde46582f699d3 0x17bc45e81130a9d 0x153e2e38407080a)))) (q (q (q (w 0x171c2a789f911a9 0x33ae17386e48a9f 0x1572676c1bd0c41 0x156a677c55900c6) (w 0x16e40ad4cf18892 0xed45094cf3802a 0x33de211863499eb 0xc7267cc0610abd)) (q (w 0x145400c4cfb83d6 0x187c312858709c6 0x33fe2e889f899fb 0x100c2038b610281) (w 0x56e2c3815a9a03 0x340e204840719d5 0x22441738caf014d 0x20c434b8747073e))) (q (q (w 0x23445ca858f0b3e 0xcd41904d05993a 0x34260cf86089a0f 0x1812685c6b90ec5) (w 0xd2c0ac4d0d89ea 0x36606c88d49a1f 0x362687c0151a1d 0x22443848d0f129e)) (q (w 0x26ac4188c9f01e6 0x24ba06cc0070806 0x1e2407b82e7195e 0x26ac5ca85ad0fba) (w 0x12242018009000a 0x58438387310922 0x341446080d90b72 0x1bc437d8cee800b))))) (q (q (q (q (w 0x36657d87468013 0x1bb42af80591a01 0x46435187490dce 0x642dc834b06ae) (w 0x17b40ad80e102be 0x159c00a88cb0b0e 0x3846798cfc82b7 0x57e2b380151196)) (q (w 0x22921abc36b11a5 0x160c6778c9b0166 0x156c221815f0b12 0x22f42b3811902b6) (w 0x34144608007000a 0x2c0422180b2800b 0x32c42b3811919de 0x2ce2c185870b12))) (q (q (w 0x56e226820b160d 0x464221854f0ab5 0x144688cb10ad6 0x57e0038d051182) (w 0x42408c828f1179 0x1ec664887a851f 0xa3c680848980d2 0x22e4659801501c2)) (q (w 0x230400380b302be 0x327c23140b39a0a 0x12240e1828f1a02 0x57e2c389b681c3) (w 0x189430f850f1199 0x38c283801888c7 0x232c0af84630b6e 0x340a071c56b0386)))) (q (q (q (w 0x224407188d50e2a 0x22e42b5807d1336 0xcd408340e381c2 0xa3c0afc1470282) (w 0x22e403e856b01c6 0x3400a81c301c2 0x38e2e3891a81c3 0xa3e287841b08f9)) (q (w 0x1e1a231c5ef1921 0x38445244898722 0x230400288d10166 0x29a002c0071a0a) (w 0x2c6a003c6970b1e 0x1004211824300ca 0x230c07d81030262 0x18c431a84c30d2e))) (q (q (w 0x6e4385833703d6 0x2d1441840b38386 0x3860e188a50372 0x322c248c2a50d99) (w 0x23444be869713ee 0x232c42a851b01c2 0x21ec0e08813199a 0x2ce65980b301c3)) (q (w 0x142c17bc01905ed 0x1d0431287250a2a 0x23522c4c8cb0d2e 0x17a42f588bd1596) (w 0x145428582f71027 0x234446586250c3e 0x32cc059870b0b12 0x45c07d80e48167)))))) (q (q (q (q (q (w 0x120a17bc6ff0e02 0xbdc200807d0886 0x2c6c00c845485ef 0x38440984ed011a) (w 0x232c312861b0d9a 0x107c17b841b0c56 0x23440028cb30a36 0x2cc37c862d0e82)) (q (w 0x139c30e45898e16 0x23417b80e108aa 0x11ec2428059010e 0x18ac002851b0b12) (w 0x310217bc0b31966 0xc72273c62509ea 0xcdc2c4c1eb16c2 0x22e433184e701c2))) (q (q (w 0x32cc201840705ee 0x18ac46287010e16 0x336443d40b38166 0x19e433d88c51172) (w 0x392059c0b30cda 0x45c07d82f30a5e 0x15844b5801881c3 0x139e2f7861a85ef)) (q (w 0x3032059cc9f0165 0x6b41f2462d8e4e 0x231634b8bfc9027 0x33c2497c2a10da5) (w 0x26de2f6896b8232 0xbda45dc0871175 0x1f408c8443051e 0xbde3158634851f)))) (q (q (q (w 0x5024d7c5e9135d 0x2baa57dc10900d2 0x101c5b04aeb8e0e 0x16dc3124b618806) (w 0x153c4684bfd8a2a 0xce434b88a50c3e 0x184c43d81490c66 0x27433086690072)) (q (w 0x148445c8c410eca 0x5fc14084f50a36 0x6e40be8bfd0c4a 0x14f42c780f31062) (w 0x142018407172a 0x32cc0598b611122 0x2ce1db83dc800b 0x5f62f587290b19))) (q (q (w 0xa0627184e50ec5 0xcaa2a7c0871945 0x110432e46138792 0xedc1954b618e22) (w 0x7f45134bfd85ce 0x32462968cee9883 0x2baa651c52f12c5 0xe7c4be4cb18e46)) (q (w 0x163c2ce88d11967 0x1c8c1cf8aea9993 0x33661ad8aea999b 0x1ea2678c5090da9) (w 0x234a3d4c8c910a2 0x1af4367485181ce 0x33ce0d883de9193 0x156267ec6b90da9))))) (q (q (q (q (w 0x4043c34d0188a2 0x4040bf4d038722 0x146534d05836e 0x6ac1ef4ca791a2) (w 0x1466e88c09a1f 0x3374664883099bb 0x1600288c1172a 0x22441738caf0e81)) (q (w 0x1a5c3838c9f000a 0x14b42ae4005994e 0x2e5628d84849063 0x257a64fc07d028d) (w 0xfc0a24ca78e0e 0x12642fc4caf806a 0x33262e3861c8933 0xc72599c1a31665))) (q (q (w 0x3ec18e4cdd8e16 0x2852688c70b03d6 0x2340a34d138b8e 0x1d7268bc56b1a2b) (w 0x17c45ef4d198bde 0x346e13e81f497bf 0x2f1a68ec6630c95 0x11346144d1f8c56)) (q (w 0x30a6388855b0aba 0xcb41d680cd13e1 0xc624f8c3291876 0x25ca690c1eb05e2) (w 0xb243674973858e 0x348e3a383a10d6e 0x349610482c90489 0x1952693c5270a95)))) (q (q (q (w 0x1c442274d298e1a 0x124a695c6570cb2 0x1972696c4b70ae2 0x2602697c6b30e1a) (w 0x7d2698c3c1078e 0xe7c4174d338082 0x98c1d08bf29a6b 0x3b407a87769a6f)) (q (w 0x34ee2ce8a5c9a73 0x26be2d7852d135d 0x34f6283850f0031 0x1d04141834904c5) (w 0x1ddc6964d3f8e8a 0x1cec17f87390052 0xc411e4d4185fa 0x224c17f4031807a))) (q (q (w 0x1c3c2968c48807b 0x271e1bc89c69127 0x1404624c1a90c19 0x50c045856c9a87) (w 0x159c2ad4d45827e 0x1a9e35386369a8f 0x1e4408a8b7b03bd 0x2dee3d287a10eea)) (q (w 0xddc17e826f0e7d 0xcb4029854a9a93 0x134421b4d4b822a 0x21446b87de9a9b) (w 0x1fc435748d780f6 0x354620986329a9f 0x21626a9c58f1281 0x68c1ef4d558ad2))))))))) (q (q (q (q (q (q (q (q (w 0x24726acc3731aaf 0xd6c53d4d5b8ba6 0x3ec08187de9abb 0x35863e187f29abf) (w 0x358e29081c1018d 0x25a26b2c4ab1739 0x72c4e84d678d3a 0x333c4324d69839a)) (q (w 0x2114334866510b2 0x17bc5a94ccf8cc2 0x1c0c18e4d6b8e1e 0x7340e5832c9adb) (w 0x6400e87de9adf 0x7c45054d718026 0x35d61c98aea9ae7 0x35de359870d14e9))) (q (q (w 0x324a3bec77d00e9 0xcd44268d79876a 0x35d41da884c9af7 0x35f664988730e46) (w 0xfda6bfc3ab1925 0x21a40e38d750c5a 0x18b66bf83931af6 0x35f43168d691099)) (q (w 0x2f163158bc48c5b 0x21926b4c4b308c1 0x171c3b14d758cca 0x130c2114d7b8d52) (w 0x360637d85629afb 0x70c1fe4d838ece 0x7340e589ea9b0b 0x36260f588449b0f)))) (q (q (q (w 0x1ce26c5c59d1279 0x1c343b04d8d8d2a 0x90c1048a549b1f 0x19c466081eb11ae) (w 0xcd443481c70e16 0x11346af8d79109a 0x4fc0df88089b23 0x2e9c084806900e2)) (q (w 0xcd40e681cb065a 0x333c404cd79109a 0x21646af8d91108a 0x2182667c441089a) (w 0x171c2b3845f0c0a 0x158c2af85ab0a82 0x39c0808109104e 0x19a4404832d174e))) (q (q (w 0x18b443781cd0396 0x18c46be86349b23 0x19c431581eb188e 0x18b4437859d0e16) (w 0x115c6bc884d066a 0x1c446678d91108a 0x17bc48d8872988f 0x21bc2b385590b8e)) (q (w 0x311c4304d918c5a 0x311e66787111b22 0x218246bcd5f11ad 0x67c0e18827142a) (w 0x1f7c0438c591336 0x156408c81170b8e 0x311c42c856912c6 0x213419a8711199e))))) (q (q (q (q (w 0x13b400c47df9af2 0x46403e855b1332 0xaac52a831b1abe 0x21a40e386550cb6) (w 0x35e442683350e22 0x14b437f87030dda 0x19bc22085690fbe 0xc744048d889333)) (q (w 0x1d2c4138ab101ce 0x21bc6bc884d066a 0x82c6af4c478c5a 0xb740f5823f063a) (w 0x311c3308669108a 0x1c0c292899910b2 0x213419a87df0dda 0x140430747df9af2))) (q (q (w 0x311e08485629333 0x1f7e3ef8d8710b9 0xccc38583831a41 0x1c2c03d88d6999f) (w 0x91c6bc884d0666 0x7ac66789730cf6 0x213443481c70666 0x20246aa48d79af2)) (q (w 0x19945d38069028a 0x29ba404c7df10ca 0x51c2ad8861033e 0x116c42c8569051e) (w 0x40441385ab0a82 0x217440480e71abe 0x193c03484250226 0x72c6b78109174e)))) (q (q (q (w 0x18b443781cf10d2 0x219446b88450cca 0x35e442683350fbe 0x29544908acc839f) (w 0x113a316cc6f165e 0x33c23efc65709d2 0x163c53848098d72 0x21962b5897690b3)) (q (w 0x73c42481c912f5 0x25de2b58a9a91af 0x502538c6bb163d 0x138c3124a9b811a) (w 0x2e9e27a860c959b 0x522637cd7f07f5 0x355619c8cf1810a 0x328a6afc8691ae1))) (q (q (w 0x72c5444ca3822e 0x1a41134a89839a 0x2c7c6b38d5e9adf 0x2da435d86b90be6) (w 0x217443481c714ea 0xf24439870f1b0e 0x28146c3885d0756 0x1c1c0e788490396)) (q (w 0x25a41ad82fc9ae3 0x17d42f98d5f0d3a 0x361c42e81c9039a 0x21ca6afc1cf1092) (w 0x1c1c6af8d7f877a 0x357e6b8884d1926 0x21341d58b691afd 0x21746af8c931ae2)))))) (q (q (q (q (q (w 0x1042114d5f9b0e 0x35fe0db83fa9ae3 0xd6c15983d7109a 0x145436b43d78756) (w 0x15a44b14d898d3a 0x3662da80d89b23 0x364e0e085210c45 0x267a437cd5f10dd)) (q (w 0x1c4c3b04d5f8732 0x88c1eb8c929b2b 0x50c0348339108a 0x72c54485670282) (w 0x6f46c3885d0392 0x21244378379104e 0xbf46bc884d039e 0x73c42481cd0392))) (q (q (w 0x213416e8c6e8397 0x24ac43043d79af2 0x21bc46b80e70396 0x21146ba8b588397) (w 0xfec1eb82b318ba 0x324c17e83ab06b6 0x72443481c7039a 0x35e442681cf1092)) (q (w 0xbf20e3c1cb10e6 0x71c0db882706f2 0x73c42481c9039a 0x71e6bc884d10de) (w 0x1f4a0e4c19f147d 0x10243e741cb8812 0x73e20487d0839b 0x328a1ebc4090c51)))) (q (q (q (w 0x15ac42b44098ad2 0x1f3e38388c48c53 0x34923e8c56b1175 0xe4468247d38cea) (w 0x21163418d2c904f 0x3442424c70b1a41 0x69c5ed484d866e 0xa3e2b4828e90af)) (q (w 0x348a42ec50b18c9 0x1bcc32e48618cea 0xbcc42646598cb2 0x213628d885c8cbb) (w 0x124a42ec5a717cd 0x32ca434c5910b36 0x74600486f8b72 0x22ee5738c7290e7))) (q (q (w 0xdf607a80f106f9 0xcb23b4c1c70ed1 0x16e441748c583fa 0x2a26261874691af) (w 0xb4a5acc4c11ae1 0x21241218247053e 0x1ea45da42d383d6 0xca23d4c1c70586)) (q (w 0x19325dac33d067e 0xa441468a5194a2 0x2f9e215864a97b7 0x300634f839d0e8d) (w 0x31962f785671b25 0x31be08c81170ffd 0x31ce00a800d020d 0x158a649c42b0a95))))) (q (q (q (q (w 0xcb2651c70f0a5a 0x34160868cb385de 0x34462d38a470a71 0x71c3b5878101ed) (w 0x255c26984669a43 0x99c0f04d23884e 0x34b615e85049a4b 0x35d608b80fb0285)) (q (w 0x29f26bcc2ab0479 0x1b0432c4a7d8bb2 0x201c2d288229b0f 0x36660f5823c9b2f) (w 0x366e0d281a9100d 0x1c3432f868d1565 0x4c00e880a9567 0x187a6cec8210032))) (q (q (w 0x4546904acd959a 0x16e43a44d9f821a 0x1c3c2f785629b43 0x14542db86209b47) (w 0x369e1b8873a9b4b 0x36a603080650ab5 0x36ae02a80590ab5 0x2ade3888441156d)) (q (w 0x10da6d6c9330ea5 0x14340094daf8f8e 0x12b43044db18a2e 0x71c5224db38c1a) (w 0x2b060e38ac0948b 0x1daa453c1c7114d 0x71c005476b838e 0x1db60e3876c8017)))) (q (q (q (w 0x1dda4f7c1c713dd 0x71c3b74777838e 0x1dd60e387748edf 0x1e9a3d2c1c70f49) (w 0x71c3d047a7838e 0x1dce0e387728f43 0x93a3cec1c70f39 0x71c5c2424f838e)) (q (w 0x2f4e0e38bd2970b 0x2fb24c0c1c71301 0x71c1624bed838e 0xe060e38380858b) (w 0x34c24f8c1c713e1 0x71c01e4d31838e 0x35060e38d40807b 0x2dea69cc1c71a71))) (q (q (w 0x13dc4c041c7838e 0x1dd43cd820496f7 0x66c026819c8f37 0x66e2be85f8809b) (w 0x1e925e2c66f1789 0x1dbc3f94db58eea 0xafc4c047f38d5e 0xef46874db7973a)) (q (w 0x36ee33886569b73 0x208a6dec1f70479 0x124a6dfc8e30a02 0x1b0c3684dc19a72) (w 0x9fc13986d09b87 0x371e3b5877a9b8b 0x37260ef87750f29 0x7400980191009))))))) (q (q (q (q (q (q (w 0x14443664dcb91ee 0x1ddc2494dcd8d3a 0xf941d68bec9b9f 0x6c46054dd187be) (w 0xcb4370864c9ba7 0x24ea6ebc1fd1bab 0x19ec3674dd98756 0x8041e38a049bb7)) (q (w 0x2a262608a889bbb 0x1d0c3a387250b7d 0x29c65388a749bbf 0x2ba638086ef15d1) (w 0x37860e185670c49 0x502526c1d31499 0x256a6f1c1191b56 0x379608c8da91b56))) (q (q (w 0x379e61484510ab5 0xbf417f80291b91 0x316619a8c589bd3 0x10ac2168d39039d) (w 0x27262b489c89bd7 0x27ba6f6c0cd1a41 0x105c307853b09ee 0x17243e64def882a)) (q (w 0xa443574df18b9e 0x16ac0798a849be7 0x131c25f861c9beb 0x37e6142809e9bef) (w 0x303a6fdc36b1525 0x4c5be8dfd8e1e 0x380620a8dce9bff 0x2abc29c80f101d6)))) (q (q (q (w 0x380e21684270a4e 0x108c01a803f0291 0x381e2ce89dc9c0b 0x2222704ca0f0cbd) (w 0x2740bd4e0b85ba 0x50c3da808b01ba 0x20fc56b8c750292 0x126c12b80e701e6)) (q (w 0x1a3428d86cc81bb 0x383e3378e0d8d16 0x2c8634586911641 0x1a3432b81f70451) (w 0x35c43184e118d1e 0x38443738e138c5e 0xb74444866900e2 0x126c1598d9d0cda))) (q (q (w 0x1a3c34584a50942 0x384a707ce0f11c2 0x384e347868b0936 0x195a707c2e11c1d) (w 0x19b43664e1583ee 0x1a2c34682e10a46 0x382a70bc49b0942 0x167429d4e198cd2)) (q (w 0x16743a389069c37 0x23b270ec68b0b1e 0x19bc3bf8e1f927a 0x372c70b80dd1c3a) (w 0x128424d868d1c1e 0xfc41f6868f094a 0x1b9c32a40dd87d2 0x1b3423b84710c5e))))) (q (q (q (q (w 0x1a343308e1911c2 0x23b2707c68f0d16 0x1a3c346877f1bb2 0x7dc5024e178cde) (w 0x1c43738e109c33 0xb843368d9d1c26 0x1294250849b0566 0x39c4bd4e1191c2)) (q (w 0x3747078e109c3b 0x37616e88891c2e 0x2a92707c66d0cad 0x8e6347868d0472) (w 0x2a9632b80650ca9 0xca2708c68f0d1a 0x1c2c18c4e1783ee 0x8cc444822503b2))) (q (q (w 0x198444f82b303ee 0x14cc38587049c43 0x3844710865f089a 0x12943468691002a) (w 0x1ed2299c89f0d1e 0x2d3c18d870501b6 0x14cc385868f0d22 0x37444f83e907da)) (q (w 0x1f343e1843681b7 0x36c38683d28a67 0x20fa06dc26104ba 0x38860738101155e) (w 0xf4a711c1cd0f99 0x3896130825d0e9a 0x1a342268e170cbd 0x31c44764e178d1e)))) (q (q (q (w 0x303c2e38e171c4f 0x1bdc17283ab1c4a 0x154c7044e1781b6 0xc5c09f81490472) (w 0x1a3c12e868d0206 0x1ed41f486f715ca 0x227c06d82f31c2e 0x38261f683f101ba)) (q (w 0x195c32f8473089d 0xc5c0a48239141e 0x1ed45728e090206 0x36c37b82f31c2e) (w 0x97434680dd113e 0xfc41f6868f0942 0x40c58540db87d2 0x11ce038822a81bb))) (q (q (w 0x76444482e11b3a 0xacc385863703d6 0x1a2c25284a10936 0x23fc47086630d1e) (w 0x1c243a14e0981b6 0x382270bc68b0d22 0x37424d85690846 0x387a704c3e907da)) (q (w 0xc6c41f80e70b56 0x31c270fc6f70e96 0x19141944e258b8e 0x38a638a86e50ea6) (w 0xeac7148e25181d 0x388418d82e50a4e 0x36c47f83ed1c3e 0x385c4838e0911da)))))) (q (q (q (q (q (w 0x7f41944c0f87d2 0x303e3858c0e9c13 0x50c18d80df0f69 0x3743858e2118ea) (w 0xfa46078e17120e 0x8a206fc3ed07e2 0x222445d8e1f83fa 0x51c034807d00f6)) (q (w 0x2fbc6ba87b50232 0xacc06e8c0f01be 0xfb425284a10936 0x36c47f83e907e2) (w 0x37e1738e0881bb 0x42449c43e98756 0x23fc1f48e0a87db 0x36e06e889f01b6))) (q (q (w 0x35e0a380d70291 0x382a06ec1a90c1d 0x1bb42b14c0f8cca 0x38a62ec8dca9c17) (w 0x1d4c48c85df1581 0xacc23988e09c57 0x129425082e11b3a 0x1a3c31881d90936)) (q (w 0x167c3074e2d8d16 0x372c41f81af1c5f 0x266c252849b0942 0x38b4706847708f2) (w 0x18c43668d3309ea 0x1a2c34682570c5e 0xb846ce88890d1e 0x11de24d84a50942)))) (q (q (q (w 0x8ac23481d9157d 0x183a55fc68f0d16 0x1c470f4e2d835e 0x19e4719c8e11c63) (w 0x367444482b308ee 0x126c25284a105c2 0x17643024477981e 0x13d46e5859d1c6b)) (q (w 0x1a3433c86cd1c1a 0x1a2c25284a10936 0x1a443af890b1c66 0x1b9c38389070d1a) (w 0xb846ce8c0f08ee 0x1294250849b0566 0x389a23bc88901b6 0x1d7c3b1870f0b8e))) (q (q (w 0xcba607c68d0d22 0x4240fe8d9d8792 0x389e1b287a49c1b 0x9744838abb1c2d) (w 0x11de16e84769c67 0x354271bc70d0ebd 0x1ddc6d74d5183b2 0x11dc33688fe9b5f)) (q (w 0x18dc01f84229c73 0x1a2c24d870b062e 0x38445074e3b8d1e 0x18c4699862e9c23) (w 0x1a3c34582571c7b 0x384670886569c7f 0x97416e8e3f0dce 0x1a3c23b88ff05f2))))) (q (q (q (q (w 0x184a71cce390d1a 0x1d9c4854e3f8212 0x390e71b890a9c83 0x39163468691128a) (w 0x391e07d81030f69 0x23fc06d8e4511d9 0x19b47094e4588ee 0x110471c889f0e16)) (q (w 0x391623b88ff1c8a 0x39261ad8ae31575 0x2abc2c78749120d 0x392418d80e70a76) (w 0x242c476883f0a4e 0x1bdc38687110e96 0x1a2c12e86910dce 0x364471d4e4b866a))) (q (q (w 0x388455888ed0a4a 0x283c03083351c66 0x198411281d904ba 0x195411988890566) (w 0x23fc725865f03ee 0x3914347868d08ee 0x227c080883f01ce 0x39247214d919c72)) (q (w 0x1a44080883f1b22 0x38e444f80db04ba 0x36e23b88ff0d1a 0x36c09f83f3062d) (w 0x1984444822503b2 0x8cc507806100ae 0x392c32f865503ee 0x1a3471c889f066a)))) (q (q (q (w 0x23fc159868f04ba 0x2b1a06dce4508ee 0x68c4f2447780c2 0x1a3429086cc958f) (w 0x95c1718d918d16 0x242a710c0db04ba 0x38e647b82b313ce 0x388606d88b31c42)) (q (w 0x3842721c373120d 0x1a3c3468e210e1a 0x19c4708c66d04ba 0x1a3c3458a089c43) (w 0x36c71c88b29413 0x299e53383289c73 0xc5c722c101107d 0x28141ad81b1113e))) (q (q (w 0x7dc11883dd07c6 0x1d9c11c86570756 0x23dc7108e390e1a 0xacc347868d0d22) (w 0x8e670880db1166 0x20fc08280fd0f69 0xf741ad8373062e 0x27a43b389070756)) (q (w 0xacc34686910e1a 0x8c410580db1166 0xcba07ece11045a 0xedc53383e3031a) (w 0xacc0fb80fd1216 0x282207ec0db1166 0x1a3407e86570dce 0x368207ece110d1e)))))))) (q (q (q (q (q (q (q (w 0x241c41f86570dce 0xd6c1b6836b03ee 0x1a3434883dd140a 0x22cc159868f0d16) (w 0x1c343b34e3981b6 0x1a441d583b71216 0x38e444f4e4b8d1a 0x22cc725823901fa)) (q (w 0x3f6708867101b6 0x1c3448583b71325 0x11344768e210cae 0x22cc347868d00ca) (w 0x109407e85c701b6 0x17bc67a88f68473 0x36c45980fd0566 0x278e4f1890a9327))) (q (q (w 0x171c06d88b31326 0x1a3c32b81f701fa 0x113c71087110d1a 0x196211cc4a10472) (w 0x278a4c9c68d1c42 0x264c0fb82331a52 0x36c459868f0d1a 0x8ce07e85c71c22)) (q (w 0x23b421285c712ad 0x8cc11c80fd0882 0x18bc42c874881fb 0xdb448387070a4e) (w 0x1a3c345869106b6 0x8e60ec89fc8467 0x120c0a0806308a9 0x2f404484230ad6)))) (q (q (q (w 0x23dc0c287650122 0x34ec073858f107e 0xe944d58a5d1bea 0x18cc3838413120e) (w 0xf940cf82390c62 0x98412b85430466 0x1a3c34584a10936 0x22cc07e82f90566)) (q (w 0xb7c3b2406381b6 0x163c073883f030a 0xe9452e8b511bea 0x18cc3838413120e) (w 0xf940cf82390c62 0x1a3c345826104ae 0xbe406d88b30566 0x46408b87b4817b))) (q (q (w 0x15040738569028a 0x8dc0f684130b1e 0x18bc3a48e13046a 0xdb448387070c62) (w 0x18c47680bd06b6 0x22cc347868b0d22 0x1c2c504406381b6 0x8ce2a2832e817b)) (q (w 0x18e03180bd113d 0x2f603d8d750f69 0x1a34348870f1a31 0xd741b487a6846b) (w 0x8e60458482846f 0x227a2a2c58f1a19 0x2e844e847658e16 0xdc44c0499383fa))))) (q (q (q (q (w 0x8e62b4823893c7 0x22cc15983ab1425 0x10ac4894a0981b6 0x23dc1598cf49227) (w 0x95c03182e31b22 0x18e06d88b304ba 0x2b8203acdc700e9 0x244a171c433022a)) (q (w 0x1c3c2e388ed03fa 0x1a34348875f0ec6 0x198407e88ff1412 0x19e4470491380c6) (w 0x3912489c0631226 0x19f44444a098362 0x255a570c0631226 0x1c3c2e388ed0856))) (q (q (w 0x1a34348875f0ec6 0x20824abc0fd11fe 0xeac1f181b305be 0xacc57088e112ae) (w 0x244c44480db1166 0x255e07c87b49227 0x1cda570c373107d 0x18a68cc7170b2e)) (q (w 0x2e841944d918cf6 0x3f447f8ba183fa 0x10ac06d88b3076a 0x3f447f823511da) (w 0x3644444867911c2 0x244c47b80630cc2 0x371e2e38a669227 0x171c708c1fd14cd)))) (q (q (q (w 0xb7c2b386231112 0x69c47b88210d96 0xacc1f189e7033e 0xedc07e88ff00c6) (w 0x36c45989131216 0x157c62f81408d97 0x264c1198a6698bf 0x364444481fd076e)) (q (w 0x3f447f80630cc2 0x244c48580db1166 0x33e2031c6cb11da 0x1e9c3fc40db80ca) (w 0x8ce2c7818481fb 0x1a2c34680630d9d 0x1fe638a87388d97 0x36e2489c3b70ead))) (q (q (w 0xdb44fe4cf986da 0x38860ec83049b23 0x242a71cc391107d 0x6d44df4e458bb2) (w 0x1a442dc8740937f 0x17c2284e4b8d16 0x393e1ad82fe9c9b 0xca2728c2e905f9)) (q (w 0x1aac3a84e5385da 0x1dcc3f54e558baa 0x39663ba8bec9caf 0xf82282cb9b0a09) (w 0xec45ee4b9b86b6 0x1c241cf8da09cb7 0x18726d0c68b0d22 0x167c41f4e5d8a3a)))))) (q (q (q (q (q (w 0x1e840fd876e9cbf 0x2f12731c32d1cc3 0x1c1c3a44bc58e22 0x399e0fe88fe9ccb) (w 0x260438c83650e71 0x7ac38586369cd3 0x39b62cd860e9cd7 0x1a3c34587070c6d)) (q (w 0x14c3bb4e6f8826 0x39ae2098e6a9ce3 0x1e92739c71111fd 0x385a73ac3bb0762) (w 0x368441f891106b6 0x368671988b3120e 0x2a9e6d08aa71165 0x383a70bc5271a21))) (q (q (w 0x23fc388844d141e 0x97434682151326 0x171c2ad84250d1e 0x23b42b388b313f2) (w 0x2f273bcda1154e 0x222419b814715b6 0x2a9c47685671cee 0x38340fd87f2817b)) (q (w 0xa5c19582ef1196 0x841db8109065e 0x1fce08c81170f6a 0x1fcc444833719e1) (w 0x46408b8e470f6a 0x1d4c4fc84dd017a 0x368438a88b3076e 0x2f655388ed0ace)))) (q (q (q (w 0x67c0dc8ae114f5 0x2f66d088b3017a 0x1ed23f9c2e51541 0x2a9e0a38adb1b56) (w 0x70c19a83d307f9 0x18c130825d017a 0xedc49d40bd8e9a 0x22cc47b80bd113e)) (q (w 0x1c43838abe95c3 0x2afe47088890582 0x1bb462f835b10a1 0x392c33a87470dce) (w 0x20fc55f81b90b72 0x146c29088211bf6 0x42436786d309ea 0x159c17383b70656))) (q (q (w 0x1a344838ae111da 0x22cc031868b0942 0x214647b80bd113e 0x34e255fc09d0309) (w 0x1d4c26e8845009e 0x287c4fc88d30656 0x1ce44a082e7076e 0x22cc428871506da)) (q (w 0x23dc05e889f1196 0x21462dc8cd4908b 0x2b8605e88d3113d 0x2b841ad83d307f5) (w 0x974428883f01e6 0x1d34031868b04c2 0x21460e180bd113e 0x1a43d28b770455))))) (q (q (q (q (w 0x3b407a81410eea 0x232c34080e705f6 0x2144565890695c3 0x1cec2c7861e98bf) (w 0x36862b381c319e3 0x2b840a081fb1add 0x23fa570c0e705f6 0x21b407f8c291882)) (q (w 0x18ca706c2e71c7e 0x1572237c47508de 0xd438886370dda 0x7642378de708a2) (w 0x1a3c34584a110da 0x2b844bd446f8ab6 0x38346f1814108de 0x227c1738e3f0ace))) (q (q (w 0x3e4553446f817a 0x11bc44483390286 0xddc1b28379107e 0x159c0718e3f1b42) (w 0x1c541738c5f11da 0x21140e18851120e 0x2f647b80bd113e 0x50c0a3807b1c8d)) (q (w 0x9741e88c0e88df 0x19743da447584c2 0xcba422c07b010a 0x11d4485485183ee) (w 0x380c2a54475817a 0x232c340891d0bba 0x15ac47085ab0a4e 0xe4441f81131c66)))) (q (q (q (w 0x70c031833507fe 0x24742e18b1c90db 0xe4439884a50936 0x70c031833507fe) (w 0x11d4719811310da 0x214c459447591ee 0x1b4a436c475113e 0x7f44f54aa78a42)) (q (w 0x376471b88ff13d7 0x2b86173868d0d22 0x222419c8dd907f9 0x227c43681c315c2) (w 0x242c47b806308ea 0x8d44764475817a 0x23dc05e890b08ea 0x8d613382fc817b))) (q (q (w 0x2f423ac6610d95 0x1b2e2808820817b 0x2602436c6d90c99 0x7f468248f789aa) (w 0x2c760fd8d2095c3 0x174c0898937117d 0x8f433a8212926f 0x16846044c0f848e)) (q (w 0x317e0898d5a9813 0x4543b74d5b817a 0xf7410b8a049b43 0x383665c87a09c07) (w 0x392e149829b0c99 0x22cc1da8d0f0179 0x281410b82fc9cef 0xd4211421787ba))))))) (q (q (q (q (q (q (w 0x39ee24d813f1cf3 0x67c0d78e3907e9 0x38e619a80bd00c6 0x1a3471c8c850c19) (w 0x321605e80630d16 0x20fc71cc1a51429 0x6fc1fa83911cfb 0x2f40318c851042)) (q (w 0x6a44104e7f866a 0x3a060cf80bd1392 0xefc1e2818b1cc5 0xb9c465868101da) (w 0x1b4a731c89f1112 0x13d4031868b0d1a 0x39fc05e8e630c1a 0xbf40ee81db0756))) (q (q (w 0x39fc44f82e711a6 0x398e4448e770756 0xfd455d8e6b1a75 0x9746428821037e) (w 0x2f4031868f0d16 0x39dc73183390756 0x39ae72f8608990b 0x3a0e0448d431041)) (q (w 0x3a0409f8e8591c2 0x3a0607380bd033e 0x3392669c56919a5 0x23842808821037e) (w 0x2f4740860d19a6 0x8f2672c0e70672 0xcb43da81f7010a 0x18c0848119022e)))) (q (q (q (w 0x234c17e81d919ca 0xce46ad88ed05ce 0x321444f8e771cc6 0x339673f8e76990b) (w 0x6dc3da815d01c1 0x5140a1807d010e 0x15a419a84a504c2 0x23fc3888e0e9cc7)) (q (w 0x1a340fb81fd1cff 0x3a066ad88ed0d1e 0x38cc743c59d0e75 0x3a0405e83290dba) (w 0x38ce4448e77190a 0x366603181351b31 0x2f40cf81b71cd5 0x2fc0d788209d13))) (q (q (w 0x366441f80a1142a 0x4fc08181011c8e 0x126c12b846f108a 0x2f4744833500c6) (w 0x5242a8875c9d17 0x391c3da870f010a 0x3a2c08c811707a6 0xcd46728e331d12)) (q (w 0x98412e868d0d22 0x339673b8d5b11da 0x281406f81f71cfd 0x356c476868f0d1a) (w 0x50c2b48e7a9c67 0x22246428e329cf7 0x8f273fcce5113e 0x7dc0ec8cd31d0a))))) (q (q (q (q (w 0x234c50282fd01ce 0x23b405e806305ce 0x339444f8c851ab6 0xfb473b8e7f0672) (w 0x3216672889f190a 0x2f40808a091cd5 0x23fc3888b5a99cb 0x1a3c34681f703fa)) (q (w 0xad42ce838096b7 0xf8c50a860904d2 0x39ae44480bd0d02 0x39aa73bce811111) (w 0x2f473b8bb50356 0x3302735c3b5190a 0x39ac642835b19ca 0x14945c04ce5913e))) (q (q (w 0x2e0634586910dda 0xdb4483835b1641 0x2c864598ce5190a 0x339605e81011cf9) (w 0x4fc0348e81044d 0x7644448e891cd7 0x32141ad8335062e 0x2c82672cb2119ca)) (q (w 0x1ed2672cce51d16 0x46408b8e471616 0x356c476833519ca 0x2c2e5908c8506b6) (w 0x32141ad8063170d 0x241a5c3cb211d12 0x20fc2df83791cca 0x1a2c252849b0d22)))) (q (q (q (w 0x33961ad80bd0bf6 0x2c2c44f8b871c65 0x15a468a4b879112 0x3e472f86049a2b) (w 0x1ec41087b50a02 0x25ec0ec823d0112 0x2f403180e70062 0x397c741813e9cbf)) (q (w 0x28140fb8d1511c2 0x18c74483f50756 0x356c05e833911da 0x2c2c44f8c8506b6) (w 0xfd272fcb21170e 0x18c19583ab1d12 0x2e1c19c8c8506b6 0x397c17381091642))) (q (q (w 0x23fa585cb0b113e 0x109422086e10c9e 0x15a45ad855b0652 0x2c2c2e38d5b11da) (w 0xf7c3a48e429643 0xc34188883f0b7e 0x126c34881011412 0x2f42fd868b094a)) (q (w 0x1c143878e44861b 0x1a3c348852f05e6 0x2c2c6ad88ed017a 0x37b473785408623) (w 0xc1c1958329009e 0x32a444f88cb05ca 0x16fc0b0858f0042 0x1a2c44f87090e92)))))) (q (q (q (q (q (w 0x17ec252849b0d22 0x399c1944307817a 0x1c142b182e5089a 0x356c476868f0d22) (w 0x2d7a5adcb0b0b8e 0x14e420b8d211bda 0x232c2928b81170f 0x1d242df81610b1e)) (q (w 0x1a44345889f0e12 0x2f42fd84a50936 0x1b8c22d85389703 0x7f44c98329044e) (w 0xc7c48588ff03b2 0x2d6c37b870f0e22 0xc1c3da80451702 0x1c243a4858f0622))) (q (q (w 0x2c84470868b0d22 0x356c47683b5061a 0x17647204307913e 0x1a4418883d10dce) (w 0x2f4130825d0d1a 0xca247fcb0b0b8e 0x1a4438282e51d02 0x1c0c6544b818d1e)) (q (w 0x2e0437b8ca8990b 0xed41868765190a 0xc3644488b3113e 0x2e064658b870a75) (w 0xca45ad81fd1ce5 0x1d945c086e30a4a 0x23fc18687b5008a 0xed459088e102c2)))) (q (q (q (w 0x241c2ce8d5b11da 0x2224459889f060e 0xdcc679430d817a 0xc1c483830d107e) (w 0x22cc1da80bd1112 0x2e040278328860f 0x1cec52d86dd1266 0x17fc41f839f120e)) (q (w 0x2c2c1ad83df0362 0xc361da889f017a 0xbbc035806f1cb1 0xca4113822505da) (w 0x1a0418b81d91d02 0xed459088e11196 0x167c6f785408ecb 0x391c504883f008a))) (q (q (w 0xc1c3b280e70202 0xed459088e1061a 0x22244658681113e 0x158a183c0bd1166) (w 0x3fc4ab430d8e06 0x23fe0d98ce88ecb 0x241e6fd86e31445 0x22cc18383b51c65)) (q (w 0x1642b143079112 0xc4437b87030f6a 0x4fc572870b0636 0x23b40db83910202) (w 0xcd458585c71ab6 0x6fc365860e8623 0x2e42365c0bd033e 0x356c476868d0d22))))) (q (q (q (q (w 0x3914346cb0b0b8e 0x1ed2348cb0b017a 0x37ba459ce47130a 0x232c3408541034a) (w 0x39aa4abc0bd0b3e 0x22cc022895701ce 0x1c2c71d81d903e6 0x2c8447086cb066a)) (q (w 0x20fc2cf86910756 0x37f448548b3817a 0xc4441f88b31c92 0x171c6ad88ed04ba) (w 0xc1e18388891616 0x222434883ab1c65 0xbfa183c307113e 0xf44346431199ca))) (q (q (w 0x98412e85d91216 0x2a6a346c0bd1616 0x1c1c31848898ad2 0x2116422813e9167) (w 0x1a3419c81b70202 0xeac70c490b860e 0xd6c0ec83f5047a 0x1ec17382ff12f6)) (q (w 0xce403180e70eca 0x8ec31b4765836e 0x10942b186e71c26 0x1ed4280852f08ce) (w 0x214044807b1042 0x1d9473d813f00d2 0x3454470890b113e 0x23b4347868b036e)))) (q (q (q (w 0x2f458585c71ab6 0x8ee183868d0672 0x36646f780bf1b35 0x1a0468a846f11c2) (w 0x356c47680631196 0x39c2a083070672 0x1a3405e883f0b3e 0x40c0508e47008a)) (q (w 0x18e11d82570936 0x18c099893f07a5 0x974073853b0a4a 0x171c6ad88ed04c2) (w 0x2f4348859f1616 0x2112031c23b107e 0x18c73188e10d96 0x1a3419c8d5b11da))) (q (q (w 0x8ec41f859f060e 0xb9c1884063817a 0x20fc031889f01e6 0x171c6ff40638476) (w 0x128408c81170f6a 0x2c2c2ec84a50936 0x356c4768063017a 0x2f607a876e80c7)) (q (w 0x25ea031c47500c5 0x14c11440bf83b2 0x152a11dc4370096 0x11c69342578866) (w 0x9760ff84330452 0x30aa130c5750dc9 0x17842a3830789b2 0x1f243ed85ac8623)))))))))) (q (q (q (q (w 0x11d624785ac88df 0x1cea24dcd4d0a8d 0x12962cb84a18e2e 0x2dca340c3931a69) (w 0x89a345c5b10b6e 0x1f642d6468d80a6 0x1d2438987508d1f 0x1b2e43788fa8d23)) (q (w 0x26043f587191b19 0x1ce23b2c5970f3e 0x1d9434747b58e32 0xedc3a9468f8f3e) (w 0x1c2c1cf894e8f93 0x20bc45a88b71043 0x1c8639086e4907f 0x7f470f8d25044d))) (q (q (w 0x1dd46d78795108b 0x24343658842913f 0x89c69282289197 0x9c22d876891c3) (w 0x1a2462588b091db 0x93c3d8490b8d06 0x74419424f86fe 0x1c5470b84928f63)) (q (w 0x1ec22edc5db0bc2 0x11ea3d8cd3d0026 0x261633989578a36 0x2c32504c07d0ff9) (w 0x4343bb4b0b8d2e 0x301432c4b0d8926 0x2d6e4a988a29643 0x19bc6974b819142)))) (w 0x26041b0868e970f 0x68f8b2e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,16980590685),(4,1130525566757953671),(5,1805979735667294212),(7,7896017197252656406674),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,7674638256168252850309),(24,6789194545579406041221),(30,2150098844208105591415719610859524),(38,423372451980984327),(49,235),(58,21763099804354644795244548),(60,8560262138234951311495),(65,62871559003799854209179781),(83,139105000063196),(89,69823350931504),(94,14647012061239258005510),(95,11073396756),(107,972878685320405128),(108,9335065929974206136480),(109,9076770979996205637767),(110,53332488618001),(111,56629010014249),(112,118209647952019),(113,14966317181),(126,1652879341253935148),(173,127008022798471),(175,534848433545741432216198643844),(184,102265387180181),(190,9408852908469007302810),(205,1144037465621504206),(227,17614035677211269466238532514847277060),(228,88519209656412),(229,27112816739),(230,26643054691),(231,27381252195),(239,1315075283132653572),(240,1315079681447600132),(250,810742502202318980),(258,10847144907794660253702),(263,9408879931166014644392),(264,131404995559591),(265,126455515504774),(267,2398355985748044693545),(281,6936696433976766726237),(282,270245118056210477),(283,15089914069593136472110),(284,8560257638483816398993),(285,807168341448865030987638505513),(295,307041168638452088749129302044),(299,463918595878076423),(301,1135011022027219100),(302,3837386685925183266823),(304,441403896880578610),(320,140201759989950),(327,1053966022292873351),(330,3355828239),(332,869298094524932256),(354,32038895664264827462058000),(357,8633945523490613641361),(361,4746658308259022034602358480183432),(363,7121289990348714803263),(369,468430991934144519),(379,1099005867930976420),(387,572025878461669447),(390,9076798001593164652694),(392,572025877991931983),(395,846777897163456660),(400,76471679362599595298521236),(426,1053947328648847525),(427,35737684910100),(446,95507501207548605684162565),(448,307041168527758110209454997532),(464,9335106447525364908189),(465,76472675594872015193186460),(481,69827176415291),(491,26106183779),(500,105010273099817),(502,10133946421),(512,80273342496835),(516,127008023060627),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(524,1459208065542299652),(529,112163609419908),(538,12027664488512367419398),(539,12027736546106405347334),(540,12027736550504854511622),(551,963883583378350214),(552,1035941177416278150),(553,1035945575462789254),(554,1035945575865442438),(561,1148541614467653792),(567,2515281263158786803703400460992540),(569,3837251556495415607313),(570,105181121531399714988720156),(571,972878685790273671),(580,869294245227503764),(582,579414275993158908073238290580),(584,1062977069368352943),(585,15053020595190753755202),(587,923326993851793540),(588,1144037465621381325),(589,807167736690847856388574085126),(590,932334193106534532),(592,68725651497020),(593,986377388634980484),(594,8389353532),(595,119860593524899),(627,9408852908468806017232),(642,262472305868950137102397882384),(665,2150187984958800258232302042628102),(674,121510061416542),(679,972891882211819653),(685,999917878962077846),(688,1013428127551529110),(699,6376087572),(708,73751264213560905203073092),(714,572010485097168925),(736,138553499295900),(738,756684461185761320),(749,123315119636695131959779394),(777,8523235350),(778,74357239909522245437104278),(788,127008694149255),(790,77077654945955001257967776),(793,129757942939812),(796,21103644531929143014340069997037010948),(809,7785431311700773118084),(812,1071984270166769830),(814,12148088979),(832,1139514621720789020),(837,8302030241949530955840),(838,3837242545447534395399),(839,170158797678754984241728405447285561196572),(840,626471413061253009550160543838),(842,200118431744044),(851,9003029034199143522468),(855,1648378493358686254),(856,1648386740299874350),(865,1144045712428351662),(869,9372085499666516394080),(909,69825498669118),(912,1000293637481139055464473378866),(918,74357940935341590908985522),(919,1144052860663316666),(931,139104060407996),(933,1098984424098644125),(945,140203706269886),(946,2535563671855190644037171617841196),(948,22972247214609227875139588),(949,1751936540138848260),(950,1769950938648330244),(951,1787965337157812228),(952,127556503052325),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,7748447747163028619411),(958,15089760920264280948740),(959,8781695141208057897161),(961,3252501),(963,869298094323605652),(964,3350805),(965,3350811),(967,3219749),(968,3252517),(969,3285285),(971,3350821),(973,252559716987521837668862312452),(974,1769972931565568044),(975,14352044320389790793794),(976,1783483730447679532),(977,14499618272979467206722),(978,1819512527466643500),(979,1842030525603495980),(980,1176501089039917271056484411686916),(982,117268165960611931365933084),(984,4746640986166338136201148935602228),(985,3350845),(986,68726724984891),(988,3252549),(989,3285317),(990,3318085),(993,3252551),(994,3318087),(996,69827176546369),(997,14942340130748496445506),(998,14610298737421724516418),(999,16980082875),(1000,15101141125),(1001,1040432680737775752),(1003,3318097),(1007,4990047236500344315685013342699654),(1008,14757962780698666025018),(1009,15053110685878018850874),(1010,80273342496875),(1011,756685010740740136),(1017,828761847171686451),(1018,900800198816596040),(1020,69827377856572),(1021,864771401797632064),(1022,1134987379439861884),(1023,1143994578694602878),(1024,963850593599782998),(1025,1035908187637710950),(1026,1008886589873487968),(1028,1148545462221480112),(1029,657604719426961424),(1033,292766964349378577),(1034,54429382639636),(1040,1148557007965823133),(1043,990898033041580186),(1048,9076798003793396162710),(1049,810728206269186100),(1055,66498004443749719185293340),(1058,88255422218534613013299204),(1060,846779546632364201),(1062,8634089656273023074441),(1064,11207688214),(1065,5839003701),(1067,4362461201),(1068,14832672850),(1070,8389271629),(1072,626468995135876361187879043229),(1074,123709823721632),(1076,15053020599040051101762),(1078,554003234286264358),(1079,139103321890973),(1081,8634058124478226407589),(1086,1134992872366907445),(1092,7933005268139679858836),(1097,1148538315999994054),(1103,141570426072578602628218113016219117338628),(1107,2150098844208105591415721020260358),(1113,1139540463667921060),(1117,126457260343401),(1119,5839003698),(1121,76169411014207791055470740),(1122,56628204609558),(1123,130857454805197),(1124,1062977069301235887),(1125,9371761210254561116188),(1126,9408893443614701092999),(1127,8523538485),(1129,4026966036),(1131,9335065932722111774748),(1136,88255421988844984502124548),(1142,22972210321121080456060934),(1147,2251609936497483573855380341899308),(1151,436884902143926289),(1155,53330676457501),(1157,105561505751093),(1159,4362567712),(1160,4362567709),(1161,69826371108929),(1162,463924093772251215),(1163,6936804533563372576901),(1164,69827377741886),(1165,8523849822),(1166,6308945942),(1167,68726725247044),(1168,9408893426020367302818),(1169,69825297276990),(1170,13825794191),(1171,9408812373322977894598),(1172,468430990793293846),(1173,8523849825),(1174,140203706269907),(1175,1071986467646464175),(1176,16980590812),(1177,8254898198),(1178,69825297104918),(1179,6510272577),(1180,4161183766),(1181,5838979125),(1182,6174728212),(1183,9408839395470833500310),(1184,69827377725500),(1185,712774),(1186,1040471),(1187,126456656355462),(1188,130304208502836),(1189,1139546511787262172),(1190,101716972797992),(1191,1148557009576755388),(1192,13540387581146570522690),(1193,17114833116),(1194,1148557007965921461),(1195,8560302678878136615108),(1196,119303454769224),(1197,64987179143083960426365063),(1198,1049444271125954600),(1199,1139544861714432196),(1200,74357498236005668642955430),(1201,8523368657784919367830),(1202,977386678698704960),(1203,1144033610820223048),(1204,1148557009576886460),(1205,999917878962151559),(1206,69827176415297),(1207,9408852905719019782279),(1208,9113790554088039424148),(1209,8633945523490613698722),(1210,833251697265803292),(1211,8301940157860812161172),(1212,977366887489404956),(1213,3557064724),(1214,16980345020),(1215,101709120962600),(1216,262470492037476332793191841836),(1217,9408915966558156980386),(1218,8523409190730717511876),(1219,869299194305118377),(1220,7933005284632488460420),(1221,1148547662922252463),(1222,1148557008771088559),(1223,1139548159443738805),(1224,70125040170545079710187655),(1225,4685941425713019625513),(1226,1139548159443640477),(1227,626471412987466033258678304930),(1228,436899746289025041),(1229,972883634532098184),(1230,139102986543292),(1231,139101979771037),(1232,810736450055700532),(1233,963858837386477632),(1234,8560158546095726952584),(1235,88521222914112),(1236,1044936279962443912),(1237,5839028244),(1238,139104194724048),(1239,1139534415481462938),(1240,9335065933273479381197),(1241,139104194724016),(1242,4563820564),(1243,1013428677844263047),(1244,1139548159779184797),(1245,70730462455180858096132256),(1246,9224371956933029240979),(1247,7969822201690302062728),(1248,7084401004151520624668),(1249,7416460413525734768776),(1250,1139516820946288797),(1251,563017030140600349),(1252,7933005263191206428817),(1253,7969898764533436170385),(1254,1099005867595538637),(1255,1071984268421759057),(1256,69823350849574),(1257,7121289990348647751840),(1258,7969822190145429897349),(1259,8560262140434176311432),(1260,45633759518740),(1261,4362485798),(1262,53332622934081),(1263,274854729019115366590001463342),(1264,69825297129494),(1265,20771337592410081520240230993746149422),(1266,69823350833184),(1267,69825498456112),(1268,1148557009711120606),(1269,56630687711273),(1270,1071984268623077543),(1271,32039596730626465721270276),(1272,17614360195767043513140630773060124676),(1273,9003074085040836804690),(1274,95668719894569),(1275,9335106447525834768546),(1276,69827377741889),(1277,3837233538248413872133),(1278,4026966052),(1279,572010484829143110),(1280,9335151507164628623556),(1281,9002839869819446263869),(1282,4161183782),(1283,9002880403865561612461),(1284,9298064316948259307644),(1285,1139538264241578148),(1286,53332488618049),(1287,95668787273862),(1288,109413085282471),(1289,53330676531248),(1290,53332622442525),(1291,262470492037476336092465086468),(1292,9002857885867424587923),(1293,122604070346817),(1294,69827377856604),(1295,69823350874150),(1296,50583038238749),(1297,53331817308189),(1298,8523235366),(1299,8523259942),(1300,11208220725),(1301,6174572595),(1302,8781695134059420057773),(1303,130857454665901),(1304,101716705206406),(1305,1148555905367113890),(1306,1071984268556165296),(1307,114905475416096),(1308,130300517498972),(1309,6174433300),(1310,50581091942420),(1311,69825498677280),(1312,10133946406),(1313,74357940935341591244529842),(1314,314473646127153998484904353836),(1315,563017029805252677),(1316,32947139699609123953328172),(1317,9999974468),(1318,8634116660276118233255),(1319,7121298999747529801761),(1320,495453140528119846),(1321,68726725246996),(1322,8633945525140149616802),(1323,8633927506343123763357),(1324,936835043887792261),(1325,68725651431484),(1326,68725651308604),(1327,1139544861714432164),(1328,37386952409108),(1329,66497856775238581375606917),(1330,5839003686),(1331,69825297104934),(1332,53331817504836),(1333,53331817111572),(1334,9297861642867714965524),(1335,122602056810528),(1336,631425893670486598187381924002),(1337,4362387478),(1338,1148557009711120574),(1339,69825498636358),(1340,3557081110),(1341,69823350931488),(1342,139652338819167),(1343,4362469408),(1344,9076770979996205047831),(1345,53332153073729),(1346,563000534983155732),(1347,9408812373322977427551),(1348,139101979844796),(1349,9371909852130196578344),(1350,1139540462862368932),(1351,936841641964216462),(1352,4362510374),(1353,32988906012701),(1354,68723033915421),(1355,9999974482),(1356,9076897086833086128283),(1357,7969898756287098962068),(1358,7084252354570109820981),(1359,5111771392894879038909064716451988),(1360,828761849185075333),(1361,4362567728),(1362,9076870068535266394247),(1363,1071986468787191953),(1364,68727664451613),(1365,130857454641328),(1366,4058752127208035762198),(1367,68725315444756),(1368,68724979900436),(1369,631419243840446821342454792354),(1370,74357239914028594649227462),(1371,8523409192380991725769),(1372,5172593863207279797479064707793044),(1373,869298644079460476),(1374,8633945525139679756445),(1375,4462635249165255850931743397904516),(1376,314470321470415540720478142508),(1377,103912372674652),(1378,1108016365787996326),(1379,69823350833181),(1380,10133970997),(1381,8523849815),(1382,1013430876934627488),(1383,9335065929974206242976),(1384,414376251131240519),(1385,1013428677844263072),(1386,8302021240249377882269),(1387,7969898764533436227717),(1388,1144052858179518559),(1389,972878685320429701),(1390,846777897163456669),(1391,7121298997547902492832),(1392,56630687637523),(1393,69827377463325),(1394,846777897163235461),(1395,126457259827241),(1396,107764153352301),(1397,16980590780),(1398,130857723289776),(1399,9076843046387410083975),(1400,9408911461310067622054),(1401,1022420481855627428),(1402,1022418282630906004),(1403,8781690634858913120422),(1404,9408965512751396298927),(1405,972865490374549513),(1406,1067447680156934276),(1407,9408911461862038323366),(1408,8302021240249378193558),(1409,8707800057628622971040),(1410,9408852906269715513494),(1411,127008023036070),(1412,3837283095438514528273),(1413,139102181204144),(1414,2150158273491163044391430826016772),(1415,9298023808193663434908),(1416,130855844028592),(1417,9408852906269715611798),(1418,9335151509363249086587),(1419,1139531664621674661),(1420,77078097870502242115002530),(1421,8302007721203017785480),(1422,163423802734133856290178482180),(1423,9335106449725394895010),(1424,70126220825214540153864254),(1425,68724980097053),(1426,1108016365787996358),(1427,69827377872958),(1428,9408947485158747242658),(1429,9298194926832661831741),(1430,1148555360443547711),(1431,869295895300382880),(1432,1130537662727880868),(1433,69823350874141),(1434,8486403092793753395252),(1435,1148547662922703024),(1436,1148547662855143593),(1437,9408979023552426016954),(1438,14942340133497879494722),(1439,810733703222796349),(1440,1013431976714764495),(1441,1148541614803321039),(1442,8389140509),(1443,4362510365),(1444,9408879913571211092130),(1445,9408708773486836179104),(1446,12012994582),(1447,9002857885867424759941),(1448,37387422310420),(1449,1148557009710989502),(1450,9261373529272213880982),(1451,6510305312),(1452,121509458256037),(1453,1139531664084418612),(1454,59929558360084),(1455,4160929811),(1456,8781695141207319584934),(1457,6510305348),(1458,468430992672604201),(1459,69825498669088),(1460,1148557008100319422),(1461,1139544860908814523),(1462,8523726945),(1463,140202833731774),(1464,9408812373322977894601),(1465,981897982156210240),(1466,62870636594536924620849285),(1467,8523227183),(1468,9076798002144061571095),(1469,17614238560735380151456110419145769004),(1470,1144034165945630846),(1471,14831730708),(1472,990890882524741684),(1473,16912310332),(1474,309517654212963832241597022236),(1475,1148544912062988454),(1476,8389484636),(1477,67076786634811),(1478,68725651243067),(1479,68725651234845),(1480,9408965508355497582782),(1481,69827176046639),(1482,8560302678878136598664),(1483,69825296998447),(1484,50581695938580),(1485,851216067862069280),(1486,262470492148165809933201719312),(1487,1139542110049312935),(1488,468430990793490473),(1489,3288719382),(1490,27491079413798),(1491,114905475432480),(1492,68725651152941),(1493,68725651284027),(1494,468430992672219143),(1495,1148556459484610662),(1496,3837386691975785865248),(1497,869298644079050780),(1498,4094124070),(1499,12818202662),(1500,1148545463832150192),(1501,1148557009039663285),(1502,8523702366),(1503,69825297129531),(1504,8117382613242311696448),(1505,140203236507838),(1506,130857387614409),(1507,1148544913740849353),(1508,572025876515348512),(1509,108312969494662),(1510,68723839295520),(1511,3837107435808439205893),(1512,69827377766462),(1513,21103644601263457654040081686669410348),(1514,972895727079120967),(1515,9408947493956987895931),(1516,572024229395554366),(1517,468430989384081446),(1518,69826370846779),(1519,1148557009711014095),(1520,1148557009576493229),(1521,77078356106882335416688802),(1522,579421832775745762476176982148),(1523,4058752127208774099017),(1524,32947139699609123953328189),(1525,1837529677708247086),(1526,14905446628855839596585),(1527,981902380337037398),(1528,6174761028),(1529,9335151509363249086651),(1530,77078097852481246535712930),(1531,468430988847120392),(1532,1819515279198765102),(1533,1148544912331448496),(1534,69823350874134),(1535,1144052852139499615),(1536,139102986346669),(1537,122408425186410819356295234),(1539,68725987065888),(1540,563003284902903825),(1541,563003286043754525),(1542,1053948428160475298),(1543,55617081739906142700634246),(1544,1098981675520925859),(1545,9261364504478491115668),(1546,9076798001593969074199),(1547,609136625549340423124380074134),(1548,7121271974300132548756),(1549,9002880403865561489436),(1550,70125667467949770584162437),(1551,8523395679932774949014),(1552,74357498236005667501834374),(1553,8560262142083443769477),(1554,468430989316923428),(1555,8191327264457340993574),(1556,69823657410009289765077124),(1557,69827377872990),(1558,66498484090639526938181777),(1559,1148555360443285679),(1560,3837359659931050475552),(1561,12027664488512367419431),(1562,4021732521227411881988),(1563,32946623154745163286880317),(1564,574473697957081921931403395206),(1565,56629211316271),(1566,56628204453895),(1567,896273505820680260),(1568,69825901010985),(1569,9408902454111483855017),(1570,53331683303456),(1571,9076798001593970114583),(1572,53332622835729),(1573,563017030878896181),(1574,1076486768202145926),(1575,119859250946199),(1576,53332622712861),(1577,8302034751047723458720),(1578,7674638256168252801039),(1579,1035950524204638342),(1580,7969898769482647863429),(1581,4381495706021704250514752201212048),(1582,9408893446911222489250),(1583,794711),(1584,4990042282926429514369593045598345),(1585,127556503502957),(1586,140202833797265),(1587,127557309145264),(1588,106115020243101),(1589,6198763614035793461288),(1590,9297915687712309362728),(1591,1144032512986611838),(1592,770135),(1593,98966516703367),(1594,972878685320413319),(1595,73753035168549275071447188),(1596,9334921799940239065116),(1597,135805256892580),(1598,53332488675408),(1599,1099005867595309229),(1600,1099008067021627556),(1601,6678478045741919027240),(1603,10810269458237556883522),(1604,77077138437119287250354216),(1605,1062977070509400240),(1606,563000535318634528),(1607,1013431976446206112),(1608,9076798003793396162695),(1609,463918595878494230),(1610,869298094323605664),(1611,70126220906306276448305288),(1612,140204712665261),(1613,1013431976714764481),(1614,8389402691),(1615,7969898764533436170375),(1616,572010484829003805),(1617,9408839397120100843670),(1618,140202632265903),(1619,139103792021700),(1621,53332622934045),(1622,53332488675357),(1623,972885833756622981),(1624,17114833084),(1625,2550317075),(1626,1013431976714756297),(1627,828761848581095571),(1628,1787953244006555652),(1629,74357719601440902302261449),(1630,1013431976714305681),(1631,9408884439714182586569),(1632,103366241099924),(1633,140204511650014),(1634,981890832444645522),(1635,8302034751047723122833),(1636,8302025743848535490655),(1637,8523368657784919343254),(1638,140204712566941),(1639,106115422920873),(1640,9076770979996205965462),(1641,7933005276386621046932),(1642,1139540462862344349),(1643,139102986444957),(1644,16980590653),(1645,1139516820946231453),(1646,828761849185206420),(1647,8302007716804031594644),(1648,139103322087612),(1649,1139548159443738781),(1651,562985691710398496),(1652,292768063391268881),(1653,67076786634805),(1654,8302034753246813757597),(1655,9076798002144061571207),(1656,68010268680557106949996604),(1657,436884902144081949),(1658,6510092336),(1659,73753035303668260283908228),(1660,572025878662881333),(1661,9002839869819446435988),(1662,1148545462288638128),(1663,572025878663061569),(1664,4990042282019735149658621567631494),(1665,106115020169373),(1666,5838782483),(1667,9334921795541790883988),(1668,88517196365916),(1669,140202632405182),(1670,114905475432540),(1671,53330676531260),(1672,68727664689229),(1673,122602056319005),(1674,7933005276386621128854),(1675,8301940157860812161174),(1676,8389492827),(1677,810740302977540228),(1678,495452590436851782),(1679,140203236450505),(1680,19949194611137382822494212),(1681,468422195304538120),(1682,1315079681783144452),(1683,5839044630),(1684,9408911461862038323398),(1685,589329584920792348176835461254),(1686,831924723608170158329017245737),(1688,314468809833471633322033012780),(1689,887308094182588581),(1691,5132053815798301307210009802981533),(1692,1842008535035191302),(1693,68725986852924),(1695,626473226745193404664540151970),(1696,170161456337575601869779096912309474443270),(1697,53332622778385),(1698,67707741933633083905573009),(1699,1013431976379072662),(1700,563000534513369133),(1701,47834259144711),(1703,1765472083670319150),(1704,129757941899301),(1705,121504558719036),(1706,7969862727490079981701),(1707,35738289143837),(1708,68723839320093),(1710,103912372183072),(1711,139101979811997),(1712,3006791),(1713,1013406682913554568),(1714,262470492148165807733977137168),(1715,1148557009576632508),(1716,4021858626415561875526),(1717,1148557008301646014),(1718,9002961468658854166676),(1719,617050326306177060),(1720,112163609419941),(1721,1139538264241643693),(1722,7969961814929628725395),(1723,140204712976574),(1724,72240106916522971331068040),(1725,140200484135007),(1726,130305551278212),(1727,869299194305052829),(1728,9261373532570748764310),(1729,631423777755100336306609701014),(1730,1013416031782633648),(1731,9408884439712303276198),(1732,1139538264174731440),(1733,68725987008532),(1735,1148555359436914878),(1736,68723839246372),(1737,123709958062225),(1738,1148553159809417339),(1739,9297861653862831333392),(1741,85771571437601),(1742,8523137046),(1743,26296571781038489540403204),(1744,14647106643978392584196),(1745,9408852905719624155286),(1746,1013431975707672733),(1747,563017029805154349),(1748,999917878961823879),(1749,999917878961578119),(1750,69826370846742),(1751,252563344724350999821138575364),(1752,8634089656273022886021),(1753,53332622811168),(1754,262463237744553761983627837444),(1755,144294679032498808326202026140991415001134),(1756,69825498456124),(1757,9076870067985174569126),(1758,6789194545579271716903),(1759,9298059812248247607377),(1760,262470492037476332792856092678),(1761,628944875140655635248625090734),(1762,1071984268623061157),(1763,122604069830694),(1764,19948899517284195091136516),(1765,1008926177124515936),(1766,1139541563179376841),(1767,262470492037476332790507159556),(1768,14905446628855973748768),(1769,563003286044024861),(1770,495453140527923222),(1771,495453140527947798),(1772,12818505781),(1773,130857722839209),(1774,69825901010991),(1775,76473561164705936614850716),(1776,1013430876867526849),(1777,8191327264454791561351),(1778,8191327264457542975623),(1779,4503229787095005882048728666259588),(1780,163426221028544491710826299398),(1781,29924124097732707426410517),(1782,19949194611138482535448580),(1784,119687567288493311217205314),(1785,1648378493358686257),(1786,68723503702045),(1787,8744770122914773704864),(1788,1067465272343003277),(1789,35737685082141),(1792,2150158270770895451292580360273924),(1793,2398355985748044619813),(1794,7969912284130894610592),(1795,68725987065921),(1796,56629009989673),(1797,9076901588234025877654),(1798,32038674249289998237212676),(1799,1108016365720846502),(1800,572013783833624617),(1802,9076870068535266394151),(1803,68727664730189),(1805,68725986967572),(1806,9999654948),(1807,468430989316923400),(1808,90713736257556),(1809,32040297801484556246286402),(1810,1826903),(1811,122106119944511073196294188),(1812,8265123243004034801759),(1813,2576175541549621358745259415650348),(1814,436899746758762513),(1815,53331682918429),(1816,3837386678228601872401),(1818,69825498677328),(1819,1148555359906750654),(1820,6510329885),(1822,73753182904654541010337960),(1823,10134478898),(1829,468430992672546863),(1830,1035941177416278159),(1831,103907406004244),(1832,32989308690468),(1833,4161232934),(1834,572024229798355023),(1835,1643872141999194156),(1836,2150098845719447346883892655210500),(1837,69826370871355),(1838,68010268698602296885641361),(1840,2150098843603384418182525842767876),(1844,20771378196846996932004104412875571244),(1846,53331683287072),(1848,15089756444154457636868),(1850,14905541226988472623148),(1852,112163609419913),(1859,68727664812092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573052,get4 s2573052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da23dac3610f69 0x23b421581fd13f6 0x105c2138dce93f7 0x32161c983fe980b) (w 0x338a654c3410dc9 0x16a46e74ce38e46 0x2f3a672c0f10b32 0xa41154bcf8046)) (q (w 0x14142344d2f8046 0x1a1c3724d35884e 0x18ac5594d3d8d12 0x353620a84929567) (w 0x32126adc2b70f41 0xc126c6c3350386 0xf0a6ccc1db06d2 0x7744bd43c38e3a))) (q (q (w 0x146c33c847a9bdf 0x2ec03a4dfd8ad6 0xb9c0ed86389bff 0x1c7419e87549c27) (w 0x38ce13482249c33 0x19b4359862b1a51 0x1eec21384189c77 0x16b43ec87db0f3e)) (q (w 0x10ac71147bb8962 0x10c41eb47db884e 0x1f6c20c8a170f6e 0x12c43dd87330dca) (w 0x1f6c3e5872087af 0x165c3e64431884e 0xaf46ad47218b4e 0x388e383894e9ab7)))) (q (q (q (w 0x390634b86790c65 0x394246bc8d71159 0xee43d04e4386ca 0x37f445443af875e) (w 0x25944c24e45915a 0x391e45688a9115e 0x8a223ac48708e9 0x61c1a34dff9bfe)) (q (w 0x146ff4e498316 0x30140e582609bff 0x34f429d853d0962 0x3946215852705ce) (w 0x397e502821908d1 0x14ec29e84b10ed1 0x15d41a087e29cc7 0x37be07a8dee9ccb))) (q (q (w 0x1f8c25683451cbd 0x1f7429b85750b5a 0xa34114457581e6 0x1c7c0e381f9140a) (w 0x14e422d84150926 0xb9c29381db0aea 0x116c1154575884e 0x39941bf853904d2)) (q (w 0x149c2ba82fd0682 0x14e21a0c0f305ce 0xd0439087171a9a 0xb9c69e8deb0dca) (w 0xd0621387af0a4e 0x23ec44c895511f1 0xca41a286e4884f 0x15d65e0889c868b))))) (q (q (q (q (w 0x2ed4194834302dd 0x1d405a8d5b05da 0x12d46d7889f03fa 0x1dbc29b8769090e) (w 0x1b7439b4075800a 0x5be4a988b4816b 0xbac2188ca905fd 0xbae29387db180a)) (q (w 0xbaa38fc335062d 0x388454642eb885a 0x1ebe34b897d06b6 0x1f6e20a842d1809) (w 0x2ca44f483491305 0x18bc0e8827b0de6 0x1a5c38386791c82 0x227e031872315d6))) (q (q (w 0x124c2a581111a71 0x3b429384150fb6 0x2f062b58c8e9307 0x260e2f185dd1305) (w 0x4442a5804b0d19 0xe601c8d1a8d1b 0x8a2647c1110a95 0x4343b54ca980d2)) (q (w 0x16b43dd87d90a96 0x43406a45ad8962 0x137432881ca81ab 0x394424981f90dca) (w 0x1ddc70981c70fc2 0x35400587751cc6 0x34f46f7836302ca 0xb9c17f85771a96)))) (q (q (q (w 0x149c29d853d0962 0x152a005c97b03b6 0x285c3b782eb021a 0x16b42e785d11be2) (w 0x14f42bb84b10016 0x352c69e8def0a76 0x36ba005c52705ce 0x152c19681c783fa)) (q (w 0x149c08985e31306 0x34f4175c0ed05ce 0x16b6002852705ce 0x152c1968341038d) (w 0x34e417385270226 0x11d42f280ed0ede 0x3cc42985ad0a72 0x31c40058d390fba))) (q (q (w 0x149c1738d4b1bde 0x1acc71b400b800a 0x31c42e9800a838f 0x194410c84668017) (w 0x8663df81cf0832 0x22b445489a71781 0x1acc7074341905e 0x11922d6c70d0c56)) (q (w 0x1d923ddc42d00d6 0xf923b2c5a7056a 0x1d943ecc3dd031e 0x13743bb82188ecb) (w 0x152c586810d09a6 0x169c39983d70dca 0x25ec2bb82ff0b3a 0x37bc591853b0a7a)))))) (q (q (q (q (q (w 0x149c1738d4b1a7a 0xf5e0fe86508433 0x1dbc69e85e30e41 0xb9c6a5821901da) (w 0x1f866f780050a4e 0x8643f082eb0a71 0x37bc0058c71000a 0x149c1738d4b1a7a)) (q (w 0x5360a680d48017 0x1e5210cc42d191d 0x119c47084190f7a 0x134c2a58047009e) (w 0x152a175c00109ae 0x10b403588e1009e 0xbac3e58a170f2a 0x10cc11d40018002))) (q (q (w 0x1eec0888d250a96 0x3ac0788ce50d1a 0x1e8c23787950f82 0x44629b85270f96) (w 0x17742f180011b9d 0x10ce27486cc85d7 0x33923cac6f90c5d 0x301429947bb81d6)) (q (w 0x22fc2a581fd05de 0x149c08985e314ca 0xbac177814c8f7b 0x1f8635483d6829b) (w 0x24223a7c74f0dc9 0x1ef4586c8fd0b5a 0x29940fb81fb03fa 0x14ec29e84b10aee)))) (q (q (q (w 0x10da3dec5e50a4e 0x1f04001841713f6 0x423787a3029a 0x178c2a587bd0aea) (w 0x163c2bb81130bca 0x149c29d853d0962 0x536336862e8007 0x1d3c2bac10d16bd)) (q (w 0xc942a5474f85de 0x105c0138227086e 0x1d3c3728777005a 0x1d3e2f085270396) (w 0x1ddc0168027044d 0x1400147a39a0a 0x228c2d6889a8007 0xac3ed8dae96bf))) (q (q (w 0x1eec4a988ca980b 0x2c3460285390b1e 0x7dc0fd81fd16be 0x141da8a650aea) (w 0x232e29381130a96 0x20b444a80eb0fb5 0x1d1464d83990ad6 0x141c3d84b0d913a)) (q (w 0x1f6c44a856b0c46 0x16e42d7882d01d6 0x18c44e8b0d0b6a 0x16a41cc882c8f63) (w 0x14e42c781110e8a 0x268438387230f62 0x226444e88a3111e 0x341a3d8c0050a4e))))) (q (q (q (q (w 0x21d447d88b70386 0x15d41df8430961b 0x17941758a17019e 0x44c2a585dd0bc6) (w 0x2ae41fc4c8f8056 0x339603183350386 0xc6c13f86f717e9 0xcd46088969062e)) (q (w 0x2c343848e450726 0x1bdc5a94d0780c6 0xe4c19a89210636 0x1c2443188ad1932) (w 0x10546834d1b80c6 0x1ec42128005191e 0x232c29381130a96 0x39c2f285e30bba))) (q (q (w 0x341e20985c70006 0x21ac458839319c9 0x25542d4883e9a9b 0x341c29c858f0222) (w 0x1ec45868d1b1a9a 0x39c2e380051196 0x17742f185e50006 0x1ec629381130a96)) (q (w 0x7dc0fe85ad1201 0x238a465ca65107f 0x104c64784151bfa 0x149c089854b084a) (w 0x306c6724c8f920a 0x14e408885a91766 0x232c45a8335191e 0x228447c8ad90e16)))) (q (q (q (w 0x178c2ee87b1120a 0x39c00285270a86 0x12c47041118006 0x152a465c1fb0f63) (w 0x1db408a81fb0f62 0x5a41ef47b18f1e 0x7dc2d6416d82da 0x31c4005811095b3)) (q (w 0x2c3658688a2991f 0x1c1c0a6c62b0299 0x2482683c89b1292 0x18c131492180c6) (w 0x26ee03189ba84c7 0x295a1d0c0630741 0x18c52a4a5780c6 0x2af60318abc94ab))) (q (q (w 0x2c7a1aac06306a9 0x18c4fb4b1f80c6 0x4e031801293ef 0xb2a4cbc063132d) (w 0x18c00c42cb80c6 0x76031801c8033 0x2c62466c0631199 0x18c5fa4b1980c6)) (q (w 0x2ae60318ab897eb 0x3032426c0631099 0x18c3164c0d80c6 0x2f8e0318be28c5b) (w 0x2f9262ec06318b9 0x18c1474be580c6 0x1236031848c851f 0x25ca68dc0631a7d))))))) (q (q (q (q (q (q (w 0x18c430497380c6 0x34de0318d3690c3 0x36c2169c06305a5 0x18c4394d3f80c6) (w 0x29360318a4c90e7 0xb12031c06314e1 0x1e445d18d5b04ce 0x1a34465823b05da)) (q (w 0x1f0460287db1a96 0x8ee01585270f62 0xd123d8c731191d 0x2f3c07b434585da) (w 0x174c3d848cb9a0a 0x12ac30747b198e2 0x34843bb81b10926 0x2412538c02b000a))) (q (q (w 0x16b44334d4d9712 0x22ba6adc1d310ea 0x36c645b8daf8b5a 0x29526e7c5ad11e5) (w 0x70c67283fd054a 0x37c63b18deb866a 0xe441fc4e0f9b9e 0x23ec42183350386)) (q (w 0x2d7c707cd5b1c1e 0x15d40fb83ab1b62 0x1417580eb1a0a 0x179401580e70b8e) (w 0x149c638800b18be 0xb943858a029c43 0x34f4458873d066a 0x1cf63418689113a)))) (q (q (q (w 0x7dc501c3ab1c1d 0x8ec0758d050aea 0x178c2f285c7000a 0x388420a8e470bba) (w 0x14dc63881110e7a 0x44c2a5842501ce 0x2c62f84130a4e 0x34140fb8b5e9c1f)) (q (w 0x152c39e823b1c1e 0x17942f185dd0222 0x31c429385370226 0x317c07380050016) (w 0x39c50185748477 0x2e2e38c8b8a9407 0x8c6978d2d08d1 0x2d7c5018db09a5b))) (q (q (w 0x2e2c3d28d2d01ee 0x7dc0fd81f90a66 0x1e0c0e687d51196 0x169c3908b3d0f3e) (w 0x178c088854b0b56 0x1400581130bca 0x14e42b88c5f0b8e 0x1e0e63885270476)) (q (w 0x1c2c2d5874b1079 0x241445887d585ca 0x14e43c1889d1a7a 0x1ec400585270476) (w 0x9743c98d248477 0x3dc69087850d1a 0x976002800b0a4e 0x1a360db81c31071))))) (q (q (q (q (w 0x1a343c1cab91be1 0x66403a8dfe8f0b 0x152c25584b5031e 0x44c175832f1926) (w 0x2f3c6908c710a4e 0x3414171800b000a 0x34842d5853903fa 0x7f468282e3179e)) (q (w 0x8ec002800b0a4e 0x22c43ea873c80eb 0x149c03a889d1a7a 0x317c08880e70016) (w 0x36ba03ac00b18e2 0x124c3d181f703fa 0x169c00088b70bc6 0x22c43d888b50a76))) (q (q (w 0x2c03a85770a7a 0x446293800518e2 0x1e8c3e181fd0e9d 0x1c542ed87210f96) (w 0x169c00081110bc2 0x22d429d853d0aee 0x2c63885271162 0x44603a87b1000a)) (q (w 0xbbc06a81930ae9 0x1f6c4fd85328327 0x2c63885270002 0x4043c24199800a) (w 0x66447a8909107a 0x44c2f1854b0326 0x171c19a870b1836 0x15dc29e8d8b0222)))) (q (q (q (w 0x14ec2d38aaf18e2 0x20ca088c0750a4e 0x64c175423b8026 0x187c2b58895082e) (w 0x44444c889d1342 0x14ec29e858f0b4e 0x1400585271b16 0x44603a8c710b8e)) (q (w 0x31c408885d30005 0x31c42f280750016 0x1d6570825c8007 0x15d419781fb14e1) (w 0x64e0028d9e8223 0x9763b282bb0fb1 0x1b9411286470395 0xdc43998bed03c2))) (q (q (w 0x1f2c3c8825d06c2 0x33c2a584d70e42 0x2c2938d211bda 0x31c42b88003000a) (w 0x178c34741cb8b4e 0x97669782b50576 0x2c72171cb450005 0xac1da8a650aea)) (q (w 0x1400585270a72 0x2992175c2e30006 0xb8c00181cb03f6 0xbac2d3825d05d6) (w 0xc0028c7105c6 0x32f455f41cb98be 0x7c40f981b91b4a 0x16ac1ad831f107a)))))) (q (q (q (q (q (w 0x2e0c172870b0b1e 0x227469e88f51712 0x171c00585270396 0x317c07387b118e2) (w 0x9761d987a48397 0x31c400281cb0f79 0x453841cb8006 0x14ec29c84ab01d6)) (q (w 0x149c0d8859f0c1e 0x173c48280050016 0x72c6478c710b92 0x10c2171c7b10006) (w 0x174450b8199019e 0x367c08883ad0a96 0x241400282e30056 0x173c293853b0a72))) (q (q (w 0x1ec46478c710b92 0xe00181cb0016 0x44633786b31a51 0x18ac001841511c6) (w 0x1d42a58901084a 0x14ec29c802b1b3e 0x2434002800b0a4e 0x1ec46388c8f0ba2)) (q (w 0x2432001c2e30396 0x43d14075907e 0x1e2403a88cb0a7a 0xb8c001859b10d2) (w 0x323c2e785d10b92 0x149c3d881cb120a 0x6002800b18e2 0x2602001c7730f59)))) (q (q (q (w 0x109c456400b877e 0x66600e87fc80eb 0x4c00e80191005 0xb8e35d8a548397) (w 0xbae1c881bd1929 0x109e42387831105 0x34e4218c2e71a95 0x70c54b8426896b)) (q (w 0x176e00085271106 0x2482171c2e307ed 0x1a3e1fe83ff071e 0xb4452a892107f1) (w 0x2e52347c68f058e 0x1cfa399c08d0cfe 0x1cf61ad831d15d2 0x1d3e3c381eb0e16))) (q (q (w 0x19ec3b2c70b18ed 0x122441c478383d6 0xe3c37b8bf48913 0x7ac3858787063a) (w 0x8ee00c823a8f0b 0xb444904793803a 0x176a3d1c3f907fe 0x42e3894d0ba6)) (q (w 0x220c5e0887e8bb7 0x142e385d31306 0x21dc079882b036e 0x223429d85390bb6) (w 0x1e122edc0010a4e 0x74466e47858672 0x171c3c287ad83aa 0x37a23c2c0e70672))))) (q (q (q (q (w 0x3cc34647b19a92 0x84a3eac9a10f7b 0x91c11f8b3900f6 0x19ec49081e70d36) (w 0x1f661e782dd0672 0x7440e9867b047d 0x174c3ea83fd0fb2 0x176c3c2833905ba)) (q (w 0x79c34d86328f0b 0x150c53e47d98cf6 0x1d3c4c188a29197 0x23ec0e1897711ca) (w 0x243429c84130ba6 0x1429380e70f0a 0x176e49e85db0672 0x1cf6385873d062d))) (q (q (w 0x19c43a7cc93115d 0x1cf23c2c87912ba 0x1d7239ec94d03d6 0x295c37b86fd0d76) (w 0x1c2c66088c3063a 0xf1449d495d83d6 0x1dbc6f483650f42 0x3b417384311a92)) (q (w 0x104c015873d111e 0x229429380e70a72 0x176c45a800110f2 0x1bcc36386308bb7) (w 0x21241a487610ec6 0x81c16a82631466 0x1fec03d8243048e 0x7ac385895d0206)))) (q (q (q (w 0x1cf633d884f0cba 0x261a2edc5db1279 0x743f3498397c6 0x25cc1fe49878026) (w 0xe5c1c389fb9242 0x30444c14a038f46 0x280a4c1c7090726 0x2a5e19c884b1342)) (q (w 0x253a55fc1c31405 0x2ba61cc8ae18b72 0x37ac43b80f31056 0x24843b1853b01ce) (w 0x211c44187071932 0x260a58ec0010a4e 0x1c1c57449838672 0x4400b8863003e))) (q (q (w 0x1f540798a030036 0x260c29d8a970672 0x171c29385d3163a 0xd444b947d58bb6) (w 0x16e44e283f902fe 0x2c3407988430732 0x70c19c887501ce 0x333c4b94a9791f6)) (q (w 0x2a5c29d4ae9990a 0x149c3ea888d1196 0x2cea3eac5db0002 0x1c2467d86f705e2) (w 0x443c85c71197 0x1c343a74b0d81ce 0x388c1c68b3b0226 0x235c4d3861f12ca)))))))) (q (q (q (q (q (q (q (w 0x223c3a7c0f3105e 0x22b42e38527161a 0x174c2ed88b7127a 0x1d3c29d49658faa) (w 0x174c456896512fe 0x149c2ed87d5116e 0x25c22edc5c70002 0x149c25a474f8dce)) (q (w 0x1f5664687a4896b 0x10c407682e70f61 0x2eac3ea47b186da 0xf9414683de8fab) (w 0xdb439f47d58faa 0x7ac33e876492cb 0x1b7417e476591c6 0x1cc691841892e3))) (q (q (w 0x1efc3bd87d5035a 0xdcc3bb876b0eea 0x3da039cd9f022a 0xed45a287890aea) (w 0xecc19741ad8926 0x34843c080530ee6 0x1e9c0e7477b81ee 0x341437283b30c8e)) (q (w 0x152c3bd80cf0aea 0x12946d383731b3e 0x178c067c1ad0af2 0x15d4738854a835b) (w 0x124c1da811314ca 0x17762f185dd0af3 0x14e401580050bb6 0x22fa3bdc93d0a4e)))) (q (q (q (w 0x1d943c4ce170dba 0x14e420a841301ce 0x1e2444547658a4e 0x176c000877b0eca) (w 0x3340394765927a 0x176c00084d70a96 0x24f429385390056 0xac17c8005019e)) (q (w 0x2eac49e85270a72 0x1ce2ed87890bb6 0x222a067c67105ed 0x43b28073066e) (w 0x4c00c819880e7 0x149c3d8853a8333 0xac0028001035a 0x2eac293853b0a72))) (q (q (w 0x6b62ed87890bb6 0xf723b2c56b1535 0x1dee17e8de904ce 0x1e92102c6470409) (w 0x2282323c35d06d2 0x176c03981ad10a6 0x6b61b9882a80e7 0x1cea3c4c1b912ed)) (q (w 0x23458d47b192e2 0x18ca4b8c56b0fab 0x20aa54dc67b0d2e 0x44468073199a) (w 0x285c216854a961b 0x183c53884ab022a 0xbe458681b101d6 0xac2e485cf000a))))) (q (q (q (q (w 0x176c49e85270a72 0x29c61cf8cc0885b 0xcdc20980e70f05 0x10b4293893d0a72) (w 0x1cce2b58732885b 0x20ac575835b1221 0x223444187231372 0xcdc46547838002)) (q (w 0xc7417288be9197 0x1c243c1833703d6 0x149c216853b01ce 0x2252039c0730bb6) (w 0x152c20a84251bfa 0x104c00281130bba 0x176c29d85390056 0x1cc2e988990a4e))) (q (q (w 0x10b6354876280e7 0x1ce2ed885300e5 0x21e22edc8531145 0xe442464427884e) (w 0x21e23c1c101104e 0xdc43d2493d9912 0x169c59e83df10ae 0x26e441088f89373)) (q (w 0xed440d88bf05da 0x163c0cf89a7036a 0x20e408084889043 0x26e60d389b88913) (w 0x15b416f867f0489 0x26e440d80890292 0x299445f81f705da 0x23e424488ad076a)))) (q (q (q (w 0x20e4080882114e2 0x220c19b80050a86 0x19f412144898002 0x1f6c46d808d03d6) (w 0x152c0fb80f10a7a 0xed453285dd0aea 0x12242d585a900ea 0x149c44183370226)) (q (w 0x1cc2b8858f0002 0x203203ac0050ba6 0x22fc17689b9197a 0x42c785c7076a) (w 0x12244bf84268913 0x441581010372 0xf7a213c5ab0b8e 0xed44dc848986c2))) (q (q (w 0x6e40e0882f100e 0x20862d5819f0386 0x270452687851b0d 0x40466083890736) (w 0x33a1cdc54b084a 0x22ba067c70b03d6 0x42938c930736 0x1e0c08089771152)) (q (w 0xe6e2c785ab066e 0x105c4d580231a69 0x349c03985a70ae2 0x1e1465e88168f0b) (w 0x22fc2ee82ed1372 0x4044bb839b076a 0x109c19b81130a4e 0x163c2d388210ba6)))))) (q (q (q (q (q (w 0x1cc00280750b8e 0x20d44bc8e5c8737 0xbb44dc88070f0a 0x20bc1da88bf0bba) (w 0x20841cd88290d1e 0x169c0898427066e 0x163c2e385270b56 0x1d400285d300e6)) (q (w 0x109e15082808737 0x26541ad89111055 0x24f43918709129e 0x1cc2c780011116) (w 0x163c4a988409043 0x2dcc213823c927b 0x5f410384bf084f 0x4cc0b887fb0c36))) (q (q (w 0x3ec08183130262 0x27dc59d86f51196 0x1c244a787410716 0xcdc45a884f0e46) (w 0xdbc48841718386 0x1f6c29982011302 0x14c17680f10a7a 0x22fc2ba85dd0a96)) (q (w 0x5c42eec3b514ca 0x149c0dc893d0b52 0x1cc2b8858f0b8e 0x1441081130bc6) (w 0x1e0c53888b482e3 0x20ba3c1c3370202 0x1e0e3c1884112aa 0x25dc23488cb11c5)))) (q (q (q (w 0x14c69080e70046 0x29942ba853d0a96 0x12c43c183d5076a 0x163c293846f095a) (w 0x14e19b8113000a 0x15d64aa88710d1d 0x1fec0be8207084d 0xc4c09a86f502b2)) (q (w 0x232c59d80fb0206 0x187c25f838b13ee 0x1c243a0894f0c42 0x15d445a884f0e46) (w 0x5842d485dd066e 0x44c410817100a6 0x142f180750736 0x15c42c785c70a4e))) (q (q (w 0x27ea029c5d300e6 0x1d63d18385072a 0x22fc3c282ed1371 0x152c26b8579076a) (w 0x169c2ce85710a4e 0xc4e089817180e6 0x22444bb8385912a 0x20b40dc800110ee)) (q (w 0x1cc2ce88990b56 0xbb44dc880e8737 0x22541da88bf0a3a 0x48c0b8c1710c3a) (w 0x22442c785c70212 0x20b42ce88990372 0xe12213c0730b56 0x1ec21381470ad6))))) (q (q (q (q (w 0xe6c07c80ff1066 0x21dc4488075111e 0x20b40dc884b0002 0x1cc2ce88990b56) (w 0x4bc0b8439b80a6 0x22442c785c70212 0x22642d5882d0372 0x44bf80730b3a)) (q (w 0x22443b2838482e3 0x16ac41681b910ee 0x25fc039859d1132 0x14c1cd81710002) (w 0x5c409b861e82e3 0x226441681b90736 0x163c2e3859d0b56 0x22620b8c05300e6))) (q (q (w 0x25c21c2c0530ba6 0x330c2a58b35084a 0x443b85270226 0x1eec20b853c8737) (w 0x149c10c85710af2 0x1c8c1cd42198b52 0xe142e381711142 0xddc005405380a6)) (q (w 0x12d449d88d3078a 0x169c460800b8926 0x1cc2ce857100a6 0xb5413141718bc6) (w 0x19fc12083858592 0x109e19c8a028737 0x20e445f88ad134e 0x15d617388f910c6)))) (q (q (q (w 0x3543b785e30f99 0xbfc29e802d02ca 0x15d407985a912f6 0x174c441843105ce) (w 0x42938171000a 0x5c602980730ae2 0x15d60e181b9105d 0x142b885e30015)) (q (w 0x14c039800b8b4e 0x1e6410286e48af3 0x3b425a876d0fc6 0xefc258853d01ea) (w 0x11bc196854b078a 0x15e42f181131276 0x17ec03985710002 0xb9c293843102e2))) (q (q (w 0x37220b8c053000a 0xb40b2837501aa 0x3cc4bd82ff0a7a 0x10c4173800502e2) (w 0x1cc000852700a6 0x2e00588a280a7 0x444688b71a06 0x14c03985ab1086)) (q (w 0x25dc18988e481ab 0x444683370202 0x16ac42188d50372 0x14c039859d11f6) (w 0x14c039800b01aa 0x239421287d48017 0x44c10c854b12ce 0x6e445b88430bc6))))))) (q (q (q (q (q (q (w 0x223403985270386 0x174c47d88d50002 0x40466040d580a6 0x2ba445b4165873e) (w 0x2194472417190ea 0x59442188d50432 0x5c4039858f11f6 0x24342e980d5066e)) (q (w 0x14c000888d0016 0x393c1fc40738bc6 0xeac45b8339152e 0x228c173893b117e) (w 0x24342e980d500e6 0x4029888d0016 0x14e33e84808017 0x1d72005c00b18e1))) (q (q (w 0x13b42fb407389d2 0x2dca06acb5314ea 0xa944fb41658b66 0x37343a186d702e3) (w 0x816384869d0a22 0x4c00e8019003d 0xc4e04481408433 0x15ea2bcc27b0e8d)) (q (w 0x15ac02945dd8e2e 0x7044034053811a 0x644c347438372 0x1e0e2cf88428edb) (w 0x333c33e8973048d 0x3044574478583d6 0x1ec11e47998e12 0x19ec12247bb840e)))) (q (q (q (w 0x1f6e4a48dda8fab 0x285a3f1c4171c01 0x7ac17b48218806 0x2e4a2800a85ef) (w 0x22fe3a98df307b9 0xf72460c50b0c41 0x1c1c3ca48cb9726 0x2356498867b0d2e)) (q (w 0x20d249dcac10ead 0x24f645488e319b6 0x11823b2c1b90ec9 0x9a411a44ad895a) (w 0x2f9c06788fc846b 0x2c44386870d0a 0x1e224c3c4130002 0x1c2c2c447898202))) (q (q (w 0x174c02988f48b13 0x237c209854b084a 0x1b941728589130e 0x444386870d12) (w 0x14e005889d0a4e 0x20f447a81010ec9 0x1a0c39b85ab0b3a 0x44c02947658d12)) (q (w 0x4443889d066e 0x1c2417b40538016 0x237c33b8765120a 0x1934209898711fa) (w 0x1b9417283250b12 0x1a24293891d0212 0x14c19b86870d0a 0x40058887113a))))) (q (q (q (q (w 0x1a242938cea8003 0x6000800b0d0e 0x11f2005c7df0cb5 0x12c42374053883a) (w 0xc960f38a0a85ef 0x2662237c6b70cad 0xb8c3b145898366 0x148431242e385ba)) (q (w 0x1f7e35e86d28ecb 0x261e34b867b0c61 0x98a4cac39f15b9 0x282c13149b98d4a) (w 0x25c433f89909383 0x2bcc4e04991811a 0x91c14f89f71092 0x23433e88498486))) (q (q (w 0x1ec3fe49c183d6 0x35f431849fb810a 0x40452b8316942f 0x1d4c354865694e3) (w 0x7ac4d48848952f 0x18c401f8d7c9093 0x1bdc18e8add8c6a 0x16dc00e4ae98de6)) (q (w 0xe644474b0d8b62 0x35c4194b1d905a 0xa5c3a94ad795ae 0x27a41578d1a966b) (w 0x2f9e0f68422967b 0x104260dc4f5187d 0x21244c3808500f6 0x30fe0f5865d0cf6)))) (q (q (q (w 0x31de35f870d13d1 0x321634c841b0c65 0x16fa61fc337187d 0x2bcc56e4c898afa) (w 0x2c3411d4c8f8f0e 0x10fc00c423b8b62 0xe1435d87da887f 0x1cc4425838d0742)) (q (w 0x16bc2da87929927 0x232e1dd88ca99b7 0x120424284e108a9 0x33ee354865899bb) (w 0x19f40f6841f0c65 0x2d460168b509a07 0x12623280490c9d 0x90c682c29f0425))) (q (q (w 0x165c4c04d1b848e 0xd6c16b4d238b4e 0x349672b869485af 0xeba696cb8f1301) (w 0x26ec39943af9972 0x1b4a65cc51b12e2 0x126c3024d358d36 0x34f628a86248937)) (q (w 0x1d26bec5110dad 0x2af41ff4d87837a 0x74c11f4daf836e 0x67c1ff4db183a2) (w 0x1d60db80749b93 0x33ea6dac2031b69 0x1be41924cfb884a 0x14f417b853a9bb7)))))) (q (q (q (q (q (w 0x9761d6825c9bd7 0x1c1c49886f9130d 0xe6416389969be3 0xe144644dff938a) (w 0x21ca1c6c38d0742 0x2354392850b0a2a 0xe8e4988df10746 0x210a464c26d049d)) (q (w 0x16ec0b248d581e6 0x37c60e8898682cb 0x95a700c1dd1c25 0xa844cb4257822a) (w 0x383e2808b08932f 0x1d84709cc991241 0x1d7c2768b529c43 0x16bc3b64e238e46))) (q (q (w 0x1f8e20187e29c8b 0x25a41fc82791241 0x9e61cc81b7138a 0x2482723c6b50cb1) (w 0x9ec0fa4e4f8d3e 0x395e35a86cc9ca3 0x34cc21183971511 0x19b431786310082)) (q (w 0x397631587070d2e 0x1b3a72fc29f0cb1 0x31743598d771c9e 0x37fe2dc8dfe9c9f) (w 0x398e0f98a890845 0x14ec24d8d390f8d 0x142436b449b8a4e 0x1c94606841b10e6)))) (q (q (q (w 0x26ca3e3c6310c5e 0x3032732cb1f0d6e 0x1c1c52f4e678f9e 0x19840e881d714bf) (w 0x26a44b982449cd7 0x1f3c37c87c69cdf 0x1f1e34b870715d6 0x39c63308e5d1cd6)) (q (w 0x19847358c0d1cc9 0x2392738ce71070e 0xfe2739ce4f0f8e 0x288c42181b71bb2) (w 0x35273bc3390a4e 0x384c4a78b530afa 0x39dc06ac7070e1a 0x3a4a7c5430bf6))) (q (q (w 0x25dc68b8dff01ae 0xce447d89670386 0x70c06a400f811a 0x239206ac3391406) (w 0x1c1c4a780d5001e 0x26a2007c2f90a86 0x195a4a7c85b011a 0x239438689678d82)) (q (w 0x2934122808d0c56 0xe5c1c38b1f12e6 0x39c419c894f001e 0x262a007c2f90cc2) (w 0x2bac1c38b1f181a 0x1c8c43386610d2e 0x251400789779206 0x1364602400f8002))))) (q (q (q (q (w 0x280e19c8db09317 0xc944b98a4d047d 0xc963158ccf03d6 0x39ca602c339129d) (w 0x1c2419a8c110cc2 0x25dc73883931ce2 0xc9406a88a292ef 0x35619c86610a86)) (q (w 0xce446e89c11135 0x22540468244864b 0xe1c1c98973149a 0xce419280d5072e) (w 0x3c4a28977180a 0x398a007c0010cc2 0x3974318862f0726 0x22ec383862b0d2e))) (q (q (w 0x139429140d58cc2 0x1b3c0e181bf097a 0x1a5c4be83ff0dae 0x35433082dd0672) (w 0x280c732432588ae 0x2514481497785ba 0x2c7c34b86cf0d76 0xc944bb886705ba)) (q (w 0x1984007845701aa 0x29f4638400f8002 0x211c3e340d58a86 0x12f436b432590fe) (w 0x1c1c34b897d1bbe 0xb744e283ff0386 0x270607980be92ef 0x1984192833912ed)))) (q (q (q (w 0x3c00086650002 0xb9c5498974864b 0xaac367497786b6 0x2a4e34b8a039cde) (w 0x24f44b9808d163e 0xe1c398882b1052 0x234549493d8732 0x31c64a788469527)) (q (w 0x1994192839912ed 0x22324bbc00f0002 0x149c511498d931a 0x236c55f88e49bff) (w 0x30344c68dff1526 0x2c7c00086650cc2 0x25dc49e8c71070e 0x19943308325128a))) (q (q (w 0x280a49ec00f0002 0x25240468b1f12e6 0x2254425887712fe 0xe4c1c38731127a) (w 0x43328661064a 0x1be44f94325801e 0x1a5c4be8aeb0b1e 0x198c000493d8e0e)) (q (w 0x3e007832512ef 0x2c2a192c6790f8d 0x643fa47c78a36 0x1eba4c6c01d0026) (w 0x1adc58f47af8b1e 0x7ac64749f38d9e 0x1ad45b94a038666 0x2a2457586cf0e4a))))))))) (q (q (q (q (q (q (q (q (w 0x38f4317827b04e6 0x1c1c34b862b0c62 0x198410a8665115e 0x2afe21e8e469527) (w 0xe36427838d02c9 0x163c1c68a21105d 0x149c0b7869715d6 0x21e444786610e62)) (q (w 0x251445b87231526 0x259a0b7c00f0002 0xe363868263149a 0x1b324b3c41b1401) (w 0x98c5b986b70a12 0x213c57587cf0e4a 0x11ac72f4a018d2e 0x27dc35b86cd0d9e))) (q (q (w 0x35cc317841b1402 0x199445488af0c56 0x1c24330884f0cd2 0x11e41cd4a018d2e) (w 0x22a436786d7173e 0x27dc1c586630592 0x1be43158aeb115e 0x21e40f58a9b0c62)) (q (w 0x198442786971402 0x5bc384800f0002 0x5be2c78538801f 0xe6e35986b516f9) (w 0x1bb437481570b19 0x280635a8cba88f3 0xaae155829f0d9d 0x288671e82730c61)))) (q (q (q (w 0x2a4e39285b30e91 0x3912585c1f719f5 0x19b46404b9f959e 0x32063ba864698e3) (w 0x1d024dcc7271371 0x2602647c6a30b76 0x26e43a34cbb85d2 0x33ee1d089b98e8a)) (q (w 0x282a6ffc4170ee9 0x4fa2bcc6a50af2 0x16e467d4a0b836a 0x39160ed82fc99f7) (w 0x2b82531c0ff14c5 0x132c6fc4ae18e0e 0x2ade2b28ab68997 0x3212651c5f31945))) (q (q (w 0x19cc55f4c858cf2 0x37962b48de4957f 0x261a3c4c3370f11 0x75c6f849878e0e) (w 0x28063398a009be3 0x27ba647c707191d 0x1469049ef880e 0x1da620187689a43)) (q (w 0x305a6fcc6651c3d 0x146f64c178e22 0x341e3988d069bdb 0x1e12476c40511d9) (w 0xccc34747858666 0x1e6619987988d1f 0x32e203ac33900e9 0x1c1c67d4cb98ad6))))) (q (q (q (q (w 0xb4e4d482d299f7 0xb8a299c4050a65 0x100c17b42e38666 0x100e3738ae885ef) (w 0x2f6a4d4c70b1405 0x2ef45224a038402 0x1cf619b873c948b 0x28624aec33712b9)) (q (w 0x37c2574c709073e 0x12c4764bdb8e0e 0x1e661c9879891db 0x37d261fc707187d) (w 0xe7c6494df186f2 0x1cf661f873c9927 0x1b524aecc3f12b9 0x1d2235ec5090d7a))) (q (q (w 0x1e562c784130f2a 0x1aba4afc67912bd 0x141c0094d619ac2 0x1adc4fb4df58a1e) (w 0x108c28a8a890d9a 0x18ac638862f03e6 0x387e34b87090cda 0x1b32723c4131bf9)) (q (w 0xacc6de417182e2 0x1a5c21984549b7b 0x10ce33e8b1b0a36 0x16b272ec4ab0ed1) (w 0x15f43b14e5f854e 0x81436785bf0542 0x333449886970cf2 0x1c8c57589f70d76)))) (q (q (q (w 0x16fe03f8140840b 0x398e41a80f31129 0x14ea732c8d51145 0x198429389ab0f2a) (w 0x199447947958002 0x19944814e6f9106 0x16442994e71911a 0x1524028849b0b36)) (q (w 0x2c2c3ab449b8a4e 0x2c2e2e889ff14ce 0x2df45498e651355 0x19a44728a0112ce) (w 0x9ec3178413111a 0x18ac00086611c7a 0x3996383869718e2 0x27fc34884d91489))) (q (q (w 0x1c4c00785270ba2 0x259c6e546918e92 0x259e31587071402 0x1bc43928a0116f9) (w 0x1c1c0b78748948b 0x12ec2114e738d2e 0x28c4368846b88d6 0x1adc2378655041a)) (q (w 0x39cc378872704c6 0x10419d8d730616 0x18ac638862f0826 0x3c1ea86610a4e) (w 0x1a5c38380011cd6 0x27dc35d86cc9463 0x1c8c1028aeb0a36 0x262c3ca42058d2e)))))) (q (q (q (q (q (w 0x1c6c3ab87131ce6 0xedc4b6810d073e 0x328434b87071076 0x15244ff8051177a) (w 0x262e293800f0ba2 0x262e4c5863d1225 0x429385d113fe 0x24f2650c00f000a)) (q (w 0x39bc28d87c702e2 0xcec1028e711942 0x149c34b8a311176 0x39ac00783d50cc2) (w 0x7dc53241718002 0x32861db8b0a9463 0x19845108b371cc9 0x18ac34b87070002))) (q (q (w 0x9ec3788e72966f 0x31c42938e3d166e 0x1c1c315862f0826 0x2cde00086610d2e) (w 0xaac49886f108dd 0x24f429c89f70b1e 0x1c1c315862f0826 0x19a446d42ab8d2e)) (q (w 0x149c1558b369ae7 0x39960008e6b0cc2 0x181406680511cb9 0x227c2e385490a8e) (w 0x14ec29c802b0826 0x39c422b89530b1e 0x149c73288bb1cde 0x259c6b9489f8002)))) (q (q (q (w 0x1a4437887251106 0x18ec132827b1ce6 0x104c29c858f18e2 0x1a5c383862b0c5e) (w 0x227c29380010cc2 0x43308ca08d23 0x259a650c00f0a4e 0x20e41cf8a930e9e)) (q (w 0x5c465083b702da 0x104c4d580e70a72 0x1a4471e889f0c5e 0x3c34b87070c56) (w 0x5b629380010cc2 0x5b46508d731105 0x226a0b6c89f0002 0x426c863d0936))) (q (q (w 0x115c4898171880a 0x17445de89ff1176 0x227c000816d1cde 0x10144c58527001e) (w 0x5b473785d113fe 0x3c0008527113e 0x72c332876c82db 0x1b342d785b50d72)) (q (w 0x22ec738851b12a6 0xe6a202c6970cc2 0x291436687410b5e 0x387c20d851b040a) (w 0x10143158b370c5e 0x1c1c0008e6b0cc2 0x38f2202c16d0d2e 0x9ee3158c7104f6))))) (q (q (q (q (w 0x22ec3e382b30165 0x1a5c383866104f6 0x12443e3449b86b6 0xaac4fb88bb0a36) (w 0x5b4202893d0936 0x3c33085270d2e 0xe320b6c0011cd6 0x1fa2155c385145a)) (q (w 0x3521c6c66b096a 0x149c29c858f12a6 0x16b41168b38880b 0x124634b870718e2) (w 0x18bc209840511f5 0x198438386970c56 0x25140b684910002 0x1a5c2dc8860880b))) (q (q (w 0x146c72b449197b6 0x16bc2da842310e6 0x7b420284910746 0x19843158c710c5e) (w 0x5b400783d50002 0x3202202c6970e0e 0xd6c4fe449181ea 0x261c0ec82fc8937)) (q (w 0x2186429800e8d23 0xf941598a370dad 0xd6c41681b110e7 0x22644b48c930b1e) (w 0x1cc443088a31702 0x1c1c0008661001e 0x5c2430c16d0d2e 0xef4541875708ba)))) (q (q (q (w 0x149c2e889ff177a 0x2a6a0b8c00f0002 0xd6c209830503b2 0x5b429387950a7a) (w 0x151a22ec6970e0e 0x17943ab87958c7a 0x149c0b888f3077a 0x2184202800f0002)) (q (w 0x72c3798bde82e3 0x16bc2da835b0d22 0x240c4a9896905ce 0x210a348c6970e0e) (w 0x1f1c1648cfb168e 0x1a443318bdb11ca 0x5b42028171001e 0x2dfc4a948618002))) (q (q (w 0x23421f8432913f 0x3cc731897912e2 0x16bc2da85b9113e 0x1a44331886112a6) (w 0x5b400085270a86 0x10ce0b885fb080a 0xedc17384310ef5 0x1174076893d06b6)) (q (w 0x3c2938433000a 0x5b410a80010cc2 0x336c27489708867 0x1b341648cfb0746) (w 0x198c44a851b0f8e 0x10140b884331136 0x4330869717b6 0x30fc0b6800f07aa))))))) (q (q (q (q (q (q (w 0x2dac131400f82da 0x2bfa0b6c70913ee 0x74c0eb88750d66 0x74009841082e3) (w 0x1f1421b43a38032 0x10ce3928740880b 0x10fe1fc899707fd 0x1e9222ec2a104c5)) (q (w 0x1e92348c35f06de 0xf923e2c36306ea 0x21861b4830504ce 0x227e2e889231615) (w 0x1bc437c8713152d 0x259e0dd8cbc927b 0x724bcc7251261 0x7e45024987937a))) (q (q (w 0x13c4033498b878e 0x2782225c44b0cbe 0x24c24cbc5e50226 0x1e9c5f549bd8e26) (w 0x3a4077877493ff 0x1c1c63840ef8f8a 0x291617388c4945b 0x270a541cc05108d)) (q (w 0xfda54bc339011a 0x9ea54dc2dd0672 0x2bfe34b827b8cda 0x23724d9c6751365) (w 0x18a585c81d0a02 0xf42031c3971242 0x32c21cbc25104aa 0x1be45754b3780c6)))) (q (q (q (w 0x230427686d296d7 0x30343ef4beb8a16 0x330a1c3c387163e 0x2c7c4dc47df8bd6) (w 0x30fe28484829373 0x32a2649c5150c35 0x17c463b4ca18566 0x3006600816c98ef)) (q (w 0x3742654c1c31971 0x168c3074cb98d22 0xad41f14cbd89fa 0x32e665c83b319f7) (w 0x358421b4d738f96 0x27c65e789f0886f 0x210a67dc3bb19f5 0xfa44794d61834a))) (q (q (w 0xb3e167826287d3 0x27aa6e8c71312d9 0x1a0458e49eb85ce 0x2c76045847c8d03) (w 0x2422608cc111095 0xaec1f24bbd977a 0xa6c3574e1f86de 0x14429946af8ea2)) (q (w 0x216a299c5470a92 0x234a71ec1d3152e 0x2c7a0b5c16b02d2 0x31c1ff83fd055a) (w 0x23433e84849caf 0x36860868da09cbb 0x1942424c67d1091 0xd6c4394e63884a))))) (q (q (q (q (w 0x1a5c4a98aeb0b1e 0x1bcc71148738e46 0x22bc33188a89c47 0x240c33188e49ccb) (w 0x226c33188949cd7 0x355e1b58d569ce7 0x1e843ba8da11879 0x19426d0c3ad04ba)) (q (w 0x113a193caad064e 0x2ab632a865700ca 0xec61d8835f07bd 0x5b21ddc3bb07b9) (w 0x201a0b6c9f7162e 0x223258bc1b10366 0x160c2de4e77876e 0x4c00e87e49cf7))) (q (q (w 0x19943264e7d8032 0x2c9273fc6870d0a 0x1bb42ac4b258d6a 0x16bc2da8e7c9d03) (w 0x3a0e611840a9cfb 0x1a1e34386851a39 0x30324ecc9d90a75 0x371268ec3f706b2)) (q (w 0x94424a85110d86 0x3a160d5890e9b8b 0x312a730c1f91cc1 0x53c1a34e898d26) (w 0x3a3625986949d17 0x284632b8a110ca9 0x24c256fc2a715bd 0x1142747c7250b5e)))) (q (q (q (w 0x75c3824e9199de 0x3c44b4e9383aa 0x15942f68c529d2b 0x102c5f2898498a7) (w 0x6400e80130396 0x3c5f74e978aca 0x41c04781489d33 0x3a7637f865e9d37)) (q (w 0x27a274fc7110ab2 0x2b4c0094ea18e1e 0x316c08c81171d36 0x16e42da85670386) (w 0x642284c5b8b5e 0xf241984e9b89c2 0x1db40e582e703fa 0x16bc2da8cdb16fa))) (q (q (w 0x156c56983318212 0x16bc0e186231d36 0x2f82751c5670b6a 0x156449083e70dda) (w 0x3a6c751870f16d2 0x16d42b381c30c46 0x57a1f3cc5b0b5e 0x740098331011e)) (q (w 0xf9c2f685ef0032 0x16e42da85670386 0x184c5be43e78b5e 0x57c2ac81090bde) (w 0x23c206840f05ce 0x336c00c801d0026 0x16e42da85670386 0x2b4c1f387110b5e)))))) (q (q (q (q (q (w 0x2a321f3c5670386 0x76410c84bf0976 0xb9c46982fd01e6 0x2b344be835b0732) (w 0x159c30f85e91bc2 0x14543c946138386 0x2b342f4861317c3 0x70c1f38de10c3e)) (q (w 0x1e4c28b83e78ace 0x17a45668de11096 0x184c0e185670c3e 0x1c3c38883308c27) (w 0x10342078de70ab2 0x34fc00c801d094e 0x16d42b3850d0c22 0xd8c31c43318b5e))) (q (q (w 0xcac46981fb0216 0x28f40ee81db140a 0x2df417380f30792 0x17bc73e876d0432) (w 0x70c00286230bda 0x16e42da858f0ace 0x3a7c751450d8b5e 0x129c27084e51d42)) (q (w 0x184419883e703a6 0x184c2d785b50ace 0x14342f68cda8663 0x70c30983310c46) (w 0x17b466343318ace 0xe4c6088e6687cf 0xbe43848d8d066a 0x2c0400e43318662)))) (q (q (q (w 0x31cc083811f08a2 0x1e642b387d51366 0xff415789c515be 0x70c1988339058e) (w 0x1436373894a823f 0xabc56f86f91b75 0x70c19c82c707fa 0x14bc2868c61014e)) (q (w 0x12fc083811701ae 0x1e6408f85b51bc2 0xce416389c50ace 0x20ca053c1c30662) (w 0x31d408481171272 0x1e642b380a70286 0xce416383fd0756 0x3552053c1c30662))) (q (q (w 0xb1c56f80a70062 0xcc419c85670386 0x12ec0e88a8c8063 0x3646f08b1f097e) (w 0x29e0e185670b6a 0x29c2538b1f0531 0x70c19c8e8f0062 0x1b9c74040318662)) (q (w 0x35e0e18ad2814f 0x37f2018c5670062 0x7400c8be50816 0x2b3c62984a70026) (w 0x70c2b38e8f0062 0x47e3788b548063 0x156c2af85850bf1 0x1afc2238d288533))))) (q (q (q (q (w 0x12fe00088968663 0x902277c4ef0159 0x16160f68635006a 0x17e6407808b1129) (w 0x184671d80650b59 0x2e72309c3771c89 0x2eac4f142b98572 0x2e8c1f1463994ba)) (q (w 0x1bdc38185588d7f 0x103420785588f33 0x26ce48887fa9297 0x22aa4f1c35b1d09) (w 0x3a243194a8d8002 0xc1417f81d90dba 0x12ec6e14acd86da 0x75c32d4acf892a))) (q (q (w 0x217c388844103a6 0x17d42f9879295bf 0x3a0a5d1c20f16ab 0x10242b4847b01b6) (w 0x129a06dc4410e22 0xb746d84c5b8b62 0x1f041a2879c98c3 0x1e721a2c43513de)) (q (w 0x2eb43f8832d05da 0xd1600083450d62 0x2bda21ac4571c79 0x28b2358c1d703a6) (w 0x21c40e887f18d2e 0x2bde2b38622945b 0x5c262dc5b718b5 0x1c4432b86a9164e)))) (q (q (q (w 0x331e1da81d303ae 0x28b269fcb271ab5 0x2a663c867198e 0x2e0eb81d3002e) (w 0x2c386899710e9 0x219c3fd8cc710be 0x2e00d80170022 0x219a256c4b10959)) (q (w 0x3a82005c00b0cda 0xedc6d649978bde 0x187c25e84a6998f 0x456f4db18c46) (w 0xed469f4dbb8cde 0x5c008801b0ff6 0x2b7e3378ade9a7f 0x1aa469f8871001e))) (q (q (w 0x1ac269fc00b10ce 0x2b2c43846b18882 0x219c358885f001e 0x1c3433786568d63) (w 0x2c69f86b10ffe 0x6c0eb81d310ce 0x2005c0170022 0x8cc6a446b18cc2)) (q (w 0x3b40148da1033e 0x27f41ee83e51052 0x2c8c46982e71876 0x20cc1d2809d06da) (w 0x90419b82b305be 0x211c642808d129e 0x94c29380010cca 0x215412f81d303a2)))))))) (q (q (q (q (q (q (w 0x3c438800b10d6 0x5c008801b0ff6 0x3372119c6b108ae 0x211c046894f026e) (w 0x44d586650826 0x115c2a1863b002e 0x2c358823301ce 0x8cc4bb87f48467)) (q (w 0x5c008801b0016 0x1ac633289928467 0x443fd8911003d 0x253e1ad801b002e) (w 0xac1968bad1bd9 0x34ec29d86dd0db2 0x25de2ce8a5b0e76 0x17bc67886dd13b5))) (q (q (w 0x44400856703fa 0x260266ec0170036 0x169c15a82bb05da 0x274459384dd0ae2) (w 0xedc4fc89410166 0x218c0dc8cdd10ea 0x5841cf887112ee 0x1f9c33281fd129e)) (q (w 0xc7c18e835b066e 0x21ac42a81d103aa 0x212c11987fb0016 0x25de00d80170022) (w 0xf446b58a6b10c5 0x21c4400825f04b2 0x4400d87fb168a 0x1c8c7498525002e)))) (q (q (q (w 0x2d1443888010e1e 0x4400d87fb003e 0x2f5453343d1802e 0x1ac60fe83b70d62) (w 0x48435883d10ffd 0x2c4a78c11026e 0x5c00887fb1002 0x212c08080e70036)) (q (w 0x5c00889b28243 0xcdc608835b0036 0x40400f8121108e 0x4400d80171096) (w 0x25da090c84b0e16 0x212c11981210e16 0x106c35186368243 0xf4638381d703a2))) (q (q (w 0x1a8e2f985f5094d 0x74438386970c6d 0x7f454846b183ae 0x1fec00587e7129f) (w 0x25de00d80170022 0xdac438899f1051 0x26ce469835b06da 0x191c3ba82031521)) (q (w 0x3832535c86b10aa 0x1eac1614bd590d6 0x80c3b781a70587 0x2f541d68a0507be) (w 0x25dc10a885504ce 0x3b407a8a6b13fa 0x2c1738c3b1366 0x5c00881210ff6))))) (q (q (q (q (w 0x3d45358aa30036 0x2c61d89b301da 0x5c00882e70ff6 0x11421d6c1210036) (w 0x129c4188ca30ad2 0x1eae351870f002e 0x22260a188890675 0xcac42381090625)) (q (w 0x159c46980e701be 0x6ac0d388631016 0x2c1da83df033e 0x8cc17387fb1002) (w 0x48400d80170022 0x25de74784a68627 0x6e44bb85ed1181 0x2f6c42348c18b72))) (q (q (w 0xdb443883b701be 0x6c3fd83130016 0x25de09080170022 0x14ec05ec0ed0179) (w 0x424101893f0a4a 0x1a8c1da8939140a 0x133c43489770ffe 0x30ec3d387a110aa)) (q (w 0xdac41488c110c6 0xb9c005836d10e2 0xc4c1ae886b06d2 0x4841198801075a) (w 0x5c008801b0ff6 0x1eac4bb88749367 0x18ec1da89390212 0x20041d6800b0242)))) (q (q (q (w 0x4400d87fb0466 0x13f44c04977802e 0x21a40d58b570c1e 0x1fd443587a710aa) (w 0x25dc26789b30ad2 0x20a446088631876 0xdac1ae836910e2 0xb9c1d6831306da)) (q (w 0x2c11988010242 0x5c008801b0ff6 0x80c21786508243 0xc4e295853a8467) (w 0x392c4c043ad81da 0x21ac42a86df0a52 0x21a43d9837e9183 0x2304511853b0b3a))) (q (q (w 0x234c180833d04da 0x2306173886b10aa 0x2a0a4bbc66308cd 0x198433189b38cca) (w 0x8f2535c1210002 0x2a0e0e981d105ba 0x63e302818f0c1d 0x32143d586a31a15)) (q (w 0xeac1e481090ffe 0x1f9c0fe80df065a 0x4840e981d1152e 0x29ac40082e70c76) (w 0x2a5e00b801b0022 0x1bec35c84510ac5 0x2f5638787610ec6 0x124c6af85dd10e1)))))) (q (q (q (q (q (w 0x34e441489ef10d2 0x12a446080f301ea 0x2f542f786a310c6 0x4240878191032e) (w 0x18ec1ea886b10aa 0x1ffc1d587f50cc6 0x4400b801b0792 0x234c079801e8323)) (q (w 0x2a6c1fe835b036e 0x7f4423833905ba 0x4841d58191065a 0x2a5c535880105ce) (w 0x64600b801b0022 0x211c19c867b18c1 0x646090819101be 0x299c0fe8435108d))) (q (q (w 0x10d609083c90bb2 0x215609086611365 0x354a435c4e108a1 0x70c1fc861f06b6) (w 0x246c43185c70ace 0x96412f83d31256 0xcd453588010e9a 0x6c00b80110242)) (q (w 0x211c33e8c0484b3 0x96612c884a84bf 0x224c053874b0b85 0x188c30f84bd10d6) (w 0x5c2b381c30bde 0x296a0eac1d50242 0x39c608853b06b6 0x19f62ce87ad0e16)))) (q (q (q (w 0xcd422b81d510c6 0x756438884b0242 0x211a460ca5b0a75 0x19f443849b39c7a) (w 0x212c09083350cfb 0x70c2314a978322 0x75442d8a9710c6 0x18ec43882590ffe)) (q (w 0x6440908a6b1002 0x96600b801b0022 0x212c1c987091821 0x212c19a8259152f) (w 0x216a0c8c1210322 0x2a5c33e4259886a 0x26ca21ac1211096 0x181426a84d107ae))) (q (q (w 0x21540c881210b3a 0x8f233ec1910bae 0x211c0468d1507e2 0xeac19580df0212) (w 0xb9c09081d303a2 0x2d4c1e886a29367 0x3c400870f1366 0x216c21a867d10e2)) (q (w 0x5c00d82590ffe 0x175c30242598022 0x6fc17083fc87a3 0x1c406f880b0756) (w 0x25dc0348a830fce 0x13dc00b80110036 0x4840c882590852 0x19f6535885e886b))))) (q (q (q (q (w 0x2a5c12c863b03aa 0x39520eac4350242 0x10a4331864b0db2 0x75443a86ab04b2) (w 0x1b643a841d58322 0x7f41eb864d09ae 0x64412f82598d56 0x97e42a885b0242)) (q (w 0x1ffc53584631001 0x218c0e1885b04be 0x6c008812103aa 0x224c6d8425f802e) (w 0x70c33e85670bde 0x114409081d510c6 0x644267825f08ae 0x21c212fc63b002e))) (q (q (w 0x3c2f084359856 0xc42f384348bc3 0x21d435585e11002 0x6c0ea886304be) (w 0x64409080170022 0x199412c819083ab 0x4840ea83390fce 0x96600b801b0022)) (q (w 0x42464287ab0cf9 0x133c31d81d1065a 0xce43f381fd0322 0x75419a883305ce) (w 0x6c12c87ff0242 0x97e42d8011002e 0x1eac17085191621 0x151c03888011016)))) (q (q (w 0x135426e86df08ce 0x194432781090d52 0x1ffc12f8429065a 0x7f433282e704b2) (w 0xce419a87e71066 0x18ec0c884cf03aa 0x48400b80110036 0x7562f78af68323)) (q (w 0x9663268c330c95 0x97e4258335152d 0x10d62d58a5b1561 0x48419a81011831) (w 0x159c71445e183a2 0x125c24e84a31296 0xcfb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,262462633392378466706752110620),(2,67),(3,16980590685),(4,1130525566757953671),(5,12886237286),(7,2072663),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,7674638256168252850309),(24,139103322169537),(28,98967322140813),(30,2150098844208105591415719610859524),(36,31435871780652443064893447),(38,423372451980984327),(41,65289669028073076425818245),(49,9408979023550479835298),(57,9408965512753544028359),(58,1148524019194282141),(60,8560262138234951311495),(65,62871559003799854209179781),(83,1103503968993730758),(89,69823350931504),(90,68726725247027),(94,1787965339506745350),(95,11073396756),(103,127006747828393),(106,17046446167),(107,1013428677844263105),(108,9335065929974206136480),(109,574474001627545014367587459234),(110,53332488618001),(111,56629010014249),(112,118209647952019),(113,14966317181),(119,262463237855265752723526688774),(126,1652879341253935148),(136,1148544913740734662),(143,1130522268155822230),(144,1573027),(166,134156258173124),(173,127008022798471),(175,534848433545741432216198643844),(178,9335047910077265846336),(181,51130847731741),(182,9335043392732535234722),(183,14831730756),(184,127558852305022),(190,9408852908469007302810),(199,53332488618047),(200,1335399),(201,3209967671400791711748),(204,1135026966690889852),(205,1144037465621504206),(214,6198808639032118452264),(227,140204511649982),(228,88519209656412),(229,1035947774888738918),(230,26643054691),(231,27381252195),(234,1148541614467711136),(239,1315075283132653572),(240,1315079681447600132),(250,810742502202318980),(258,9408979015854435246242),(263,9408879931166014644392),(264,131404995559591),(265,126455515504774),(267,2398355985748044693545),(268,981897982155915292),(281,495453140528209927),(282,29140413980717),(283,15089914069593136472110),(284,8560257638483816398993),(285,68010231742057156204273716),(295,307041168638452088749129302044),(299,56630687973383),(300,807170154911494033511581073480),(301,1135011022027219100),(302,1819512527936544812),(303,139101174259764),(304,441403896880578610),(305,102266259734690),(316,77078356151918331220476061),(317,9003074084488598683816),(320,140201759989950),(327,123709488177287),(330,3355828239),(332,628947897159993720095716720790),(341,42373970153603864579779157329649672354),(348,17614096561584327188257083269163917359),(353,14610042008051426590736),(354,32038895664264827462058000),(357,869296994543485073),(359,837766849014022289),(361,70124634342182055505436808),(363,7121271971551084273725),(369,77077212224100530763669666),(373,1013416031178530973),(379,307041169819187842248950194204),(387,572025878461669447),(390,9076798001593164652694),(392,572025877991931983),(393,6174179347),(395,846777897163456660),(400,76471679362599595298521236),(402,1139521219596877986),(403,4058752127208035762239),(408,9408884439714182652111),(416,8191219112636886548508),(418,94294533977181262300711605907481754745538208394952708),(426,105015844151461),(427,35737684910100),(446,95507501207548605684162565),(448,307041168527758110209454997532),(450,102266461036706),(451,76473265890690621108625570),(454,259998239068387795058844565525),(459,12886466733),(461,1076487319165960318),(464,1139514621251829917),(465,124809201172684),(470,6174449683),(471,32038932580268223836233732),(472,571992890763640861),(477,571992890830880815),(481,8523595835),(488,53332488618063),(491,495453140528185385),(499,8302007728900203085969),(500,8486511185232728072233),(502,10133946421),(512,80273342496835),(513,9113736517489580744868),(514,14942322109752514502662),(516,127008023060627),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(524,1459208065542299652),(529,112163609419908),(531,9408978994411810865312),(534,140202632265839),(536,47834259169287),(537,1139544861982818523),(538,68723503505428),(539,33551454981417354465230854),(540,12027736550504854511622),(543,626471412470835602005341520032),(549,609136323133350497794323972231),(551,963883583378350214),(552,1035941177416278150),(553,1035945575462789254),(554,1035945575865442438),(558,860289795288826018),(561,1148541614467653792),(565,114912321380484),(567,9076843046387410395302),(569,3837251556495415607313),(570,12839492374438441771036),(571,972878685790273671),(572,9039904516195933970589),(580,562985691710447648),(582,58337607600939420448153748),(584,2150098845719558045365482402496518),(585,15053020595190753755202),(587,923326993851793540),(588,1144037465621381325),(589,12684009508),(590,932334193106534532),(592,68725651497020),(593,986377388634980484),(594,8389353532),(595,119860593524899),(598,468425493705203782),(602,1842020080779960341),(607,117659824619572),(613,130302598054029),(627,9408852908468806017232),(631,122607224619151),(642,262472305868950137102397882384),(646,139104798736604),(665,2150187986168168849249794175631432),(674,121510061416542),(679,972891882211819653),(685,999917878962077846),(688,1013428127551529110),(698,123705863176220),(699,6376087572),(700,1139538264241963181),(706,73753035303652865040760965),(708,436899746289295377),(714,572010485097168925),(726,17114652838),(735,7969714098256210960517),(736,138553499295900),(738,756684461185761320),(749,1144013269855035457),(750,4612109407376003186714),(752,12148039837),(764,810723254305456144),(776,17114652807),(777,562979093835259945),(778,74357239909522245437104278),(788,127008694149255),(790,9408708773487171616928),(793,129757942939812),(796,20771337597365468528672609921581719598),(803,14905446628856040955950),(809,7785431311700773118084),(812,1071984270166769830),(814,12148088979),(830,4990022472861493840098500797259871),(832,1139514613868953628),(835,58830784897094),(837,8302030241949530955840),(838,106113677393948),(839,9408708771837098868896),(840,14905446628856040898589),(842,200118431744044),(851,9003029034199143522468),(855,110621398517228527652814911),(856,16980148387),(862,1044948926493753519),(863,292768063793922070),(865,1144045712428351662),(869,9372085499666516394080),(909,69825498669118),(911,869298094323564692),(912,14610384314611744227394),(918,74357940935341590908985522),(919,1144052860663316666),(921,123708548612265),(926,9408839382274411929664),(929,123705862881296),(931,139104060407996),(933,1098984424098644125),(935,1112492474403037332),(945,140203706269886),(946,1013430876934242449),(948,2804229396311381688324),(949,1751936540138848260),(950,981897982156013608),(951,1787965337157812228),(952,127556503052325),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,7748447747163028619411),(957,1338799984786681399450123550998534),(958,15089760920264280948740),(959,8781695141208057897161),(961,1144000075715584093),(962,7416460411876467294344),(963,869298094323605652),(964,1013420429225042077),(965,3350811),(967,3219749),(968,3252517),(969,981897982156111924),(970,4095650118955552137298),(971,3350821),(972,999917878962077875),(973,252559716987521837668862312452),(974,1769972931565568044),(975,14352044320389790793794),(976,1783483730447679532),(977,77076142290422958132576416),(978,1819512527466643500),(979,1842030525603495980),(980,1176501089039917271056484411686916),(982,101167217795220),(983,1139518464105816084),(984,563000534983155748),(985,3350845),(986,68726725025851),(988,3252549),(989,6789194548878142374023),(990,869283245211426837),(993,3252551),(994,14905446626656480772125),(995,139103322054832),(996,69827176546369),(997,14942340130748496445506),(998,14610298737421724516418),(999,16980082875),(1000,15101141125),(1001,1040432680737775752),(1002,828759099802173576),(1003,3318097),(1004,13154754729),(1005,8781460923787038916660),(1007,1148555359436939483),(1008,1076417492458979369),(1009,32039854985041848588976134),(1010,80273342496875),(1011,756685010740740136),(1016,16980435108),(1017,828761847171686451),(1018,900800198816596040),(1020,69827377856572),(1021,864771401797632064),(1022,1134987379439861884),(1023,1143994578694602878),(1024,963850593599782998),(1025,1035908187637710950),(1026,1008886589873487968),(1028,1148545462221480112),(1029,657604719426961424),(1033,292766964349378577),(1034,54429382639636),(1040,32039854985043498058162180),(1043,990898033041580186),(1048,9076798003793396162710),(1049,810728206269186100),(1055,1148556451766411303),(1058,88255422218534613013299204),(1060,9334957825989352431752),(1062,1013429776952918153),(1064,11207688214),(1065,5839003701),(1067,4362461201),(1068,14832672850),(1070,8389271629),(1072,292763115857379348),(1074,123709823721632),(1076,15053020599040051101762),(1077,1035942826683719814),(1078,554003234286264358),(1079,139103321890973),(1081,9408979015847454973984),(1086,1134992872366907445),(1092,534855084150544472801042153620),(1097,1148538315999994054),(1103,8560329651540653170750),(1107,2150098844208105591415721020260358),(1113,1139540463667921060),(1117,126457260343401),(1119,906210496653136089734894305340),(1120,68725651243028),(1121,76169411014207791055470740),(1122,56628204609558),(1123,130857454805197),(1124,307041168638452088749129244700),(1125,572024227247915055),(1126,1148541615004549255),(1127,8523538485),(1129,4026966036),(1130,1144000075715223573),(1131,9335047902374241239068),(1136,88255421988844984502124548),(1142,342312608973602825),(1147,2251609936497483573855380341899308),(1151,436884902143926289),(1155,53330676457501),(1157,105561505751093),(1159,4362567712),(1160,4362567709),(1161,69826371108929),(1162,463924093772251215),(1163,6936804533563372576901),(1164,69827377741886),(1165,8523849822),(1166,6308945942),(1167,68726725247044),(1168,1148524020670759074),(1169,69825297276990),(1170,13825794191),(1171,9408812373322977894598),(1172,468430990793293846),(1173,8523849825),(1174,140203706269907),(1175,1071986467646464175),(1176,16980590812),(1177,8254898198),(1178,69825297104918),(1179,6510272577),(1180,4161183766),(1181,2576121063724932449364843182899244),(1182,9261310487120478986302),(1183,9408839395470833500310),(1184,69827377725500),(1185,712774),(1186,1040471),(1187,126456656355462),(1188,130304208502836),(1189,609133602681357510002217107588),(1190,101716972797992),(1191,56629211340841),(1192,13540387581146570522690),(1193,17114833116),(1194,1148557007965921461),(1195,8560302678878136615108),(1196,119303454769224),(1197,64987179143083960426365063),(1198,77077212219591982528610452),(1199,1139544861311574212),(1200,74357498236005668642955430),(1201,8523368657784919367830),(1202,563009333223759925),(1203,1013431976714281105),(1204,1148557009576886460),(1205,999917878962151559),(1206,69827176415297),(1207,9408852905719019782279),(1208,123708548628649),(1209,869296994543542434),(1210,833251697265803292),(1212,16980345051),(1213,3557064724),(1214,16980345020),(1215,101709120962600),(1216,262470492037476332793191841836),(1217,1148557006153883817),(1218,8523409190730717511876),(1219,75566055071188231870718099),(1220,7933005284632488460420),(1221,69822545518633),(1222,981897982156275784),(1223,1139548159443738805),(1224,8301940157860812193927),(1225,4685941425713019625513),(1226,1139511872942538909),(1227,1148557009174143191),(1228,436899746289025041),(1229,972883634532098184),(1230,139102986543292),(1231,139101979771037),(1232,810736450055700532),(1233,963858837386477632),(1234,8560158546095726952584),(1235,88521222914112),(1236,8560190076242196078761),(1237,5839028244),(1238,139104194724048),(1239,1139534415481462938),(1240,9335065933273479381197),(1242,4563820564),(1243,1013428677844263047),(1244,9335151500565344010402),(1245,8302007725051375820960),(1246,16980344955),(1247,7969822201690302062728),(1248,11073396765),(1249,7416460413525734768776),(1250,1139516820946288797),(1251,563017030140600349),(1252,7933005263191206428817),(1253,7969898764533436170385),(1254,1099005867595538637),(1255,1071984268421759057),(1256,69823350849574),(1257,7121289990348647751840),(1258,7969822190145429897349),(1259,8560262140434176311432),(1260,50581561843732),(1261,4362485798),(1262,53332622934081),(1263,274854729019115366590001463342),(1264,69825297129494),(1265,12684369985),(1266,69823350833184),(1267,69825498456112),(1268,1148557009711120606),(1269,56630687735849),(1270,1071984268623077543),(1271,3911083585281550499844),(1272,144297005627674729323015748231728120111110),(1273,626468995062089370050976153762),(1274,95668719894569),(1275,1139514621721690274),(1276,69827377741889),(1277,1135000024628928636),(1278,4026966052),(1279,33551602663459632861003820),(1280,1108012517094449353),(1281,57181517258799),(1282,4161183782),(1283,9002880403865561612461),(1284,9298064316948259307644),(1285,6789108966739917545608),(1286,53332488618049),(1287,95668787273862),(1288,74357719601440902301991080),(1289,53330676531248),(1290,53332622442525),(1291,73753035303666061059326084),(1292,9002857885867424587923),(1293,122604070346817),(1294,69827377856604),(1295,69823350874150),(1296,73753182904654541010378920),(1297,53331817308189),(1298,8523235366),(1299,8523259942),(1300,11208220725),(1301,6174572595),(1302,15503483004),(1303,130857454665901),(1304,11207893057),(1305,1148555905367113890),(1306,1071984268556165296),(1307,114905475416096),(1308,130300517498972),(1309,6174433300),(1310,50581091942420),(1311,69825498677280),(1312,10133946406),(1313,74357940935341591244529842),(1314,56628405936150),(1315,563017029805252677),(1316,32947139699609123953328172),(1317,9999974468),(1318,1040433780048076967),(1319,7121298999747529801761),(1320,495453140528119846),(1321,68726725246996),(1322,869298644079460514),(1323,851279847053607069),(1324,936835043887792261),(1325,68725651431484),(1326,68725651308604),(1327,139103792021668),(1328,37386952409108),(1329,8117414157133615865989),(1330,5839003686),(1331,69825297104934),(1332,53331817504836),(1334,9297861642867714965524),(1335,122602056810528),(1336,6789217066326187851933),(1337,4362387478),(1338,1148557009711120574),(1339,69825498636358),(1340,3557081110),(1341,69823350931488),(1342,139652338819167),(1343,4362469408),(1344,9076770979996205047831),(1346,563000534983155732),(1347,9408812373322977427551),(1348,139101979844796),(1349,9371909852130196578344),(1350,117660629925952),(1351,936841641964216462),(1352,4362510374),(1353,9335151509363181977757),(1354,68723033915421),(1356,9076897086833086128283),(1357,106115624304809),(1358,7084252354570109820981),(1359,5111771392894879038909064716451988),(1360,828761849185075333),(1361,4362567728),(1362,9076870068535266394247),(1363,1071986468787191953),(1364,68727664451613),(1365,130857454641328),(1366,609138438975003871660595593416),(1367,68725315444756),(1368,68724979900436),(1369,77077544288009656045191330),(1370,74357239914028594649227462),(1371,1040455223679312073),(1372,631407757753825344061393076372),(1373,869298644079460476),(1374,869298643609600157),(1375,127007486189734),(1376,314470321470415540720478142508),(1377,103912372674652),(1378,1108016365787996326),(1379,69823350833181),(1380,10133970997),(1381,8523849815),(1382,8560172024452035813396),(1383,628944875140655633598753669294),(1384,414376251131240519),(1385,1013428677844263072),(1386,8302021240249377882269),(1387,4381498181901782785244854370746420),(1388,17114652711),(1389,972878685320429701),(1390,9003056067342048198805),(1391,127007083225174),(1392,1148557008301424797),(1393,69827377463325),(1394,846777897163235461),(1395,126457259827241),(1396,1139511872942481555),(1397,16980590780),(1398,130857723289776),(1399,9076843046387410083975),(1400,9408911461310067622054),(1401,1022420481855627428),(1402,1022418282630906004),(1404,9408965512751396298927),(1405,972865490374549513),(1406,1067447680156934276),(1407,9335151506612389576872),(1408,8302021240249378193558),(1409,8707800057628622971040),(1410,9408852906269715513494),(1411,127008023036070),(1412,3837283095438514528273),(1413,8486403073003550941265),(1414,1013431426018943123),(1415,9298023808193663434908),(1416,130855844028592),(1417,9408852906269715611798),(1418,9335151509363249086587),(1419,702640713217089569),(1420,9408947493955041632418),(1421,8302007721203017785480),(1422,7969930299079227113617),(1423,1139516821281816738),(1424,70126220825214540153864254),(1425,68724980097053),(1426,1108013067185807558),(1427,69827377872958),(1428,9408947485158747242658),(1429,9298194926832661831741),(1430,1148555360443547711),(1431,869295895300382880),(1432,1130537662727880868),(1433,69823350874141),(1434,572024227046481959),(1435,1148557009710751906),(1436,1148547662855143593),(1437,9408979023552426016954),(1438,5172640922157994983524606187921570),(1439,810733703222796349),(1440,1013431976714764495),(1441,1148541614803321039),(1442,8389140509),(1443,4362510365),(1444,9408879913571211092130),(1445,9408708773486836179104),(1446,12012994582),(1447,9002857885867424759941),(1448,270245117183557637),(1449,1148557009710989502),(1450,9408843898519966613556),(1451,6510305312),(1452,121509458256037),(1453,1139531664084418612),(1454,59929558360084),(1455,810739200848347188),(1456,8781695141207319584934),(1457,6510305348),(1458,468430992672604201),(1459,69825498669088),(1460,1148557008100319422),(1461,16980402364),(1462,8523726945),(1463,140202833731774),(1464,9408812373322977894601),(1465,981897982156210240),(1466,62870636594536924620849285),(1467,8523227183),(1468,9076798002144061571095),(1469,17614238560735380151456110419145769004),(1470,1144034165945630846),(1471,14831730708),(1472,990890882524741684),(1473,16912310332),(1474,309517654212963832241597022236),(1475,1148544912062988454),(1476,8389484636),(1477,68726054076475),(1478,68725651243067),(1479,68725651234845),(1480,9408965508355497582782),(1481,69827176046639),(1482,8560302678878136598664),(1483,69825296998447),(1484,50581695938580),(1485,851216067862069280),(1486,262470492148165809933201719312),(1487,5132006769542672493382499042590760),(1488,468430990793490473),(1489,631419243434645481565482975284),(1490,27491079413798),(1491,114905475432480),(1492,68725651152941),(1493,68725651284027),(1494,468430992672219143),(1495,1148556459484610662),(1496,3837386691975785865248),(1497,869298644079050780),(1498,4094124070),(1499,12818202662),(1500,1148545463832150192),(1501,1148557009039663285),(1502,17046528094),(1503,69825297129531),(1504,123709957939360),(1505,140203236507838),(1506,130857387614409),(1507,1148544913740849353),(1508,572025876515348512),(1509,108312969494662),(1510,68723839295520),(1511,468396903785209861),(1512,69827377766462),(1513,21103644601263457654040081686669410348),(1514,631418941461494533986939224198),(1515,9408947493956987895931),(1516,572024229395554366),(1518,69826370846779),(1519,1148557009711014095),(1520,8302016732800855998516),(1521,9408978994413287415970),(1522,65894390187793823386845316),(1523,918844288368189605),(1524,32947139699609123953328189),(1525,8707876633667238756512),(1526,14905446628855839596585),(1527,981902380337037398),(1528,6174761028),(1529,9335151509363249086651),(1530,9408947485158948569250),(1531,468430988847120392),(1532,1819515279198765102),(1533,1148544912331448496),(1534,69823350874134),(1535,1144052852139499615),(1536,1139531664151920802),(1537,122408425186410819356295234),(1539,68725987065888),(1540,563003284902903825),(1541,563003286043754525),(1542,106115355779234),(1543,55617081739906142700634246),(1545,9261364504478491115668),(1546,9076798001593969074199),(1547,70126220933327874010955926),(1549,941361730507317316),(1550,70125667467949770584162437),(1551,8523395679932774949014),(1552,74357498236005667501834374),(1553,8560262142083443769477),(1554,468430989316923428),(1555,8191327264457340993574),(1556,69823657410009289765077124),(1557,69827377872990),(1558,66498484090639526938181777),(1559,1148555360443285679),(1560,3837359659931050475552),(1562,4021732521227411881988),(1563,32946623154745163286880317),(1564,574473697957081921931403395206),(1565,56629211316271),(1566,56628204453895),(1567,8560262141533687955592),(1568,69825901010985),(1569,9408902454111483855017),(1570,53331683303456),(1571,9076798001593970114583),(1572,53332622835729),(1573,563017030878896181),(1574,1076486768202145926),(1575,119859250946199),(1576,53332622712861),(1577,1013428127551529120),(1578,7674638256168252801039),(1579,1035950524204638342),(1580,7969898769482647863429),(1581,1013431426018992285),(1582,1148544911525945506),(1583,794711),(1584,1044941228771451043),(1585,127556503502957),(1586,140202833797265),(1587,127557309145264),(1588,106115020243101),(1589,6198763614035793461288),(1590,9297915687712309362728),(1591,1144032512986611838),(1592,134156258173092),(1593,98966516703367),(1594,972878685320413319),(1595,1148557008704381135),(1596,9334921799940239065116),(1597,135805256892580),(1598,53332488675408),(1599,1099005867595309229),(1600,2150098845719558045365482201071620),(1601,6678478045741919027240),(1602,13758963876),(1603,10810269458237556883522),(1604,1008928926910218396),(1605,1062977070509400240),(1606,563000535318634528),(1607,139104999809181),(1608,9076798003793396162695),(1609,1013431976714764493),(1610,869298094323605664),(1611,70126220906306276448305288),(1612,140204712665261),(1613,1013431976714764481),(1614,8389402691),(1615,7969898764533436170375),(1616,797212457570738214),(1617,1148538315932745878),(1618,140202632265903),(1619,139103792021700),(1620,123708548587689),(1621,53332622934045),(1622,53332488675357),(1623,972885833756622981),(1624,17114833084),(1625,2550317075),(1626,1013431976714756297),(1627,828761848581095571),(1628,14905446628854698606621),(1629,2150158270771006118239079124811820),(1630,436891499951816733),(1631,9408884439714182586569),(1632,103366241099924),(1633,140204511650014),(1634,981890832444645522),(1635,69826370871318),(1636,8302025743848535490655),(1637,8523368657784919343254),(1638,140204712566941),(1639,106115422920873),(1640,9076770979996205965462),(1641,7933005276386621046932),(1642,1139540462862344349),(1643,139102986444957),(1644,16980590653),(1645,9335065932723052249140),(1647,8302007716804031594644),(1648,139103322087612),(1649,1148557007965921437),(1650,77077322904563873509294228),(1651,562985691710398496),(1652,292768063391268881),(1653,67076786634805),(1654,8302034753246813757597),(1655,9076798002144061571207),(1657,436884902144081949),(1658,6510092336),(1659,73753035303668260283908228),(1660,572025878662881333),(1661,571992889958408224),(1662,1148545462288638128),(1663,572025878663061569),(1664,4990042282019735149658621567631494),(1665,129755862343813),(1666,126455716831366),(1667,1139518469944688692),(1668,88517196365916),(1670,114905475432540),(1671,53330676531260),(1672,68727664689229),(1673,122602056319005),(1675,8301940157860812161174),(1676,8389492827),(1677,70126183868677649702387846),(1678,619028357324096069213833412762),(1679,140203236450505),(1680,1918587496001439842308),(1681,309517049787010571166598676524),(1682,4021867631414518071340),(1683,5839044630),(1684,9408911461862038323398),(1685,589329584920792348176835461254),(1686,20771337597365468528672608820727742493),(1687,468400752277233669),(1688,314468809833471633322033012780),(1689,887308094182588581),(1690,130855843791021),(1691,626471413061253001856599474333),(1692,1842008535035191302),(1693,68725986852924),(1694,1013430876934611104),(1696,170161456337575601869779096912309474443270),(1697,53332622778385),(1698,67707741933633083905573009),(1699,1013431976379072662),(1700,563000534513369133),(1701,47834259144711),(1702,16912310364),(1703,1765472083670319150),(1704,129757941899301),(1706,7969862727490079981701),(1707,35738289086493),(1708,68723839320093),(1709,10939777126),(1710,103912372183072),(1711,139101979811997),(1712,1144000075715584033),(1713,1013406682913554568),(1714,262470492148165807733977137168),(1715,1148557009576632508),(1716,4021858626415561875526),(1717,1148557008301646014),(1718,9002961468658854166676),(1719,617050326306177060),(1720,112163609419941),(1721,2150158270771006118245675523375133),(1722,7969961814929628725395),(1723,140204712976574),(1724,72240106916522971331068040),(1725,140200484135007),(1726,1062977069167222960),(1727,869299194305052829),(1728,9261373532570748764310),(1729,631423777755100336306609701014),(1730,1013416031782633648),(1731,77077322904561673680732317),(1732,1139538264174731440),(1733,68725987008532),(1734,1139534413736353968),(1735,1148555359436914878),(1736,68723839246372),(1737,123709958062225),(1738,1148553159809417339),(1739,9297861653862831333392),(1740,292763115857453076),(1741,85771571437601),(1742,8523137046),(1743,26296571781038489540403204),(1745,9408852905719624155286),(1746,1013431975707672733),(1747,563017029805154349),(1748,999917878961823879),(1749,999917878961578119),(1750,69826370846742),(1751,7121271971552024608925),(1753,53332622811168),(1754,2150190453584585906418744278794244),(1755,144294679032498808326202026140991415001134),(1756,69825498456124),(1757,127007083225192),(1758,6789163017631221293095),(1759,9298059812248247607377),(1760,262470492037476332792856092678),(1762,76775349870719781553152165),(1763,122604069830694),(1764,869298094524989473),(1765,1008926177124515936),(1766,1139541563179376841),(1767,1148541061422694496),(1768,137997232881729),(1769,563003286044024861),(1770,495453140527923222),(1771,495453140527947798),(1772,12818505781),(1773,1139548710004695209),(1774,69825901010991),(1775,76473561164705936614850716),(1776,1013430876867526849),(1777,8191327264454791561351),(1778,999917328266281095),(1779,4503229787095005882048728666259588),(1780,163426221028544491710826299398),(1781,2515281263158676087210160513318932),(1782,1918587497101152796676),(1783,3557105669),(1784,8389042205),(1785,1648378493358686257),(1786,1013429776953188485),(1787,8744770122914773704864),(1788,56628070391816),(1789,35737685082141),(1790,123708548628676),(1791,14942191500415115345926),(1792,2576128482901506729126833940480006),(1793,2398355985748044619813),(1794,7969912284130894610592),(1795,68725987065921),(1796,56629009989673),(1797,9076901588234025877654),(1799,3837359656632179826705),(1800,572013783833624617),(1801,1148557006153965730),(1802,9076870068535266394151),(1803,68727664730189),(1804,69825297096763),(1805,68725986967572),(1806,9999654948),(1807,292758717542432797),(1808,77078356178969068593225890),(1809,1148557008435798206),(1810,1826903),(1811,122106119944511073196294188),(1813,2576175541549621358745259415650348),(1814,436899746758762513),(1815,53331682918429),(1816,3837386678228601872401),(1817,3837197511650619736100),(1818,69825498677328),(1819,1148555359906750654),(1820,6510329885),(1821,17114652870),(1822,106114214813768),(1823,10134478898),(1824,139101711401124),(1825,68723436593188),(1827,123708548628549),(1828,4501275802401721557015),(1830,1035941177416278159),(1831,9408979015856448610466),(1832,851279296895164548),(1833,4161232934),(1835,5131964671117675326400601003270280),(1836,2150098845719447346883892655210500),(1837,69826370871355),(1838,972891882211803305),(1839,140203236253871),(1840,262463237744544753136515039236),(1841,896276805966422054),(1842,1035937878343753792),(1843,1139516821214732450),(1844,20771378196846996932004104412875571244),(1845,1144040762612105321),(1846,53331683287072),(1847,1035951070872674400),(1848,1144040760464621673),(1849,1035937877538447412),(1850,14905541226988472623148),(1851,1144006668691431464),(1852,112163609419913),(1853,1135030266232406171),(1855,58830784634918),(1858,6510092348),(1859,68727664812092),(1861,4501284810151336230941),(1862,200118431686700),(1863,16980386011),(1864,4990042282019735149658621567631559),(1866,139102583685172),(1867,557138912068617926376649146470),(1868,1139530566855147724),(1869,8486484173537817460935),(1870,9076870067984168173734),(1871,71939609662750368669941926),(1872,1148557009174118615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd561fc835507fd 0x1ca439582ab1a51 0x330c35986750df2 0x152e36d854a8557) (w 0x1a8e17f80f503bd 0x1eae1ae82e905fa 0x215607d81031001 0x25de03f80771001)) (q (w 0x26ce03d80851001 0xf92181ca3b0605 0x243251dc2c1034e 0x2c92535c00f0b3a) (w 0x2d144214a83888e 0x2bde5838902952f 0x2c9627484ed0ab5 0x2ad638884471569))) (q (q (w 0x1b4a5edc33719a5 0xd947304c058976 0x182426985029823 0x16944cc45038c1e) (w 0x30663f786949333 0x204a4ccc1af1331 0x2444421481386e6 0x1fc45f3814c9867)) (q (w 0x104c3d74be78e0e 0x20c23d7c53d0a76 0x104c5664cd38bd2 0x26ae00089ab0cc2) (w 0xcce19982dd047d 0x33a24c2c4411309 0x21743074acd834e 0x1a846be4cdd8b3a)))) (q (q (q (w 0x1a6433d86d699d3 0x342e08b855e99e3 0x4a68ac5c71bcd 0x1e4a5f2cbe50876) (w 0x34a62be84e3097a 0x2ba69fc0ff0281 0xd241e94d538562 0x46408b88329afb)) (q (w 0x36c615782629b43 0x2b4c66d8d3d0f25 0x142c5f04dc39d1e 0x369411d861e97c3) (w 0xa0c6d8423b95a6 0xa0e1a486d70daa 0x36c640780711bf1 0x379e36682cd0d85))) (q (q (w 0x36ba706c2ed1cc1 0xa5a5c1b71696 0x1b5a1e0c3c1078e 0x6944164de79bce) (w 0x39162ec88a29c53 0x2a64382858b0e5d 0x22644d08bc08b17 0x10da397c5c70ba2)) (q (w 0x246408a84d9078e 0x1cbc48e85471856 0x3c450852707aa 0x1ca43af4115912a) (w 0x1acc5078793079e 0x31743088cbf17f6 0x4544518b5f0e1a 0x199444a889b0c56))))) (q (q (q (q (w 0x212c00086610cd2 0x2fec5d14115842a 0x319a21bc84b18ba 0x26840ea472f8a22) (w 0x1cba54cc3d51132 0x10941eb4ba38cf2 0x1b3c3c986a91126 0x199433c869b1012)) (q (w 0x2fd410a84371136 0x45444b870f16aa 0xb645fa4bfb9096 0x1c3c4258b5517f6) (w 0x32125fdc115112e 0x2e8c159822503b2 0x226c0fe866517f6 0x228c10a8569086e))) (q (q (w 0x226a21bc115112e 0xacc62e82e11b62 0x19b45554bfb9096 0x226428a8a9898cf) (w 0x2e042ce80dc9533 0x13d425e8519101e 0x15ec06685769703 0x1e7c3b588690686)) (q (w 0x1e5c50182670ee6 0x23846fc82270f1a 0x2274448841708b6 0xd0e21481fd0cd2) (w 0x1f345e780cd0edd 0xca41a18b630a7a 0x1b8436c86df0852 0x19346ea86510466)))) (q (q (q (w 0x1aa4359889b03fa 0x227444886990da6 0x2a645c084a90cd2 0x22545fd8115112e) (w 0x2bb21a1c8a3086e 0x311c197457b8d66 0x1b4c1d587291d36 0x1c3c3b1875d125a)) (q (w 0x4242128ca28f1b 0x1ae46ea86510f26 0x226c0fe878d0d52 0x2254334869b0af6) (w 0xd0c5aa8bf516aa 0x212c21b889517f6 0x45444b88a30e1e 0x2c9c0cb8c2a8687))) (q (q (w 0xb3458f8e66886f 0x1e3617a80e48af7 0x532470c7111505 0x176449a4a838d32) (w 0x2d5449f4a998792 0x224c648845095db 0x244e2ec891296ab 0x39ca278c4f11aa5)) (q (w 0x159c25f4b818a36 0x311e0d5888e97f7 0x39142728d2913d1 0x22642c784f50c0a) (w 0x185c30c8dc29aa7 0x13d471a4db19d2a 0x36c4722c8990b1e 0x228c3878d529c97)))))) (q (q (q (q (q (w 0x354e74a8db11c96 0x163c27a81a50c1d 0x12f43c985b3105a 0x354e6a98cdb1132) (w 0x19a434b8be710ed 0x37b25f3c8951ce6 0x151c48e802b00a2 0x392e49588a09b63)) (q (w 0x21dc68186c50eb9 0x3684220889b0cca 0x1c3c2b4855d1126 0x39546618e729cab) (w 0x16f42c0857f1a52 0x39144518d53097a 0x38ec308844e9cab 0x183a733ce73089f))) (q (q (w 0x1d443b4e7d8366 0x203c73e888f022a 0x399c27a884b0a3e 0x39144518e55112e) (w 0x22642de85c1093e 0x4566a984bd0b1e 0x2cfc4a04e558a36 0x2f8415585b11146)) (q (w 0x395444a866910ee 0x2284694858f1096 0xaae08a8b811aa6 0xff41a487d90751) (w 0xb744bf83ff1c0a 0x16c4702c88f10ee 0x12f444a866917c2 0x45430c86171aa6)))) (q (q (q (w 0x45608a851b0556 0x1b8c2958e610659 0x119c0388e048557 0x1c442ac8b3f084a) (w 0x445188971282 0x16042d8857f1986 0x14845f08895101e 0x13d430b86190a36)) (q (w 0x228425e8d290b1e 0x228a2bfc1151aa6 0x15fc7224e559986 0x15fc2de85811caa) (w 0x15fe6948d53097a 0x2262722cb3f1221 0x147c28d880f01ba 0x25fa72ac58f09ea))) (q (q (w 0x17644518b4b0686 0x311c17083d51096 0x13d430786051c52 0x6a44074e298b1e) (w 0x163c27a860f1c52 0x399e6398de29c53 0x2b0420a8b091c09 0x25041e4875306f6)) (q (w 0x21ac44988a30e2a 0x13d44488b451cce 0x203c72a8895097a 0x2e3c5f0856f0a42) (w 0x34a430b823b105a 0x45471488990c32 0x354c450857f1136 0x24b4493423b8b1e))))) (q (q (q (q (w 0xf061db83c08aff 0x45608a823b097d 0x8ee27284e10afd 0xcac56086e31a21) (w 0x139638a83b70f92 0x223a694cc630e7d 0xd6c1c3882d1222 0x2bac08a85b919b6)) (q (w 0xf243aa87131262 0xe1e45086971096 0xc9261ecbad1879 0x25e43c94b1f963e) (w 0x1b5c35e811512f3 0x212c2bd8b1f0e5e 0x25e26a9c6970cc2 0x1cbc36b81150a12))) (q (q (w 0x226a4bcc6970cc2 0x21dc51086650c56 0x6cc1f14e058cc2 0x395674788989c53) (w 0xedc733c8731145 0x25c2714c1b31c52 0x24c42da884b17ca 0xe1439388991caa)) (q (w 0x212c38386971c0a 0x399a72ac9791d2a 0x38a472a4e6793ca 0xacc70282df101e) (w 0x1a5c6a9888f12f2 0x336a4bcc6610e0e 0x354e74a89310ac2 0x223c6a98e291131)))) (q (q (q (w 0xb746d0880f0e4e 0x212c68182df070a 0xacc33c86971d2a 0x157c2128b649a07) (w 0x25e674a856912f2 0x1f4444c81ab1ccd 0x21dc33c89791b42 0x189c315889b1d2a)) (q (w 0x340c51086f30dfe 0xacc33c86970e0e 0x25e6425857b111e 0x1f1c44c86791ccd) (w 0x6ac44c4a2192f2 0x2852681c9790f8e 0x13544894d538bb2 0x36cc3068b971b6e))) (q (q (w 0x115c44e8891177e 0x21cc4518b671442 0x1f1c44c8d030cf2 0xac4104a2192f2) (w 0x228c2ec8a209c0b 0x1f1c44c8d0310e6 0x10ca510c67912f2 0x1b5c35e8793022a)) (q (w 0x28844478b1f0e5e 0x212c34b867912f2 0x176465544338e0e 0x1cbe3878e208d7b) (w 0x25e629c8e050a75 0x1262329c0870ca5 0x17d47504499892a 0xa429e4a218d72))))))) (q (q (q (q (q (q (w 0x24ea0f0c1e1082e 0x1054534493b977e 0x238633688e094d3 0x1182357c6af0ea9) (w 0x2f8430d4b1f89b2 0x2fec66d85ef1d1e 0x4a42ac4cab9d2a 0x13dc30241298ac6)) (q (w 0x2045ba4d038baa 0x1f5616e87d48103 0x345c23b8e7317f5 0xce41ea88991342) (w 0x36ba5bac0610416 0x2fee19c884b05ba 0x3400a8161020d 0xce4030807b027e))) (q (q (w 0x22542808e2e9a2f 0x2252710c1a50866 0x29bc6f24e299332 0x388445085a51c52) (w 0x17468b81bf101e 0x32b268bcb75034a 0x3a544508de58b4a 0x2dd65ba8d17112e)) (q (w 0x81c5ba8bfb1059 0x188c08a861e96eb 0x1ec19c87d497f7 0x1c3c5fa47d596ea) (w 0x2fd63f1853896eb 0x25e2665c44d1995 0x2a9a2e4c5270b92 0x140406e497985c2)))) (q (q (q (w 0x2a9e212846481bb 0x32268bce451059 0x29ea710c1bf05c2 0x2cfc53d4e558346) (w 0x17a42f687929ccf 0x3a0613483e29cfb 0x1d82741c6e90eb9 0x311259ec723167a)) (q (w 0xedc47f4c4589ee 0x3a4e1a8845c9d13 0x30c06381b50141 0xec26284228143) (w 0x225408088348077 0x1d7439583849d47 0xafc1f043858daa 0x11721b7c93b06de))) (q (q (w 0xcba1f0c34904ea 0x11766fc81fd07b2 0x31fa298c5310e59 0x414021472d8e16) (w 0x7cc2108636820b 0xe7418f44218e16 0x1a9a1cec70b03e2 0x2202353c70b03e2)) (q (w 0x2a7445a4c7f801e 0x206a54ec2fd10fa 0x1fbc7464ea5834e 0x23bc54a88369d4f) (w 0x238c54a88349d53 0x222c54a882a9d57 0xe601c84cc952b 0x133629485970bb9))))) (q (q (q (q (w 0xa4426e857113bd 0x2e0c1ee87550ea6 0x1c5462584b70e62 0x204a2eec36d1282) (w 0x19cc24048138582 0x2602625c40d0816 0xf7c39f828d095e 0x3ab66468bab07ca)) (q (w 0x1a5c0a68b590fe1 0xec465e898096b3 0x3abe36e89d08763 0x230c32b820914ad) (w 0x7ac56e84031982 0x19d419b862b0e16 0x22fc25b89509187 0x15c438a89410e72))) (q (q (w 0x246426e87150e76 0x6446ad44b7964e 0x19cc0b848bf8e9a 0x22fe45f892092a3) (w 0x22ce34b86791165 0x356a0ebc1d703a2 0xa845194a578cc6 0x2dea758cbb91986)) (q (w 0x36cc304860d0b26 0x2dee29788328b27 0x3f66f98b7701f9 0xdc41ee826b0e71) (w 0x28742578d6884d7 0xa6c61544ad895a 0xf726b4c91916ef 0x283a6f9c3b706e6)))) (q (q (q (w 0x1964279805d0552 0x13be15684ee8553 0x5b2531c1b514c5 0x70c0ea416d83a2) (w 0x342e2978d0a83ab 0x8ea4c2c5651309 0x1c1c57f423b8bea 0xa0e1f0828295ff)) (q (w 0x27fa2bfc5f50afd 0x19e410249ff8d0a 0x3a5e2538e96840b 0x36a261c4c3159d) (w 0xecc35f40db83a6 0x93612682b88d7f 0x222215cc5c70cf9 0x9346db467d8ad2))) (q (q (w 0xaae20382aa849b 0x2ba203cb891d59 0x30606480c10546 0xa8e47186631201) (w 0x1e12444c51b1771 0x12cc3b44acf811a 0x3c42d585390e7e 0x1dc43d84db786e6)) (q (w 0xdb4209853712ca 0x3ab607988d28ee3 0x7ac6678a4d0665 0x250a199c62b0e5a) (w 0x32124a1c971084a 0x2f0201cc6990072 0x2e247024a4d8386 0x2a0a702c5390a76)))))) (q (q (q (q (q (w 0x2ef42994eb38836 0x30dc5f845e58bca 0x122c2cb84a51a32 0x103471d4bf18a4e) (w 0x2df400e80190026 0x10f471282a896fb 0x4330839b16fa 0x25144a889430a36)) (q (w 0x195c14f8a108553 0x2c8c421439b8da2 0xe6c359890d1146 0x1b9c38580390b6e) (w 0xaa420d86991d66 0x43308527001e 0x25144a1862b0a36 0xaa639487de8073))) (q (q (w 0x70c526857d10c9 0x24344218b45116e 0x251401c82a9001e 0x6e4712861c887b) (w 0x1f7e2d8851b0ad6 0x22da01cc039087a 0x243465487df152e 0x25140008e71001e)) (q (w 0x2c8c447443d8072 0xd0433288790e7a 0x17ac5264341915e 0x3ac12b8db68e7b) (w 0x349a12bc5271562 0x19060898a650c82 0xcdc04689911a35 0x401c866103d6)))) (q (q (q (w 0x26460dc882a8fbf 0x115c4428bc104ae 0x6e4409883a84af 0x15ac6c98bc1103a) (w 0x12d44d548138cca 0x4335889b0fd2 0x204c12b87df0c82 0x42fd873d0682)) (q (w 0x1401c84570a4e 0x186a12bc43d0bd6 0x149c2b5873310b2 0x199444583418a36) (w 0x400782571202 0x95e21e85eb0072 0x10f6457866510f1 0x233225ac7951855))) (q (q (w 0x1ccc1a08c570836 0x2514486854312e2 0x3c48086651116 0x391a1a0c0390002) (w 0x163c2a38539084a 0x70c52688650b8e 0x163c5a146418a4e 0x104c20d85390eda)) (q (w 0x10944b88dfd1ce2 0xe42938547096a 0x19942b5834104ae 0x163c30d44b58002) (w 0x19ae2e3856b0a36 0x12cc39f83730325 0x349c22a84cf1c0a 0x10f4212807d0ee2))))) (q (q (q (q (w 0xac3998dfd172a 0x19ac29d85390826 0x150c5f88641096a 0xe422b86610a4e) (w 0x64e000856b0682 0x221400085c71025 0xd0401c81931286 0x169c2678532887b)) (q (w 0x104c20d85390396 0x10f42a384251bfa 0x95c22b852717e2 0xe40c988fd0682) (w 0x95c32088ae84af 0x2ee201cc0390326 0xa7c32b419398ba 0x95e38686f91466))) (q (q (w 0x28bc285851516f9 0x1d3433086b30552 0xd461c425384a6 0x1b5c28a8423001a) (w 0xb5434d87d903ce 0x198412882531176 0xa7e52b885a84a7 0x330c3b18e5f1465)) (q (w 0xd063a6829f0d66 0x33da21ec50b09e5 0x1b3436a8699045a 0x18641178146845b) (w 0x108c0be86350c2e 0x10f411685150032 0xd443ae86e70de6 0x15c030806500ba)))) (q (q (q (w 0x84c1318a33001a 0x8b63b1892d054e 0xb9c00785b11539 0x39c0dc8184845f) (w 0xd441d2815912f6 0x7ac739822f02fa 0x1ca43ae8c7b03b2 0x148400c8423013a)) (q (w 0x1984007850b0a2a 0x22fc49683411176 0xe41298e250ec6 0x56600680150002) (w 0x5ea1d2c22f02f9 0x170c4bd80e70372 0x18840dc8a9c887b 0x39cc17383a5087a))) (q (q (w 0x27431a81d903d6 0x3a4c37386f30846 0xe14141869905be 0x340ac86cd0daa) (w 0xd0445d8661001e 0x38943b188bf125a 0xe4129874d053e 0x198c4c641598002)) (q (w 0xb7c05542838396 0x142c27986d5055a 0xb9c0078a9c8157 0xe141178986870b) (w 0x7ac0f68e730946 0xe414188bb03b2 0x5bc0be43858002 0x104c21185851d26)))))))) (q (q (q (q (q (q (q (w 0x1b9c37983850c6a 0x2ac14187290eba 0x8b40ac8453118e 0x150c3b1892d117e) (w 0x1d3414f86610a4e 0x94c71283411176 0x20ea055c0010072 0x22d20acc8350cc6)) (q (w 0x40ac88531646 0x60a0b7c527001e 0x1bfc56e86350076 0xd442d8847902fa) (w 0x2dfc0be422d8692 0xc7c0738add0dfe 0x8b40b78e730e16 0x1ae414186610a4e))) (q (q (w 0xd4445f8e250682 0x1aec131834f0692 0x1d3414f82530156 0x602116c0010072) (w 0x8bc4b3809d0372 0x7ac0f68e7302de 0xd441a4822d03b2 0x1aec13188bb117e)) (q (w 0x1ae4141874d053e 0x94c71283410156 0x5ba04ec0010072 0x160c0ab86210386) (w 0x3cc0ac41578072 0x55c0be85b112f6 0x39cc211862f0d8a 0x19840ec81eb03da)))) (q (q (q (w 0xa0c35d82631176 0x1b9c1a080ab0d72 0x27459486f50de6 0x1d3414f8e2504a6) (w 0x30e20abc0010072 0x108c01a86c7001a 0x1bcc0ab8c7b0c62 0x198404e8b290dce)) (q (w 0xd0445d874d053e 0xe400082531c4a 0x39ca04ec0ab0d76 0x4cc4ae81b902de) (w 0x1d3414f86210c36 0x27428a8cf105ba 0x94c71283411176 0x25ea055c0390002))) (q (q (w 0x7640f58e7301e6 0x16dc26081590c66 0x22ec04e86990156 0x19841298e250682) (w 0x285a04ec0390002 0x18ac38580cf03d6 0x238c334888a8157 0xc4470b85e482af)) (q (w 0x5be4728bf10e2a 0xb741fe8dd91145 0x5f60e183390666 0x18c401a86c7048d) (w 0x33c0f580ab1186 0x3c2ed862b0e16 0x19a4446829f0cc2 0x176a055c8b70002))))) (q (q (q (q (w 0x5f445b80ab066e 0xe404e8661111a 0x5bc56580010cd2 0x18ec01c809d0a4e) (w 0x2744a2890c8157 0xa8a055c00f0156 0x2ac735800f1596 0xe601c809d0002)) (q (w 0xddc3fc826f13f9 0x2adc20d8e968157 0x33e31d898511c2 0x1cea0b7c251161d) (w 0x39b20bec7170ae2 0xe4455418189fa 0x8b65d2822483db 0x2b0414d84d513fd))) (q (q (w 0x8be48c8c2b0c0a 0x94e337841f0c69 0xa0e19f833d0655 0x1c44315866f12c1) (w 0xcce081871e8623 0x1c1c34b8b3115d5 0x1c3c2f78cee867f 0xd3e235839a8683)) (q (w 0x1c4432a81f303d6 0x19b40a68c710c56 0x6ec3b243858e16 0x3c47485670b72) (w 0x108e00788e8874b 0x72c21ec5ed1681 0x114e2dc899c8397 0x242ac850f08a1)))) (q (q (q (w 0x1bec37884950c36 0x22bc0d38a7a88ab 0x240c229835b0732 0x323c1d2881d0e46) (w 0x108c2dc8e8f0396 0xc1a0e5c4230ace 0x5a44a0430789ae 0x134c615416982ce)) (q (w 0x45c07243a589aa 0x2f94221840d02aa 0xdb40d383de81cb 0xa4c14d865088a7) (w 0x159c01c88ee896b 0x143e11d862289e7 0x14ce30f84bd0c45 0x11922a3ce91014d))) (q (q (w 0x14540cc45858fc6 0x17960438d3e8bb7 0x24a230bc9bb1729 0x2a82320c66503fa) (w 0x8f413a83a705e2 0xf5408181e9062e 0x9d645a83b510a2 0xc5a1d3c7f30655)) (q (w 0xb040f983b51736 0x67c08482751116 0x70c45a81c11046 0x13cc08181490372) (w 0x19ae2b48c1e84eb 0x19be16e833907f9 0x1b1e08180fb0ff9 0x22fa366c4ab1041)))))) (q (q (q (q (q (w 0xb7459c8b490d36 0xe462f88f88e2f 0x39c0808a6c8e7b 0x1e560438a088ecb) (w 0x337a3ecc58f14c5 0x36fc30344f389e6 0x27f4077897a8fbf 0x1fc03b87fc8fd3)) (q (w 0x1fe63548b6c8fe7 0x2f1c4868813978a 0x23bc06788f90c56 0x222c33289010e7a) (w 0x45c3fe415782ae 0x109461348518232 0x19b450848539326 0x24043718e0890b3))) (q (q (w 0x2e74255820f0a72 0x183c30485c70bae 0x234448281ab16ae 0x23fc471873d11de) (w 0x26fc42048c39116 0x230c411859f0116 0x15a444583b5159a 0x233639e88ef11c6)) (q (w 0x40448b885117b5 0x208a48bc73d11de 0x93427f867f05a6 0xd7c628860f0bae) (w 0xd6c48b88410b3e 0xed47428b5707c6 0x23446889050356 0x1f8a126c8cd11c6)))) (q (q (q (w 0x314402285410bae 0x21043fe852b0b3e 0x39c08081030eca 0xf7c1ad865d1982) (w 0x24140d583b516ae 0x7f4308890085a7 0xb9417983290ffa 0xc5c38581f30636)) (q (w 0x222c1da8e8506b6 0x233645a824d05a6 0x314465e85d70f95 0x210429481ab1972) (w 0x222c46681010eca 0x2344482824d05a6 0x31441c0424d916a 0xaec15a8e85177e))) (q (q (w 0x241416989e51116 0x176445a81ab05f2 0x5fa169c24d121a 0x163c6df8101036a) (w 0x3144304860d1082 0x245e1348380919b 0xf8c35f83df0506 0x3a7a4a1c3b50356)) (q (w 0x24042f6843b09e2 0x7dc0fe80c114b2 0x208c197851d0122 0x1e240dc888b159a) (w 0x24140b0894311f2 0x464084856905f2 0x23bc1da8851010e 0xbbc73040c18e7a))))) (q (q (q (q (w 0x387c1af832f0656 0x2344482888b1222 0x314228ec1a3076a 0x23e4126878997fe) (w 0x210428e833704ea 0x214401080870182 0xf5439e88ef0212 0x91c364877e8183)) (q (w 0x1b2633f8d1b1846 0x19fc36484411a35 0x46442881e915ea 0x23bc2b4833717b6) (w 0x3432364c08d0e7a 0x19fc47c84830b3e 0x404420808d1636 0x1ff4221855b0b8e))) (q (q (w 0x40c428856901f6 0x1b26364873d11de 0x1b24471833705a5 0x25763748c128eff) (w 0x1cf4477870f0ebd 0x1dfc1f5868e92c3 0x25843ae85ef11f2 0x1cf4477870f10e2)) (q (w 0x26163768d6c92cf 0x1dfc55d83f31af1 0x5140a4827511f2 0x25744b389fb0ffa) (w 0x5724b3c337062e 0xd2c0ba898d8b0e 0x45c3bc8d75127e 0xc5c39e88ef12ce)))) (q (q (q (w 0x15724b3c337130a 0xd2c0ba86e7131a 0x27ec1798779063a 0xc5c39e88ef028a) (w 0x2eca0bac337130a 0x1dfc1a5cbff142a 0x2144092827511f2 0x1cf4477819f02ea)) (q (w 0x27ea0bac337062e 0x259c0ba81491aea 0x5d619b873d11de 0x21c4486868f0499) (w 0x38e45d94967866e 0x259c3a68bff0efe 0xd2e0cf834a92cf 0xfcc1a58d7912c1))) (q (q (w 0x25743bf8abb07d6 0xd2e19b831712ce 0x159c47c89670272 0x1cf4477831702ea) (w 0xd2a0bac1eb066e 0x5142b388f903d6 0xcdc0ba811900f6 0xb4a0bac73d11de)) (q (w 0xcdc3078dbf037e 0x167c364819f11c6 0xb4e0ba81011082 0x23bc1a085250a75) (w 0x3ec3fe80e70e7a 0x23e40ba81330206 0x179c4f7434b85a6 0x14ec20a84171246))))))) (q (q (q (q (q (q (w 0xd2c48683bd0a82 0x238c02280e7120a 0x40c07d87fd0d92 0x23e40e188b502ea) (w 0x1a44488434b85a6 0x179c48087cb0d5a 0x149449187531996 0xef446889050db6)) (q (w 0x36a433d82428d23 0x56c480836f0b8e 0x23bc46883bd03d6 0x1ff40cf89fb0e7a) (w 0xcdc099810301f6 0x70441181c3116a 0x16642d482d311f2 0x5d408088410696))) (q (q (w 0x1124649819882b7 0x1c3c58285ef19a6 0xd2c2c7815b121a 0x214409982d311f2) (w 0x3ec3fe873d11de 0x9320adc1750206 0x23e4169c8710c5a 0x21440ad81470ace)) (q (w 0x3ec4fd83370206 0xd2e39e88ef02ea 0xdbe294852b0fc5 0x24343b285411a06) (w 0x159c47c859f0696 0x1ff4022815b028e 0x3ec420885113f6 0x5d407381010206)))) (q (q (q (w 0x241419b86c911c6 0x14ea0adc73d11de 0x18120bac54106de 0x4fc3f98dbf17fe) (w 0x2414681817501ce 0x4640228015121a 0xd2e471873d11de 0x13e43ac84d908cd)) (q (w 0x14ec0ba83c90db6 0x1fcc07385c71046 0x51c0a180691b56 0x238c1a588f90ace) (w 0x24340ad8157120a 0x23bc08c8045002a 0x15a464f434b8e7a 0x167c47c436f8232))) (q (q (w 0x51c08085671082 0x13e639e88ef027e 0x1b262148b071201 0x1f0c3acc8450871) (w 0x1b2443487cd0f2e 0x36fc7078467082e 0x234448285910b36 0x208c471873d11de)) (q (w 0x119c20b87588d93 0x13d431247599612 0x1e443e187588eff 0x58c0ce47598f9a) (w 0x119c3ac84db0172 0x16a42cc81a10efe 0x4042e383c91082 0x23e42b381431b56))))) (q (q (q (q (w 0x16402b88230d92 0x163c27c80690fe6 0x24141b788e30696 0x55c44582f911a2) (w 0x11400a890d02b6 0x58e39e88ef0232 0x37fa1a5c9931201 0x278429e8cb90216)) (q (w 0x21042f386910346 0x159c0a080e70202 0x46402288d1120a 0xedc56688230fe6) (w 0x1cf4477815b1116 0x121e2478487002a 0x7f4480844d160d 0x23e42ea8a6703ee))) (q (q (w 0x222c39e88ef090e 0x121e471815b076e 0x29a44c082bb13cd 0x2efc533892303f2) (w 0xedc38d88d1120a 0x222c47188f90bb2 0xcd445a848702b6 0x35ca247c90d02c6)) (q (w 0x21042d485990346 0x504073810102ea 0x1fcc243848f0ace 0x24144718acd1046) (w 0x11400a888b11a2 0xedc39e88ef0232 0x24340ad8335116a 0x1c4474e448782c6)))) (q (q (q (w 0x7f4354890112c6 0x171c533875703ee 0x121c2b484430ab6 0x58c19a88b5076e) (w 0x222c39e88ef0232 0x3a720b1c90d02b6 0x24044b187110882 0x1d5c0fb81fd0d52)) (q (w 0x11041a5448794ce 0x121c2e3855b084a 0x1cf447785690182 0xedc0ad888b02ae) (w 0x66434c84208697 0x111c2ae88310dfe 0x264c48087111852 0x23bc438855b084a))) (q (q (w 0x56c0ab888b0e7a 0x123e3368ac4890f 0x1cf447787110d52 0x136e0fb81fd1202) (w 0x121c2e38a670eae 0x24341db815b1116 0x33ec70f83b0890f 0xec662881b10baa)) (q (w 0x1a46742891713cd 0x2ffc5df8a6703f2 0x159c47c871b0762 0xbe44688905090e) (w 0x56c445873d11de 0x24341a588e3076e 0x14746908dea8697 0x1b8c17781fb0bbe)))))) (q (q (q (q (q (w 0xcbc01084dd17fe 0x214466389e10656 0x24141db834b0212 0x1cf447782f911a2) (w 0xd2e0ad888b121a 0x38b2243c0330ff9 0xe9a364c8231b7e 0x13cc08488510792)) (q (w 0x1cf44778bff11f2 0xcd448681630d8e 0x24d21d3c34b116a 0x1dfe08487598792) (w 0xf245b684db14cd 0xe9c3bf84f311f2 0x24341a588b5066a 0x56c44581630d8e))) (q (q (w 0x3142169c2d302c7 0x1d944208525150e 0x1cf44778101026e 0x89a1a5c335116a) (w 0x3ac078845f1cc2 0x14a42bb8b6303c2 0xad43d087cb0f22 0x387c65c835f09ee)) (q (w 0x33cc307818107c6 0x2414628859f0362 0x13c6f643a791a2 0x105c1c08283176a) (w 0x14e429d82b50576 0x18042fe83df07c6 0x1dbc037846889b7 0x42c08787cd0fc6)))) (q (q (q (w 0x136c4a185cd0bae 0x22d41d388d1120a 0xbe444582d3066a 0x136e0ad815714d2) (w 0x52c27a8c550339 0xf8c466860d0566 0x208c74281ab06b6 0x13ce0ad888b11fe)) (q (w 0x1f8c0378aa70ac5 0x136c2eb89ef0a4a 0x604085810f0b8e 0x6ac4a18b5709e6) (w 0x1cf4477870f120a 0xcd445a83a708ae 0x222c0ab816305a6 0x1f8a26dc2f902b6))) (q (q (w 0x6ac5ab84f7009a 0x10942e3846708ca 0x1de4685893f0296 0x4f43f980cb0a5e) (w 0x208c1a584db00d2 0xb4c19a88b511fe 0x1cf4477870f120a 0x56c0ab81631116)) (q (w 0x22d419a8aa0809b 0x350c411807f09e6 0x464363885108ae 0xcac172873d11de) (w 0x1f3209ec04d0212 0x29a409e85cd0bae 0x7ec37182ef0ede 0x2144197832b0042))))) (q (q (q (q (w 0x2344482804d0212 0x56c445873d11de 0x4f619a862c809b 0x58c43883b5116a) (w 0x1ff2026c8f9009a 0xcd462c836f1aea 0x52e39e88ef0ad2 0xb042048df91201)) (q (w 0x50441180690f2a 0x934060834b1392 0x238c2b4814b116a 0x1cf447788f9009a) (w 0x1360b1815b1116 0x159c08b852f1625 0x25bc363814085a7 0x13416987950ace))) (q (q (w 0x30439e88ef02c6 0x14ea060c14b116a 0x3484411835b0fb2 0x147456683dd1082) (w 0x2fb41da80211116 0x1b8c17782ed0eea 0xed4197832b03f6 0x222c4688905116a)) (q (w 0x424428813d0042 0x58c0ad82f910e2 0x1d720a5c73d11de 0x2c4c37d85ef164a) (w 0x13438785670296 0xd2e39e88ef02c6 0x378c3f98421011d 0x304169815b0282)))) (q (q (q (w 0x6646fb8b130dfe 0x1c3c0a58cd30696 0x23bc2b381630bde 0x18da060c04d0e7a) (w 0x16420984f9061e 0x39c363853d0a76 0x14943768b050182 0x6646fb8b130dfe)) (q (w 0x1c3c0a58cd30696 0x23bc2b381630bde 0x2612026c04d0e7a 0x15746d5852f090e) (w 0x214409282748183 0x52e026873d11de 0x208c0b1c3b51599 0x238c718890084eb))) (q (q (w 0x1b1c098895b1852 0xabc54f80ad0206 0x24b43b08211164a 0x2c1416086fb0e06) (w 0x6e40a588231626 0x222c43881c10bde 0x56c45a8157009a 0x52e39e88ef0e1e)) (q (w 0x52e0a5824d11f1 0x6d447c87891081 0x279416088230382 0x52a108c19f121a) (w 0x23bc12688f90ace 0x22d4108870b0e7a 0x52e0ad888b009a 0x330c49687e11201))))))))) (q (q (q (q (q (q (q (q (w 0x2c4c58286fb084a 0x1340ab82110bde 0x1cf4477815b1116 0xe9c461424d916a) (w 0x208c0da88410b3e 0xed412688f911fe 0x8440a5813b024e 0x55c026888b05f2)) (q (w 0x30209dc15b116a 0xcd40cf81451a26 0x23bc38781b71082 0x4ec0e188f90e7a) (w 0x110c3ef40c1809a 0x149449f855f0b8e 0x6fc0cf86c70eca 0x1c3c0db88410b3e))) (q (q (w 0x70c47c873d11de 0x306060804d0276 0x66427a80531b7d 0x155c2f985f50c0e) (w 0x110436440538b8e 0x29c21286411202 0x10943cc8aa08297 0x238c6df807108ce)) (q (w 0x55c445873d11de 0x6fc411833502b6 0x13409d81c311f2 0xc6c1f5876082af) (w 0x1c3c2ac87990df6 0x110432089008423 0x52c0ab8211084a 0x214408e812500a6)))) (q (q (q (w 0x1cf447780c10212 0xcd40ad819f1116 0x6dc420859f037e 0x13409d81c311f2) (w 0x15a46df860e80a7 0x67c39e88ef00a6 0x6dc420859f037e 0x13409d81c311f2)) (q (w 0x14c5ff860880a7 0x6dc47c88410b3e 0x1340cf813b0386 0x165c2d38504809b) (w 0x3062d5817480a7 0x18242e78cdd0b91 0x35a208ec897113a 0xdbc56b413b8ba2))) (q (q (w 0x20b40a5c5f90ad2 0x55e0cf8895034a 0x345a0a5c14b1129 0x17bc74a88a10372) (w 0x3ac20adc9a11132 0xaa43b18be1145e 0x2bb2108c84b0d66 0x110c1698da1081e)) (q (w 0x39744b888970836 0x1f442b58877013a 0x226c7398b810cca 0x27642586610422) (w 0xb3a108c1bf1395 0x1bb42a3424d85b6 0xb6e0d58a3e859f 0x2f9441985111839))))) (q (q (q (q (w 0x20c429786530886 0xc3e425855d0ab6 0xd2e24a849f0b79 0xe9e2ce85270a71) (w 0x3462233c7a71d4d 0x121e3f784930d2a 0x165226dce5b1301 0x136a1d8c3b10362)) (q (w 0x34cc618826513be 0x2d9c68387f10826 0x224444e8cfb0302 0x10cc44a82150c76) (w 0x13ce07c883289b7 0x22621a1c74d0685 0x171c2f784f99c0e 0x171c50d83868a0b))) (q (q (w 0x7d21c3c5ef1146 0x106c3e88dc50e66 0x24ea28ec679190a 0xef44f38db904d2) (w 0x6045ab889116b6 0x18242c78e071142 0x21b439b45478356 0xf8c34a828b0522)) (q (w 0x2f3464689810772 0xc3a2cac7cb0fda 0x3fc2df45c98cfe 0x228421988948b7f) (w 0x1824306859d0a02 0x1bbc3a441b38366 0x101e203860e8ba3 0x19422fcc5a506e6)))) (q (q (q (w 0x12d41f1828b0522 0x181425787368523 0x176470844b58b42 0x25f457f889b0792) (w 0x168643b83431146 0x1a5c2bd87f90da5 0x228c42585a1022a 0x15022d0c8770686)) (q (w 0x11a4025806f1a42 0x13f420a84ad0a56 0x22443348a4914d2 0x22741e08bd90e36) (w 0x167439d873704e2 0x168472543c18e2a 0x226443b83431146 0x349c0d88d9e8687))) (q (q (w 0xac71d8425023a 0x14ec29c889b1146 0x1994334859d19fe 0x3a5425f873d0a4e) (w 0x47643b8891112e 0x19a444d8d1f1129 0x19f22d0c8770cca 0xa443b94607833e)) (q (w 0x1da420c80510f6e 0x3343038cdd191a 0x16745d5889d0212 0xa460738895111e) (w 0x1b746888da70689 0xcb41d984d90c86 0xa446ea832f0c82 0x227429d8539179e)))))) (q (q (q (q (q (w 0xa460fe859d111e 0x1b7c1968c150c9d 0xa441a2c6e30a4a 0x2254107889b03fa) (w 0x168443b85050e1e 0xa46447811d1146 0x183c0d88ded08b9 0x1674217845908b6)) (q (w 0x1cdc6d3846688b7 0x193c37086d91876 0x14ec29c8bcf08b6 0x2eac44e81fd068a) (w 0x28e40a6445b8b3a 0xa9c3b386e90e26 0x104c336862b1422 0x226c359853916be))) (q (q (w 0xecc3b9445d9146 0x3a3473087eb0652 0x306c1cd4467882e 0x1acc336862b1c76) (w 0x1cdc6d3869308ce 0x117437186db0a56 0x1684148845b1136 0x2274451870f0a0a)) (q (w 0x16745d5811d1122 0x52a148c88f10ee 0x2cfc1b983c10392 0x167414889411d12) (w 0x223c08e88770676 0x226c388848e8297 0x1f240fb81fd0d52 0x72637186db13a2)))) (q (q (q (w 0x3dc0fe82ef13a1 0x104c20b87811a0e 0x29a429d85390f3e 0x227444883b10392) (w 0x225468183b70e36 0x7f45da40f78866 0x136c15d889b0702 0xedc67d83e307be)) (q (w 0x10cc44a86690762 0x72644e88911142 0x1c4c44d8aff0e91 0x7242ff896d1c22) (w 0x3dc38386970b1e 0x21dc450811d076e 0x1c8c66c8e8481ef 0x52c45080f71146))) (q (q (w 0x3de44c8343111e 0x476013802d0455 0x52e39b86db1c09 0x72644c84331c95) (w 0x1f8a148c92b1131 0x1f8a1a1c0cd175a 0xcbc195820305de 0x18bc33186270686)) (q (w 0x104c33d87071a0e 0x227429d85391292 0x27ba1a1c8a101ee 0x118423284fd0046) (w 0x1924583889a8737 0x277a1e0c1f7084a 0x22745f386630952 0xe6a22dc8951122))))) (q (q (q (q (w 0x1f8c0ba845b0782 0xcac3a98297009e 0x1b8c36d852b0652 0x2254681889d0686) (w 0x228444c871b0392 0x1a42148c3c90522 0xa2444e85d90786 0x167c4168cd5111e)) (q (w 0x163c44c859d1142 0x376c3a443438522 0x1c1c1a183a11a6e 0x22842c780f71096) (w 0xa442cf882d0b3a 0x16744a443439132 0xf0433d83428783 0xa4644c80f70522))) (q (q (w 0x198444f4343897e 0xa4444b83431ce6 0x7261e488990392 0x1d4148c937111d) (w 0x72445180f71096 0x228444c85a5105a 0x20b21a1c5431d2a 0x3dc4258075195a)) (q (w 0xd0c44c81c91146 0x17e2148c8990522 0x25fc0ab43438362 0x85444c81ab0352) (w 0x1824148889701ee 0x10cc450859d08ae 0x4545dc41579132 0xb7c27c88a112a6)))) (q (q (q (w 0x228c44c81b3101e 0x6ce07b86750392 0x223c03a8e391059 0x228c07b884b0366) (w 0x22620d9c8990392 0x226c0ab88950a8e 0x1d441641b38366 0x167430483c1834a)) (q (w 0x203c0df84271142 0x228c07b884b1a86 0x22640ab88950392 0x21ca0abc1b3111e) (w 0x72445180f70cf6 0x109e45081b39132 0x1d2219c1f70621 0x72445180f71096))) (q (q (w 0x2d8c35f863888b7 0x397418784130212 0x224444e85690cfe 0x724451870f01ee) (w 0x134c27a8cdd0b8e 0x6cc450859d0c1e 0x116c4478291112e 0xc3e0ab8899105a)) (q (w 0x20c42ad84eb0f25 0x228c14888970e1e 0x11760ab85c70392 0x13ac0548b7b0ac5) (w 0x171c0e488a30e1e 0xa4444b8da102ae 0x17c14480ae88cf 0x1e4c2b78ca31302))))))) (q (q (q (q (q (q (w 0x3246d0809508ce 0x6d416f8a8f0102 0x2254280880f0112 0x183c27a84d3061e) (w 0x16745d58c8d19ba 0x116c44781b31142 0x2264448889d105a 0x55c0e488a301ee)) (q (w 0x2bf202fc291112e 0x39346514081850a 0x228c22e87930ad2 0x2be14888970392) (w 0x254c4478b451141 0x2bc04b84c916ea 0x212c23380811886 0x55c2e381c91146))) (q (q (w 0xa4444b805f02c2 0x22416f80c9151e 0x134c2fc408181ee 0x22841b9817d0c1e) (w 0x22444bf80978366 0x167c0ab80f7042a 0x4fa057c89900be 0x2bc0648081006e)) (q (w 0xde07b82df0112 0x6fc4478b45084d 0x25a01bc05f006e 0x17c2cf81571122) (w 0x15a42e440819132 0xa4444b870f01ee 0x55c2e381c91146 0xb7433a8bb8812f)))) (q (q (q (w 0x2f5470988a08367 0xdc40781b31c52 0x17c0ab85c71096 0x1f5444c8291112e) (w 0x228c040888f01ee 0x167c51b80970392 0x303a01bc89900be 0xdc6d0808503ca)) (q (w 0x1f5416e8b7504a2 0x212c0578081111e 0x225c0e488a301ee 0xde0ab85c70522) (w 0x3dc44c884b0781 0x311c01b81c91146 0x2fea01bc899006e 0xe444b85ef0ace))) (q (q (w 0x2884655405f806e 0x27468b88a11d2a 0x17ec02f815b0372 0x4246d64081806e) (w 0x336c3ed86a9164a 0x22847478be10c36 0xdc4f28e450566 0x159c1c3882d076e)) (q (w 0x67c44780811146 0x228204bc0370372 0x6e404b8e951cce 0x2044518037033e) (w 0x159c6e14097911e 0x165204ec0371d2a 0x246425681a70bbe 0x2a3c44d8e73101e))))) (q (q (q (q (w 0x10942758447112a 0x224444e855b0ac2 0x163c04088a3076e 0x1e4c2678e7d022a) (w 0x345c01b85b70b62 0x1392057c09d1142 0x1afc4ff89e10bbe 0x3de1db8489164e)) (q (w 0x177c14b84e513fd 0xd841b889e1065e 0x2bc0848b270e76 0x16dc2d88793099e) (w 0xedc01b88910b1e 0x2744508d170e2a 0x2c02057c0811146 0x42433184ad084a))) (q (q (w 0x3dc5e489ff1302 0x1c5413581a710ae 0xedc593891909ba 0x14845f0880f0ade) (w 0x224444e8a1b0c3a 0x228c04e88a1006e 0x179427940818102 0x18742ab84430282)) (q (w 0x225428d8971011a 0x345c01b80af0102 0x225a040c09d1142 0xdc04080af8072) (w 0x2ba040c88f012e 0x203a04bc0370ace 0x25c0b183871b26 0x21dc01b8039112e)))) (q (q (q (w 0x20644780970102 0x214a057caff12f9 0x3de1db81fd0cca 0x91c08ac0570425) (w 0x19ec0f38157847e 0x38c5fd415b85aa 0x228c04e88a1012e 0x2041ea89a100be)) (q (w 0x34c201bc0370bf6 0x248c3a8837509aa 0x1b6c29484ab11a6 0x18140798a230a82) (w 0x38e441b405f8b3e 0x293446c408191ce 0x246c2f385c70182 0x40441b80e711d6))) (q (q (w 0x3ec0818801008a 0x2762bd8d8c812f 0x217c04e80970099 0xffc53e8d08812f) (w 0xfdc5f1809d11ce 0x217c19a83930af6 0x2761c9897d0b1e 0x7ac33d89b3048d)) (q (w 0x30619a82dd0cba 0x3f4011866308d1 0x1e942a0885d0eea 0x27945c98d231302) (w 0x43c0c687e31792 0x1c541358b270216 0xef448c85df0bce 0xa5c688898081fb)))))) (q (q (q (q (q (w 0xcac19786e305da 0x1c541358b2701fa 0xef448c85df0bce 0x183413488f681fb) (w 0x2e5c38d83c31b66 0x6ac1f18a7b1226 0x7e411641b3877a 0x7962bd87c68393)) (q (w 0x142c3b183e10da5 0x16d45f785f10d72 0x24c434b8aeb0b5e 0xda116c72310be) (w 0x18ac42c4285827a 0xda148c70d0d66 0x35dc474430f94aa 0xe1e26b864a86eb))) (q (q (w 0x64e28d86730325 0x2fba1e0cccf006d 0xda213c5af0b6a 0x12c4523445b8726) (w 0x17ac2f88bee88bb 0x7f4757875288cf 0x19b43964489876e 0x1374524448f8c56)) (q (w 0x334a258c9190ea6 0xbbc70644bf822e 0x135e39e88ee8993 0xe4e1c9857b07fd) (w 0xa7226dce8d0a81 0xa5435682011406 0xd945c64295878e 0x13962598c34853b)))) (q (q (q (w 0x3d429c8d490e7e 0x16747438a850db6 0x2f44bd44eb85ce 0x15040168c3489e7) (w 0x36d227cc97b14a6 0xb9c49c832d0526 0x14161e489388527 0x151e38785f31061)) (q (w 0x98c45f8a3306b1 0x19cc2208c2286b3 0x172616c8ce88b43 0x15f6311857d0c49) (w 0x20da2f5c03911e1 0xe45f746078072 0x129e2be84a68c4f 0x133231cc03911d1))) (q (q (w 0x182425a822f0312 0x1c542ec89191c32 0x8be2ce8a1d04e2 0x124a320ca491cd1) (w 0x7bc199464f8b9a 0x246416b894083df 0xcce00788e685af 0x72328cb591261)) (q (w 0x1dc452e45318a62 0x145e28b86248ca7 0x4a348c00f106d 0x185a35fc5b70b62) (w 0x362c39e46178a36 0x39ec0bd46c7801e 0x1bbe1b688d28d93 0x1cfa2fcc17d0bf1))))) (q (q (q (q (w 0x2a12396c3790b4a 0x194e2ce836d0ca6 0xbf4180810f0921 0x1246173800517fa) (w 0x287c08481f7182d 0x1c840ba473397fa 0x33ac0e781cd1a72 0x132419741cd800a)) (q (w 0x22b2264c0050656 0xb9c10b4721876a 0x187a3b2c36d042f 0x1da641785750d16) (w 0x1dc600283771821 0x1d923bfc0ed01ea 0xd6c69d4765876e 0x1afc586840c8f03))) (q (q (w 0x1e266fa8c228d7f 0x6b643c81ad1115 0x1e4e4558373106d 0x2ad228bc1bb0a2d) (w 0x3c45547958a4a 0xbd617a85308f3f 0x1ba40538073059d 0x188c0dc85c280e7)) (q (w 0x29e24f84950c36 0xb3e0078aaf0e79 0x1db228bc5b70a2d 0xe4401b45318bd2) (w 0x167c63c87468723 0x174c44147d58b1e 0x2b9463a87e68ba7 0x27a23ecc99b0202)))) (q (q (q (w 0x1c3c2fa892709d2 0x3a46a58de88fb7 0x352439d88d30db6 0x3a62d282e706f2) (w 0x3c3efcde50e79 0x2ac41be876e8fc3 0x1b8c069810f0e76 0x804194832f0dba)) (q (w 0x1e9c10783c5110a 0x124c43f82650f66 0x175c2808b750f9a 0x337440685c70b9a) (w 0x67c0df8a150c1e 0x37c401b8b8f027a 0xf54423888710f6 0x8063f088810b3e))) (q (q (w 0x25542638c890e5d 0x1c8c2fd88471776 0x14945bc893886fb 0x171c5a98a230756) (w 0x1fce0d2870f142a 0xda3fccc3d13dd 0x804445837d0fe6 0x58444687e11102)) (q (w 0xdf62e38e388403 0x1f7e4408c7f0fbd 0xdc1738c991529 0x140440681bf027a) (w 0x167c0b088470c1e 0x1f7c42381a516ea 0x15a443f437d86fa 0x223410087df06fa)))))))) (q (q (q (q (q (q (w 0x16cc510876c8403 0x338c63f837d8b76 0x1f8634d8b748fbf 0x5cc09e47f3908e) (w 0xe5442381f1050e 0x211c5ba803705b2 0x1fcc394852d0b1a 0x167406e41739056)) (q (w 0x24c43f880d01bb 0x157409b81850ad2 0x24e40848b4b036e 0x1ca43b083ab02e6) (w 0x1c3c3ef888b0a5a 0x2dd416c882b072a 0x38740c24093908e 0xf545a581b712fe))) (q (q (w 0xe5404d828703b2 0x211c5ba82d90d42 0x313c0918182826f 0x5ce2708d348247) (w 0x60e13e894d0631 0xdc0c181230afd 0x5cc2b181091272 0x1d8c37486fd0756)) (q (w 0x1db435c892d0eba 0x1c3c1ea8093026e 0xb64415839504aa 0x16f2049c84716ea) (w 0x28e2091c5fb097a 0x4de3ae86d30e26 0x175c27b842909bd 0x34e43d08487014a)))) (q (q (q (w 0xdc4bd8e43017a 0x8cc14381d903e2 0x22ec25486a10136 0x1ae4359876d110a) (w 0x21fc09181370d52 0x1c3c445888710f6 0x25fa04dc58f04ca 0x67c0c683ff1272)) (q (w 0xf543078605031e 0x1ae45d1876c814b 0x48c09b417385b2 0x5cc2c7870f1116) (w 0xb641ca87df0136 0x151a04dc84716ea 0x2d2c2b4897f07da 0xe6c29c412387aa))) (q (q (w 0x158c3f18175084a 0x294084810b09ee 0x21fc45d89390466 0x1aa45a5812312fe) (w 0x330c3ae83ab110a 0x15bc29685810ec2 0xb64049858f0136 0x211c4438b75072a)) (q (w 0x24e387882b07aa 0x21fc27b8dc102e9 0xb8404a80c90116 0x61c27a880d099a) (w 0x167430486050352 0x6dc254888710f6 0x171204dc76d021e 0xb8404a80c909ee))))) (q (q (q (q (w 0x1e9440684cd0f96 0x35240d4818909ea 0xf142ce86090c0a 0xb9c04d8939077e) (w 0x21ec0db813d006e 0x1f7c4458847110e 0x17d42f9876d0952 0x24e41580930b8e)) (q (w 0x26e0c7818d1271 0x24e44682010125 0x24e0498c5f1101 0x224a052cb4f006d) (w 0x1db41548c9110d6 0x70c0ea8ad30a2a 0x22042f7870f0ace 0x223404988830072))) (q (q (w 0x4f601c88808247 0x48c28d888d03aa 0x2202049c0931106 0x31b2091c093128a) (w 0x188c3128b9f0b8e 0x48c28d85650792 0x159406b81c30126 0x8bc4a040d78246)) (q (w 0x6a46b241238b3a 0x1c30486050a72 0x4ec70b89de800f 0xc1c31e871517e2) (w 0x247453b888b086e 0x21ec4408c7f0002 0x4ee04985d9110e 0x6241d284cd1301)))) (q (q (q (w 0x181425a82710796 0x287448c873b0c12 0x17641e1859d0e2a 0x60e3398b6082e7) (w 0x60c44286ab000d 0x299c354871303ee 0x2db43aa871b1246 0x4ec0b9888b0792)) (q (w 0x115c443887b0bb2 0x1e04980d71106 0x104c0ec835b067d 0x4ee747876c81af) (w 0x24a0c1cab70f11 0x238445d42018bb2 0x8ce0008880845f 0x12b47438be91439))) (q (q (w 0x17542e587150b3a 0x6ce2ec81b284ab 0x244213ec6731111 0xc1e4158879035a) (w 0x163c2d589910c3d 0x31d408b8c6a8737 0xe960df81430292 0x2b4c3b685b51a79)) (q (w 0x12a628a89b0886f 0x137e35d892f0ebd 0x2a12080c101006d 0x17cc5aa44e186da) (w 0xbcc01b449f893e 0x218465d82fe85e7 0xbfe1ef83e5051a 0x26a219ac335006d)))))) (q (q (q (w 0x8ec0ea457f8ce2 0x78e0f180368477 0xda2c0c74b006d 0xc7401b43198632) (w 0xc6e18d8036863b 0xda1c1c383006d 0xc7c01b438f871e 0xc5e18b8036863f)) (q (w 0x41a2e2c70b006d 0x3ec01b410785f2 0x40e081803681f7 0xda31ec709006d) (w 0xcdc01b4315862a 0x7a60f48036866f 0xda1d4c2f90751 0xbc401b43098612))) (q (q (w 0xe261c4803685e3 0xda1c5c38b006d 0x7c401b41eb83d6 0x7ce0f9803683e3) (w 0x7d219dc2f90675 0xc2c01b41f585f2 0xe7e1cf80368617 0xda384c99b006d)) (w 0x2b9401b470b965e 0x1d564fb80368e97 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,262462633392378466706752110620),(2,67),(3,110513871978536),(4,1130525566757953671),(5,12886237286),(7,2072663),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,7674638256168252850309),(24,139103322169537),(27,1474612),(28,1843287),(29,13423386765),(30,2150098844208105591415719610859524),(36,31435871780652443064893447),(38,16912916604),(41,309517049897758597850946093072),(47,38387305919408948052926493),(49,9408979023550479835298),(57,631423778013390785985061249224),(58,1148524019194282141),(60,8560262138234951311495),(64,1008923974744916054),(65,62871559003799854209179781),(73,106114147401768),(75,68009973429080682650394710),(77,3579096242847157231649),(78,1139528366422401110),(80,515044718053547153251739172996),(82,9002857885867223064628),(83,9298172445126060277967),(85,69827377405997),(87,1139537714083168424),(89,69823350931504),(90,68726725247027),(94,1787965339506745350),(95,11073396756),(96,963876435277455446),(103,127008694264009),(106,17046446167),(107,139092851925029),(108,9335065929974206136480),(109,70126220901799928511668391),(110,68725986893841),(111,56629010014249),(112,118209647952019),(113,14966317181),(114,35727262197876672828555502083728638084),(116,37782510923156916384628765),(119,262463237855265752723526688774),(123,67103352950395507508256809),(125,10000425012),(126,4686036002954663182401),(128,10537312308),(129,10000310324),(130,59244043621148172366184581),(131,702643465285042229),(136,1148544913740734662),(138,126455515504777),(142,468412297619251205),(143,1130522268155822230),(144,1573027),(145,69827377766466),(148,9076798001593970114721),(155,631423777755100332456842076252),(157,9335065924476580724776),(158,123709420797992),(165,37782916774057731949166664),(166,134156258173124),(171,70126183868681498664444068),(172,1035937875927834652),(173,1035929081043329193),(175,534848433545741432216198643844),(177,4362412049),(178,9335047910077265846336),(180,572025874367619093),(181,51130847731741),(182,1139531664151920805),(183,1135012671898640540),(184,127558852305022),(185,572025879267123266),(186,3911124117677995622406),(190,68725852823612),(192,53331481927712),(193,574474001996506921287833665669),(199,53332488618047),(200,1335399),(201,9408879932814342496418),(204,1135026966690889852),(205,1144037465621504206),(214,9298023796647515365416),(217,572015433302425665),(227,140204511649982),(228,468401852191678500),(229,1139537164662710374),(230,2535603289866342160697246972551174),(231,27381252195),(234,1148541614467711169),(235,16980189347),(239,1315075283132653572),(240,10773267874351486959653),(241,95119098552372),(242,1139534414273323170),(244,92919806599220),(245,11342749748),(246,123709420994624),(247,869298094323638405),(248,11611185204),(249,11074052148),(250,774711505958502453),(256,869287093569577000),(258,1148557006690754722),(263,9408879931166014644392),(264,7969898769482849108113),(265,126455515504774),(267,292768064666509353),(268,981897982155915292),(278,1148557008301637718),(279,968387732761280617),(281,117659019313192),(282,29140413980717),(283,15089914069593136472110),(284,8560257638483816398993),(285,9408852906269715587265),(294,102266460979345),(295,307041168638452088749129302044),(297,9003051563742487937157),(298,2576175536713955068366425967607874),(299,631425288912419899384035377314),(300,807170154911494033511581073480),(301,1135011022027219100),(302,1819512527936544812),(303,139101174259764),(304,441403896880578610),(305,102266259734690),(309,563017027993190445),(314,1134986279256596521),(316,77078356151918331220476061),(317,9003074084488598683816),(318,1148544913673625776),(320,140201759989950),(321,4094124054),(322,1148524018724503604),(327,123709488177287),(328,140203236114600),(329,2150190453584585937943940529537028),(330,572014334193319983),(332,628947897159993720095716720790),(334,68725651234869),(335,109962102554729),(337,1135033563357347945),(340,140203236532443),(341,32039596640536879310225412),(348,609131485068614060672138862687),(353,14610042008051426590736),(354,32038895664264827462058000),(357,869296994543485073),(359,5838708756),(361,140202833797267),(363,477900472245833618766617624668),(365,69825498677313),(369,77077212224100530763669666),(373,1013416031178530973),(376,12550823988),(377,12013690932),(378,74357940935334443680751763),(379,307041169819187842248950194204),(383,17614096554156082120668584334258864148),(385,414364154623983636),(387,1135012670489198632),(388,98417364869172),(389,103916265316404),(390,9076798001593164652694),(391,869298643609600052),(392,127008023060646),(393,6174179347),(394,134701248585780),(395,846777896022474804),(396,9002857885867223318580),(397,9002857885867223187508),(398,9002839868169239298100),(399,9002857882567748780084),(400,76471679362599595298521236),(402,1139521219596877986),(403,4058752127208035762239),(408,9408884439714182652111),(409,139103255052384),(410,12953526324),(411,12416524340),(413,105565532782645),(415,139101375791268),(416,9408852906269715611783),(417,37782510936674313209126941),(418,74357129228999522687541286),(421,138553499295951),(423,40878588668249656953003789778173624452),(426,7121289991448763343008),(427,35737684910100),(428,631407757643117854173751951514),(439,968384433152589959),(442,9408979005958091751510),(446,77078356048347633345077288),(448,307041168527758110209454997532),(449,106115557187636),(450,1071986469190164661),(451,4058752127208774164559),(452,103916399468596),(453,139100906020916),(454,259998239068387795058844565525),(455,106115557072948),(456,106115556941876),(457,9334921797192333410464),(459,12886466733),(461,68010268680561504996270120),(462,1139510223473844372),(463,139100905775156),(464,1139514621251829917),(465,124809201172684),(466,534855083855360532226795249704),(467,68725987008580),(468,9298010295745312423989),(470,6174449683),(471,32038932580268223836233732),(472,314468810091703526858204454941),(477,571992890830880815),(480,106115422822452),(481,8523595835),(488,53332488618063),(491,495453140528185385),(496,105016045478050),(499,8302007728900203085969),(500,8486511185232728072233),(502,10133946421),(512,80273342496835),(513,9113736517489580744868),(514,14942322109752514502662),(515,2535541388632694783153534759567392),(516,127008023060627),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(524,1459208065542299652),(528,1062973770632175749),(529,139103657705574),(531,9335065932723589333078),(534,140202632265839),(536,47834259169287),(537,127008023060519),(538,68723503505428),(539,626465669999509053855686197288),(540,12027736550504854511622),(542,1013430876934693071),(543,626471412470835602005341520032),(549,609136323133350497794323972231),(551,1148544912935469256),(552,1035941177416278150),(553,562985691710398481),(554,621515421257923492424256774349),(557,139101174472756),(558,68727664648261),(561,1148541614467653792),(563,9408852910117939150934),(565,114912321380484),(567,9076843046387410395302),(569,3837251556495415607313),(570,12839492374438441771036),(571,972878685790273671),(572,9039904516195933970589),(579,123315045764135049763504172),(580,572017632728326185),(582,58337607600939420448153748),(583,15503630509),(584,38387305775271218646384658),(585,15053020595190753755202),(587,923326993851793540),(588,139653010940109),(589,12684009508),(590,932334193106534532),(591,77078097834465200302645448),(592,68725651497020),(593,986377388634980484),(594,8389353532),(595,68010047283624719485788320),(596,1139534415682797773),(598,4686036001855420047430),(600,21104030036376312666483325587518111788),(602,563017030140936269),(603,314474552821518694062750154812),(607,9076811514592278274195),(609,76775349870719781284741294),(612,3910988990995329368068),(613,130302598054029),(614,68725785714714),(619,16913186940),(621,1639370193920950292),(623,9408965512754483560623),(624,563000535318700052),(626,490931946432856068),(627,9408852908468806017232),(629,563003284567588917),(631,122608365469839),(632,16040190086),(633,1787965339506868230),(636,37782326406179881922953236),(641,101553347930352102320373776),(642,8523259926),(646,139104798736604),(647,77077323035183658147897504),(651,1013428677172764817),(654,9371981941067564523700),(664,68010305569566948811145256),(665,1013431976446238880),(674,121510061416542),(675,1148538315999994006),(677,67625804152854),(679,972891882211819653),(685,999917878962077846),(688,1013428127551529110),(698,123705863176220),(699,6376087572),(700,1139538264241963181),(701,139101174374562),(702,1013430327178821792),(703,8523296588094776975529),(704,1098984423897145396),(706,2150192936718957386241499688140806),(708,436899746289295377),(709,628949711360505988119847649435),(713,20771337609746077662833545067477958688),(714,170158797841039024103484407978871717634080),(720,8523368657784785150085),(726,17114652838),(735,7969714102104635875461),(736,138553499295900),(738,2007092),(740,1044947826982265005),(744,9335178530961013309619),(745,1008898681883779112),(749,9298172442926567243900),(750,38388006918186353922916405),(752,12148039837),(754,7969898751339095310469),(757,139653077975166),(764,2535541389538946371962991991324701),(771,123709420699676),(776,17114652807),(777,562979093835259945),(778,74357239909522245437104278),(779,70125999545369695217778824),(787,1013429777288773836),(788,127008694149255),(790,9408708773487171616928),(793,129757942939812),(796,126458938441830),(798,16980549684),(800,2535563670948496279326199267049516),(803,14905446628856040955950),(807,123314344747337198137344066),(808,1139548161054662856),(809,1044903839536783413),(812,1071984270166769830),(814,12148088979),(821,1040453574143320214),(823,106115624149152),(830,64987179260194044620488852),(832,1139514613868953628),(835,58830784897094),(837,8302030241949530955840),(838,106113677393948),(839,9408708771837098868896),(840,139102583488540),(842,200118431744044),(849,88253798679875045894193189),(851,1017926228882399405),(855,13503588686185123004494),(856,16980148387),(862,69825498677277),(863,68010231742054406217244806),(865,1144045712428351662),(867,6510272532),(868,5111721884058499449252898944483468),(869,9372085499666516394080),(870,32039854998555396451901444),(887,68723839246356),(900,972883632921313332),(901,869295894763405364),(907,1148544911525879970),(909,69825498669118),(911,869298094323564692),(912,123158187999295),(918,563009333559205917),(919,77078356178955873983930530),(921,574474001885821943895133003829),(926,16912449623),(929,123705862881296),(931,139104060407996),(933,846777894210412596),(935,1112492474403037332),(938,1139514621251829812),(940,8523595798),(945,140203706269886),(946,572025876515299369),(948,68010268680582400213254172),(949,1751936540138848260),(950,981897982156013608),(951,1787965337157812228),(952,309517048606306346713332465668),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,7748447747163028619411),(957,1338799984786681399450123550998534),(958,15089760920264280948740),(959,37782842847449505214029845),(960,103912238227524),(961,1144000075715584093),(962,7416460411876467294344),(963,869298094323605652),(965,3350811),(966,7748474768760792842387),(967,3219749),(968,3252517),(969,7896071240446439505981),(970,8523409190731657109587),(971,3350821),(972,999917878962077875),(973,252559716987521837668862312452),(974,1769972931565568044),(975,139102583783488),(976,1783483730447679532),(977,77076142290422958132576416),(978,1819512527466643500),(979,1842030525603495980),(980,1176501089039917271056484411686916),(981,10773191305461307375656),(982,101167217795220),(983,139093724274708),(984,563000534983155748),(985,3350845),(986,68726725025851),(988,3252549),(989,6789194548878142374023),(990,869283245211426837),(993,3252551),(994,14905446626656480772125),(995,139103322054832),(996,69827176546369),(997,14942340130748496445506),(998,14610298737421724516418),(999,16980082875),(1000,15101141125),(1001,1040432680737775752),(1002,76473265823115179778089000),(1003,3318097),(1004,35893070856767305378277916142898135080),(1005,9408979007059281985743),(1008,9408906952763778801826),(1009,32039854985041848588976134),(1010,80273342496875),(1011,756685010740740136),(1012,32038969428721474224758790),(1016,16980435108),(1018,900800198816596040),(1020,2150192940648704214792391100874756),(1021,864771401797632064),(1022,1134987379439861884),(1023,1143994578694602878),(1024,963850593599782998),(1025,1035908187637710950),(1026,1008886589873487968),(1028,1148545462221480112),(1029,657604719426961424),(1033,1040449724912492641),(1034,54429382639636),(1040,32039854985043498058162180),(1043,990898033041580186),(1048,9076798003793396162710),(1055,1148556451766411303),(1060,9334957825989352431752),(1062,1013429776952918153),(1064,1135025313731870844),(1066,963869836059918422),(1070,8389271629),(1072,292763115857379348),(1074,123709823721632),(1076,15053020599040051101762),(1079,139103321890973),(1081,9408979015847454973984),(1086,1134992872366907445),(1097,1148538315999994054),(1107,2150098844208105591415721020260358),(1113,139103389163684),(1117,126457260343401),(1119,140200686117036),(1120,68725651243028),(1122,56628204609558),(1123,130857454805197),(1124,307041168638452088749129244700),(1125,572024227247915055),(1127,8523538485),(1129,4026966036),(1130,1144000075715223573),(1131,9335047902374241239068),(1136,15503909071),(1142,342312608973602825),(1155,53330676457501),(1157,105561505751093),(1159,4362567712),(1160,4362567709),(1162,463924093772251215),(1164,69827377741886),(1165,8523849822),(1167,68726725247044),(1168,1148524020670759074),(1170,13825794191),(1172,468430990793293846),(1173,8523849825),(1174,140203706269907),(1176,16980590812),(1177,8254898198),(1180,4161183766),(1182,9261310487120478986302),(1183,9408839395470833500310),(1184,69827377725500),(1186,1040471),(1187,126456656355462),(1189,609133602681357510002217107588),(1191,56629211340841),(1192,127007083225214),(1193,17114833116),(1194,1148557007965921461),(1195,8560302678878136615108),(1196,119303454769224),(1198,1130504673687797908),(1199,1139544861311574212),(1201,8523368657784919367830),(1202,563009333223759925),(1204,1148557009576886460),(1205,999917878962151559),(1206,69827176415297),(1209,869296994543542434),(1210,833251697265803292),(1211,963850594338021462),(1212,1071986468787331217),(1213,3557064724),(1214,16980345020),(1215,101709120962600),(1216,262470492037476332793191841836),(1217,1148557006153883817),(1218,950360688592978068),(1219,75566055071188231870718099),(1220,7933005284632488460420),(1221,69822545518633),(1223,1139548159443738805),(1225,4685941425713019625513),(1226,1139511872942538909),(1227,1148557009174143191),(1228,563003284634443793),(1231,139101979771037),(1233,963858837386477632),(1234,8560158546095726952584),(1235,88521222914112),(1238,139104194724048),(1239,1139534415481462938),(1241,963863238788849750),(1242,4563820564),(1243,1013428677844263047),(1244,9335151500565344010402),(1245,8302007725051375820960),(1246,16980344955),(1248,11073396765),(1249,7416460413525734768776),(1250,1139516820946288797),(1251,563017030140600349),(1252,7933005263191206428817),(1254,1099005867595538637),(1255,1071984268421759057),(1256,69823350849574),(1257,7121289990348647751840),(1258,7969822190145429897349),(1259,8560262140434176311432),(1260,50581561843732),(1261,4362485798),(1262,53332622934081),(1263,274854729019115366590001463342),(1265,12684369985),(1266,69823350833184),(1269,56630687735849),(1270,1071984268623077543),(1272,144297005627674729323015748231728120111110),(1273,626468995062089370050976153762),(1274,95668719894569),(1276,69827377741889),(1278,4026966052),(1279,4095636594410358423596),(1280,1108012517094449353),(1281,57181517258799),(1282,4161183782),(1283,9002880403865561612461),(1285,6789108966739917545608),(1286,53332488618049),(1287,95668787273862),(1288,74357719601440902301991080),(1289,53330676531248),(1290,53332622442525),(1292,9002857885867424587923),(1294,69827377856604),(1295,69823350874150),(1296,140204712845519),(1297,53331817308189),(1298,8523235366),(1299,8523259942),(1300,11208220725),(1301,6174572595),(1302,15503483004),(1303,130857454665901),(1304,11207893057),(1306,1071984268556165296),(1307,114905475416096),(1309,35738154770449),(1310,50581091942420),(1311,69825498677280),(1312,10133946406),(1313,74357940935341591244529842),(1314,56628405936150),(1316,32947139699609123953328172),(1317,9999974468),(1318,123709957939393),(1319,7121298999747529801761),(1320,495453140528119846),(1321,68726725246996),(1324,936835043887792261),(1325,68725651431484),(1326,68725651308604),(1327,139103792021668),(1328,37386952409108),(1330,5839003686),(1331,69825297104934),(1332,53331817504841),(1333,1143983581094977623),(1335,122602056810528),(1336,6789217066326187851933),(1337,4362387478),(1338,1148557009711120574),(1340,3557081110),(1341,69823350931488),(1342,139652338819167),(1343,4362469408),(1344,9076770979996205047831),(1345,134155922415812),(1348,139101979844796),(1349,9371909852130196578344),(1350,117660629925952),(1352,4362510374),(1353,9335151509363181977757),(1355,1144000075715813441),(1356,8523620374),(1357,106115624304809),(1360,828761849185075333),(1361,4362567728),(1362,9076870068535266394247),(1364,68727664451613),(1365,130857454641328),(1366,609138438975003871660595593416),(1368,68724979900436),(1369,77077544288009656045191330),(1372,631407757753825344061393076372),(1374,869298643609600157),(1375,127007486189734),(1377,103912372674652),(1379,69823350833181),(1380,10133970997),(1382,35738288988177),(1383,905329640121639074),(1384,414376251131240519),(1385,1013428677844263072),(1386,8302021240249377882269),(1388,17114652711),(1389,972878685320429701),(1390,9003056067342048198805),(1391,127007083225174),(1392,1148557008301424797),(1393,69827377463325),(1395,126457259827241),(1396,1139511872942481555),(1397,16980590780),(1399,9076843046387410083975),(1400,9408911461310067622054),(1401,1022420481855627428),(1402,1022418282630906004),(1403,9371914372227129131110),(1404,9408965512751396298927),(1405,972865490374549513),(1409,8707800057628622971040),(1411,127008023036070),(1412,3837283095438514528273),(1413,8486403073003550941265),(1414,1013431426018943123),(1416,130855844028592),(1418,9335151509363249086587),(1419,702640713217089569),(1420,9408947493955041632418),(1422,7969930299079227113617),(1423,4095645602710534299716),(1424,70126220825214540153864254),(1426,1076479072627450006),(1427,69827377872958),(1428,9408947485158747242658),(1429,9298194926832661831741),(1430,1148555360443547711),(1433,69823350874141),(1434,572024227046481959),(1435,1148557009710751906),(1437,9408979023552426016954),(1438,77078356160953570572337314),(1441,1148541614803321039),(1442,8389140509),(1443,4362510365),(1445,9408708773486836072605),(1446,12012994582),(1448,270245117183557637),(1451,6510305312),(1452,1139544861647282376),(1454,59929558360084),(1458,468430992672604201),(1459,69825498669088),(1460,1148557008100319422),(1461,16980402364),(1462,8523726945),(1463,140202833731774),(1464,9408812373322977894601),(1465,981897982156210240),(1466,9408839394919600980130),(1467,572025878461538351),(1473,16912310332),(1474,309517654212963832241597022236),(1475,1148544912062988454),(1476,8389484636),(1477,68726054076475),(1478,68725651243067),(1479,68725651234845),(1480,9408965508355497582782),(1482,8560302678878136598664),(1483,69825296998447),(1484,50581695938580),(1488,468430990793490473),(1489,13758963888),(1491,114905475432480),(1492,68725651152941),(1493,68725651284027),(1495,1148556459484610662),(1496,3837386691975785865248),(1498,4094124070),(1499,12818202662),(1500,1148545463832150192),(1502,17046528094),(1504,123709957939360),(1505,140203236507838),(1506,130857387614409),(1507,1148544913740849353),(1509,108312969494662),(1510,68723839295520),(1511,468396903785209861),(1512,69827377766462),(1513,21103644601263457654040081686669410348),(1515,9408947493956987895931),(1518,69826370846779),(1519,1148557009711014095),(1521,9408978994413287415970),(1522,8043748802220925706402),(1524,32947139699609123953328189),(1525,8707876633667238756512),(1526,14905446628855839596585),(1527,981902380337037398),(1528,68725584355400),(1529,9335151509363249086651),(1530,262471096943135026072648826886),(1531,468430988847120392),(1532,1819515279198765102),(1534,69823350874134),(1536,1139531664151920802),(1537,122408425186410819356295234),(1538,1071986467445186736),(1539,68725987065888),(1540,563003284902903825),(1541,563003286043754525),(1542,106115355779234),(1548,224307687555116),(1552,74357498236005667501834374),(1554,468430989316923428),(1555,8191327264457340993574),(1556,69823657410009289765077124),(1557,69827377872990),(1558,66498484090639526938181777),(1559,1148555360443285679),(1560,3837359659931050475552),(1561,1144000075715321916),(1565,56629211316271),(1566,468430992672440327),(1567,8560262141533687955592),(1568,69825901010985),(1570,53331616145440),(1572,53332622835729),(1573,571993587560425658023180025988),(1574,1076486768202145926),(1577,1013428127551529120),(1580,7969898769482647863429),(1581,1013431426018992285),(1582,1148544911525945506),(1583,794711),(1584,1044941228771451043),(1585,127556503502957),(1586,140202833797265),(1587,130857387532464),(1588,106115020243101),(1591,1144032512986611838),(1592,134156258173092),(1593,98966516703367),(1594,972878685320413319),(1595,1148557008704381135),(1597,135805256892580),(1598,53332488675408),(1599,139102583586856),(1600,2150098845719558045365482201071620),(1601,6678478045741919027240),(1603,10810269458237556883522),(1604,1008928926910218396),(1605,1062977070509400240),(1606,563000535318634528),(1607,139104999809181),(1610,869298094323605664),(1611,70126220906306276448305288),(1612,140204712665261),(1613,1013431976714764481),(1614,8389402691),(1616,797212457570738214),(1617,1148538315932745878),(1618,140202632265903),(1619,139103792021700),(1622,53332488675357),(1623,972885833756622981),(1624,17114833084),(1625,2550317075),(1626,1013431976714756297),(1627,828761848581095571),(1628,14905446628854698606621),(1631,9408884439714182586569),(1632,103366241099924),(1633,140204511650014),(1634,981890832444645522),(1636,8302025743848535490655),(1637,8523368657784918950023),(1638,140204712566941),(1640,9076770979996205965462),(1641,9076811514592278274198),(1642,1139540462862344349),(1643,139102986444957),(1646,68725986926624),(1648,139103322087612),(1650,77077322904563873509294228),(1651,562985691710398496),(1653,67076786634805),(1654,8302034753246813757597),(1655,9076798002144061571207),(1657,436884902144081949),(1658,6510092336),(1660,572025878662881333),(1662,1148545462288638128),(1663,572025878663061569),(1664,4990042282019735149658621567631494),(1665,572010485164662857),(1666,126455716831366),(1669,1108004270018969747),(1671,53330676531260),(1672,68727664689229),(1674,4381532850872712662539311218983007),(1676,8389492827),(1678,619028357324096069213833412762),(1679,140203236450505),(1680,1918587496001439842308),(1681,309517049787010571166598676524),(1682,4021867631414518071340),(1683,5839044630),(1684,8560172045896539406396),(1685,589329584920792348176835461254),(1686,20771337597365468528672608820727742493),(1687,468400752277233669),(1690,130855843791021),(1691,626471413061253001856599474333),(1692,1842008535035191302),(1693,68725986852924),(1696,170161456337575601869779096912309474443270),(1697,53332622778385),(1698,67707741933633083905573009),(1699,1013431976379072662),(1700,563000534513369133),(1701,47834259144711),(1702,16912310364),(1703,1765472083670319150),(1704,129757941899301),(1705,69825498185757),(1706,7969862727490079981701),(1707,35738289086493),(1708,68723839320093),(1709,10939777126),(1710,103912372183072),(1711,139101979811997),(1712,1144000075715584033),(1713,1013406682913554568),(1715,1148557009576632508),(1717,1148557008301646014),(1719,617050326306177060),(1720,112163609419941),(1722,7969961814929628725395),(1723,140204712976574),(1725,140200484135007),(1726,139650796069038),(1727,869299194305052829),(1728,9261373532570748764310),(1729,631423777755100336306609701014),(1730,1013416031782633648),(1731,77077322904561673680732317),(1732,1139538264174731440),(1735,1148555359436914878),(1736,68723839246372),(1737,123709958062225),(1738,1148553159809417339),(1739,9297861653862831333392),(1740,292763115857453076),(1741,85771571437601),(1742,8523137046),(1743,26296571781038489540403204),(1745,9408852905719624155286),(1746,1013431975707672733),(1748,999917878961823879),(1749,999917878961578119),(1751,7121271971552024608925),(1752,28412966863745717153005589),(1753,53332622811168),(1757,127007083225192),(1758,6789163017631221293095),(1760,262470492037476332792856092678),(1763,122604069830694),(1764,869298094524989473),(1765,1008926177124515936),(1766,1139541563179376841),(1767,1148541061422694496),(1768,137997232881729),(1769,563003286044024861),(1771,495453140527947798),(1772,12818505781),(1774,69825901010991),(1775,76473561164705936614850716),(1776,1013430876867526849),(1779,76775497453693314849685697),(1780,163426221028544491710826299398),(1782,1918587497101152796676),(1783,3557105669),(1784,8389042205),(1785,572025876515258397),(1788,56628070391816),(1789,35737685082141),(1790,123708548628676),(1792,2576128482901506729126833940480006),(1793,2398355985748044619813),(1794,37782326469235775942262856),(1795,68725987065921),(1797,9076901588234025877654),(1801,1148557006153965730),(1802,9076870068535266394151),(1804,69825297096763),(1805,68725986967572),(1806,9999654948),(1808,936854835097075848),(1809,1148557008435798206),(1811,122106119944511073196294188),(1813,2576175541549621358745259415650348),(1815,53331682918429),(1817,3837197511650619736100),(1818,69825498677328),(1819,1148555359906750654),(1820,6510329885),(1821,17114652870),(1822,106114214813768),(1823,10134478898),(1824,139101711401124),(1825,68723436593188),(1828,4501275802401721557015),(1831,9408979015856448610466),(1832,851279296895164548),(1833,4161232934),(1834,69823350931485),(1835,5131964671117675326400601003270280),(1836,2150098845719447346883892655210500),(1840,262463237744544753136515039236),(1841,896276805966422054),(1842,1035937878343753792),(1845,1144040762612105321),(1847,1035951070872674400),(1848,1144040760464621673),(1850,14905541226988472623148),(1851,1144006668691431464),(1852,112163609419913),(1855,58830784634918),(1856,292768064733552672),(1857,1148553161353314526),(1858,6510092348),(1859,68727664812092),(1861,4501284810151336230941),(1862,200118431686700),(1863,16980386011),(1865,860284847150874779),(1867,68010121102126211715899494),(1868,1139530566855147724),(1869,8486484173537817460935),(1872,1148557009174118615),(1873,900801843922632732),(1874,1008885487811174433),(1876,9298122869237550063666),(1877,9298059818841827352626),(1878,4026966045),(1881,134155922415817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda3c4caa1006d 0x2bd401b47df95e6 0x96e17c825a8fe7 0xda190c321006d) (w 0x255401b480f996e 0x20ce55c8036905b 0xda316c62d006d 0x320c01b484597c6)) (q (w 0x1e1e3c380369097 0xda429ccc1006d 0x123401b4857992a 0x21664c78036891b) (w 0xda070c0e1006d 0x209c01b486b999a 0x1de63bc8036904f 0xda32ec65d006d))) (q (q (w 0x35d401b486d90de 0x21c617c8c7290df 0xda43bcc59006d 0x339401b46cb8d96) (w 0xb8e17180369113 0xda447cc69006d 0x1a3c01b47858f0a 0xbae17580368d1f)) (q (w 0xda3a7c74f006d 0x1eb401b48919306 0x225653880368f5b 0xda201c403006d) (w 0x286401b4897932a 0x226e57480369133 0x9ea102c205006d 0x212401b427b85f2)))) (q (q (q (w 0x5b60b680369093 0xda44ecc01006d 0xbe433e471f8e3e 0x227e17c8e508cfb) (w 0xda2f0c5e1006d 0x108401b4105820a 0x1a9e35380368843 0x14721cec39d006d)) (q (w 0xbe4057451d85f2 0xbe61c28036815f 0xda026c04d006d 0x261401b438592ba) (w 0x25e04b80369143 0xda1c9c393006d 0x215401b409d813a 0x306060803690ab))) (q (q (w 0xda0f7c1ef006d 0x123c01b48a3959e 0x230e5038036891f 0xda3ecc7d9006d) (w 0x159c24f40378afe 0x181c57185ea893f 0x42c0ee87708aff 0x24e450288d312f6)) (q (w 0x230e46188be919b 0x146c468c6790905 0x23fe14888e891ef 0xc820f2c85f03c9) (w 0x244e07380f3066a 0x80c2f58c7711d1 0x43c195832d0792 0x23640ba853b0dc6))))) (q (q (q (q (w 0x163c21384cf03ca 0x181c42f891311d6 0x18ac12941e58b72 0x244e0ec833e84a7) (w 0x18f422d8335087d 0x245e0f2897c887f 0xd6c1cc8ead0c0d 0x217c0f2843f122e)) (q (w 0xe442bf41e58386 0x17ac04b878706b6 0x79426b885f0d1e 0x13746a0443f8386) (w 0x24641ad810b021e 0xeac1ff89390ea6 0x17ac38a866f05ba 0x10fc1738ea91b0e))) (q (q (w 0x22f442f88eb0672 0x10fe0e181e509ae 0x12321e0c3c112e5 0xe4404b8827066a) (w 0x19a45848537119a 0x13d429088d91032 0x24642e38ced149a 0x163c2d586070792)) (q (w 0x70c0f284d711d6 0x292204bc43f1102 0x1cec13888bd11d6 0x287438a875309ba) (w 0x135c48c85df012e 0x87405c448d83ca 0xca40ca818d0176 0x344425c86e30656)))) (q (q (q (w 0x10fc440848d10ba 0x1aa44bc88191232 0x287434987150ea6 0xf240f284d7012e) (w 0x2e619a83f8812f 0x18ac31b81f1117e 0x17ac0e184130b8a 0x222205dc693012e)) (q (w 0x2ec2a0819581ce 0x2ed45c281fd11d2 0x9241258b8f06ca 0x79426b885f07aa) (w 0x25c2f5843f1102 0x3c4730424986b6 0x2ec29c85410a56 0x22f447583d50006))) (q (q (w 0x7e4138824906b6 0x10fc44081fd11d2 0x9263bf88cc8177 0x22040f284d70176) (w 0x14ea05dc8eb087e 0x281419486e3032a 0x25c2f5885f0176 0x1dfc44440bb86b6)) (q (w 0x294c05a80e70652 0x135c42f88eb0176 0x17ac21f888103ca 0x222205dc35b012e) (w 0x23ac12481958202 0xd6c04b85eb10be 0x135c05d85ab0c0e 0x92621f888103ca)))))) (q (q (q (q (q (w 0x181c1248a050329 0x217c1ad80bb0b56 0x25c2f581e509ae 0x70c42f82848177) (w 0x1cea124c0970bd6 0x73c38c8b8b0a6a 0x184c0fd87771cc2 0x37c46980f501da)) (q (w 0x652125c2e7140a 0x6562d586070722 0x23ac05d824b0491 0x22040f284d7117a) (w 0x317447440bb887e 0x652125c85f03fa 0x17ac0f284d710be 0x71c4744195812e))) (q (q (w 0x1b74389832d03fa 0x79426b81950e76 0x25c2f5843f1102 0x1b920cac0bb0756) (w 0x34e439d81cf0a6a 0x39840fd81fd0e32 0x3d40768613065a 0x23ac0ca82e711a6)) (q (w 0x22040f284d7117a 0x92c4404195887e 0x6541ad83fb087e 0x17ac0e180bb0756) (w 0xb9c19a4097812e 0xd6c1fc8097065a 0x2ec1d581c3032a 0xff4650813e812f)))) (q (q (q (w 0xefc1e287a4832b 0x42c04b424b8eea 0x12346f7824a891b 0xc8c1248613021e) (w 0x10fc44080bb012e 0x79426b88bd11d6 0x3d45a88304812f 0x6340c589188177)) (q (w 0x1b5c25d863283cb 0x1407442498d32 0xbc41c4831e81d3 0xc8e3f98634860b) (w 0x2f921c4c7151c55 0x27a21fc5af0b6a 0x6fc1c784cb0842 0x1c7c02187f3036e))) (q (q (w 0x7cc43b8087083e 0x6fc1424043866a 0x1ca42f9875c813f 0x3c39e44218e1e) (w 0x10943248c26891b 0x1b9c37b831c8973 0x132e2f7850e8977 0x13e65298b5d09f1)) (q (w 0x2dca287c1af1811 0x14d64278be5187e 0x2e841d5842d07ad 0x61c0c4832a885b) (w 0x7ec087832c830f 0x75425e8c9a8313 0x19e431741d58bde 0x5022bfc41b0d32))))) (q (q (q (q (w 0x1a3e03e85690232 0x1f2a39ec36b07bd 0x183c30484fd0b9a 0x183c28088188ebb) (w 0x27f2413c19f037e 0xebe07a8d0f075e 0x1b3a43bc1eb0f75 0x23121f0ca7507c2)) (q (w 0xc72444c88105ca 0x40418d48c583b2 0x7c438f4917873e 0x1dfc4bd491d917e) (w 0x220447587b1140a 0x39843b88b8c9247 0x77450289390216 0x22f447588811246))) (q (q (w 0x9941d5885f00ea 0x1c641a34771917e 0x9dc1ff434786ca 0x22fc3b8858f030a) (w 0x32644774277923a 0x3aa213bc8bf04ee 0xd1a3b8c2e71932 0x384c73088ef029e)) (q (w 0x7e408587e903ba 0x220450289390312 0xeac45e885f11d6 0x1e8c17388bf04ca) (w 0x217c48e8277106e 0x220433288fe829f 0x233470988ee84ef 0xeac42f88eb1102)))) (q (q (q (w 0xb444d9823c868f 0x76450281f7068e 0xeac3b8897b01f2 0x18b40a780e7117e) (w 0xe543b8414f90be 0x22fc1e7814f061e 0xa6c502414f90be 0x53c337429b852e)) (q (w 0x4240ca42d191e2 0x234c0fe80e714f2 0x31741ad827711d2 0x217c1fe83f9059a) (w 0xb444788881029e 0x53e478885f0c5a 0x4fc0a281c10ad9 0xcac40c810900ee))) (q (q (w 0xbcc40083b502c6 0xc6c44081f305ca 0x115c2e28853062e 0x358c0548426832b) (w 0xf8c40c82b312fa 0xf8a054c3b502c6 0xb941da83291b7a 0x17140f5807b0632)) (q (w 0x40441b81a310aa 0x29f40404277832a 0x1dc0548cb111ce 0x20dc0d181631032) (w 0x1e4c47782771102 0xf540ca810110aa 0x6cc47340a986b6 0x23ac10287c711e2))))))) (q (q (q (q (q (q (w 0x20020cac8bd10be 0x20c09f80c700b6 0x1e4c08081b51132 0x147c045819511de) (w 0x171415982c11032 0x2a446c835b07aa 0x22c08081488107 0x68c4ac8819106e)) (q (w 0x23640cf81ab034e 0x9de0548a7f032b 0x2124080879311dd 0xd6c429865d1366) (w 0x2204041827685a3 0xf5405488d905a2 0x4fc08088368107 0x20c487819f0346))) (q (q (w 0x2a8a054c65d1366 0x46c030823d0566 0x7ac32e89b30152 0x358c47340a98106) (w 0xf7c40c82b30356 0x1541da8a3b07ba 0x2b64474405580b6 0x23c41728889065a)) (q (w 0xb94084832b076e 0x220402a8855063a 0x16e2e280830152 0x16b447780fd11e1) (w 0xf7c41b8195073e 0xed445e88eb1222 0x7cc40082f30636 0x15442a85c500b6)))) (q (q (q (w 0x7f447481f70106 0x42419780a91102 0xbcc4624055876a 0x4fc0348977044e) (w 0x46e041890e80b7 0x12dc49e865111dd 0xf6433685ad11e2 0x7dc0fe822b11d2)) (q (w 0x19a418e805b03b2 0x22c4bb88d905e6 0x22f4475813f00d2 0x20c05488810b8a) (w 0x20da02ac055033e 0x154080805b8346 0x69c40c40558236 0x15608d80550107))) (q (q (w 0x167c0d28a3f029d 0x239c6a28101106e 0x15445581bf012e 0x42454c814e8153) (w 0x25c47381bf0152 0x4fa054c0551156 0x31d42b6807d1c7e 0xbcc38f81f31002)) (q (w 0x4042c0839105ca 0x22ac0a780970b8a 0x2fa439d411b80aa 0x2744778715143a) (w 0x17542e5860f09fe 0x20dc040859f035e 0x27647388bd11d6 0x2a440c80970236))))) (q (q (q (q (w 0x46e02a88ab029e 0x2a440c80970139 0x154455811b036e 0x1cdc1bd8a48813b) (w 0x23bc70286db0e76 0x175c46c84ff040a 0x204413860f16ae 0x20dc2cf809d11e2)) (q (w 0x206408d819f036e 0x22ac04b88e70152 0x22f442f88eb00aa 0x2f3c0ed824a80ab) (w 0x27617388d305fa 0x2064309806d0495 0xacc17088ef1bf2 0x2741ad83fb1962))) (q (q (w 0x37c53c81890216 0x22f447581fd0cca 0x1a4c13d406d85ce 0x1ba4389835b0e72) (w 0x35dc71b83fb11de 0x1b44748c5d0d66 0x23fa036c88110be 0x1b41d583cf01be)) (q (w 0xa140a783391102 0xa42036c74d10be 0x1c4c4e3409d879e 0x2746bb8e3711de) (w 0xcd402a409d8d66 0x20dc4d1809d0153 0x276455806d036e 0x1fa40ed81dd0495)))) (q (q (q (w 0x29e40c483c50216 0x7f405482e701be 0x22f4475809d11d2 0x22ac03681b7106e) (w 0x217c38b409d9102 0x1a5c39688ee8237 0x268c33d86cf0d26 0x30416e81b7106e)) (q (w 0x126c54d414f9156 0x56c0ab88bf03b2 0x30416e83390cf6 0x2740a786bb0236) (w 0x17e2036c8ab00da 0x6b441586090b9e 0x103204ec8811106 0x306242847b00fa))) (q (q (w 0x1be4394857f1b95 0x53e38987368237 0x222a0abc9210ebd 0x20ac0d8887b013a) (w 0x222c2d2888310f2 0x222a04ec5fb02c2 0x12c3bb415b9236 0x6be4958092832b)) (q (w 0x1c6a13bce851105 0x29243b98c0316ee 0x1a5468187eb0fda 0x17641e1427b8e6a) (w 0x9ee138827a85a3 0xd1e43d88870365 0x67c53d4395911a 0x159c747835b086e)))))) (q (q (q (q (q (w 0x22041a3888312fa 0xf664fc848d1116 0x187c56985150a61 0xfee0e185671bc2) (w 0x22ec119803102b5 0xf6443c80070c76 0x11ee35e882a82b7 0x222c34b8cd50faa)) (q (w 0x21e443d888702e6 0x12d419e827a8a63 0x2464743859d143a 0x14c4441427b8e2a) (w 0x222a0adc3d902b6 0x21e444689531c0e 0x2cf21ecc15b0126 0x31fc383870f0bde))) (q (q (w 0x159c30d44b5908e 0x1db22b6c5ef0a2a 0x1c3c2b3849f1686 0x15b42f7863b196a) (w 0x260469184a08adb 0x56c2b6888c8943 0x220c09e83d91106 0xa9444e413d87b2)) (q (w 0x27346c489ad015e 0x2be383862b0cda 0x1acc15488c70ed9 0xe444088e10cda) (w 0xfec4fc887882b7 0x4ea1ecc0391102 0x23841ec888b015e 0x221442380391102)))) (q (q (q (w 0x6cc29840af827a 0x21ec44380af1106 0x222c7038882815f 0x24c4a9815b10f2) (w 0x4f444280af111a 0x4ee13389fc815f 0x194c1d38db11c35 0x149c01c8883013a)) (q (w 0x21e44408c7f091a 0x223473b8b26813b 0x4f6354888b0d66 0x287439b8bd71119) (w 0x14c634982f887b3 0x2844153865307b2 0x171c43c813d0cae 0x1674388862b015e))) (q (q (w 0x80605782011116 0x22321ecc5d9015d 0x254c44645818d66 0x80605782010bb2) (w 0x179c1e489df164d 0x169c50782890b9f 0x22343b68a1d0ade 0x1a5c0ad86991116)) (q (w 0x2bc43d88870d26 0x2a9410088830c76 0x18ac32b8655088e 0x1041a7415b8e22) (w 0x19540ad862f0c62 0x22320adc7110c56 0x283c1538767144e 0x7dc0ad86e90b8a))))) (q (q (q (q (w 0x2bc2e38aa50cae 0x2c9a0adc7110c56 0x56c1a7c6a90792 0x26f43e444479116) (w 0x21e225ac4b5111a 0x80444184b50062 0x1604223815b0d52 0x222a0adc66d02b6)) (q (w 0xf2c5938753137a 0x8060ad88850d5a 0xf2e20a84fd08c1 0x1eba223ce8107bd) (w 0x12d60798dfb0dc6 0x156430d84551d35 0x143439285670df6 0x1a5c1ec88831262))) (q (q (w 0x56c22b80af0b8e 0x25040dc81ac87b3 0x159c1fd839b0c3e 0xf6444580af0b8e) (w 0x1dd47138d208737 0x11a429581670046 0x105427e8d110302 0x10bc13881751492)) (q (w 0x16747438255143a 0x1c5433185cb0baa 0x59c1cd888282cf 0x221c10083d91116) (w 0x56c44280af10f6 0x1b643e0825882cf 0x8065ee87530f3a 0x171c2ec8cb51105)))) (q (q (q (w 0x59e0b3887f015e 0x120424289cd17c9 0x1bfc37686350066 0x211c33c841f0a5a) (w 0x110c08c855a84ab 0x211c2978255081e 0xc7a12ac0af0b8e 0x1ca42c68177169a)) (q (w 0x7cc08280990eda 0x107c05785c70b8a 0x4245b880ff1272 0x24fc08b87e7010e) (w 0x171c1da870f19de 0x22340498879015e 0xc7a04cc25502ce 0xf7c195835b05ca))) (q (q (w 0x1cf42e281f30206 0xed404c882b0346 0x24c43c81170fce 0x24fc084870f19de) (w 0x171c0b3888d04aa 0x292204cc569015e 0x1ec40be826f14d2 0x221c1b6896514b6)) (q (w 0x21fc445859d10f6 0x5de0d58594820b 0x167443d88870b9a 0x956445809310f2) (w 0x14ac21780231a41 0xf2c1a184690a82 0x122c20a8a6909fa 0x41412a82598b3a)))))))) (q (q (q (q (q (q (q (w 0x2bc43d888b0cc6 0x24c43c815b110a 0x254c04c887f02ce 0x2bc2eb8167111a) (w 0x2642b688828133 0x56c4428167111a 0x2bc01c85d28133 0x230204cc0991102)) (q (w 0x2642c7882b06e6 0x10541e484b0815f 0xdec55885410a52 0x21e404987150e76) (w 0x21ec4438a53015e 0x21fc41580990b1e 0x31d40f9808e815f 0x1c7c0e183a50292))) (q (q (w 0xd6c1b981ad12fe 0x39c4158df10e62 0xe444080af0ace 0x24c5a28878815f) (w 0x2642c780af1282 0x159c26540af9056 0x35ac1d583df033e 0x2232082c0391102)) (q (w 0x16bc3b681051caa 0x2bc44580990b6a 0xc444041059056 0x49c052415b8072) (w 0x2c9426587e70e06 0x25ac4cb82d30fb6 0x4a2052c5ed0ace 0x1b4c37886fb09d2)))) (q (q (q (w 0x27941598aeb0d2e 0x1db42f6819f0c32 0x220404c85b50b5e 0x2642d784370072) (w 0x223401c88810ace 0x4141ad836b014a 0x16bc3b6815b10f2 0x2bc44587070b6a)) (q (w 0x26441580391102 0x21ec44380fc814b 0x2642dc888b10fe 0x7cc18f40af814a) (w 0x2bc265888c820b 0x6e401c88810ace 0x2942db85b10eda 0x1140ba40af8132))) (q (q (w 0x221c073884b02b7 0x14a420a8c8682cf 0x1f620d6c02d03be 0x21e4447897f05e6) (w 0x22143ca81cc84ab 0x5d405e87a11bba 0x2642c7887b110e 0x24e20e6c715099e)) (q (w 0xf24027ca05009e 0x159c12a8365039a 0x220450e835b04e2 0x6f438a80390e76) (w 0x1db405788790126 0x16e42db85b11116 0x21fc04c858f014a 0x2be0b98092814b))))) (q (q (q (q (w 0x6be05281af1105 0x13841738d49075d 0x1e5c60c41bd86da 0x1ec4534896503be) (w 0x3d41b68e870db6 0x1b746a441cd89c2 0x21e41b68e87039a 0x21fc04c858f035e)) (q (w 0x9da0d7c0a51106 0x3843f341cd814a 0x7cc5568aa50b06 0x2a0c31a813d0b7a) (w 0x264398834b0cda 0x18ac0d785c5014a 0xec26086c8827b 0x2a2c04e42558b82))) (q (q (w 0x4f433687110e1a 0x4040e6835b04aa 0x162440681b507aa 0x220c2c7887f035e) (w 0x29404c87310b82 0x17342eb8176813b 0x221c2eb8259027b 0x22ec703858f10f6)) (q (w 0x6bc04c809d110a 0x276052888310fe 0x221c04e80af10f1 0x276052888310f6) (w 0x2be04e886b1115 0x2bac34b84df0ea9 0x20ac0d8860f09ea 0x2642c78847015e)))) (q (q (q (w 0x222c39180a51106 0x27424688810e1e 0x2be3a6809310f2 0x21e4079836b13b1) (w 0x20aa049c74d0126 0x163c057809306fa 0x1234440888b0132 0x2f40ba4093813a)) (q (w 0x5de2c78e34815f 0x24c44680a51106 0x15ec36941af8132 0x6bc27a81b310f2) (w 0x21ec42388870d52 0x220c04e888b0d2e 0x6be049888d014a 0x1b6436d8ad10c95))) (q (q (w 0x6bc0bb85d90ea2 0x294441858f045e 0x1db4470888510fe 0x222c04c85b30b76) (w 0x223404e848d1102 0x340c0d641778126 0x27641368a230a82 0x5dc41580f3147a)) (q (w 0x2642c7887b110e 0x223443f80a51106 0x163c23d41778126 0x223405288830132) (w 0x6dc19041ad8126 0xe5443c897f035f 0x340c0bb8167108e 0x24c44680a51106)))))) (q (q (q (q (q (w 0x2640d6858f10fe 0x812049c09d1116 0x211c41585c1168e 0x22342fd80930132) (w 0x4143f3409d868e 0x1db4685879912d6 0xe7c387856917ca 0x211c63f85b30b76)) (q (w 0x4042e280930132 0x1734524814a814b 0x2944458cdd191a 0x221c2e384d30c02) (w 0x115c04c858f10f6 0x2741a3888d0126 0x283404c858f13ba 0x194a052c0990b1e))) (q (q (w 0x2204119848d0cc2 0x16ec5f24105814a 0x2b2444585470ab6 0x211c44381bd0ad2) (w 0x223404980990b1e 0x414052809d068e 0x2642c789dd0b8e 0x296525831e813b)) (q (w 0x24c04e800710f1 0x27401c8882813b 0x16dc2d8876c820b 0x52e04e88830132) (w 0x158408b854f0fcd 0x10fc3b681678a0e 0x26442385b50b5e 0x274441828f0aca)))) (q (q (q (w 0x5de04981051102 0x5dc0498007060d 0x52c5f28166800f 0xa3c00385b70b62) (w 0x220c08288810aca 0x211c04c8093013a 0xe8c28880da800f 0x2e1c5e385f50dfe)) (q (w 0x11042b4820f1126 0x137c1d040938ce6 0x266288869d133e 0x27629f86e31bf5) (w 0x36e018800f012d 0xcfa082c339000d 0x177c5fa414b8826 0xcbc3ac86e303f6))) (q (q (w 0xabc1e941678656 0x14173877a82ef 0x15640978562835b 0xf1c59a8a04825f) (w 0x83e2a3815c839b 0x5ca117c1a90c11 0xd6c3ef4233800a 0x9de622875c84b3)) (q (w 0x652183c66d1771 0x65623484610046 0x1184011804b1a41 0x1674529404b88d2) (w 0xd1e1db85dc8687 0x9e639782791911 0x21021a5c3391349 0x23c21bec59d0b3e))))) (q (q (q (q (w 0x194c45b4395801e 0xe8e20f8c968737 0x1da20c2c2550309 0x70c6aa42558ace) (w 0xde439d43a58ace 0x159c1f343cb8b1e 0xf9e0f5800687b3 0x24c204ec0f30139)) (q (w 0x22ac11688f11ba2 0x16e402d43fb81b6 0x36c45583fb00b7 0xacc4f243fb8b8e) (w 0x36c53d88aa886f 0x11561ad822d11e2 0x115428a83fb0c41 0x2fac126808287f7))) (q (q (w 0x1c9439383fb17de 0x36c455885f1262 0x115402d84550d2e 0x357202dc0db1156) (w 0x36c455805b033e 0x1d4a02dc22d11e2 0xef421b86d30d52 0x1c4c41b850b0346)) (q (w 0x25f457585b9084e 0x8b434b88f100b6 0x22aa02dc0db1156 0x91c00340838152) (w 0x8b64a088fa8347 0x1c3c39d8713185d 0x2484187835b0b56 0xe4441c8011071e)))) (q (q (q (w 0x7cc38f4247809a 0x91e081824707f7 0x91c213c45b07f5 0x40c21342478206) (w 0xfee08183fa884f 0xe4421bcae31071 0x109c02683fb06b6 0x91e054824711f6)) (q (w 0xfee2f788330ec1 0x1cfc34985c50c6d 0x7f42e744278fe6 0x20f44218d9d1236) (w 0x109c2d385970b56 0xd6c01a8007084f 0x1d2c18782890722 0xcc1c284bb07f6))) (q (q (w 0x52402681090022 0x70c19085670286 0x440818247074a 0x91e0548335000a) (w 0x23c2c78ac310ad 0x24642e38d930c3e 0x2b8c00f43218386 0x215c175835b074b)) (q (w 0xd6c1c883a485d7 0x16ac2958166874b 0x39c00f81091562 0x524384815f09ba) (w 0xeac19089190ea6 0xbac00383a507f2 0xc402687e50e2a 0xcd40e1886f08ae))))))) (q (q (q (q (q (q (w 0x644401415f8ace 0x17bc14288bf1786 0xcd40e1886f0e16 0x38c5e041678ace) (w 0x59c3ff815f0fea 0xc42b3886f009a 0x1a0afc3350386 0xc6a0b3c669101e)) (q (w 0xc6a175c63d08b6 0x3ec17983218b8a 0x2a4123815f100a 0xa1447d43a5866a) (w 0xfee41c85ab1282 0x218c1d2835b0722 0x3ec17982eb009a 0x91c0af8335100a))) (q (q (w 0x2dd411643a58152 0xe3c1c1815d0b0e 0x16ac190886306b6 0xf541d289a70d1a) (w 0xbcc175804d01c2 0x2a40af880501f6 0xa620afc335048e 0x91e388844d11c2)) (q (w 0x38c2ad43a58e9a 0xdec1c444558232 0x250425683c906ce 0x109422188db0cc6) (w 0x16ac1d288f308aa 0xd9e3468119000a 0x25f4575819b0011 0x21621d2c74d0892)))) (q (q (q (w 0x156c08f84991912 0x116c3a683a50893 0x269c08c8367009a 0x131c4b4436787aa) (w 0x30ba1d2c45b105a 0x5c22ac30f07d6 0x11844618d1c88c3 0x47c2af86ed0e06)) (q (w 0x33143878017066a 0x4641b388fb0a8e 0x11cc0034461802a 0xacc1398359058e) (w 0x1ba437e831903b2 0xbc460642c7866a 0xcd41fb82c71a3a 0x132163c8f30cc6))) (q (q (w 0x1a341ad845b086a 0xe9631e83a486b3 0x8f2239c6631741 0xfc4239800703c6) (w 0xd6416383ab117e 0x236c479814501ce 0x110c226805900ca 0x151c6628461084a)) (q (w 0x5419a836711f6 0x2a40af8119002e 0x1e1a00ac1bf1036 0x1c45fb42c787d6) (w 0x206c1638359800e 0xfac18b81d9037e 0x1bfc22542c7866a 0x13bc1568129015a))))) (q (q (q (q (w 0x4a6226811900ce 0x82c0038071044d 0x23cc094836783ee 0x1d3c0df881b058e) (w 0xcd41f5831703b2 0xde01b80068253 0xb1e331866911e6 0x15a40af83eb0252)) (q (w 0x4e409989590152 0x7ac1ac4129802a 0x198c19a831703b2 0x7641c2875e86b3) (w 0x1c40fe82270d76 0x21dc00343f18cc6 0x250447d870f07e2 0xc3c1f9804d0b56))) (q (q (w 0x23cc1ac835b08b6 0x206c3468017066a 0x2bc447d4359837e 0x16ac03389410562) (w 0x116c187804d041a 0xfc6346801706b6 0xfce37587010635 0x112c32f82b10159)) (q (w 0x7641f9836700ce 0x206c19a83f1062e 0x1f4c18740ad837e 0x2b433482c7000e) (w 0x4a41ac8711089a 0x15a44ac81330272 0x46400b8335002a 0x23ea00ac0a902be)))) (q (q (q (w 0x20e42d589411566 0xe441c78383009a 0xc62056c35b08b6 0x8ac376870303b2) (w 0x1ec09a80071996 0x2b2094c11900d2 0x113405c830f041a 0xfec02640ad802e)) (q (w 0x2e61ad845b0722 0xb2c17885c50631 0x89403881d91036 0xacc19a81fd1bf2) (w 0xf04003420d8cc6 0x23cc05c83f5041a 0xdbc46d8017015a 0xf041ff40ad866a))) (q (q (w 0x23b205cc335002e 0x5d429e82270b52 0xc6c18c80e703b2 0x20e2106c8f50b8a) (w 0xb94371820d111e 0x10a4197832901a6 0x2e400381fd08e6 0xcd41b788db008a)) (q (w 0xacc6d740b98756 0x4fc0ec80690456 0x5c19a8101112a 0xacc1ff40d38232) (w 0xcd409f80690456 0x5b4026420d8232 0x149429d8ab10b1e 0x7c413183530e0a)))))) (q (q (q (q (q (w 0x39c18a83090c56 0x1c4400b81d9041a 0x2b72069c0d31072 0x1c7c3ef85c50cda) (w 0xb1c05c88f301a6 0x2b419a836f11b6 0x2b405c88f3006e 0xcd41b788db058e)) (q (w 0xfcc09a855e806f 0x113432f80670dfe 0x1a05cc1190e22 0x34e034807b17ee) (w 0x19c212847307cd 0xc62033c1d901a6 0x7f42e2832905ca 0x23cc03387bb000e))) (q (q (w 0xabc15682a10172 0xeac08c803713a6 0xdbc46d82c7015a 0x2a40af8015066a) (w 0x24842d5822c806f 0xe441c7804d1072 0x2b401b835b08b6 0x57c00b80a9002a)) (q (w 0xde48d8842802b 0x213431284c71605 0x4a44814067861e 0x1c03489191bf2) (w 0x2c1c57340ad80f6 0xeac15980ad0173 0x16423b83f907fe 0x17b400c8067000e)))) (q (q (q (w 0x36ac2e385e90bde 0x31d408c814700f6 0xc42b3836f009a 0x5419a80170386) (w 0x209200ac0a902be 0x182430282d7016e 0xacc19a80770b3a 0x1ffc03f882480cf)) (q (w 0x182430282d7016e 0x21bc033859d0566 0x24ac3ff4067866a 0x4241448426815b) (w 0x2b6c1ad8391061e 0x40c019874b006a 0x171c6d580ad0022 0xcd4002886f00ce))) (q (q (w 0x20944cc8842806b 0x16744a0806791ca 0x1d2c03f835b0722 0xa2416240b7866a) (w 0xc6c421830f171e 0x16745d485c5111e 0x1ffc484887505e6 0x2c4495833507aa)) (q (w 0xd405b8135011e 0x1bdc18640b1800e 0x210c302888f0b8e 0x20942ce89990a02) (w 0x1dc02c892b11ca 0x1c01a812d0162 0x6fc4958066806b 0x183a01ac035036e))))) (q (q (q (q (w 0x1acc40e406786fa 0x171c3d281371406 0x9dc5d48609171e 0x140440f8d97100e) (w 0xacc398806709ea 0x13ec32740678e1e 0x1694287860f0c12 0x16945c780b18f4e)) (q (w 0x205c41a82bd056e 0x6dc0df806711be 0xa12033c005033e 0xd6c1ff40b790b6) (w 0xa3419486dd0e76 0x34e15983350516 0xb12094c8290509 0xf540948b8f1332))) (q (q (w 0x34c5d487311a9a 0x1cc41be8067016e 0xc5c0f888be816f 0x2dc080839107ea) (w 0x1c19a803500ce 0x6dc14240358566 0x64443340678bc2 0x34e1428093016f)) (q (w 0x20745c782b70161 0x2ea43988d4d1076 0xe1422a40b18b3a 0x7f411381d90e3e) (w 0x1404980b70162 0x19c3878007066a 0x34c09880d3033e 0x24e01a808b00d2)))) (q (q (q (w 0x210a058c92b1049 0x183c0db84fb1a5a 0x21bc2ce8cdd16ae 0x24ac0d489090ffe) (w 0xaf415b8335000a 0x22c04985690162 0x2a401a808700fa 0x240a01ac015000e)) (q (w 0x24e05684091256 0xe0c401815d01c1 0x151c450871f12c6 0x19c06981250262) (w 0x21c2b4807d0126 0x171418e4093866a 0xcd4069c0fb05e6 0x16b4056412983b2))) (q (q (w 0x12bc25041379006 0x183c38c826f09a6 0x366c39d873f0c12 0xd6c1c88b830b3a) (w 0xcd4002874b00fe 0x4a409b407f8e62 0x7e46fc81f700fe 0x1c034822b0452)) (q (w 0x158c09a88a080ff 0x2c2c2e387111b56 0x1dc08c860f0c12 0xe4438f412980b2) (w 0x366c09441358202 0xcd403f80770b3a 0x76409a8df90126 0xd403480070456))))))))) (q (q (q (q (q (q (q (q (w 0x39e201ac0150152 0x18ac63886350d32 0x1fe3308ae70b8a 0x102422084111841) (w 0xbcc18e40938e22 0x34c401412981f6 0x1fc043807d0126 0x1c3328661066a)) (q (w 0xe0c1078e7080ff 0x223c18d819f147e 0x3ec17980e110de 0x200c2ce85c5022e) (w 0xcd42b4807d0126 0xcc00386650cc2 0x162c070409380fe 0x1fd404f82f30a5e))) (q (q (w 0x18ac3888aef011e 0xcc0498ae70b8a 0x1984334807f03a2 0x1c00a80a9006a) (w 0xe3c0f740338e62 0x10e0818042806b 0x11f203fc0a90ad2 0x102c2ce81a5146e)) (q (w 0x2dc03f801f081a 0x5401985690e12 0x1fe0548119022e 0x10c047cadf1895) (w 0x15a408b811900fe 0x156a021c0a90066 0x15a4220807f94de 0x2dc4c4807e8127)))) (q (q (q (w 0x40c07d859d0126 0x10c10881451b36 0x2a419a85690e12 0x3a8a021c033002a) (w 0x13dc524407f834a 0x14ec294807f0127 0x294c34184af04e2 0x171c3028609000a)) (q (w 0x24a03fc0e71182 0x1fa049c605095e 0x1fe00a859d0086 0x10942268b6511b9) (w 0x34e472870f0ac6 0x34c04985d702e9 0x1a0c00280450232 0x14ec29486df0a4a))) (q (q (w 0x175c04940d384e2 0x24ac06987f51492 0x12cc34180a9000a 0x1cec13885290a82) (w 0x54529853b0db6 0x2b9c2e2814c8127 0x1a4c2a084130126 0x3ec08180e714a6)) (q (w 0x1c03f80150b3a 0xa14056407f8086 0xcd43d682848127 0x7dc0fe8af681a7) (w 0xb941ad832d1282 0x34c0f987890e3e 0x1c19a87ad0126 0x45c08c85530b3a))))) (q (q (q (q (w 0xcd409f81490212 0x14040b988e48127 0x1cc42ce8d4d0162 0xe3c0f883168163) (w 0x6445e1886681a7 0x2c40698b75117e 0x6fc304860f0b8e 0xcd40028093033e)) (q (w 0xcc021807f0b3a 0x6ba019c0150152 0x10e12f83350202 0xfdc25e81771621) (w 0x1a5c3e7897d1bbe 0x17ec19a80430af6 0x97c22d863d002a 0xbaa021c033009a))) (q (q (w 0x1fe19a80fb05e6 0x20b439183a504f1 0x13431e825f0086 0x17ec05483350066) (w 0x366c3044033802a 0x38f43c240438b8e 0x36a2049c457011a 0xfac4a383170266)) (q (w 0x67c30485c705c6 0x19d42ce81d3050a 0xcd40f5834b047a 0x2a4448804d05ba) (w 0x202a058c0150066 0x71a069c7f501ba 0x57422883cd0e56 0x4e4685854719a2)))) (q (q (q (w 0x14bc070828500ea 0x224069801b022e 0x13438780b100f6 0xcc00a80931122) (w 0x167402140b18152 0xd404f807516ea 0x224402680b10022 0xd600a80330152)) (q (w 0x7ac019867b0695 0x103422440438066 0x34a03ac25f00fe 0x4e403a804d101e) (w 0xcd40db8131024a 0x21403d85fb0126 0x48c3ff40758112 0x1fc07d880e80ff))) (q (q (w 0x21403d8335000a 0x5401a80330086 0x97c1c9407f809a 0x2a419a807500fe) (w 0x10c01a8033002a 0xce2cf8834802b 0x1232021c0290445 0x1bf418d4075874e)) (q (w 0xcd4190407f8dd2 0x98c57c83f68127 0x1fc3a781f11242 0xbc438f81d1066a) (w 0x251400a40938126 0x544a288fa8153 0x24c00a8c5f0163 0xd5417883208127)))))) (q (q (q (q (q (w 0xcd438f80930386 0x34e01c80148127 0x2aac36a82810a45 0x198404f8c0d0d76) (w 0x445f829f061e 0x24c1c1838f002a 0x1cfa04fc74d01a6 0x1ca471b8e6f0b3a)) (q (w 0x1b3c2fb88a30d26 0xd6c18786bb194a 0x542a1845b009a 0xe3c45f86611012) (w 0x3864a880b681bb 0x40708c0d01b9 0x24c1c18015013e 0x206a04fc74d01a6))) (q (q (w 0x3766cd88390342 0x210a070c43711f5 0x167453e8919195a 0xff41d580e10a86) (w 0xe441ad833505c2 0x34c049845b009a 0x38600a81bf013e 0x29f40548c0b1085)) (q (w 0x1341c880150a86 0x37404f80b108b6 0x24c1c880d301c2 0x27e2f185488127) (w 0x20e2054c6650001 0x40407386c71562 0xe4293848d0126 0x1ec0034015802a)))) (q (q (q (w 0x16dc28a8de080f7 0x2c64f580148127 0x1a069c243000d 0x102404740e19386) (w 0x28d2047c5690a86 0x38ec359844f18ba 0x2aac6e541258cda 0x330a098c8e10cda)) (q (w 0x4ce2fa83310df2 0x317435984210261 0x1c5c148413190c6 0x46a09ac863079e) (w 0x218c3368125197e 0x1d7c37c86e90262 0x46e359870d026a 0x8ea092c2d9050d))) (q (q (w 0x13744ff41358ace 0x4e601c8818826f 0x3a920aec1ab1009 0x19e44d6415f8356) (w 0x1e5c3d5416d8a36 0x16442cd88691302 0x68633d8ca682ef 0x257a0d4c51f1639)) (q (w 0x11ac4dd41af8e0e 0x2dc2b381c3160e 0x7ae20581d30242 0x7ae0f580391001) (w 0x48433a833918c1 0x1d456f41ef816e 0x1994334886710b6 0x7be0f78006841b))))) (q (q (q (q (w 0x20142058413041a 0x31c405b420d83d6 0x83e2ce891f0d26 0x102c108ca2d016d) (w 0x36ec01d8184845b 0x1fec00f80b7036e 0xd6c1b6837901ce 0x83c2e28d3b0a82)) (q (w 0x104c11687310b3a 0x8340f588051796 0x1ff435881858816 0x83633f800683d7) (w 0x1fec4dc85451a69 0x10043f281b30bb2 0x104431b827303d6 0x1ff434b8707030a))) (q (q (w 0x9443ff86c304a2 0x53444f81f51962 0x68438386970c6e 0x12743fe81850822) (w 0x159c4a541a183d6 0x128c74c870f0bde 0x20140f5849d092e 0x24c2107c7fd0342)) (q (w 0x7c08485b9023e 0x1ffc2b38b4717fa 0x201406d87fb041e 0x128c74c840d0342) (w 0x7ac24e84970ffa 0x7ae2f784668343 0xc92107c7bd0029 0x6d42df41d783ae)))) (q (q (q (w 0x8ee62d86be845b 0x752121c63d122d 0x301c24641d58ace 0x9ce3838b5884bf) (w 0x349213cc70f093d 0x171419142818d06 0xa1e5f8848c850b 0x2922146c68513bd)) (q (w 0x1b9c03942918d06 0x14e2ce805280e7 0x92a14fc7151195 0x38c0d0424b800a) (w 0xab616a80068543 0x1a0f1c1e3000d 0x19ec00342af85ba 0xade33880068563))) (q (q (w 0x1a15ec677000d 0xb2400342c785be 0x8c611880068593 0x1a044c089000d) (w 0x214003408d811a 0x7a60f48006810b 0x1a103c207000d 0x82c00342098412)) (q (w 0x79e0f380068417 0x1a165c337000d 0x8f4003423f847e 0x9161228006847b) (w 0x7d2003c241000d 0x85419d41f5842a 0x9060d08014842b 0xca408582ed1cb1))))))) (q (q (q (q (q (q (w 0x1ac16ac3b5065e 0x7f4112822700de 0x6bc3fa84010fca 0x9043fd863703b2) (w 0x19840a688030562 0x10440c286970c5e 0x6860d087fd0c7a 0x1fec0d7c5c71c0d)) (q (w 0x2b438780151296 0x36743ff42418342 0x157c4a5810903d6 0x150c24b840f081a) (w 0x246c0848d1485b3 0x29e412042dd9b3a 0x157c16c81091b96 0x68416e87ff0e1e))) (q (q (w 0x128c24b840f081a 0x90640181fd093a 0x20146d189f90ffd 0x103c20681a11c0e) (w 0x65c1e2859285b3 0x184c16ec18b077e 0x7f417380df14f2 0x5740c0813c85bf)) (q (w 0xb7c01a87fb1c0e 0x159c6e5859d015a 0x128c24b84010fca 0x200c0d08543093a) (w 0xac433682410fea 0x255a01ac6610cf2 0x1a4c05a40ad8aca 0x17141f3863485c3)))) (q (q (q (w 0x13f409e860885c7 0x1ffc71d88030c1e 0x103420087e505b6 0x4f60d0859d0356) (w 0x1c3c0f585670ab1 0x3f43ff42db8a86 0x1f9409e880505b6 0x103c20681a10802)) (q (w 0x543fd40fd892e 0x9fc0fa40fd81fa 0x159c16f8dca827b 0x68420087e50482) (w 0x115c24e84a3092e 0x18ba120c0fd0c76 0x30aa09ec635027a 0x19543ff86a90572))) (q (q (w 0x1b9c12088031c76 0x61420880fd027a 0x3f601a840d0342 0x171c49c81091a8d) (w 0xf245e88919100a 0x61401a82e3081a 0x90607e81a10822 0x7dc3fd82af0489)) (q (w 0x4240968a790ca6 0x6842ac8563025e 0xd4171840f081a 0x2d2a096c411030a) (w 0x7c3fd812f820a 0x6842a88df105b2 0x4143fd401f8b8e 0x24e40fb83b5048a))))) (q (q (q (q (w 0x7c2af810914f2 0x350c40582c70112 0xb8c387812d0b8e 0xb6c6e58411030a) (w 0x128c207803501fa 0x200c3318497093a 0x5cc3ff840d1c76 0x7e0d084010fca)) (q (w 0x1c4432a834f0ffd 0x4b60d084111c76 0x198c12082db0ffd 0x103c206812d1006) (w 0x3f2096c035092e 0x4b440242418cd2 0x3042ce8a36825b 0x2b42b48dcb02ba))) (q (q (w 0x10340c280fd0fea 0xd424e84a3092e 0x3060d080150ff6 0x372c5e381b30ffd) (w 0x19943fa8e971006 0x543fd80c10cd2 0x125c20884010fca 0x8ba060c49d0946)) (q (w 0x252c2ce880b0b8e 0x2b42b48dcb0352 0x125c20681a1030a 0x1b9c01a849d0946) (w 0x2b412087f4815b 0x61420880c1027a 0x7c09640ad806a 0x15a40468480803f)))) (q (q (q (w 0x2b400f87f50183 0x7e2068185006a 0x2dc08282b7047d 0x7440e981910016) (w 0xd6c52787fa8017 0x13ac6c889470c1e 0x20140ec81a10b3a 0x37f40d1824509ea)) (q (w 0x1fd4171808d08fe 0x10440c286610cc6 0x2e31d800b081a 0x2a01ac01f1001) (w 0x194c3fd8105055e 0x19e440080010cca 0x2002056c1a1003e 0x2a600f83e70152))) (q (q (w 0x1c3c2b481af0ab1 0x2a207ec0011002 0x10340888803015a 0x3f40d040a98822) (w 0xb8a056c40d081e 0x1fec05686610cca 0x4444018185002a 0x55a056c411081a)) (q (w 0x1fec374869b0d8a 0x18d43198c7b08fe 0x1984332808d0ca6 0x44440181850342) (w 0x2b40548411081a 0x2a400080348153 0x2a6157812e806b 0xb8a056c2a713e9)))))) (q (q (q (q (q (w 0x10440c280fd8562 0x38ec50e87fe8223 0x199431788030d26 0x2014000859d0cc2) (w 0x171400f86271002 0x125c251849d0222 0x68400a8121081a 0xd2088c411030a)) (q (w 0x1fd40b987ff1ab6 0x1f9420086650cd2 0x318c50e40358342 0x64405b8d5b0cda) (w 0x4400801f03a2 0x6840c2859d006a 0x1a6436284a6806b 0x23840e186331a56))) (q (q (w 0x2dc09083110cda 0x7c2b381d103a6 0xd440280391002 0x1ffa01ac411030a) (w 0x1ffa05bc2a10bde 0x2c4018e3b128a 0x194c3fd8105055e 0x7c40080010cc2)) (q (w 0x7bc20681110342 0x7c313400b806a 0x128c24e800b100a 0x2e01a81ef092e) (w 0x1acc0b8840d0ca9 0x1c3415b87ff0822 0x134c0be8406806b 0x48630481118c1e)))) (q (q (q (w 0x1dd201ac0350ffd 0x11b42ae412d8626 0xb24131413d8ac6 0x8540464157855a) (w 0x120a0aec1430282 0x390a0b8c08d041a 0x1e741b282e90d46 0x3d43cd417d8f1e)) (q (w 0x64620f8480830b 0x1e320d0c43311e5 0x2edc5c8415382a6 0xf5c5b286a90dc2) (w 0x82c32c41a983fa 0x131406141af888a 0xb1c1228485124a 0x7142898495041a))) (q (q (w 0x74616381a28187 0x74e20d867913ad 0x218c6e58be5187d 0x9060858c80845f) (w 0xc5a07bcdc701ed 0x34a081c10303d2 0x20e2150c1a31a0a 0xa9e0738101059e)) (q (w 0xde407985ab0605 0xb4015897a8573 0x251408d88fa859f 0xb6405888f285b3) (w 0xc9c6bd854c8163 0x251447d832b0756 0x23cc215801505ce 0xae2089c11305b2))))) (q (q (q (q (w 0x2d2c0d1883903b2 0x23e44318661055e 0x251447d85430666 0x2c40468105002a) (w 0x44a058c8db0002 0xb6447980b10cc6 0x364415381668163 0x2140ec88db0016)) (q (w 0x91411f807b011a 0x22b42a1833311f2 0x373a089c6610162 0x1c04688db0cc6) (w 0x44c1658d9103b2 0x150c19988f90cc2 0x2c4456894511f6 0x2c44568a310002))) (q (q (w 0x2c453288ac8227 0xa9e0af8a7e82cf 0xb1c15980b1115a 0x6341ef40b18226) (w 0x2fb412e8e528227 0x7f46e742b98576 0x23ec0b382d983ee 0x23ca0b3c0b1128a)) (q (w 0x4c647d88ad0262 0x244a16dcc8f1071 0x377c0798a3d1512 0x25f42c787070d2e) (w 0x4144e242df9072 0x1c3c03142e3855e 0x37c0c4824a80c7 0xf3c1fe81050c26)))) (q (q (q (w 0x3b441c8abd059a 0xbf401480f3041e 0x218c47a82e711a6 0x541ad811b11e6) (w 0x2f3c4bd420f91f2 0x184c166c24b03ba 0x43c17381fd01be 0x218c47a80a90216)) (q (w 0x20e2054c11b11e6 0xfda054c0a91be2 0x29141d582af020a 0x46c47980a91272) (w 0x2a647c820f002a 0x1d043aa84bd09bd 0x18f4391869d1ace 0x2da41a487ce841f))) (q (q (w 0x83c6e585f31676 0xccc3878a2110c6 0x330c1f442e991f2 0x1c8c19985f316d2) (w 0x372c25a82da85d7 0x1c8c45682e905d6 0xb6e47c83331442 0x16cc59d84791679)) (q (w 0xe82174c70f0be6 0xac41f088390d76 0x218c34b8cb1096a 0xccc16d870f115a) (w 0x1aec21042eb91f2 0x1c3c107875516e6 0x2762181c0631442 0x20bc1ad858f01e6)))))))) (q (q (q (q (q (q (w 0x18c510895302ca 0x328a181ccb10606 0x1f82184c54708e2 0x18da186c0190be6) (w 0x6ba187c699180a 0x68a0d7c20d0d66 0x81c02b826303c6 0x17d46338198840f)) (q (w 0x10841088c5d1786 0x208a18ac4d70d66 0x76428c822700e2 0x1a6418788e30da6) (w 0x1be42fa81991746 0x10843af87630dd2 0xc3e38782111632 0x9ca05fc0bf0479))) (q (q (w 0x27cc11ec97d03ae 0xd6c0a5431b8d2e 0x25ec0ec89d90a82 0x5446a859f0297) (w 0x210a190c2e31086 0xc8e1ad83991d5a 0x52c1d58d7f11a9 0x25f4481858f01be)) (q (w 0x54191857b047a 0x15ec336831a8297 0x377c544833e847b 0x276451e835b03b2) (w 0x167c07986970e0e 0xadc104846e8637 0xc960fe8a508413 0x4c00c801d0015)))) (q (q (q (w 0x762da85af0027 0x35c2193ca2112a6 0x55c3178a5f1b12 0x25f4498834d0df2) (w 0x1c1c34b87310422 0xb046fc43338562 0x2dca038c071066b 0x12e419243378a2a)) (q (w 0x297a19cc3c91742 0x1040fa433b96d6 0x1a5c17c40418af2 0x139c5a185da83eb) (w 0x1b5a19fc56704f2 0xd2e158869b055a 0x9e42738b43066d 0x142c05343378ace))) (q (q (w 0xac41f38632814f 0x17bc1a08d00869b 0xa3c00543418e1e 0xa821a9c7d1069f) (w 0x10742e18831024e 0x110c4c48b951796 0x17bc1068171011a 0xb4c28d85650e1e)) (q (w 0xb4c1a941278372 0xd663738e8286ab 0x19b447088c70331 0x6640dc8da486cf) (w 0x3cc2b380a71082 0x28bc12b419989ae 0xdbe3598bb904af 0xde608281c307fd))))) (q (q (q (q (w 0x4a1c1c1051b09 0x75409ac13504f2 0x1d843948012870b 0xe4638785ef16de) (w 0x1aa4084892d1b45 0x10b4192832f084a 0x8fa1c9c5ef03fa 0x142c0094207840e)) (q (w 0xadc1578bb91556 0x2a1ccc6b30552 0x4600d8011002e 0x5e4868c411201) (w 0x2b4c56a80930025 0x131c009401b8386 0x1594629857d0c4a 0x84c1f7823e8127))) (q (q (w 0x172413f830d0722 0x440c985ef16ea 0x1b5435d88091916 0x64e106851b055e) (w 0x1c1c35281e70c61 0x9fe042800a8427 0x59c473430d80f6 0x3b429b81948743)) (q (w 0xefc1e2824e832b 0x6f62ce81bc874b 0x37a204dc09b0c1d 0x31342ac43a78216) (w 0x1d843b186fb0012 0xe2c65840098e1e 0x83c00985f31676 0xf0638781ef1442)))) (q (q (q (w 0x4861b6859d0241 0xeba1e6c2b110e5 0x27f446983e504ce 0x14dc0ef8814879f) (w 0x5dc6188bb1082e 0x191c3d0879104ee 0x30ec1e7836906ba 0x48448288e31202)) (q (w 0x2252090c00505ce 0xf8c501883b07ce 0x121c3d382890766 0x4441b982cb000a) (w 0x18245d58b8909a6 0x167466e8c8d0c1e 0x7bc1e68121009a 0x2412090c1ab000a))) (q (q (w 0x104c3c041779216 0xac41f38285062e 0xd3213bc2cb03bf 0xd0c2a086930826) (w 0x4a13bc27701ce 0x16cc52f83ab1c46 0x5640ec8d0f191e 0x1c8c3308b4713fa)) (q (w 0xa16658835b12a6 0xa1416583c100a9 0x194c13b4285801e 0x198414282a30b3a) (w 0x6ac1e641218242 0x9862b9826084ef 0xb24103827f0345 0xac40808895060a)))))) (q (q (q (w 0xf9c16585c50252 0x2a34427830284ff 0x48445488af0cc6 0x1cdc36c8c3c850b) (w 0x198c3e68291015e 0x2d5c182c2e71a92 0x22940c0860f09ee 0xf421d9c59d1162)) (q (w 0x173426643cd89ee 0xf4604d8604879f 0xf341e7830510ba 0x22941d982e7030e) (w 0x167445488af1162 0xc160908285116a 0x39c56e82590869 0x171413f81df105e))) (q (q (w 0xc1416582b107ce 0x48414288b5109e 0xed410181ac8243 0x3b41b681ad9522) (w 0x22b417581df8dde 0x9fc5a2883884b3 0xf04142c04d10c6 0x447388ad04b2)) (w 0x48446d88f30cc6 0x243 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,852055),(1,262462633392378466706752110620),(2,67),(3,8560081975006121230376),(4,77077507502624395243356350),(5,9798992004),(7,2072663),(8,163),(9,14631420108),(10,1581108),(11,9372081023002708713513),(12,119860593524871),(13,1013428677844148381),(14,139103322218702),(15,968362990125498500),(23,7674638256168252850309),(24,139103322169537),(25,900805693891387464),(26,8523053361275547402280),(27,1144000075648450588),(28,1843287),(29,13423386765),(30,2150098844208105591415719610859524),(32,626467785914859289138797387817),(33,1771072099552969424901),(36,31435871780652443064893447),(37,257515709381282297887949234194),(38,16912449588),(39,4161183751),(41,37782842991580088935923728),(42,117660092907572),(45,139103322161238),(47,38387305919408948052926493),(49,9408979006508049604770),(51,140200685838388),(54,140202094542912),(56,463910898155986961),(57,77078060940978702150983880),(58,6510272580),(60,8560262138234951311495),(61,9195020328),(63,1130506872912248884),(64,1008923974744916054),(65,117653516058676),(66,9195003944),(68,9731907624),(70,13490004008),(71,8523364146483743998084),(73,8744770119065946103968),(75,123709421002838),(76,631425893818114600570394525853),(77,436901396831928373),(78,414368553475940381),(79,47834259382294),(80,515044718053547153251739172996),(82,73751411773994994248482868),(83,1135030816055427279),(84,9408974507856223862880),(85,69827377405997),(86,105014568730665),(87,982956431121363956413130776582),(88,123151745474600),(89,69823350931504),(90,68726725247027),(91,68010305569533958764396597),(92,7933000780483373375529),(93,4026966021),(94,1787965339506745350),(95,55617081703859196289941524),(96,8560257634635324358696),(97,37222765390068204915938193275857469480),(103,127008694264009),(105,8560118003803140194344),(106,17046446167),(107,139092851925029),(108,9335065929974206136480),(109,16980385985),(110,123155772473377),(111,56629010014249),(112,7416460413525533196328),(113,14966317181),(114,35727262197876672828555502083728638084),(116,4612122915423555747869),(119,262463237855265752723526688774),(123,534855081420025466296696381478),(125,10000425012),(126,124257967702056),(128,10537312308),(129,846777893941313576),(130,12953526312),(131,702643465285042229),(136,309514329777766464941046857760),(137,427877702889340951),(138,126455515504777),(141,1148544913606451296),(142,468412297619251205),(143,1130522268155822230),(144,9408875428664892194856),(145,69827377766466),(146,8707732500884695056524),(147,42374254102384741972813199109732442152),(148,1098979475155214388),(150,14942277067155680837636),(151,9408708769087849996328),(152,8265109688217842221120),(153,1148545463832207567),(154,77077507516134643631456449),(155,4095636603756207259692),(156,123709420601360),(157,32988906004525),(158,74357129229057803381416086),(165,9372085506263921705001),(166,134156258173124),(167,137997098778716),(169,7748474770410060284051),(171,102266460979240),(172,1035937875927834652),(173,4981098332044850176020),(174,65289410715086706126782517),(175,123154966519841),(177,4362412049),(178,9335047910077265846336),(179,15033172055),(180,572025874367619093),(181,51130847731741),(182,139104194666697),(183,1135012671898640540),(184,972891882211819560),(185,572025879267123266),(186,3911124117677995622406),(187,138551350878261),(190,118781573940566444449562664),(192,53331481927712),(193,574474001996506921287833665669),(194,2068969203677620443952951140171782),(195,3355713563),(196,3355779079),(199,53332488618047),(200,8560262138234951237765),(201,77077323003650212942323752),(202,1012666387638205771042796249109),(204,76170628670473779670327317),(205,1144037465621504206),(208,8265109729449528262695),(209,8560118009300698333224),(212,631424986090592554350415495209),(214,3800322046148852645906),(215,1148544912062472232),(217,572015433302425665),(222,4612163453318565634088),(227,140204511649982),(228,468401852191678500),(229,1139537164662710374),(230,69827176079407),(231,27381252195),(232,8560118002702353498152),(233,118761014763656),(234,1148541614467686593),(235,139101711376572),(239,563006582632652840),(240,10773267874351486959653),(241,95118829191208),(242,69827377242135),(243,11611185192),(244,90718635196456),(245,1148541615004549206),(246,123709420994624),(247,1335336),(248,11611185204),(249,11074052148),(250,1139541563112349748),(256,172881721430971722680908198335741566500908),(258,1148557006690598964),(259,4705979597358883394684320961953832),(260,1108012517094187048),(261,127004801294376),(262,15638011944),(263,9408979023551284920372),(264,1335420),(265,1139538264241578024),(266,105565531840553),(267,292768064666509353),(268,981897982155915292),(278,972863841242325125),(279,4706073691079214519542133214478432),(280,101716705206312),(281,69827377840225),(282,29140413980717),(283,15089914069593136472110),(284,8560257638483816398993),(285,8302030241950000717958),(286,139103724642466),(287,8560118009300832780328),(288,2150098845719558045365482536615940),(289,1139511872741154868),(290,8560118009300832550952),(291,76775312950216084623114375),(292,127557107581092),(293,3910993494593413103620),(294,102266460979345),(295,307041168638452088749129302044),(297,1099005316161634437),(298,68010268676078800585883676),(299,631425288912419899386115793058),(301,1135011021691519029),(302,1819512527936544812),(303,53332622893088),(304,53882311630898),(305,102266259734690),(309,563017027993190445),(313,139103724871880),(314,1134986279256596521),(315,1148556999710482472),(316,9408875429215923265736),(317,38388006936217796808876098),(318,1148544913673625776),(319,89070978367528),(320,490934144717930540),(321,4094124054),(322,9298167872247065641000),(323,6107619400),(326,33551455035463848864268334),(327,123709488177287),(328,4021795574921199894572),(329,2150190453584585937943940529537028),(330,572014334193319983),(332,628947897159993720095716720790),(333,7449518127),(334,68725651234869),(335,572025876515356719),(336,70126183868674899044253736),(337,1135033563357347945),(339,123154966519856),(340,140203236532443),(341,32039596640536879310225412),(342,11879686184),(343,12953460776),(344,1908776),(347,15638257704),(348,14905446628855235551270),(350,128108608430120),(353,14610042008051426590736),(354,32038895664264827462058000),(355,11879456808),(356,11879702568),(357,12415565864),(358,2150192928557785636018736511205382),(359,4630945797),(360,8523620411),(361,140202833797267),(362,262463238002821688166518407172),(363,477900472245833618766617624668),(364,1148541056724574247),(365,9408848389469840867369),(366,309517049934562005758473764887),(367,9335061410978126889013),(368,130300517253171),(369,139101174210600),(372,77078356039340435700990109),(373,9408848389469840867381),(376,12550823988),(377,12013690932),(378,74357940935334443680751763),(379,307041169819187842248950194204),(380,1071986469190164532),(383,17614096554156082120668584334258864148),(385,1148557007630123072),(387,140203236393136),(388,9408825884121792848022),(389,103916265316404),(390,9799016488),(391,42374254122188759253699946481671544870),(392,127008023060646),(393,6174179347),(394,9408974511704515264636),(395,846777896022474804),(396,9002857885867223318580),(397,9335061393381981069341),(398,9002839868169239298100),(399,9002857882567748780084),(400,9372085506261505548328),(401,9372085506265733644341),(402,495453140528119849),(403,140204712927447),(408,9408884439714182652111),(409,1139534415548448808),(410,463906498498666504),(411,631418941572197524674342027328),(412,67103352950395507575676969),(413,139103791710372),(415,631425590848695366619821047932),(416,631418941572179510276503748808),(417,68726725287956),(418,74357129228999522687541286),(419,4686036000755170156597),(421,13960060968),(422,129755525840936),(423,1013428127148425348),(425,123709488177298),(426,140202833797321),(427,35737684910100),(428,140204176163038),(435,76171108326355947365261436),(439,9408970008657193992354),(442,9408979005958091751510),(444,1013416031648350248),(446,138548934877277),(448,307041168527758110209454997532),(449,1013416031782567976),(450,9408875429215654707393),(451,4058752127208774164559),(452,314474552710721136029979852844),(453,139100906020916),(454,259998239068387795058844565525),(455,106115557072948),(456,1148541614467678398),(457,77077323003596880587767849),(458,139654957023358),(459,12886466733),(460,1148544913673560104),(461,76775349699539559902879797),(462,1139508573870653492),(463,139100905775156),(464,15034138720),(465,70126220906306276447813765),(466,37480611406062145702821916),(467,163426221028544491710826340358),(468,9298010295745312423989),(470,6174449683),(471,262472607177973247735996153877),(472,314468810091703526858204454941),(477,571992890830880815),(481,8523595835),(485,995364245313331229),(486,53332488609865),(487,68725987041306),(488,53332488618037),(492,1013428127551193233),(499,11073388584),(502,10133946421),(505,1022420481855356980),(513,9113736517489580605492),(514,14942322109752514502662),(516,127008023060627),(524,1459208065542299652),(528,140203706245335),(529,139103657705574),(534,9408839333890665005097),(536,47834259169287),(540,12027736550504854511622),(542,1013430876934693071),(543,76472860120872193237770402),(547,35738289020960),(551,1148544912935469256),(553,562985691710398481),(558,68727664648261),(561,1148541614467653792),(567,9076843046387410395302),(569,463910898491703337),(570,12839492374438441771036),(571,972878685790273671),(579,123315045764135049763504172),(580,572017632728326185),(582,1015895),(583,15503564852),(584,38387305775271218646384658),(585,15053020595190753755202),(589,12684009508),(592,2535563667321644988466722431680556),(594,8389353532),(596,1139534415682797773),(603,314474552821518694062750154812),(607,9076811514592278274195),(609,76775349870719781284741294),(612,3910988990995329368068),(619,16913186940),(621,1639370193920950292),(626,490931946432856068),(627,9408852908468806017232),(629,563003284567588917),(632,16040190086),(633,1787965339506868230),(636,4612100389179081719828),(641,101553347930352102320373776),(642,8523259926),(647,563003284902879249),(651,1013428677172764817),(654,9371981941067564523573),(664,1071983719336484916),(665,1013431976446238880),(666,4706058835194243242142126646034496),(675,1148538315999994006),(677,67625804152854),(685,999917878962077846),(688,1013428127551529110),(698,123705863176220),(699,6376087572),(702,1013430327178821792),(703,134155586871497),(706,2150192936718957386241499688140806),(720,8523368657784785150085),(726,17114652838),(738,2007092),(744,9335178530961013309619),(754,7969898751339095310469),(757,139653077975166),(771,123709420699676),(776,17114652807),(777,562979093835259945),(778,74357239909522245437104278),(779,70125999545369695217778824),(787,1013429777288773836),(788,127008694149255),(793,129757942939812),(796,126458938441830),(800,2535563670948496279326199267049516),(803,14905446628856040955950),(809,1044903839536783413),(821,1040453574143320214),(830,64987179260183048833105973),(832,1139514613868953628),(835,58830784897094),(837,8302030241949530955840),(839,968384431541878919),(840,139102583488540),(851,1017926228882333748),(855,13503588686185123004494),(862,69825498677277),(867,6510272532),(869,9372085486470296240180),(870,32039854998555396451901444),(887,68723839246356),(909,69825498669118),(912,123158187999295),(921,574474001885821943895133003829),(926,292768064196575261),(929,123705862881296),(931,139104060407996),(938,1139514621251829812),(940,8523595798),(945,140203706269886),(946,572025876515299369),(948,68010268680582400213254172),(949,1751936540138848260),(951,1787965337157812228),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,7748326147773932134452),(957,1338799984786681399450123550998534),(958,15089760920264280948740),(959,37782842847449505214029845),(961,1144000075715584093),(965,3350811),(969,7896071240446439505981),(971,3350821),(975,139102583783488),(976,1783483730447679532),(978,1819512527466643500),(979,1842030525603495980),(980,1176501089039917271056484411686916),(985,3350845),(986,68726725025851),(988,3252549),(993,3252551),(994,14905446626656480772125),(995,139103322054832),(996,69827176546369),(997,14942340130748496445506),(998,14610298737421724516418),(999,16980082875),(1000,15101141125),(1003,3318097),(1007,1022420481855488052),(1009,32039854985041848588976134),(1012,32038969428721474224758790),(1016,16980435108),(1017,1022418281489924148),(1020,2150192940648704214792391100874756),(1023,1143994578694602878),(1028,1148545462221480112),(1033,1040449724912492641),(1040,32039854985043498058162180),(1055,1148556451766411303),(1058,9408978994413287260212),(1064,1135025313731870844),(1066,963852242866847796),(1070,8389271629),(1072,292763115857379348),(1074,123709823721632),(1076,15053020599040051101762),(1077,140204712370228),(1078,139103321694260),(1080,85771907293237),(1086,1134992872366907445),(1099,1139511871801630772),(1101,1139511871331786804),(1107,2150098844208105591415721020260358),(1113,139103389163684),(1119,140200686117036),(1120,68725651243028),(1124,307041168638452088749129244700),(1127,8523538485),(1128,972891882211819656),(1129,4026966036),(1131,9335047902374241239068),(1136,15503909071),(1142,342312608973602825),(1147,1013428676904665224),(1155,53330676457501),(1157,105561505751093),(1160,4362567709),(1162,463924093772251215),(1164,69827377741886),(1165,8523849822),(1167,68726725247044),(1170,13825794191),(1172,468430990793293846),(1173,8523849825),(1176,16980590812),(1177,8254898198),(1180,4161183766),(1184,69827377725500),(1186,1040471),(1191,56629211340841),(1193,17114833116),(1196,119303454769224),(1206,69827176415297),(1210,833251697265803292),(1213,3557064724),(1214,16980345020),(1215,101709120962600),(1216,262470492037476332793191841836),(1219,75566055071188231870718099),(1220,7933005284632488460420),(1221,69822545518633),(1225,4685941425713019625513),(1227,1148557009174143191),(1228,563003284634443793),(1231,139101979771037),(1235,88521222914112),(1239,1139534415481462938),(1242,4563820564),(1243,1013428677844263047),(1248,11073396765),(1252,7933005263191206428817),(1255,1071984268421759057),(1256,69823350849574),(1258,7969822190145429897349),(1261,4362485798),(1265,12684369985),(1270,1071984268623077543),(1272,144297005627674729323015748231728120111110),(1274,95668719894569),(1276,69827377741889),(1278,4026966052),(1279,4095636594410358423596),(1280,1108012517094449353),(1281,57181517258799),(1282,4161183782),(1285,6789108966739917545608),(1289,53330676531248),(1290,53332622442525),(1294,69827377856604),(1295,69823350874150),(1296,140204712845519),(1297,53331817308189),(1298,8523235366),(1300,11208220725),(1301,6174572595),(1312,10133946406),(1313,74357940935341591244529842),(1314,56628405936150),(1318,123709957939393),(1321,68726725246996),(1324,936835043887792261),(1325,68725651431484),(1326,68725651308604),(1327,139103792021668),(1328,37386952409108),(1331,69825297104934),(1333,1143983581094977623),(1335,122602056810528),(1337,4362387478),(1340,3557081110),(1341,69823350931488),(1344,9076770979996205047831),(1350,117660629925952),(1352,4362510374),(1353,9335151509363181977757),(1355,1144000075715813441),(1362,9076870068535266394247),(1364,68727664451613),(1365,130857454641328),(1368,68724979900436),(1374,869298643609600157),(1375,127007486189734),(1379,69823350833181),(1382,35738288988177),(1385,1013428677844263072),(1388,17114652711),(1389,972878685320429701),(1390,9003056067342048198805),(1392,1148557008301424797),(1393,69827377463325),(1395,126457259827241),(1397,16980590780),(1399,9076843046387410083975),(1405,972865490374549513),(1413,8486403073003550941265),(1414,1013431426018943123),(1418,9335151509363249086587),(1419,702640713217089569),(1423,4095645602710534299716),(1424,70126220825214540153864254),(1427,69827377872958),(1428,9408947485158747242658),(1429,9298194926832661831741),(1430,1148555360443547711),(1433,69823350874141),(1435,1148557009710751906),(1438,77078356160953570572337314),(1442,8389140509),(1443,4362510365),(1445,9408708773486836072605),(1451,6510305312),(1459,69825498669088),(1460,1148557008100319422),(1462,8523726945),(1463,140202833731774),(1466,9408839394919600980130),(1480,9408965508355497582782),(1482,8560302678878136598664),(1483,69825296998447),(1484,50581695938580),(1488,468430990793490473),(1489,13758963888),(1491,114905475432480),(1492,68725651152941),(1493,68725651284027),(1495,1148556459484610662),(1498,4094124070),(1500,1148545463832150192),(1502,17046528094),(1506,130857387614409),(1510,68723839295520),(1511,468396903785209861),(1513,21103644601263457654040081686669410348),(1519,1148557009711014095),(1522,8043748802220925706402),(1529,9335151509363249086651),(1532,1819515279198765102),(1534,69823350874134),(1554,468430989316923428),(1556,69823657410009289765077124),(1558,66498484090639526938181777),(1561,1144000075715321916),(1565,56629211316271),(1568,69825901010985),(1570,53331616145440),(1572,53332622835729),(1583,794711),(1586,140202833797265),(1591,1144032512986611838),(1592,134156258173092),(1594,972878685320413319),(1598,53332488675408),(1600,2150098845719558045365482201071620),(1606,563000535318634528),(1614,8389402691),(1618,140202632265903),(1623,972885833756622981),(1624,17114833084),(1625,2550317075),(1626,1013431976714756297),(1628,14905446628854698606621),(1631,9408884439714182586569),(1633,140204511650014),(1636,8302025743848535490655),(1641,9076811514592278274198),(1643,139102986444957),(1646,68725986926624),(1648,139103322087612),(1651,562985691710398496),(1653,67076786634805),(1657,436884902144081949),(1658,6510092336),(1660,572025878662881333),(1662,1148545462288638128),(1663,572025878663061569),(1665,572010485164662857),(1672,68727664689229),(1676,8389492827),(1679,140203236450505),(1680,1918587496001439842308),(1681,309517049787010571166598676524),(1683,5839044630),(1684,8560172045896539406396),(1687,468400752277233669),(1691,626471413061253001856599474333),(1692,1842008535035191302),(1693,68725986852924),(1696,170161456337575601869779096912309474443270),(1698,67707741933633083905573009),(1700,563000534513369133),(1701,47834259144711),(1702,16912310364),(1703,1765472083670319150),(1704,129757941899301),(1705,69825498185757),(1707,35738289086493),(1708,68723839320093),(1711,139101979811997),(1712,1144000075715584033),(1713,1013406682913554568),(1717,1148557008301646014),(1719,617050326306177060),(1723,140204712976574),(1726,139650796069038),(1728,9261373532570748764310),(1729,631423777755100336306609701014),(1735,1148555359436914878),(1736,68723839246372),(1738,1148553159809417339),(1740,292763115857453076),(1742,8523137046),(1743,26296571781038489540403204),(1746,1013431975707672733),(1749,999917878961578119),(1753,53332622811168),(1760,262470492037476332792856092678),(1763,122604069830694),(1764,869298094524989473),(1766,1139541563179376841),(1769,563003286044024861),(1771,495453140527947798),(1772,12818505781),(1774,69825901010991),(1779,76775497453693314849685697),(1780,163426221028544491710826299398),(1782,1918587497101152796676),(1783,3557105669),(1784,8389042205),(1785,572025876515258397),(1788,56628070391816),(1789,35737685082141),(1792,2576128482901506729126833940480006),(1793,2398355985748044619813),(1797,9076901588234025877654),(1802,9076870068535266394151),(1804,69825297096763),(1805,68725986967572),(1806,9999654948),(1808,936854835097075848),(1815,53331682918429),(1817,3837197511650619736100),(1820,6510329885),(1821,17114652870),(1824,139101711401124),(1828,4501275802401721557015),(1831,9408979015856448610466),(1835,5131964671117675326400601003270280),(1840,262463237744544753136515039236),(1841,896276805966422054),(1842,1035937878343753792),(1845,1144040762612105321),(1850,14905541226988472623148),(1852,112163609419913),(1855,58830784634918),(1858,6510092348),(1859,68727664812092),(1861,4501284810151336230941),(1862,200118431686700),(1863,16980386011),(1865,860284847150874779),(1872,1148557009174118615),(1877,9298059818841827352626),(1878,4026966045),(1881,134155922415817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea0d6c0ed0359 0xb2c02a42598396 0x2cf45ef801c860b 0x9e403981990767) (w 0x1c3c2f780110ace 0x135a0ccc12111a6 0xe40cc83c180b6 0x743a341998242)) (q (w 0x26ba1ebca210d3e 0x1aec009826306a2 0x265c5108ce107ae 0x16dc00943519ad6) (w 0x159c13c833f014e 0xd6c1a8887d0bde 0xf0409080110332 0x4a0ccc1210072))) (q (q (w 0x9e405381b90a66 0x114a19fc5ef0ace 0xcfc00488070756 0x17bc398856718ca) (w 0x114c16143d79be2 0xf740278267017a 0x6641eb81208587 0x36441b682c287af)) (q (w 0x234c61d82c3876a 0xe445e836d05ce 0x4840cc83d70c72 0x288400e83328333) (w 0xf5e0cc8121009a 0x145427384c101f9 0x29c1a080130dfe 0x17bc0cc856704f2)))) (q (q (q (w 0x3f61eb87310242 0x924009850b19f9 0xc12124c2b107ce 0x66407e83418072) (w 0x17bc1d940fd8242 0x37c41a641998e1e 0x170c41784c1098e 0x1cc0cc88b5067e)) (q (w 0x213c2b38279066e 0x3f409081ed0bde 0x43c101892880e7 0x38e441d40fd885e) (w 0x66618188408243 0x183c0ba84590d0d 0x664079859f0a82 0xf541ff819f188a))) (q (q (w 0x18c75688408407 0x13c101406386b6 0x80e03183f70756 0x9e641d8b0b1c5d) (w 0x9e4101830311c5 0x18c1ff819f07aa 0x80c16f88f88407 0x5403183ff037e)) (q (w 0xabc0f781051696 0x372466e406380e6 0x34e46f4848706b6 0xf3407e817501da) (w 0x35240ac883b107a 0x16741738df11d56 0x4145a58005002a 0x1cc403982af03de))))) (q (q (q (q (w 0x198c05441ef80c6 0x1cc40f788f311b6 0x3652031c07300c6 0xd6c1c7873b117e) (w 0x1cc1c2806283df 0x80e3548b9080c7 0x275213cc6fb0ab1 0x3a40ac42df836e)) (q (w 0xabc00880b1025e 0xf540368001091a 0xe0a058c06300e6 0x2c404b82af1bb2) (w 0x1cc00a806300e6 0xba404c801280c7 0x1ce38787231442 0x4240ec8e1d02b9))) (q (q (w 0xacc49c81f7000e 0x23467a83b51522 0x13cc3d040998ad2 0x7dc003835d03b2) (w 0xacc15f804f07be 0x208c67a83b51522 0x30ec04c819f036a 0x1404681bd1202)) (q (w 0x13e204cc17705ce 0x3702058c2e71a92 0x18245ab810f09a6 0x5740cf8cdd0c1e) (w 0x3b407a82930212 0x35241b280b101ce 0x22d4457859d09d6 0x115c03981770132)))) (q (q (q (w 0xb9c00285690022 0x9dc4204073841a 0x2665a3883d037a 0x20bc6f883031169) (w 0x4403180730132 0x30ec16186ee80e7 0x1cc47988ad05d6 0x49a039c2e7000a)) (q (w 0x32d43118171087e 0x15942f780110a36 0x1ce03180730133 0xd6c1b68cb109ad) (w 0x97c2ce811081d3 0x23ac1d74127891a 0x49c46989fd04ce 0x3a40d5800507ca))) (q (q (w 0x234a074c0730742 0x2b843034127835a 0xd6c1b6836b09ae 0x1cc0748639024e) (w 0x208442e8c7c81d3 0x1d436389150056 0x149c4588457050e 0x22ac45684d70b3a)) (q (w 0x3a445781ed0f3e 0x2a039c07300c6 0x46408b82a103d2 0x81402640e98596) (w 0x15dc14841278422 0x183c646834309a6 0x67c0738cdd0c12 0xb2c0748147028a)))))) (q (q (q (q (q (w 0x1674002808d0ad2 0x3a40a3412f841a 0x57604685690596 0xa12093c12f024d) (w 0x18c0938863040a 0x30c29a412780e6 0x3a40a285470202 0x25fc046856902ba)) (q (w 0x1cc0318127041a 0x3a600083048187 0x292093c0c300e6 0x18cc31884130e02) (w 0x4be34980a58b8a 0x49c04cc09900c5 0x386a074c07301d2 0x30a093c59d14b6))) (q (q (w 0x104c69440998132 0x5761b980c394ba 0x1cc0bbc01104fd 0x7a60088204835b) (w 0xbc418c835b0185 0xb2c0d1837d02ae 0x135c008808d0742 0x7a433085c507ce)) (q (w 0x3a40398063035a 0x1cc04c83410132 0x34c03282a080e7 0x2662f9801280cb) (w 0x4ba074c039012d 0xfb4184412f86b6 0x2dd43b0834b0756 0x2e8c00985f30e52)))) (q (q (q (w 0x4410682af1012 0x6b603980630e1e 0xf540368c5f0741 0x118a0d6c073035a) (w 0x18c0d680e90326 0x185c47b406380e6 0x834046856b0386 0x1cc031801481d3)) (q (w 0x196c22684f080c7 0x23a039c9250cae 0xaf404680c1083e 0x306188820b0882) (w 0x2a420c9c27312a5 0x6b603185ad03ee 0x352453c82dd0651 0x7dc45a82e70b3a))) (q (q (w 0x229403185ad0326 0x6b445688a91162 0x121a0f4c0631a3e 0x10540868d490eee) (w 0x10c429c8d27082e 0x113c21284cf05ce 0x22c445288a91c76 0x2c2086c8ab0a4e)) (q (w 0x16740868457071a 0x2a343cf88ab116a 0x7a40d688a5115a 0x4a086c0630c76) (w 0xdbc19881e98a2a 0xaa42f78cc30df2 0x8140d681ec840b 0x18c00882b7021a))))) (q (q (q (q (w 0x62c0cb8608821b 0x108409980128317 0x171c66141338d66 0x167439b86050e26) (w 0x13d4349813309ae 0x2ee43678aab1c9e 0xabc35982b70236 0xe6408680630022)) (q (w 0x2a92086c063021a 0x78c01a82630d82 0x225c08183f305e2 0xe7c08082431136) (w 0x40e165870d0e9a 0x18d43498413123d 0x18ac1f385c50c62 0x83c2108012832f))) (q (q (w 0xbc418e41ad9442 0x17141048add04c6 0x44315848f07ce 0xadc0cb41e3856e) (w 0x16740868063032f 0x65e2ce81968417 0x1acc108c1ad0099 0x43400881970e1a)) (q (w 0x6b4142419780c6 0x18c386810d0d66 0x65e0cb88ad0022 0x330c2e381030101) (w 0x4424684d70e46 0x18c15b8197021a 0x98c17a80348207 0x3acc1298209197e)))) (q (q (q (w 0x18ac24783e70b8a 0x6bc15b870d0e9a 0xe841058102806b 0x40e0868015032e) (w 0x92401a823103c5 0xaa438680110b5a 0xd6081810d00c6 0x4242128d810ec1)) (q (w 0x37c522842d0756 0x35442a041038e1e 0x10940d4410d8602 0x1c3c2ae855b0df6) (w 0x6d461641978212 0xf605e803c8353 0x6be1b287191d0d 0xeb43b7829d0f41))) (q (q (w 0x90410b420b800a 0x2a441da81f91272 0x80a118c2e70312 0x7f41978dd70756) (w 0x9066f68e1a8407 0x9266908ded1965 0x13241df83c50f41 0x97e705831e84a7)) (q (w 0x290a13bc7df15b9 0x65c101427f85e2 0x109413c41978cca 0x1994387842d032e) (w 0x42c21c8584832f 0x2ed41418189043a 0x1f344c087c305da 0x311415a82bb0302))))))) (q (q (q (q (q (q (w 0x33d40d58b571d0a 0x8760848a728407 0x9e6177852b0dc9 0xa0e17381c90fd1) (w 0x29140fe810b0599 0xa16173818901be 0x2d5c0c08c450f95 0xa4e1ba84d6850f)) (q (w 0x19a45738d7711c5 0xc0c480429d806a 0x199414e8d1f057f 0x1cda14ec0350022) (w 0xb0e6c787130a62 0x262166c57f0025 0x1c3c5b48a21041e 0x34ec746873e8133))) (q (q (w 0xf43d0420f8b3a 0x141e283bf0312 0xc0c482403d85ce 0x37bc01e42dd8022) (w 0x123403682dd006a 0x3cc2cf812c807b 0xf140c483a50f4a 0xcf41738def000a)) (q (w 0x1b401a82dd007a 0x4b61da803d891a 0x440cc899f107d 0x3cc1ad8013006a) (w 0x27f411285f50be6 0x9940ed8b2912f6 0x1c3c01a8011025a 0xed4246806d053a)))) (q (q (q (w 0x264026412d8756 0x1234036812d0333 0x4b61da83ab0022 0xeb46f780470495) (w 0x2c2125c2e70c26 0x88c33484eb05f6 0x398453c824b0452 0xb9c0d783ad0c26)) (q (w 0x16746a680051bde 0x7840e440b18e62 0x1fbc27287730f2e 0x34bc36e87190fd6) (w 0x34ec107873f14b6 0x16746a688c10e76 0xa1c20c41c98e62 0x21743db81a50a72))) (q (q (w 0x1dcc3d280030556 0x141e2818b031e 0xcf4398859d1a9a 0x167426d834283c3) (w 0x7260f081c88497 0x47608e8d2f0a81 0x33617780cd0659 0x167408e80b10391)) (q (w 0x1efc27d877c8393 0x63c22f84191042 0x786398859d1a9a 0x9bc112822b03f6) (w 0x34ec252873f0966 0x782137c59d023a 0x7ec2ce818f10ba 0x8941158d19123e))))) (q (q (q (q (w 0x474137826d04e2 0x13920e4c1c90b3a 0x49c69d873f0056 0x337420c41e18b3a) (w 0xaac3dc81a50a72 0xf140c582530006 0xcf4398859d1a9a 0x72433481e10162)) (q (w 0x1fac078824a84a7 0x88a125c7730006 0x10a013c02d004e 0x7e401385410046) (w 0x78419e82530496 0x2c4398859d1a9a 0x20ea011c1c90cd2 0x16b4013c8af00ce))) (q (q (w 0xcb43b581f701d6 0x10643db818b0312 0x34ec39f86dd0966 0x1674002873b024e) (w 0xb601a86690cca 0x62c0138ad90659 0x2d401a86650b3a 0x1674016837b04e2)) (q (w 0x49c0158d3a804f 0xd0c015891e805b 0x8c013802d04e2 0xed401a80b10392) (w 0xbaa011c12d0b3a 0x239c04c870f166e 0x9e008848d11f2 0xe82016c2d90449)))) (q (q (q (w 0x19a447988db1a3e 0x1c82021c0350cca 0x9c39880430152 0x95a011c3ab0046) (w 0x1acc0e3827d0ce6 0xec09240678a36 0x2404081804c8077 0x159c1a980088163)) (q (w 0x17bc3b186b305a6 0x1a9c0f8803a8013 0x1b201dc57f0d42 0xed4004c0390012) (w 0xb32011c3ab0046 0x2b9c37486f90e52 0x1c3c2f782050ec2 0x19845b780350022))) (q (q (w 0x18e403388d88207 0x4433286690206 0x33d40134067806a 0x11c1a282408207) (w 0x167408e8df903fa 0x10940848d82808f 0xc945d0832f0d52 0xc7a092c70f03fa)) (q (w 0xb4093c1d90202 0x23cc6c786e90dfa 0xd6c67a8839024a 0xf74081837306da) (w 0x2e62016c023006a 0x43c0858ded1cc2 0x6a42c7811d0992 0x33d447a88390202)))))) (q (q (q (q (q (w 0x17d42f9815f0026 0xdb41b98361005a 0xf8c1ee835b0206 0xb600280350046) (w 0x2da40928baf0ec5 0x22bc6af81208207 0xc5445a41219202 0x37c090812d9aee)) (q (w 0x17d400985c7006a 0x9c08181990be6 0x3982081c0350022 0x1450281af075a) (w 0x57e398859d1a9a 0x1be4394803b0025 0x1d8c3b086b90dd2 0x444578b7503de))) (q (q (w 0x1acc161403b8e1e 0x167408e815f0076 0xd43a681250262 0x496011802d0206) (w 0x37bc06f815f0261 0x71e00a88ae8333 0x34843f684db14a5 0x42c08781a50eea)) (q (w 0x171c2ce8609000a 0x353408e84c90393 0x1cc401a80230b3a 0x78405488ac83c3) (w 0x40c39881250332 0x8c01a874d005a 0x16b430880ac805b 0xb940ec825e815b)))) (q (q (q (w 0xca411284250212 0x4040fe8ba1065e 0x49405688f2824b 0xdb41ad802d0e1e) (w 0xf5416d83731072 0x33d4011803507ba 0x131c74986d2824b 0x146404a81a902f6)) (q (w 0xa9c1cb80130202 0x4942fa85f30eb6 0xb6c1b683731072 0xf740cf835b19ea) (w 0x8c00883d507c6 0xafa092c035005a 0x2b401a80df0022 0x1aa4192417b806a))) (q (q (w 0x5402688af1d42 0xd40bd80ad006a 0x37c056812082f7 0x1d6c0098211006a) (w 0x5ec2e385f50be6 0x14e2090c70f0022 0x3ac36e8d1111da 0x11c19483451562)) (q (w 0x16746fc81fd1742 0x11c05681c6808f 0xd401181210e1e 0x353408e84c90392) (w 0x484398859d0332 0xd401680230e9a 0x37c4224047824a 0x22b409880a901d7))))) (q (q (q (q (w 0x1d340168125008e 0xb601180350022 0xb40368a1311cd 0x132016c0010046) (w 0xd6c1b883691962 0x11e016802307ba 0x403681210205 0x47617386128207)) (q (w 0x48639d82710e6d 0xee0368d8f0075 0x7dc0fe85ad038d 0x47409086dd0652) (w 0xb401181030b3a 0x262092c035008e 0x4c405488bf01be 0x11c0368125115a))) (q (q (w 0x443a6802d04ca 0xb60008023006a 0xd9a023c36d07b9 0xe4c48086b30552) (w 0xd41ee835b06a2 0x26601680110046 0xe443598da51075 0x20ea092c5ef0ec6)) (q (w 0xd6c1a88463067e 0x49405683730022 0x67c1c9809906e6 0xd401683dd07c6) (w 0xc9431c40998046 0x49601a86a90d66 0xca411282e5024d 0x2b431c412783fa)))) (q (q (q (w 0x11c3b18359024e 0xd6c02d84d70f26 0x4941ea800107ba 0x8c01680350132) (w 0x4e408081a8824f 0x49c0f585b702c6 0x16c26b8793008e 0xb41ee809906b6)) (q (w 0xf540008023006a 0x17bc0ea8254808f 0x1da423181348133 0x159c05380990aea) (w 0x19b410240998bde 0x24046f88098814f 0x26619388af002a 0xd41c98009015a))) (q (q (w 0x4023806d0046 0x64c4714009805a 0x3444140402d9a3e 0x33d40214047816a) (w 0x75c48041278012 0x27f44bd835b0efe 0x23f45738a050436 0x22bc00a81358cca)) (q (w 0xd400486650046 0x2b64502417b824e 0x4ca0c9c17b0046 0x198435982f90d32) (w 0x53417083288267 0x104c2d685c503ee 0x1b424680750b3a 0x49c0bd81930266)))))))) (q (q (q (q (q (q (q (w 0x8e00480230086 0x199431c835515cd 0x2b40118009006a 0x24011803900ce) (w 0x13dc2434009806a 0xf6c66e860f0a06 0x1e9c3eb87eb041e 0x16745d587a50ee6)) (q (w 0x253c01a4023993a 0x19c47e823080cf 0x19e01a80051bde 0x32c40d686bb0ea9) (w 0x19c02680758e1e 0x5e46a240678022 0x234c41b810901ce 0x45a38215148a))) (q (q (w 0x3292093c35b07aa 0x20467985c70756 0x49c4358755106e 0x44658895306b6) (w 0x2401a82c11032 0x19c47484d70002 0x401a83d505b6 0x2411a803c80cf)) (q (w 0x1aa432686e1009a 0x240441f88b5061e 0x1b401a80110606 0x19c08183ab0002) (w 0x23e41d580ea807b 0xf447982db004e 0x29e2013c0350022 0x57c730803d8316)))) (q (q (q (w 0x146f781af075a 0x16745d487311a9a 0xb0415a802280cf 0x2ea43988d4d0047) (w 0xd400480818b3a 0x13fc27d848681d7 0xefc0c782c50f4e 0x2ea43988d4d000a)) (q (w 0xbb402341278b3a 0xca2023c6dd0dc6 0x7f45018047024e 0x3ac0e3859d1752) (w 0x3ae01a800900ce 0x13641768d23008d 0x1c841928ba10652 0x280c0fe88f5000a))) (q (q (w 0x23cc05488ad0576 0x24013873101d6 0x126c03a4027806a 0x123448088e91962) (w 0x16745d4802280eb 0x17cc59681348047 0x4c394870f038e 0x8c45788091746)) (q (w 0x23f4008822100ea 0x198400482b30cca 0x1b2075c03515ce 0x8c075812798be) (w 0x88402188fd00ea 0xd400880270cca 0x241410140278012 0xd4056802d1aee))))) (q (q (q (q (w 0x1400080270c76 0x57e056829281d7 0x4013863b01d6 0xeac09640eb806a) (w 0x3ae01380eb0206 0xd4075811b05b5 0x273c00940eb804e 0x40e2e385f30c0a)) (q (w 0x40c349814f0075 0x19b447080ad05f2 0x9c359863b0566 0x19c040806d0b3a) (w 0x401a800901d6 0xdb43908e028077 0x3ac39880a91b22 0x9c31d874d0262))) (q (q (w 0xec01a800111ce 0x1ca42f98d8e80cf 0x2b417c86990026 0x239c03386b311c2) (w 0x9c01a80010076 0xb431d815e8077 0xec3348027091a 0xf4502402d806a)) (q (w 0xf40998126807b 0x1cc42ce8d4d0046 0xec10f8027005a 0xec02180350012) (w 0x2c4013c3270047 0x29c01a80230bde 0x1d2016c0230022 0x19843328221040a)))) (q (q (q (w 0xd40118011005a 0x8c01c83c10012 0x159c0cb881c805b 0xb042f7803518ca) (w 0x29c01a80230012 0x7aa01dc0230022 0xf60dd86230a2e 0x10a402389f102e9)) (q (w 0x1884216858f085e 0x494369404383fa 0x10c0f58699076a 0xaec15a802d0566) (w 0x148401c88bd11d6 0xd400482c10272 0x10e01d80230c72 0x256401e8b45106d))) (q (q (w 0xb401c81c10086 0xd416081390a42 0xec01185fb0012 0x4e429082b3060e) (w 0x2401a82c10076 0x2ee431c402d8046 0x148401686610cca 0xd4160803b0272)) (q (w 0x2601180090566 0x17bc01a81970131 0x8c01c800900da 0xe4004806d0ace) (w 0x44053402d8046 0x8c01c800900da 0x16940884009805a 0x8e0d883731ba6)))))) (q (q (q (q (q (w 0x542016c11d0509 0x210a01ac19d01a2 0x1ffa01dc8b7120e 0x54a01ec0f901fe) (w 0x10e297811701f2 0x11e00485d911c9 0x19e41a80330d79 0x1b64728d531069)) (q (w 0xee41f1828b1409 0x24243e582ff0c8e 0xb8c45b40758012 0x24340ca80750133) (w 0x183c2ce859b10d2 0x15c42eb80091212 0xed402740a78c1e 0x4fc08288b70153))) (q (q (w 0x1f340578045007a 0x24463789090b9a 0x2240da82c70192 0x140427b85fd104a) (w 0x60400480a709ea 0x1d40548d38814f 0x26604c890c80eb 0x14c2c8886900ea)) (q (w 0x1834304850109ee 0x244848181014e 0xb8c4584075800a 0x2a62ec8074814f) (w 0x2f4c73a8b9707c5 0x10bc02440ad8f96 0xbf436e86e10d5e 0xf9469c853704ce)))) (q (q (q (w 0x1824056836910c2 0x13dc3e587f70926 0x1260c08b670c1a 0x2b64bd88c911a5) (w 0x28c1e480350eb1 0x2240da82c7018e 0xd616881611022 0x3e400f805d017d)) (q (w 0x244428813f01ce 0x208c0448e21018e 0x41415781b705c6 0x13d45b380350022) (w 0x124c3c580490c1a 0x182428084f700a6 0x6040548bbd0c1a 0x1d4002800916ce))) (q (q (w 0xb8c0d988a8803f 0x11c304859d11c6 0x2447288df1172 0xc8401d401f803e) (w 0x244218df1121a 0xee00f85d9006b 0x22416381bf1cad 0x201c41789751082)) (q (w 0x13d428084f700a6 0x183450a86090092 0x1401a803b177a 0x1b4008801f0012) (w 0xf200fc009003e 0x26a01dc0e702b6 0xea01ec6010bfe 0x244637403b9212))))) (q (q (q (q (w 0xec0448e21027e 0x13d428084f7104a 0x41404c859d0c0a 0x2401e81ab116e) (w 0x1a143e4403d833e 0x6ac00f40498d12 0x25ec136837e80a7 0x1763d9819511a6)) (q (w 0x1b61e3829b0ead 0x13c08581850159 0x1d6414d86ab14ce 0x21a41e18b6d0792) (w 0x2ef402ec3c300ba 0x2430185ff0b3a 0x7c01e800502c2 0x13c6e0407580a6))) (q (q (w 0x48c1e480ad0e36 0x1b4048c4fd0113 0x5842ec86050786 0xf601e8d03000a) (w 0x1d401e80a71a99 0x238a01ec053003e 0x1d6454859d05c6 0xabc17182d711c5)) (q (w 0x22a40828075008e 0x2401e88e50356 0x358201ec01f033e 0xf42ec80478012) (w 0x20f402e4075803e 0x5ac30185ff0b3a 0x11c02980050066 0x242019c01f007a)))) (q (q (q (w 0x1b4302883509ee 0x1d45de805f0786 0x11c01980050012 0x7e00f803d00a6) (w 0x1a5c10982091a6d 0x34da019c2730e0e 0x1c1c34b803d8426 0x18ac019890c808f)) (q (w 0x242473581bd0e22 0x4400f86610012 0x14e02481b28067 0x54a019c0050066) (w 0xf4c01d830d0a5e 0x4240fb83cd048a 0xfd41d589390652 0x18ac2ce8209157a))) (q (q (w 0x6dc0828099055e 0x239473588b70e22 0x4417386610012 0x440b280468077) (w 0x11c49588b4808f 0x18ac388820911c2 0xcc01d86611cca 0x38545334047803e)) (q (w 0x17645b683c90d52 0x24ac151405d8c56 0x198402e406d85c6 0x11c036871100bb) (w 0xce019801f0076 0x1a5c1514035806a 0x167c0798df1021a 0x17401dc66102b2))))))) (q (q (q (q (q (q (w 0xec388803505ce 0x7e00f82e70066 0x2392019c0050365 0x7fc113403580ce) (w 0xc6c486403b80d6 0x11e2fd88431be2 0x2402ec9090461 0x7c6f7800500cf)) (q (w 0x2c7a035c00500a6 0x2b4044853709ee 0x166c2ce8b6d05a2 0x22dc191897c80db) (w 0x262c0364075921a 0x22c466b890480db 0x1674035807500da 0x7c00280090b1e))) (q (q (w 0x37bc033406b82c2 0x2432033c00500a6 0x2d5c0c383cf0296 0xf443bb84fd0926) (w 0x37bc1738189079a 0x4445b8909075a 0x2441e840758012 0x262c044cd0305a2)) (q (w 0x2db2048c16100ea 0x19c03a80910d0a 0x19e00f800500d6 0x22a2035cdef0461) (w 0x1674471806b19ae 0x1ae46f80050b1e 0xedc10b804f1901 0x13545fc40759316)))) (q (q (q (w 0xf241e8877501be 0x262c173818916da 0x19c472806b075a 0x7c6f780050012) (w 0x37bc002823080cf 0x20f4036859f107a 0x1400487830b3e 0x1d2035c067003e)) (q (w 0x1af4044406d8092 0x37bc1d6806d1316 0x25ec06b854080eb 0x20f46a680f31d5a) (w 0x24035804700ea 0xd4033801f000a 0xf201ac00900ce 0x4415b86970c56))) (q (q (w 0x11e37e85d0807b 0x287a033c1b51391 0x72c479406b83fa 0x3a3c21e801280eb) (w 0x167445a40898952 0x159c00d4091915a 0xd941bb87a08037 0x14a420a82908133)) (q (w 0x26e29d85410e6e 0x15942b08cd30025 0x29e00882628147 0x2f92054c0110ea9) (w 0x4461440af8022 0x2fe00880e48163 0x2622063c0110499 0x440ab40c98022))))) (q (q (q (q (w 0x35e008820681a3 0x8f2072c01106dd 0x16e419940118022 0x40e220818281d7) (w 0xc32051c51d0145 0x4360a3814301f2 0x15a4284843b02e1 0x43c085876e8223)) (q (w 0x48e2b389b68237 0x43e3bd810f0655 0x39e2092c73d1069 0x79c0d186330986) (w 0x49e12882ad0d36 0x45611f81150345 0x72096c7651201 0x272098c1c107b2))) (q (q (w 0x3bc180409d8b56 0xa7c45340ef85fa 0x4b609689028267 0x4e647780db1155) (w 0xcca09fc0091205 0x24486414b84e6 0x54600488b6829f 0xcea0a9c00911f5)) (q (w 0x1402941578562 0x234c136897a82b7 0x596002834682bf 0xedc5fe811312d9) (w 0xda409d80b28227 0x7641ad81568277 0xdb438a811282d7 0x53400e804082f3)))) (q (q (q (w 0x19b43f886970e0e 0x1902020c8e10c56 0x82c2b885e70b4e 0x262c6f781891236) (w 0x240403a883a82f7 0x4e609c88e68303 0x53c00480db11f5 0x22a406d88da8307)) (q (w 0x7dc2e38b20830b 0x61e1db8a1f0e66 0x23aa0c5c63f1409 0x241ca418f891a) (w 0x60e0c181508327 0x8043ab86d9070d 0x6561db80490f92 0x2392075c0eb1069))) (q (q (w 0x2442141978012 0x25e04b88aa8333 0x67633280cf115d 0xe82099c36d0265) (w 0x39466141a98782 0xe0c6be837881cb 0x179c6a741ad855e 0x5f648d8b2702fa)) (q (w 0x22c405581cd0792 0x8240d6871502ca 0x43a0d7c0090e22 0x3322076c0ed076a) (w 0x1aa400987570a2a 0x195c66981b90476 0x37ec0fb81091082 0x61c2268a1f17fa)))))) (q (q (q (q (q (w 0x22d40a783b705ce 0x238410481ad0296 0x159c38880090c56 0x52e11d8986821f) (w 0x5fe07c815502fd 0x46418682df0015 0x23c2086c10d022e 0x3a445583470012)) (q (w 0x96c1bc41b5800a 0x2400d82af035a 0x246c5408938835b 0x6020ddc5670792) (w 0x6f609f81791666 0x392086c1050219 0x23c4227850b0be2 0xadc0da8097068e))) (q (q (w 0x39600288e90352 0x5f20d7c62b035d 0xf240558715039a 0x3040d7810e82fb) (w 0xea20d7c0e5056e 0xff41bc8349024e 0xc40e180e9020a 0x22bc158801b055e)) (q (w 0x49e0728009037a 0x22dc1b680ed0ddd 0x43c1738731035a 0x49c15b80c1035e) (w 0x39600280e50012 0x1c1c23782730079 0x287c47c883903ee 0x18ac15b81791666)))) (q (q (q (w 0x23cc38881530182 0x23e201ec0e50742 0x23d40a9801102fa 0x39401e88ad11e6) (w 0xf401c8166807b 0x3b631d892b01cb 0xa32086c1b70219 0x1c6c2d18c45052e)) (q (w 0x2db435e81a5140a 0x39400288d90792 0x244a2839a821f 0x23c40b288aa824f) (w 0x18ec0728009024e 0x1e7c0d98394824f 0xadc09384d7031e 0x18ec0728009000a))) (q (q (w 0x596060801e824f 0x49e31d80e5024e 0x240b3cc5f11e1 0x3b40bec63b01ca) (w 0x1a44467810e81db 0x49c07684d705c6 0x912076c17d0c76 0x5f408282af1452)) (q (w 0x3b4093808d057a 0x39631d80e502ca 0xe82019c8eb0065 0x39403185eb01aa) (w 0x39245fe40d5928a 0x169c35584a119ce 0x14055873b164e 0xdb438a8ddd05ce))))) (q (q (q (q (w 0xdb44a040ed876e 0x23a447580ec821f 0x354072806311e2 0x25c0b983a0824f) (w 0x23c44758005024e 0x49e072806301aa 0x18c06a803311e1 0x35409381a901ca)) (q (w 0x17c17186908067 0x18c47880050bb2 0x135c3cf80e511d6 0x35401981270272) (w 0x3d40ec8a608067 0x8343ba8007059e 0xacc0fb810b0c8e 0x2a44195804f07be))) (q (q (w 0x141da8cf50356 0xb9c61d8909011a 0x56c07280091206 0x36ca031c033003e) (w 0x34e433e8493033e 0x1aac056810901ce 0xcac027871b00be 0xf242ec8b6d05a2)) (q (w 0xa54458801f000a 0x18c45788b705ce 0x5cc07280330012 0x1403188b1116e) (w 0x3e4064405f8012 0x146c33e85e502e2 0x18e01988410372 0x19f42f280f9069d)))) (q (q (q (w 0x373410c40ad8372 0x2b6056820d1d1e 0xcc2b4806311f1 0xacc16382a681ab) (w 0x2b2003c20d000e 0x12440ec80070ac2 0x2340ca86a901aa 0x2ccc02484570ad2)) (q (w 0xf417382950276 0x7dc084854300be 0xcc5fe810b143e 0x1b6c32487c8800f) (w 0xb3c012853d08ca 0x1432382fb0eea 0x1c740d387a8815b 0x44c05d8a7b07ba))) (q (q (w 0x238c24880ad0177 0xa5450f813b0092 0x13c2a1803d05ce 0xcc5fe810b076e) (w 0x13c09d80ba81ab 0x2ee5fe810b076e 0x2b4075c0eb11b5 0x13c50f8b330176)) (q (w 0x2ff40858491076e 0xf417382950092 0x1c06a80330a86 0x7a4312400780be) (w 0x15d446b80ad95a6 0x2ee45685671d1e 0x2ec756816b0fd1 0x22c400283c9009e))))))))) (q (q (q (q (q (q (q (q (w 0xf41738295116a 0x17c00380330a86 0x6e474780ac800f 0x5445a381990b72) (w 0x17c0a781530ace 0xf2003c033000e 0x2b6019854301da 0x1a4c0ec82b10c61)) (q (w 0x28744bd86e70de6 0x149469180bd0376 0x350467583650132 0x2c9c2f3810b0c8a) (w 0x246c1958a05009e 0xb9c48580050792 0x1c546ee80330156 0x17c01e80ad115a))) (q (q (w 0xcc003890b0a86 0x2b40ef8150815b 0x150c02f803d000e 0x45c1a940078066) (w 0x198c4ac88f900c6 0xcc2a18007007a 0x13c1ad83a680bf 0x8bc549813b17fa)) (q (w 0x20e4383869703a6 0xedc1738661000a 0x150c01e866312b2 0x5c2031c08d0066) (w 0x146c0e98e8f015e 0x2564046805f00c6 0x150c003803d0cc6 0x238a02fc15b0066)))) (q (q (q (w 0xf4331805f01d6 0x1c019854302b6 0x62c5b6405f9666 0x18e07288af0792) (w 0x4c0318e8f1159 0x15a4046811103a6 0x39402f88b51cca 0x33e402fc0070066)) (q (w 0xf447a80ec80c7 0x28a056c0330a86 0x5c430e85550aae 0xcc00480e50a36) (w 0x20f407640a38372 0x2b4087858f0146 0x150c01e866312b2 0x237c07640a38066))) (q (q (w 0x150c01e86630146 0x18c1db8d570066 0x8ca031c05f000e 0x1a2c30e40a39162) (w 0x22b44d3851b0bd2 0x2aa429a882f0146 0x15a4046811103a6 0x17c38a80631cca)) (q (w 0x1c330803301ca 0x6644f18a9280bf 0x53c38386971bf6 0x222031c2e70ca6) (w 0x66404e814f003a 0x104c09e86f10296 0x2e542f48c6f02e2 0x1f441a9828f0a36))))) (q (q (q (q (w 0x4c296806302a6 0x15a404681d30222 0x198402f81511cd6 0xcc00480e5000e) (w 0x28140fb80e0800f 0x7604681050792 0x1c00e801f0065 0x17e0868032803b)) (q (w 0x1b7c16784ab0ff1 0x288c30785d70a82 0xb9c3c18e3901e6 0x39400489091206) (w 0x15a402f8d610332 0xcc004801d000e 0x53a00fc033003e 0x17c19081991be2))) (q (q (w 0x7400f8e6b0ad2 0x1c019800901ca 0x20e40188840803b 0x70c15783fe803f) (w 0x7640ab810511f2 0x3ab4079835b0602 0xcc02f801f05ce 0x23e4171883880c7)) (q (w 0x22601980630ace 0x16642d484d10f95 0x942a0846908ca 0x3cc3e28775059e) (w 0x42c04480ef1d5a 0x141e480fd0656 0x256401e82e7052a 0x150c031856711ea)))) (q (q (q (w 0x3d42a040258066 0xe2408d85a708ba 0x42c6a083650132 0xcac02785e70d0a) (w 0x141e4891b164e 0x2ac38a82e7052a 0xcc2a1803d004a 0x2344e081a2804b)) (q (w 0x18e1578661020a 0x7c03181850545 0x256402f83d501ca 0x150c01e80250cc6) (w 0x18c41c401f8066 0x198c4ac805f01d2 0x18e0198543007a 0x17c0728aa902b1))) (q (q (w 0xf4012866312b2 0x7c38a80330a86 0x66200fc02500c6 0x54c2b3805f1be2) (w 0xcc00e801f0306 0x20ea003c00707aa 0x76003882f00d6 0x171c30684f511a1)) (q (w 0x3e407f80c90ab6 0x8540a3819f028a 0xb3c366401f800e 0x183c2a085d51162) (w 0x167c50a890716ce 0x67c22b801f003a 0x8540a280e7028e 0x57c142401d800e)))))) (q (q (q (q (q (w 0x2400e89031212 0x1c10a814501ce 0x32bc5d3847c803b 0x67c0a2801f020e) (w 0x10240038215028e 0x7433585c70882 0x24241188150803b 0x46400580210a0a)) (q (w 0x1400e8109022e 0x22ba00ec0070012 0x1024003815b1882 0x74043807d0016) (w 0x54419a8824803f 0x2c204801f1206 0x1a4045808700fa 0x760038009003a))) (q (q (w 0x22b450f806b0341 0xd4003801d02a6 0x11d413082f6803b 0x14ac18981cf0a7a) (w 0x1f746f780bd00da 0x85c1ae82370f42 0xedc0bc8b3303f6 0x4ec50f898b00d6)) (q (w 0x54c45688f505ce 0xd200fc007000a 0x7600f801d0ad2 0x229c00382b50775) (w 0x7e0038d99000a 0x2c0108bfd00b9 0x50c63a8109022e 0x240038005042a)))) (q (q (q (w 0x8600e81b90ace 0x6406c8275000d 0x51c03b8dab0bd2 0x48c0dc8567042a) (w 0x4cc00f835b0232 0x2c02280050092 0x3e407f80071b32 0x6600e802101ce)) (q (w 0x51c0b180771049 0x159c0048007042a 0x2c08c801d0372 0x6401080f901fe) (w 0x77470e81428033 0xef456682310e86 0xfb400380051666 0x1c0248215077a))) (q (q (w 0x66200fc01d0ace 0x6600c801f168e 0x25ec2e38e191c01 0x2b6c07380b111a6) (w 0x42408588af0286 0xf240c4832b01be 0x159c002821505ce 0x6445b88b1003a)) (q (w 0x17ec4d380070012 0x3a2a00ec019003a 0x42c700871d06c6 0xf240c4832b0506) (w 0x7e003800505ce 0x20bc00488b71162 0x2e200cc019003a 0x1c02c807d00ae))))) (q (q (q (q (w 0x65c2268186803b 0x19a4330856915ce 0x23f40d94021800e 0x1c44012c8f31206) (w 0x156c24184e30532 0x198400480050886 0x7408c80070cca 0xcc1238ae68067)) (q (w 0x6e408c8009000e 0x840a3814510e2 0x4b200ec119003a 0x92010c0070cca) (w 0x241d18025800a 0x6400386650cc2 0x65c46f81b28067 0xcc022c8db007b))) (q (q (w 0x1c00c8669000a 0xd4c1da81248067 0x45c00580330372 0x19a40a48145033e) (w 0x640038215003a 0x2c20480248093 0x1c3328009010e 0x1c3348005008a)) (q (w 0x845a3825880af 0x24043800b0812 0x7402b80070cca 0x1043b288e280b3) (w 0x1645738041832e 0x74334804900ae 0x12600c8007042a 0x16604384090015)))) (q (q (q (w 0x94019808f0089 0x19a4004800500ae 0x1c10a801d0cca 0x40c04740258032) (w 0x1d41ab883a8067 0x8600386650042 0x104019c0590065 0x2401285fb0042)) (q (w 0x85400e86690cc2 0x1240738019000e 0x15a401e8958803b 0x19a42a18005003a) (w 0x22da00ec0070032 0x199445780091026 0x19a4454819d115a 0x6600e80070032))) (q (q (w 0x374305893106f9 0x246248824803b 0x25ec49588c88043 0x8416888d31316) (w 0x5840db868f01ce 0x47c00c83d5003a 0x1e400385c7177a 0x120c271819b09ea)) (q (w 0x156c004807d0cf2 0x762b484430232 0x1c0a98c4111e5 0x1a00ec01d0043) (w 0x38cc4fe40259882 0x242414281fd03b6 0x960038009004a 0x50413480690455))))))) (q (q (q (q (q (q (w 0x2c4fe80f9049e 0x42c0db85e51c02 0x1d6441d804f0212 0x24ac00f83c91316) (w 0x240c47e85d905a2 0x14010801d004a 0x242b4801907aa 0x13b45e2401d800e)) (q (w 0x3408c80b10532 0x3622087110ad2 0x2c22086730321 0x15a400680590812) (w 0x7600e8009004b 0x171c43283cb006d 0x70c004801b149a 0x5c38a8019003a))) (q (q (w 0x7401880070012 0xb4481403d8032 0x2400b803d1212 0x6400e8031000e) (w 0x18a42d080b6805b 0x10242b48019149a 0x7600e802d0a36 0x2448183c90269)) (q (w 0x64003801d0cca 0x2c02c8190805b 0xb42048441001a 0x7433085690012) (w 0x379c3148032801b 0x293428d85ed0126 0x198400685690386 0x3600c8009003a)))) (q (q (q (w 0x764808df11075 0x84016c00d0069 0x2400c80170062 0x310400e4017800e) (w 0x6401680210036 0x7600b8731000e 0x7448482851205 0x1c0048017023a)) (q (w 0x7600f8840802f 0x60c00e801b11f1 0x6200ec01907aa 0x7200bc0170022) (w 0x5e0168017120a 0x1447d88f502f5 0x76003811d05ce 0x62430f858f0415))) (q (q (w 0x20f401b898b0b8e 0x37c46f7801b0332 0x70c003811d05ce 0x5c00e85670032) (w 0x236a00bc009005a 0x2aa441a801b02e6 0x238c38a88df000a 0x65c00c8ae70022)) (q (w 0x1c00b8669001a 0x37c0088422801b 0x140d983c90f3e 0xe540c783a1000e) (w 0x1e004800d09ae 0x24006892b02cd 0x1e00683a1000e 0x135c007800d0351))))) (q (q (q (q (w 0x4600680070bf6 0x1c2f58179012d 0x233c008800d0012 0x3400380090bd6) (w 0x3603b800a800f 0x461db81fd01ed 0x1f3a00bc00704fd 0xc1200cc0070716)) (q (w 0x1c00a401b800e 0x7e16480d6803b 0xb2a010c12f1439 0x3ec005402d800e) (w 0xe2c01f82c901ae 0xd343ef87f30152 0xac41f3869714be 0x71423b4031800e))) (q (q (w 0x19406982a100f2 0xac41f380c1011a 0xce2b4800702ee 0x2b7437f8a6f0ac5) (w 0x34458b82f1063a 0x4640d18065058e 0x78c2ce85c500f6 0xcc15883e70806)) (q (w 0x1c2fd83d502ee 0x2c04282a0806b 0xf60ae8842806f 0x100c0f18035006d) (w 0xf9c2e281290066 0x1c2fd83d50562 0x6c0168031009a 0x19946124035800e)))) (q (q (q (w 0x1340408cf4807f 0x14ac0254041800e 0x1260208034808b 0x15fc05f8c6f0abd) (w 0x1bc437c86fb03e6 0xe7c0238749063e 0x17142c787830202 0x12e00385690d2e)) (q (w 0x2941ad839f1865 0x13e00386790d2e 0x284368844309e1 0x20940e9851f0472) (w 0x89c15982c100d2 0x7640f881f3007e 0x19940fe804b009e 0x15a434b8053027e))) (q (q (w 0x1c2fd80250cf2 0xb944ed404b800a 0x1714080839f063e 0xa1c65c404f800e) (w 0x242402788430362 0xb52027c19703fa 0xfc01d822700de 0x24240fe804f03b2)) (q (w 0x29a02bc1970cd2 0x1adc185805997e6 0x9cc0fa87f1091e 0x17600386970b8a) (w 0x1740298057027d 0xd402480050096 0x4642af40498012 0x1bfc20f800b0192)))))) (q (q (q (q (q (w 0x4a44598e410de6 0x12e00385690b8a 0x147c07d80c90905 0xb040348825028a) (w 0x4401f822718de 0x1c2b4866503fa 0x23f40d9813e80a7 0x7640f9805300af)) (q (w 0x9433c80410096 0x1400385fb0012 0x14e73f81b28097 0x13e00481fd009e) (w 0x4fc46e83b11075 0x31c444b804f11fa 0x13e00386970b8a 0x274408c8a0b1049))) (q (q (w 0x90c44d82e50016 0x14a02fc0070202 0x334189405383fa 0x65c01d806f0eea) (w 0x1a402f80530f06 0x39fc11382c10572 0x2b9c00481fd007e 0x2a402c405380ae)) (q (w 0x14c13981f50d6e 0x13c0ec81f103e6 0x142e280410d2e 0xd402480070096) (w 0x240d988f0806b 0xd6002803511d6 0x17ec00380150065 0x3a1a019c00712fe)))) (q (q (q (w 0x1c542fd80910042 0x7444084021800e 0x20bc01b899900f6 0x540bb81291152) (w 0xf9c20181e30b8a 0x25fc02680070562 0x7c01b4041800e 0x1f7c09480a90716)) (q (w 0x100c0f1804114be 0x25fc1f385c50066 0x54200fc0070562 0x6a019c007002a) (w 0x143c140401f803e 0x2ed45018003058a 0x8413881d9044a 0x3a1c33281fd143a))) (q (q (w 0x9445888af0122 0x19e400485fb002a 0xcc02680070e2a 0x35bc29a4003800e) (w 0x1be418f857f03b2 0x1d2402381011526 0x163c2cf8681105e 0x15a434b86790b8a)) (q (w 0x14d2010c007002a 0x764113806903a6 0x1a0441780a51526 0x1c34b86790b8a) (w 0x19940fe80210d7a 0x540128569115e 0xc00380090bf6 0x5a402240038066))))) (q (q (q (q (w 0x337420a84fd1a22 0x4842e5809b0522 0x19a413d8d03143a 0x17ec45488b10122) (w 0x54003804d0e2a 0x1a044be4021800e 0x106003858f0b3e 0x22bc17281fd1449)) (q (w 0x1a5c2e28c71063e 0x5441781010d02 0x1bc1244045800e 0x7f401d822702ea) (w 0x1fc3a2403b800e 0xec457805d04e6 0x20bc080804503b2 0x22c445485c50d02))) (q (q (w 0x1af40038041002a 0x22a433480411a06 0x7c0018021002a 0xe00380050066) (w 0xd400180070105 0xdf467f803c8007 0xb40bb8031009a 0xc00483e70562)) (q (w 0x3c26b401f800e 0x972010c54319fe 0x352c499809f080a 0x2d46cf854b06e2) (w 0x1a4c01587370e7e 0x104c481814d0d8e 0x8c29c86690cca 0x29ac02685270002)))) (q (q (q (w 0x7c01081931212 0x242a180050b8a 0x22da000c0070006 0x1c0048015128a) (w 0xc5a000c0010006 0xe00385c504ee 0x16a00ac5670021 0x29c35b81f5001e)) (q (w 0x1c247804d0032 0x189c1ad817e801f 0x7dc10f8abf0166 0x27b44fa401f8372) (w 0x1ad42858629157e 0x1c16580308043 0xae00383188047 0xc7a018c0070639))) (q (q (w 0x1c07d4033800e 0xee00382f2806b 0xbc201ec0070b89 0x1c0544041800e) (w 0x11e0038380808b 0x21b2024c0070ef1 0x1c365404b800e 0x14e0038402809f)) (q (w 0xbe202bc0070739 0x1c0264059800e 0x1760038854809b 0x40202fc007091d) (w 0x1c02a4063800e 0x1ae00383e680ab 0x5da036c0070251 0x1c0fa406f800e)))))))) (q (q (q (q (q (w 0x1e00381e280eb 0x1b4106828f006d 0x1de035803d005a 0x11a03cc0230099) (w 0xbb40c68a7b088e 0x299c356832f0652 0x744568489076e 0x40b0804b11ea)) (q (w 0x11e03c81fd009a 0xec01a8057014d 0x15a4008404b854a 0x1b8c2d4853e80af) (w 0xca44c0841701e2 0x1ab415d82d506be 0x10a456389110bbe 0x11cc217848914ce))) (q (q (w 0x7f447a883911b6 0x109408f407d876e 0x5403e407f95d6 0x6a4023800500ae) (w 0x5603c8001091a 0x1f1c0b6804b06a5 0xf246e38338808f 0x5445686650ace)) (q (w 0x1234000801d0352 0x1fa00ac07903fa 0xcbc239835b0212 0x6640cb83b51222) (w 0x22dc0278567008e 0x12340d4802711f6 0x8c0fe80010032 0x5600a801d009a)))) (q (q (q (w 0x1ac41c85ab0185 0x2b7437f8614804f 0x159c03b847700a6 0x1ec069806100ca) (w 0xb401e806d006e 0xe400d404780d6 0xc41ad8027008e 0x68c06880410056)) (q (w 0x1bc036803700f6 0x18ec000803d005a 0x9e00a82b100d6 0x22b42b4801102a5) (w 0x348c515402b803a 0x9ac5e689d10fc6 0x36742ef81e50216 0x246435686ab01fa))) (q (q (w 0x54c2448715076e 0x236c33388f503fa 0x141d088ad0056 0x7401380150002) (w 0x19c0b188248057 0x4454b8117006a 0x38c30e40318ace 0x5442b381b9161a)) (q (w 0x1aa47314037803a 0xacc03486d10906 0xcc0ec803f044e 0x287439d869306b6) (w 0x1c5401b882f0b56 0x7f4332803102a2 0xec28d8567003a 0xd4c08b8561006a))))) (q (q (q (w 0xc601e83550cf2 0x18c0a0822d0019 0x105c01489b4801b 0xed407e87750652) (w 0x32c11482270572 0x18c0a0800d00d2 0x7f4332821d1cfe 0x1c441281c1152e)) (q (w 0x462b38011032e 0x54433280e30671 0x159c00e80090022 0x14fa008c0050062) (w 0xe243b7845d179e 0xbb40288d230f42 0xcbc13582790dc6 0x1ab4355864313a2))) (q (q (w 0x1c541db84891326 0x199473f85eb03da 0x1400e81fd0012 0x54013802b0022) (w 0x1d4c0228b148023 0x1d413986a90d6e 0x29a00ac03d0d2e 0x4c4ff80170512)) (q (w 0x16434986990f6a 0x27e413586a909ba 0x540268715164e 0x240a98025076e) (w 0x744708711115a 0x23cc1d0862b00be 0x560088001007a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,97),(1,1044945077330706596),(2,67),(3,1108012515349430312),(4,255),(5,9798992004),(6,7969714102104635883665),(7,15503990908),(8,103),(9,14631420108),(10,224),(12,2072763),(13,14362001448),(14,193),(15,21102939022283789454091475384512664418266298785831),(16,8560329705424105840681),(17,2072616),(22,1515560),(23,7674638256168252850309),(25,1098981675118133396),(26,1220755),(28,1843287),(29,1466515),(30,245),(33,118210050629779),(36,945840594210685075),(38,2064508),(41,1112516664732614820),(42,14362804310),(44,130857723289815),(45,139103322161238),(46,117657744490582),(47,1892525),(49,1286293),(51,7933005261541938987153),(53,1351720),(54,134152767963283),(55,1286184),(57,74357498236005668642996367),(83,12483674284),(99,12483698833),(103,127008694264009),(109,16980385985),(138,70126183868681498664402984),(152,1139534415615680657),(155,4095636603756207259692),(159,15436071014),(168,12885934144),(177,4362412049),(183,1135012671898640540),(192,1035896090862026780),(204,10470015004),(246,123709420994624),(344,1908776),(425,123709488177298),(582,1015895),(603,314474552821518694062750154812),(607,9076811514592278274195),(702,1013430327178821792),(757,139653077975166),(771,123709420699676),(787,1013429777288773836),(788,127008694149255),(929,123705862881296),(969,7896071240446439505981),(1000,15101141125),(1136,15503909071),(1160,4362567709),(1164,69827377741886),(1214,16980345020),(1274,95668719894569),(1280,1108012517094449353),(1312,10133946406),(1324,936835043887792261),(1362,9076870068535266394247),(1375,127007486189734),(1382,35738288988177),(1393,69827377463325),(1395,126457259827241),(1399,9076843046387410083975),(1405,972865490374549513),(1427,69827377872958),(1429,9298194926832661831741),(1591,1144032512986611838),(1641,9076811514592278274198),(1708,68723839320093),(1713,1013406682913554568),(1785,572025876515258397),(1881,134155922415817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573052 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xd6c40e813112f9 0x3c0c0891102c6 0x1adc053400f809a 0x22ba00bc05f00b2) (w 0x16c00c8017001e 0x123434b802301b6 0x37ca000c001009a 0x20ec48181150566)) (q (w 0x14c001800702de 0xb4037806d06a6 0x1cc401e806b0562 0xdc409b4003803a) (w 0x12dc48c8b2706c2 0x19c566881c800f 0x2b8a007c117006a 0xd4c007883b1656))) (q (q (w 0x3e1db8731019e 0x18c1148afb065d 0x2cac15a81f90372 0x23f457384b7000e) (w 0x27d200bc3b70e62 0x195c55280070512 0x1459386a90d0a 0x2c25f80128033)) (q (w 0x3140178aef012a 0x6e438885671ac6 0x1c4400c40238a42 0x3c00b862b0cda) (w 0xc2b38005076e 0x4400a80010012 0x31bc021800c801f 0x14840118a59018e)))) (q (q (q (w 0x58c0cc88250e86 0x1c4403983b51ab2 0x4fc315866d11c2 0x440008003001e) (w 0xe00a85670012 0x4c197810919a5 0x16432b869903ee 0x1c441e48b270d52)) (q (w 0x22bc315866d11c2 0x42b3800302a2 0xe00a801d0022 0xd6c11281d90065) (w 0x1c25b82b503f2 0x16c400f4007876e 0x2afc6f980130c0e 0x242f581f7043e))) (q (q (w 0x18a4005801d03da 0xedc5208140801b 0x189a007c1b90ad6 0x4ac02481550042) (w 0x242f586f5001e 0x2c02e801d03da 0x15f4009400f8c52 0x1540dc800f1402)) (q (w 0xf4759866d0c56 0x3e3e8856b0a36 0x3c303879315c5 0x2c01d8007001a) (w 0x18a475987d100ba 0x17ac0008005007a 0x23ac00e81ed0012 0xe400188e90036))))) (q (q (w 0x1a005c011002a 0x12dc37b879300c6 0x2c46c86690032 0x23ac315866d076e) (w 0x6c47485eb03da 0xf400480390006 0x4400a8001000a 0x3a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h42 h44 h58 h59 h60 h64 h76 h91 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2573052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3870,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z954 27),Z1659,Z2444⟩,⟨⟨Z179,Z4024,Z179,Z179⟩,(R u85 Z1110 85),Z1868,Z2700⟩,⟨⟨(R u76 Z497 76),Z4152,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2029,(R u121 Z2943 121)⟩,⟨Z721,Z1525,(R u101 Z2310 101),Z3412⟩⟩,⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z1002,(R u114 Z1757 114),(R Z2485 u128 128)⟩,⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨(R u76 Z594 76),Z1340,(R u120 Z2057 120),Z3129⟩,⟨(R u15 Z779 15),Z1546,Z2343,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z1799,Z2604⟩,⟨⟨Z401,Z4085,Z401,Z401⟩,Z1199,(R u101 Z1936 101),Z2850⟩,⟨(R u76 Z613 76),(R u21 Z1456 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3205 u128 128)⟩,⟨(R u76 Z821 76),(R u27 Z1566 27),(R Z2378 u106 106),Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R (R Z1839 u44 44) u164 164),Z2647⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1228 120),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨Z671,Z1504,Z2221,(R Z3260 u128 128)⟩,⟨(R Z908 u50 50),(R (R Z1630 u64 64) u160 160),Z2399,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3898,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z184 76),Z4029,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1129,(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1322,(R u120 Z2043 120),(R u121 Z2979 121)⟩,⟨(R u15 Z727 15),Z1532,(R u101 Z2320 101),Z3420⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u148 148),Z1771,(R Z2511 u50 50)⟩,⟨⟨Z333,Z4067,Z333,Z333⟩,(R u85 Z1167 85),Z1905,Z2806⟩,⟨(R u76 Z598 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u57 (R u42 Z2070 42) 57),(R u121 Z3143 121)⟩,⟨(R u15 Z786 15),Z1551,(R u42 Z2347 42),Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),Z1809,Z2613⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,(R u120 Z1215 120),(R u101 Z1940 101),(R u120 Z2895 120)⟩,⟨(R u76 Z617 76),(R u85 Z1475 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3209⟩,⟨(R u21 (R u1 Z836 1) 21),(R u27 (R u15 Z1572 15) 27),Z2383,Z3661⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u21 Z1078 21),(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨⟨Z465,Z4126,Z465,Z465⟩,(R u57 Z1242 57),(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨Z684,Z1511,(R u76 Z2258 76),Z3317⟩,⟨Z923,Z1634,Z2409,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R u101 (R u65 Z1704 65) 101),Z2463⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R u15 Z530 15),Z1330,(R u120 Z2049 120),(R u121 Z3039 121)⟩,⟨(R u15 Z736 15),Z1538,(R u42 Z2330 42),Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,Z1782,(R u114 Z2589 114)⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,(R u85 Z1171 85),(R u37 Z1910 37),(R Z2830 u56 56)⟩,⟨(R u76 Z602 76),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u121 Z2109 121),Z3158⟩,⟨Z793,Z1557,Z2359,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),Z1814,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1219,(R u37 Z1959 37),(R u120 Z2908 120)⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),Z2203,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1600 u79 79) u91 91),Z2388,Z3668⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,(R u21 Z1085 21),Z1849,(R u114 Z2677 114)⟩,⟨⟨(R u42 Z477 42),Z4132,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u121 Z1268 121),(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨Z698,Z1515,(R u37 Z2278 37),Z3322⟩,⟨(R u114 Z927 114),Z1640,Z2416,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R Z1735 u50 50),Z2476⟩,⟨⟨Z291,Z4041,Z291,Z291⟩,(R u21 Z1143 21),(R u101 Z1891 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨(R u76 Z547 76),Z1336,(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨(R u15 Z744 15),Z1542,(R u42 Z2336 42),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1028,Z1791,(R u114 Z2593 114)⟩,⟨⟨(R Z375 u136 136),Z4079,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1190,(R u37 Z1915 37),(R u120 Z2840 120)⟩,⟨(R u76 Z609 76),(R u76 Z1437 76),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z816 76),(R u15 Z1561 15),Z2371,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),Z1819,Z2643⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1496,Z2217,(R (R Z3237 u59 59) u191 191)⟩,⟨Z883,Z1614,(R u15 Z2392 15),Z3742⟩⟩,⟨⟨⟨Z174,Z4019,Z174,Z174⟩,(R u85 Z1106 85),Z1857,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u76 Z486 76),Z4139,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1288,Z2018,(R u121 Z2939 121)⟩,⟨Z713,Z1519,(R u37 Z2290 37),Z3328⟩,⟨(R u27 Z941 27),(R Z1655 u128 128),(R Z2432 u79 79),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3871,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z956 27),(R u37 (R u1 Z1666 1) 37),Z2450⟩,⟨⟨Z180,Z4025,Z180,Z180⟩,(R u85 Z1111 85),Z1869,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z499 76),Z4153,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1313 u58 58) u154 154),(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨Z722,Z1527,(R u101 Z2311 101),Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z1760 u106 106),(R Z2486 u128 128)⟩,⟨⟨Z300,Z4049,Z300,Z300⟩,(R u85 Z1158 85),(R u101 Z1898 101),(R u114 Z2796 114)⟩,⟨(R u76 Z595 76),(R u27 Z1353 27),Z2059,(R u121 Z3132 121)⟩,⟨(R u15 Z780 15),Z1547,Z2344,Z3522⟩⟩,⟨⟨⟨Z87,Z3960,Z87,Z87⟩,Z1039,Z1800,Z2606⟩,⟨⟨Z402,Z4086,Z402,Z402⟩,(R Z1205 u56 56),(R u101 Z1937 101),Z2858⟩,⟨(R u76 Z614 76),(R u21 Z1461 21),Z2170,(R Z3206 u128 128)⟩,⟨(R u76 Z822 76),(R u15 Z1569 15),(R Z2380 u106 106),Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z1840 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨Z680,Z1506,Z2222,(R Z3261 u128 128)⟩,⟨Z920,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 (R u65 Z1692 65) 101),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u76 Z185 76),Z4032,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1130 21),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4161,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1325,(R u120 Z2045 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u15 Z730 15),Z1533,(R u101 Z2322 101),Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u148 148),Z1773,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4069,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1168 85),(R u37 Z1906 37),Z2823⟩,⟨(R u76 Z599 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 (R u42 Z2074 42) 57),(R u121 Z3144 121)⟩,⟨(R u15 Z787 15),Z1553,(R u42 Z2348 42),Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),Z1810,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,Z1216,(R u101 Z1941 101),(R u120 Z2904 120)⟩,⟨Z618,(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1573 15),Z2385,Z3663⟩⟩,⟨⟨⟨Z151,Z4007,Z151,Z151⟩,(R u21 Z1080 21),Z1845,(R (R Z2670 u50 50) u56 56)⟩,⟨⟨(R u42 Z466 42),Z4127,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u57 Z1245 57),(R u101 Z1997 101),(R u121 Z2932 121)⟩,⟨Z687,Z1512,(R u76 Z2267 76),Z3318⟩,⟨(R u114 Z924 114),Z1635,Z2411,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z988 u91 91),Z1712,Z2465⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,(R u21 Z1140 21),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨(R u27 (R u15 Z531 15) 27),Z1331,Z2050,Z3105⟩,⟨(R u15 Z740 15),Z1539,Z2332,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,Z1785,(R u114 Z2590 114)⟩,⟨⟨Z363,Z4074,Z363,Z363⟩,Z1182,(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨(R u76 Z604 76),Z1431,(R Z2112 u106 106),Z3168⟩,⟨Z797,(R u27 Z1558 27),Z2365,Z3604⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),Z1815,Z2639⟩,⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,(R u37 Z1960 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z650,(R u85 Z1488 85),Z2205,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1605 u79 79) u91 91),(R u15 Z2389 15),Z3670⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4015,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1103 85),Z1852,(R u120 Z2679 120)⟩,⟨⟨(R u42 Z478 42),Z4134,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u121 Z1271 121),Z2009,(R u121 Z2936 121)⟩,⟨Z699,Z1516,(R u37 Z2281 37),Z3323⟩,⟨(R u114 Z929 114),Z1646,Z2420,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,(R u114 Z1750 114),(R Z2482 u128 128)⟩,⟨⟨Z293,Z4043,Z293,Z293⟩,(R u21 Z1144 21),(R u101 Z1892 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨(R (R Z564 u79 79) u91 91),Z1337,(R u120 Z2054 120),(R u57 Z3117 57)⟩,⟨(R (R u15 Z747 15) u143 143),Z1543,(R u42 Z2340 42),Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1031,Z1796,Z2594⟩,⟨⟨(R Z377 u136 136),Z4080,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1193,(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨(R u76 Z610 76),(R (R Z1442 u91 91) u124 124),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z818,Z1562,Z2375,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z1822,Z2644⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1224 120),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1500,Z2218,Z3257⟩,⟨Z894,Z1620,Z2394,Z3746⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4020,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1107 85),Z1865,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u76 Z488 76),Z4140,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1305,Z2020,(R u121 Z2940 121)⟩,⟨Z718,Z1520,(R Z2299 u173 173),Z3351⟩,⟨(R u27 Z944 27),(R Z1656 u128 128),Z2435,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3872,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z181 76),Z4027,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1112 85),Z1870,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z502,Z4158,Z502,Z502⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2035 u56 56),(R u121 Z2945 121)⟩,⟨Z723,Z1529,(R u101 Z2313 101),Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u148 148),Z1765,(R Z2487 u128 128)⟩,⟨⟨(R u15 Z320 15),Z4065,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u85 Z1159 85),(R u101 Z1901 101),(R u114 Z2797 114)⟩,⟨(R u76 Z596 76),(R u27 Z1355 27),Z2064,(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),Z1548,Z2345,Z3524⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z1040,Z1801,Z2607⟩,⟨⟨Z403,Z4089,Z403,Z403⟩,(R Z1206 u56 56),(R u101 Z1938 101),(R u120 Z2888 120)⟩,⟨(R u76 Z615 76),(R u21 Z1462 21),Z2188,(R Z3207 u128 128)⟩,⟨(R Z827 u79 79),(R u27 (R u15 Z1570 15) 27),(R Z2381 u106 106),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R (R Z1842 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1235,(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z681,Z1507,Z2254,(R Z3262 u128 128)⟩,⟨Z921,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z187 76),Z4033,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1131 21),(R u37 Z1878 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u27 Z528 27),Z4167,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1326,Z2046,(R u121 Z3036 121)⟩,⟨(R u15 Z731 15),Z1536,Z2325,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,Z1774,(R u114 Z2573 114)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4070,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1169 85),(R u37 Z1907 37),Z2824⟩,⟨(R u76 Z600 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z791,(R u27 Z1554 27),Z2353,Z3598⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3987,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1052 21),Z1811,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1217 120),Z1957,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u15 Z619 15),(R u85 Z1482 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u21 (R u1 Z847 1) 21),Z1583,(R u15 Z2386 15),Z3665⟩⟩,⟨⟨⟨Z153,Z4008,Z153,Z153⟩,(R u21 Z1081 21),Z1846,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R u42 Z469 42),Z4128,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z1998 101),(R u121 Z2933 121)⟩,⟨Z690,Z1513,(R (R Z2270 u106 106) u124 124),Z3319⟩,⟨(R u114 Z925 114),Z1637,Z2413,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u42 Z1723 42),Z2468⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,(R u21 Z1141 21),(R u101 Z1889 101),(R (R Z2776 u50 50) u56 56)⟩,⟨(R u27 Z532 27),Z1334,(R u120 Z2051 120),(R u57 Z3106 57)⟩,⟨(R u15 Z742 15),Z1540,Z2333,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1026,Z1787,(R u114 Z2591 114)⟩,⟨⟨Z370,Z4077,Z370,Z370⟩,Z1187,(R u37 Z1912 37),(R u120 Z2838 120)⟩,⟨(R u76 Z606 76),(R u76 Z1432 76),(R u42 Z2124 42),Z3178⟩,⟨(R u76 Z814 76),(R u27 (R u15 Z1559 15) 27),Z2369,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z1817,Z2641⟩,⟨⟨(R Z429 u137 137),Z4101,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1221 120),(R u37 Z1961 37),(R (R u120 Z2910 120) u128 128)⟩,⟨Z651,(R u85 Z1490 85),Z2213,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1606,Z2390,Z3689⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4016,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1104 85),Z1854,(R u120 Z2680 120)⟩,⟨⟨(R u42 Z479 42),Z4135,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 Z1280 121),Z2011,(R u121 Z2937 121)⟩,⟨Z700,Z1517,(R u37 Z2284 37),Z3325⟩,⟨Z930,Z1653,Z2425,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,Z1751,Z2483⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1154 u151 151),(R u101 Z1894 101),(R u120 Z2793 120)⟩,⟨(R u76 Z592 76),Z1338,Z2055,(R u57 Z3118 57)⟩,⟨(R (R u15 Z748 15) u143 143),Z1544,(R u42 Z2341 42),Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,Z1797,Z2600⟩,⟨⟨Z395,Z4083,Z395,Z395⟩,Z1194,(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨(R u76 Z611 76),(R u21 Z1449 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨Z819,(R u15 Z1563 15),(R Z2376 u106 106),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z1824,Z2645⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1501,Z2219,(R Z3258 u128 128)⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3749⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4021,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1108 85),Z1866,(R u114 Z2689 114)⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2022,(R u121 Z2941 121)⟩,⟨Z719,Z1521,(R u101 Z2304 101),Z3359⟩,⟨(R u27 Z945 27),(R Z1657 u128 128),Z2437,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3896,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,(R u37 (R u1 Z1677 1) 37),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u76 Z182 76),Z4028,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1128,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z510 u106 106),Z4159,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1316,Z2042,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u15 Z725 15),Z1530,(R u101 Z2317 101),Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),Z1770,Z2488⟩,⟨⟨(R Z323 u5 5),Z4066,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R u101 (R Z1904 u69 69) 101),(R u114 Z2798 114)⟩,⟨(R u76 Z597 76),(R u27 Z1358 27),(R u57 (R u42 Z2067 42) 57),(R u121 Z3138 121)⟩,⟨(R u15 Z785 15),Z1550,(R u42 Z2346 42),Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,Z1808,Z2610⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,Z1213,(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨(R u76 Z616 76),(R Z1470 u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3208 u128 128)⟩,⟨Z830,(R u27 Z1571 27),Z2382,Z3651⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,(R u21 Z1077 21),(R (R Z1843 u44 44) u164 164),Z2657⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨Z683,Z1510,(R u76 Z2256 76),Z3263⟩,⟨(R u114 Z922 114),Z1633,(R u15 Z2402 15),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u91 91),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z190,Z4035,Z190,Z190⟩,(R u21 Z1132 21),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1328,Z2048,(R u121 Z3037 121)⟩,⟨(R u15 Z734 15),Z1537,Z2329,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3946,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1017,Z1775,(R u114 Z2588 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4072,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨(R u76 Z601 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2106 121),Z3155⟩,⟨Z792,(R u15 Z1556 15),Z2358,Z3601⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3988,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1813,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z414 1),Z4094,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1218 120),Z1958,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u15 Z621 15),(R u85 Z1484 85),(R (R Z2196 u59 59) u171 171),Z3227⟩,⟨(R u21 (R u1 Z849 1) 21),Z1588,Z2387,Z3666⟩⟩,⟨⟨⟨Z157,Z4013,Z157,Z157⟩,(R u21 Z1083 21),Z1848,(R u114 Z2676 114)⟩,⟨⟨Z476,Z4131,Z476,Z476⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z1999 101),(R u121 Z2934 121)⟩,⟨(R Z695 u142 142),Z1514,Z2276,Z3321⟩,⟨Z926,Z1638,Z2414,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u42 Z1727 42),Z2472⟩,⟨⟨Z289,Z4040,Z289,Z289⟩,(R u21 Z1142 21),(R u101 Z1890 101),(R u120 (R u114 Z2790 114) 120)⟩,⟨(R u76 Z542 76),Z1335,Z2052,(R u57 Z3111 57)⟩,⟨(R u15 Z743 15),Z1541,(R u42 Z2335 42),Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3951,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1027,Z1788,(R u114 Z2592 114)⟩,⟨⟨Z373,Z4078,Z373,Z373⟩,Z1188,(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨(R u76 Z607 76),(R u76 Z1434 76),(R u42 Z2135 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z815 76),(R u27 Z1560 27),Z2370,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),Z1818,Z2642⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u37 Z1969 37),(R (R u120 Z2911 120) u128 128)⟩,⟨Z654,(R u85 Z1493 85),Z2214,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1608,(R u15 Z2391 15),Z3694⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4017,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),Z1855,Z2683⟩,⟨⟨(R Z480 u12 12),Z4136,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1282 u91 91),Z2016,(R u121 Z2938 121)⟩,⟨Z705,Z1518,(R u37 Z2287 37),Z3327⟩,⟨Z936,(R Z1654 u128 128),(R Z2430 u79 79),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z996,(R u114 Z1754 114),(R Z2484 u128 128)⟩,⟨⟨(R Z297 u69 69),Z4045,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨(R u76 Z593 76),Z1339,(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨Z777,Z1545,(R u42 Z2342 42),Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1037,Z1798,Z2601⟩,⟨⟨Z400,Z4084,Z400,Z400⟩,Z1196,(R u101 Z1934 101),Z2849⟩,⟨(R u76 Z612 76),(R u21 Z1452 21),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z820 76),(R u27 (R u15 Z1565 15) 27),(R Z2377 u106 106),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z1831,Z2646⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1227 120),(R Z1983 u167 167),(R u57 Z2926 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1503,Z2220,(R Z3259 u128 128)⟩,⟨(R Z906 u50 50),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3756⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4022,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1109 85),Z1867,(R u120 Z2692 120)⟩,⟨⟨(R u76 Z496 76),Z4149,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2026,(R u121 Z2942 121)⟩,⟨Z720,Z1524,(R u101 Z2307 101),Z3384⟩,⟨Z946,(R Z1658 u128 128),Z2439,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
