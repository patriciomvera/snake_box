import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2722154 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 16040845519) (lf 13946306041455445753914)) (node (lf 13892722831) (lf 29140413874196) (lf 136903762026649) (lf 3227925)) (node (lf 12282175639) (lf 16980091053) (lf 61029808136231) (lf 3187075)) (node (lf 10805780625) (lf 5839118407) (lf 7315726385) (lf 10805780625))) (node (node (lf 11074084997) (lf 3154436111) (lf 5839151123) (lf 141304224653501)) (node (lf 10134659219) (lf 105015642742935) (lf 1567303803656110156) (lf 3227941)) (node (lf 18143619751945) (lf 106115691372719) (lf 66527500755045) (lf 105565196386356)) (node (lf 15369412773) (lf 4765294601) (lf 2007251) (lf 15369412773))) (node (node (lf 13355786375) (lf 1450033) (lf 121510599237829) (lf 141304358985967)) (node (lf 10182981044251920580612) (lf 12685107355) (lf 17114587355) (lf 3277117)) (node (lf 1794203) (lf 35738356260897) (lf 7315693645) (lf 117660629778496)) (node (lf 12282290311) (lf 6241787981) (lf 16712114357) (lf 12282290311))) (node (node (lf 84122371432581) (lf 3959873587) (lf 51682885550102) (lf 141304291852480)) (node (lf 7822230218758660702340) (lf 11658630518499585720364) (lf 486445941139456068) (lf 3277149)) (node (lf 14966841499) (lf 6778626117) (lf 7449927759) (lf 138552827412566)) (node (lf 127555161342088) (lf 1695823) (lf 16577650871) (lf 127555161342088)))) (node (node (node (lf 1106053) (lf 12684992677) (lf 1712209) (lf 17114816731)) (node (lf 2951695242168969052172) (lf 1098981675319574676) (lf 136354006204568) (lf 3227927)) (node (lf 118209782161559) (lf 69823350956091) (lf 495453140528185382) (lf 3342715)) (node (lf 12953329817) (lf 6912794631) (lf 60480119504944) (lf 12953329817))) (node (node (lf 13221666949) (lf 4058562945784431820814) (lf 14698602707) (lf 9445872513900345000124)) (node (lf 14161207443) (lf 1107986125593821334) (lf 16980353243) (lf 3227943)) (node (lf 17593863929864) (lf 140200686117039) (lf 8121032807) (lf 138550545711156)) (node (lf 125905692565637) (lf 57179302821896) (lf 2023635) (lf 125905692565637))) (node (node (lf 11208417415) (lf 12953460911) (lf 8117540287063797563540) (lf 9445881521099734106334)) (node (lf 12147925139) (lf 16845889723) (lf 17114587343) (lf 3350935)) (node (lf 12684845197) (lf 35738289143840) (lf 7315497005) (lf 136352327729216)) (node (lf 127005338427527) (lf 7315628109) (lf 16443547861) (lf 127005338427527))) (node (node (lf 9731940485) (lf 12550840499) (lf 119311441649815) (lf 3195139)) (node (lf 30238247673863) (lf 139101174472891) (lf 130307766132933) (lf 3244383)) (node (lf 999903581619568790) (lf 6778560517) (lf 69826438291535) (lf 2031736)) (node (lf 163831125229612) (lf 6375989319) (lf 141303956185305) (lf 163831125229612)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 14027440332) (lf 68727732019293)) (node (lf 7674638256168252850312) (lf 1499191) (lf 8255168603) (lf 3195163)) (node (lf 12282159239) (lf 69823216705591) (lf 9076870068535266394310) (lf 100065759117336)) (node (lf 55528894341157) (lf 127008023109831) (lf 1007667) (lf 55528894341157))) (node (node (lf 1543577607) (lf 16040468655) (lf 1744981) (lf 2089087)) (node (lf 29138736029715) (lf 4228358203) (lf 16980353229) (lf 3195179)) (node (lf 720660063086346376) (lf 17114325179) (lf 991337) (lf 117659958689846)) (node (lf 56628540203047) (lf 745549) (lf 2056371) (lf 56628540203047))) (node (node (lf 1122313) (lf 11879686289) (lf 9003002018649834291348) (lf 9445881518900173848766)) (node (lf 12147957909) (lf 1548349) (lf 194620404039779) (lf 3162443)) (node (lf 990879889287708812) (lf 141300197728433) (lf 139104127590605) (lf 125358553464916)) (node (lf 15637733541) (lf 14027432077) (lf 16712130791) (lf 15637733541))) (node (node (lf 11610988677) (lf 12550824083) (lf 8191327264458147414166) (lf 3293443)) (node (lf 47832446984199) (lf 12953559221) (lf 8707908163813707907236) (lf 3342687)) (node (lf 1318945) (lf 11953940565911115702276) (lf 140203773452463) (lf 138553766936676)) (node (lf 12483674284) (lf 7449731087) (lf 1153058410315186392) (lf 12483674284)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 5839167571) (lf 68727664902204)) (node (lf 1812111379) (lf 34088551858198) (lf 9224371956933029675162) (lf 3277089)) (node (lf 7896026202252887867526) (lf 11732696719070832541742) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 12148121765) (lf 126458200178887) (lf 67076786634802) (lf 12148121765))) (node (node (lf 4764917767) (lf 12819226767) (lf 50583239802900) (lf 69827176546398)) (node (lf 46730922074117) (lf 4228341787) (lf 1576312102422495310) (lf 3326251)) (node (lf 155037179535378) (lf 17114325167) (lf 16712016101) (lf 136351656640566)) (node (lf 1324114368627269638) (lf 1794255) (lf 9224480056518695862450) (lf 1324114368627269638))) (node (node (lf 1677860873) (lf 1466419) (lf 52232641372183) (lf 141304358969537)) (node (lf 12147925125) (lf 35738221977645) (lf 59930162520133) (lf 3293515)) (node (lf 990895282853150860) (lf 1153027620231053472) (lf 130307430383788) (lf 1753174)) (node (lf 96768164659336) (lf 15906611405) (lf 17114783959) (lf 96768164659336))) (node (node (lf 1216014783430647814) (lf 29140480991253) (lf 9076798001593970114710) (lf 3178761)) (node (lf 10268893331) (lf 16980123837) (lf 1892455) (lf 3309933)) (node (lf 158333969637392) (lf 116561924366468) (lf 139654017433774) (lf 139653412798566)) (node (lf 7315267629) (lf 14027448463) (lf 8389615707) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 12685025453) (lf 14966972559) (lf 17114833147)) (node (lf 11745222791) (lf 32988905898004) (lf 136354006221012) (lf 3326229)) (node (lf 14429659287) (lf 9298023808194401697964) (lf 495453140528414790) (lf 3219847)) (node (lf 12953329817) (lf 6912860231) (lf 7315529777) (lf 12953329817))) (node (node (lf 13221568645) (lf 7449468967) (lf 14430150867) (lf 139104127525053)) (node (lf 10403094675) (lf 855784546461073558) (lf 1567320846287716428) (lf 3326245)) (node (lf 17593863946260) (lf 12953575607) (lf 7047274597) (lf 1474612)) (node (lf 15369281669) (lf 5436399625) (lf 2007219) (lf 15369281669))) (node (node (lf 10134610055) (lf 4362477615) (lf 121510599237781) (lf 141304358887647)) (node (lf 10268876947) (lf 16845873339) (lf 140202699579599) (lf 3244351)) (node (lf 12550627475) (lf 35738356162593) (lf 7315693613) (lf 1572928)) (node (lf 15503646887) (lf 7315529805) (lf 16980549861) (lf 15503646887))) (node (node (lf 9731907717) (lf 3691405331) (lf 122610110881991) (lf 141304157634752)) (node (lf 1237015) (lf 11658900736126696767532) (lf 486445941139456036) (lf 3293533)) (node (lf 12819030159) (lf 5167947781) (lf 7449927727) (lf 139652339056726)) (node (lf 127555161325704) (lf 5436465223) (lf 2039929) (lf 127555161325704)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 663631) (lf 17114816699)) (node (lf 6493974569610265067656) (lf 1098977826827436180) (lf 6376104027) (lf 3277079)) (node (lf 12282159251) (lf 35738356211759) (lf 131407277777095) (lf 1179664)) (node (lf 12953329809) (lf 56630687948871) (lf 59380607877168) (lf 12953329809))) (node (node (lf 13221798021) (lf 11879702695) (lf 14430134419) (lf 9445872513899808129212)) (node (lf 12013756563) (lf 1107989974220062870) (lf 139103053717709) (lf 3309863)) (node (lf 119307280507017) (lf 17114341567) (lf 8121032805) (lf 139650057355316)) (node (lf 125906229436549) (lf 57179973926920) (lf 2023603) (lf 125906229436549))) (node (node (lf 13355901063) (lf 11879702673) (lf 9003002018649834406036) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 12550824091) (lf 1144036915530088654) (lf 3227973)) (node (lf 14832607387) (lf 35738289045536) (lf 68726792429645) (lf 138551351017536)) (node (lf 127005875298439) (lf 6241755149) (lf 16443547829) (lf 127005875298439))) (node (node (lf 95117487743109) (lf 12148170899) (lf 118211661586583) (lf 3227907)) (node (lf 47830433718279) (lf 12685107381) (lf 130307497435301) (lf 3277151)) (node (lf 999903581619568782) (lf 55531042086981) (lf 69826438291503) (lf 2064508)) (node (lf 1433773) (lf 7449731143) (lf 1153058410315284712) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 14027440272) (lf 68727732019261)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 6376087579) (lf 3326235)) (node (lf 14429642887) (lf 69823216672815) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 55528894275589) (lf 118211393151111) (lf 811091) (lf 55528894275589))) (node (node (lf 2617319431) (lf 12819226791) (lf 51132995624981) (lf 69827243663455)) (node (lf 46730922074131) (lf 4094124083) (lf 1826911) (lf 3244331)) (node (lf 972865490711134356) (lf 12819292335) (lf 136904835916005) (lf 1490998)) (node (lf 56628003266567) (lf 745551) (lf 1859795) (lf 56628003266567))) (node (node (lf 1140924423) (lf 106114751766673) (lf 1761367) (lf 9408965512754617893054)) (node (lf 14295441557) (lf 35738222026805) (lf 15504023779) (lf 3195211)) (node (lf 990895282853200020) (lf 869299194305052832) (lf 139104127590573) (lf 126458065109076)) (node (lf 11879637129) (lf 14832738501) (lf 16712130775) (lf 11879637129))) (node (node (lf 13758472325) (lf 837769598330101906) (lf 9076798002144061571222) (lf 3318163)) (node (lf 10256632912558071889926) (lf 139101174472885) (lf 9003056068993060733092) (lf 3228003)) (node (lf 35736342700049) (lf 125908377247941) (lf 131407143362735) (lf 139653278580836)) (node (lf 1417261) (lf 4058707078566841466894) (lf 1153058410180968664) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 6107603027) (lf 68727664771132)) (node (lf 3422724115) (lf 30239925518358) (lf 1810525) (lf 3293473)) (node (lf 1253401) (lf 106115691405495) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 11611185285) (lf 117661570228358) (lf 2023669) (lf 11611185285))) (node (node (lf 4765048839) (lf 16040583343) (lf 46734747664404) (lf 69827176546366)) (node (lf 46732801155093) (lf 8254906427) (lf 1576329145188302926) (lf 3195187)) (node (lf 155037179789339) (lf 9371810785588751548590) (lf 136355080093924) (lf 138550679928886)) (node (lf 12282355879) (lf 14631420108) (lf 16980582645) (lf 12282355879))) (node (node (lf 9739988966106397196292) (lf 3691421747) (lf 51682885648454) (lf 141304224751809)) (node (lf 14295408773) (lf 68723839311925) (lf 59930162520101) (lf 3342667)) (node (lf 12819112087) (lf 1153027620096835744) (lf 138554371571884) (lf 125358687682646)) (node (lf 127555161342116) (lf 14832738445) (lf 17114783927) (lf 127555161342116))) (node (node (lf 9731956871) (lf 33538661720085) (lf 136903762043093) (lf 3211529)) (node (lf 100615582834835) (lf 12685058221) (lf 61029808365639) (lf 3211631)) (node (lf 1319065) (lf 125358017388676) (lf 7449976913) (lf 138555109113976)) (node (lf 4094009381) (lf 14966972615) (lf 8389615675) (lf 4094009381))))) (node (node (node (node (lf 155655) (lf 11879686285) (lf 16040714383) (lf 16980599003)) (node (lf 13892968591) (lf 846776247694688404) (lf 119311374647448) (lf 3162391)) (node (lf 100615582834823) (lf 1564735) (lf 495453140528414758) (lf 3277179)) (node (lf 12953329809) (lf 6912925767) (lf 60480388137040) (lf 12953329809))) (node (node (lf 13221601413) (lf 4228243471) (lf 14698586323) (lf 9445872513900345131228)) (node (lf 14161191059) (lf 1107989974220161190) (lf 139103053766869) (lf 3162407)) (node (lf 13745371906056) (lf 140200686117047) (lf 8121032807) (lf 125356405981236)) (node (lf 99517413499013) (lf 5436383241) (lf 2056439) (lf 99517413499013))) (node (node (lf 11208351879) (lf 4362477613) (lf 119311307415701) (lf 141304358887615)) (node (lf 99516071190675) (lf 12819325107) (lf 14967038159) (lf 3277119)) (node (lf 14698111123) (lf 35738221944865) (lf 8389501005) (lf 125357211287616)) (node (lf 15503515783) (lf 6241755205) (lf 16980549845) (lf 15503515783))) (node (node (lf 10268778629) (lf 11289668611578937106450) (lf 122610110881943) (lf 3162371)) (node (lf 30238247673875) (lf 106115557187765) (lf 468429893160960036) (lf 3342685)) (node (lf 855771900466610318) (lf 6778691653) (lf 8523735119) (lf 1867876)) (node (lf 385069) (lf 6376005711) (lf 141303956299993) (lf 385069)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 663629) (lf 1144052860663316666)) (node (lf 7674566190327676371080) (lf 9002857884217955877012) (lf 8255152219) (lf 3293463)) (node (lf 14429642899) (lf 69823350956087) (lf 128108608413863) (lf 125353990062096)) (node (lf 106113677861009) (lf 56630687883271) (lf 1007715) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 14698569875) (lf 9335178535360133824700)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 14832804045) (lf 3326247)) (node (lf 119307817394325) (lf 12819325111) (lf 860261) (lf 105565330604086)) (node (lf 1026919682631049348) (lf 57179973910536) (lf 2056419) (lf 1026919682631049348))) (node (node (lf 13356032135) (lf 106114751783057) (lf 9002984002601856041108) (lf 9445881521099733975230)) (node (lf 117110136283283) (lf 16845856923) (lf 1859683) (lf 3342661)) (node (lf 14832607393) (lf 35738154827808) (lf 68726792429613) (lf 139650862661696)) (node (lf 1035927981531652230) (lf 14027432133) (lf 16443416757) (lf 1035927981531652230))) (node (node (lf 11611021453) (lf 12550856883) (lf 122609976533143) (lf 3252619)) (node (lf 47832447000599) (lf 139100906021045) (lf 9003074085041039229124) (lf 3293535)) (node (lf 999903581619536014) (lf 46734412128261) (lf 13503584176538181550126) (lf 2080894)) (node (lf 1532077) (lf 5302181903) (lf 1153058410315284696) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 8707709976289488437388) (lf 14027423888) (lf 68726792364093)) (node (lf 1204243) (lf 34638307581975) (lf 14967087323) (lf 3178785)) (node (lf 14429905047) (lf 11732417495893935570990) (lf 8781695141208057757862) (lf 1245208)) (node (lf 1315079681447600132) (lf 127007486173319) (lf 811059) (lf 1315079681447600132))) (node (node (lf 4764803079) (lf 11745419407) (lf 51132995510293) (lf 69827243532351)) (node (lf 46732801122323) (lf 4094124059) (lf 69825364451415) (lf 3260715)) (node (lf 972865490711134344) (lf 140200551833775) (lf 15638257893) (lf 125356540198966)) (node (lf 56628540137479) (lf 181425459019852) (lf 1859763) (lf 56628540137479))) (node (node (lf 1677795335) (lf 12953460881) (lf 52232641470535) (lf 141304359002361)) (node (lf 99516071190661) (lf 68723839311931) (lf 15436906723) (lf 3244363)) (node (lf 990895282853200012) (lf 1153027620231151776) (lf 130307497500845) (lf 136353669906516)) (node (lf 15637717129) (lf 15906480325) (lf 16712130743) (lf 15637717129))) (node (node (lf 13758734477) (lf 1482805) (lf 9076770979996205891734) (lf 3326211)) (node (lf 10256777027746147745798) (lf 12953559213) (lf 9003074083391570215076) (lf 3309923)) (node (lf 158331889188880) (lf 117111747289221) (lf 140203773255855) (lf 136354877866086)) (node (lf 3288703013) (lf 14027448519) (lf 2056315) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 5704933395) (lf 68726725247036)) (node (lf 5570224147) (lf 34088551759894) (lf 68725718605909) (lf 3178789)) (node (lf 18143619768341) (lf 12953575611) (lf 1908841) (lf 139648178307096)) (node (lf 15369347237) (lf 126457663250566) (lf 2056437) (lf 15369347237))) (node (node (lf 10134560903) (lf 16040452239) (lf 50583239688212) (lf 69827176415294)) (node (lf 46732801122309) (lf 4501284810151336230938) (lf 140202699612375) (lf 3309875)) (node (lf 1269907) (lf 1581121) (lf 1941613) (lf 139650191573046)) (node (lf 11745419399) (lf 1679437) (lf 16712114405) (lf 11745419399))) (node (node (lf 9731907719) (lf 3959857203) (lf 51682885648406) (lf 141304291885304)) (node (lf 14295670933) (lf 68723839311917) (lf 55531981545509) (lf 3178845)) (node (lf 10403111055) (lf 1613893) (lf 1957999) (lf 126458199326806)) (node (lf 1044931881714614408) (lf 15906480269) (lf 16577781975) (lf 1044931881714614408))) (node (node (lf 113809185431687) (lf 32988906012708) (lf 119311441764505) (lf 3244303)) (node (lf 118207768879251) (lf 139100905971885) (lf 61029808365607) (lf 3285391)) (node (lf 1319057) (lf 125358554259588) (lf 7449976881) (lf 139654620758136)) (node (lf 7315234853) (lf 16040714439) (lf 8523833435) (lf 7315234853))))) (node (node (node (node (lf 141838207991812) (lf 15906250925) (lf 8781650092566125265038) (lf 16980598971)) (node (lf 927837190414786694) (lf 1098981675319574692) (lf 136354006220952) (lf 3211543)) (node (lf 118207768879239) (lf 35738356244535) (lf 468430992672604198) (lf 3309947)) (node (lf 10805780625) (lf 5839052807) (lf 60480388137008) (lf 10805780625))) (node (node (lf 11074183301) (lf 7449600047) (lf 14295916691) (lf 9445872513900345131196)) (node (lf 12013723795) (lf 1107989974220161174) (lf 14832853205) (lf 3211559)) (node (lf 17593863946248) (lf 12953575599) (lf 860263) (lf 126455917625396)) (node (lf 125906229502117) (lf 57179973926980) (lf 2023651) (lf 125906229502117))) (node (node (lf 13355835527) (lf 4362477585) (lf 9003002018649834406084) (lf 140204578824383)) (node (lf 117108257235091) (lf 12819325083) (lf 17114587351) (lf 3326271)) (node (lf 12684845205) (lf 35738289143856) (lf 8389500973) (lf 126456722931776)) (node (lf 127005875364007) (lf 7315497029) (lf 16980549813) (lf 127005875364007))) (node (node (lf 10268844169) (lf 12282405043) (lf 135804250415303) (lf 3187075)) (node (lf 47830433718291) (lf 12953559227) (lf 486445941139210276) (lf 3211615)) (node (lf 999887088542466190) (lf 5704818693) (lf 8523735087) (lf 1884262)) (node (lf 483375) (lf 7449747535) (lf 141303956283609) (lf 483375)))) (node (node (node (lf 9798992004) (lf 12684992653) (lf 663569) (lf 2072701)) (node (lf 7674638256168252850316) (lf 1098981675319459988) (lf 6376087635) (lf 3326231)) (node (lf 118209782145171) (lf 69823350956079) (lf 131407143297191) (lf 98966247473176)) (node (lf 1351717) (lf 12027736550504854511622) (lf 1007699) (lf 1351717))) (node (node (lf 1105927) (lf 11879702671) (lf 981902380739747986) (lf 9445872510601273245884)) (node (lf 1220629) (lf 1531963) (lf 16980353237) (lf 3162411)) (node (lf 119307280490633) (lf 140200551866551) (lf 8121032805) (lf 116560447045686)) (node (lf 1368103) (lf 647245) (lf 2056403) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 12953460909) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 6913040483) (lf 3260743)) (node (lf 846764701211852940) (lf 141300197744817) (lf 13429788191944442740780) (lf 1736788)) (node (lf 11208532105) (lf 15906513101) (lf 17114800375) (lf 11208532105))) (node (node (lf 13758505101) (lf 12282388627) (lf 9076798002144061571270) (lf 3260675)) (node (lf 47832446984211) (lf 16980091067) (lf 9003074085041039229092) (lf 3318163)) (node (lf 999903581216882830) (lf 55531042021381) (lf 140203773452495) (lf 126459138850916)) (node (lf 1532079) (lf 7449862223) (lf 1121531563521933528) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 1728595) (lf 68727664902236)) (node (lf 1543675923) (lf 34088551858214) (lf 14967070875) (lf 3244321)) (node (lf 118209782145159) (lf 11732696719620923932718) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 1315106069726666756) (lf 127008023044231) (lf 679987) (lf 1315106069726666756))) (node (node (lf 2617434119) (lf 16040452263) (lf 50583239802948) (lf 69826438225983)) (node (lf 29138736029701) (lf 4228341811) (lf 69825364418639) (lf 3309867)) (node (lf 972865490711117960) (lf 17114325175) (lf 16712016103) (lf 126456051843126)) (node (lf 1324087980348203014) (lf 1695949) (lf 1728691) (lf 1324087980348203014))) (node (node (lf 1677795333) (lf 864788446912544912) (lf 52232641470487) (lf 141304359002305)) (node (lf 117110136316053) (lf 68723570860085) (lf 1876069) (lf 3260747)) (node (lf 990895282450497676) (lf 9445602264933595480224) (lf 139104127393965) (lf 139652204838996)) (node (lf 15637815433) (lf 13758931085) (lf 17114783975) (lf 15637815433))) (node (node (lf 918828891648401540) (lf 33538661834773) (lf 9076798002144061472918) (lf 3350935)) (node (lf 10256777044238822162438) (lf 139101174472877) (lf 9003074085041038983332) (lf 3342691)) (node (lf 158333969637400) (lf 125908377182341) (lf 131407076245678) (lf 138553901154406)) (node (lf 4094042157) (lf 16040730831) (lf 8523849851) (lf 4094042157)))) (node (node (node (lf 10000343173) (lf 4228243495) (lf 6107619411) (lf 141304224653533)) (node (lf 3025491222364862709779) (lf 100617327796375) (lf 68725718556749) (lf 3195173)) (node (lf 13745439023113) (lf 140200686117051) (lf 7047274597) (lf 100067638165556)) (node (lf 12148056197) (lf 5436399685) (lf 2007267) (lf 12148056197))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 117112149942421) (lf 69826371108926)) (node (lf 10182836929063844724740) (lf 12819341499) (lf 14967070935) (lf 3178813)) (node (lf 1532059) (lf 35738356260913) (lf 8389501029) (lf 116561118134336)) (node (lf 15503581351) (lf 5436448837) (lf 16712114389) (lf 15503581351))) (node (node (lf 10268778631) (lf 3557187603) (lf 47834259308566) (lf 141304291885248)) (node (lf 117110136283269) (lf 68723570810925) (lf 59930162274341) (lf 3244381)) (node (lf 12819062935) (lf 5704884293) (lf 8523735143) (lf 136353804124246)) (node (lf 127554490237064) (lf 8707854109071898083468) (lf 16577781943) (lf 127554490237064))) (node (node (lf 11745239183) (lf 32988906012692) (lf 136903762043033) (lf 3178773)) (node (lf 10268893319) (lf 16980091061) (lf 56631493189671) (lf 3252619)) (node (lf 1581217) (lf 1630279) (lf 7449747505) (lf 139654889193596)) (node (lf 7315365933) (lf 13893165199) (lf 8523833403) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18b23c0c38508b5 0x16ac1554783895e 0x2ec09142a38546 0xa142d1828e8557) (w 0x3640d282fb050b 0x1e1613382a6851f 0x1e1e06c819f0509 0x11723c4c5f70c79)) (q (w 0x82c0a7478b8832 0x163c21b420b8412 0x14b4273478d8c2e 0x7c23c7c53f06ca) (w 0x18f23c8c31f0652 0x167431547938b1e 0x2ec13f462b8c5e 0x11ba3cac25b0c5f))) (q (q (w 0x13da3cbc5d90986 0x65a278c4f10b3e 0x199433384f78d3a 0x8f40434799800e) (w 0x16ac2da85128f37 0x1e7e07681228f3b 0x15623d0c55f0c75 0xf5414681a10332)) (q (w 0x49a3d1c5b7087e 0x164414c47a580b2 0x1ea62cb845c8f4f 0xa43d5c0cb001d) (w 0x11223d6c4470896 0x112a224c4510b42 0x171431284518b5e 0x1ec612d82988f5f)))) (q (q (q (w 0x1ece2e286030c49 0x11ca3dac4190871 0x1ee608187b78bb2 0x1eee07c80ff001d) (w 0x11c623885a908ed 0x1d0a23bc59b0511 0x1efe3b587bd8cb6 0x1f0618e832703e1)) (q (w 0x140a3e1c1830269 0x195c31447c5899e 0x166c2f847c78c06 0x1c0c36945f18be6) (w 0x1f2620c845a8be7 0x1d0a3e5c5250b11 0xc8c39e47cd8f86 0xcdc15147cf8656))) (q (q (w 0x1f4e2c984e48fa3 0x1f562ed8337054d 0x1cb23ebc5e1054d 0x18e23ecc74d0faa) (w 0x163c31c47db8bee 0x10ea3efc45b0fbb 0x17dc31d47e18832 0x1f9630186268fc7)) (q (w 0x18f23f3c2670fa9 0x1fae2fb87e9861a 0xb3a3f6c1c5009d 0x14843b247ef8c0e) (w 0x1a4638186908fe3 0xa223f9c17b02c9 0x5ec09847f58b56 0x1fe612781f08fef))))) (q (q (q (q (w 0xa5a3fdc25b0501 0x59a110c2250442 0x14f431647fd82f6 0x19ce339868c8fff) (w 0x1a362dd85c50ea9 0xed435b86ef0db1 0x704154480183d2 0x20162ea85ec9007)) (q (w 0x334403c26b0511 0xfb41f887de9013 0xfc618282a687db 0x1ae60f486770d71) (w 0xa9a3efc4230895 0x704151480b8bb6 0x13a407c323101b 0x165427248118382))) (q (q (w 0xbfc2e386289027 0x205e30381f0902b 0x1a223dcc4c70f71 0x157c31f46898dfe) (w 0x206e2d182a89033 0x207625785c50895 0x207e25384ad0775 0x1a3a410c2670511)) (q (w 0x8040f8468f8cee 0x209609e80ac9047 0x20a6065882784de 0x20ae0e185df0a31) (w 0xa8a416c2ff0511 0xcbc0f8482f8376 0xa342db844e865f 0x20ce32a85ea9063)))) (q (q (q (w 0x1d0a41ac323054d 0xc341a548378312 0x16a42db82a89073 0x20f62ed82a89077) (w 0x7a241fc5970875 0x168c31246b78d6e 0x10b40a284989083 0x10b62d28628828b)) (q (w 0x20b613385c71059 0x18723d6c81f0f59 0x1a404548438a7e 0x211e2fb861a908b) (w 0x3a424c30d052d 0x212e06780c38186 0x156a426c0cf026d 0x125c265484f87aa))) (q (q (w 0x125e0b6816507f6 0x1341cd84230f59 0x1eb61ae83a68997 0x19aa428c6030c91) (w 0x1c35988538dfe 0x13cc106855a90ab 0x8340f1485789da 0x7c2106c55b040e)) (q (w 0x1b5242cc2ed05fa 0x214e1da800710a6 0x186242dc53d0c31 0x6bc14d485d85b6) (w 0x218612d827c90bf 0xa2a431c58d09c5 0xd9421b486584ce 0x504254849890cf)))))) (q (q (q (q (q (w 0x21ae0a0849890d3 0xa5a436c55109dd 0x96c14b486f8b2a 0x21ce29683a690e3) (w 0xbbe177830103e1 0x5b40b382c70675 0xcee33b8674858f 0x78c2798207109d)) (q (w 0x19de0d0867589de 0x138243ac0af0879 0x21e621b88778b26 0xa24196820903e1) (w 0x21ee13387850516 0x201a43ec26d0b71 0x1e1c00788078192 0x2206064882c90ff))) (q (q (w 0x20b2441c26d03e1 0x17dc30b488581b2 0x22261868870910f 0x17aa445c6050b71) (w 0x17442f5488d8b82 0x22460c78280911f 0x1922449c2db0c35 0xfec1cd4895898e)) (q (w 0x1cd244bc04d098e 0x16742f548998a7e 0x14342e888970c92 0x182c0f848978a1e) (w 0x227616d834c9137 0x186244fc0ed08c1 0x15f430c48a18a8e 0x229617a87c09147)))) (q (q (q (w 0x229e0bf835b06b2 0x10f2454c0e3024d 0x14fc30b48ab86ca 0x17aa457c5f7115b) (w 0xb6c3ca48b18b7a 0x19b433580069167 0x19b62de84ec8cd7 0x5a245ac17f02d9)) (q (w 0xd9439248b7827e 0x22ee1b287349173 0xa9a45ec3c70c2d 0x23060e388bf9106) (w 0xa1a461c33d0cbd 0x6fc0f848c584ce 0x232609f8154918f 0x7a2465c0bb0ff5))) (q (q (w 0x164413f485590aa 0x224c16d80bb119b 0x1ace35981e8919f 0xed2468c58d09c1) (w 0xbac0f846d58daa 0xd9443942eb85f6 0x1824260886a90e7 0x234e2aa84ee90d7)) (q (w 0xa2246ac2470695 0x2ec14048d78412 0x2ae055827291b3 0x13ba46dc13f059d) (w 0xd7421d48dd8aa6 0x23862c8863c91bf 0x19963338665000d 0xd4a333c13d02d1))))) (q (q (q (q (w 0x3b422f48e38646 0x239e0c2835291cb 0xa72474c6030c95 0x96c14d48eb860a) (w 0x2bc24d844a91db 0x117c2cb829a91df 0x23ce1bb84f291e3 0x21fa478c0ed11e1)) (q (w 0x21fe2e081bf05d6 0x4a247ac3370ca5 0x11ec2f748f7816e 0x23ee026839a91f3) (w 0xd3247ec13d02a5 0x1b404748ff848e 0x23ec23d84ca9203 0xddc22444cb8b7e))) (q (q (w 0x240e2df85ee91f7 0x2416213826f0b71 0x20a2483c0cb1049 0x1bc2084829884e) (w 0x240a484c08b0122 0x11fc2f749038902 0x24360a081529217 0x4ca487c1af1111)) (q (w 0x28c0b3491182f6 0x245602883aa9227 0xb3616682cb0b71 0x245e2a382df0c31) (w 0x17ce1da85f30dcd 0x3a181c2c10605 0x2466098813d00ca 0x21a48dc0e308bd)))) (q (q (q (w 0x212c48c4087846a 0x24762de85ee9233 0x246248fc5c10bdd 0x7c248cc7fd02f6) (w 0x2392173c2e705ea 0x225c3b642f58832 0x24861ea84ee912f 0x1d3a491c41908bd)) (q (w 0x1132265c0bb0996 0x38c48c49258846 0x1d3c48cc41908be 0x14341bf85d11206) (w 0x1d641cd83ff07f6 0x23c438a4927809a 0x6bc49387330eb2 0x21fa493c1c306fe))) (q (q (w 0x132c13f487f809a 0x21fc39182db04b6 0x19643a186550ed6 0x249c1c881c30e66) (w 0x1c52265c8970eda 0x174449384cb1216 0xffc48c44cb8a1a 0x1ee43ac839b07f6)) (q (w 0x179c2d0804d06fe 0x1db426585bf0e9e 0x1e5438a450d912e 0x1d3c39182db0a1a) (w 0x1ccc26585bf0b82 0x19643b587430386 0x132e44b876d0caa 0x23e2286c101054d))))))) (q (q (q (q (q (q (w 0xe44242487f8b7e 0x117c2c98502912f 0x246620783aa91f3 0x99c462802708ed) (w 0x1fc04844778b36 0x24a62af8638924f 0x174429984d30a2d 0x24b603681589257)) (q (w 0x11d2497c57103e1 0x24c62f0810f0856 0x1f62499c4cf0a09 0x13415447d981c6) (w 0x63c14249358096 0x24e61fe8578926f 0x15a62b4856b1001 0x144a49dc5930a0d))) (q (q (w 0x6bc282493d89a6 0x25062c68502927f 0x139a4a1c53f0c31 0x7c09949458a7e) (w 0x126c2244947826a 0x1744299891c9293 0x253606882849297 0x145a4a7c07f047d)) (q (w 0x117a4a8c1af06fe 0xe14230493b9276 0x176c19282a492a7 0x255e057893692ab) (w 0x117a4acc13f02a5 0x8b4411495b870a 0x257602085169047 0x139a4afc0d70899)))) (q (q (q (w 0x16d41434961926e 0xd741d649638b3e 0x259e20783ac92cb 0x25a62cf85b50515) (w 0x257e2e6842312bd 0x142219dc33b000d 0x1fc0b6496b870a 0xcbe19a832e92db)) (q (w 0x25be2e581ab0515 0x99c3c282330551 0x103c2af85888467 0x25ce2ef878492e3) (w 0xa8a46bc8d70515 0x161a4bac1af060a 0xb4449b49778abe 0x25e618282a4926f))) (q (q (w 0xccc151823502d9 0x25f6207858a92f7 0xe144bfc4cf0a0d 0x21ee119887a9303) (w 0x260e01f80450115 0xa924c2c3851245 0x8c444d40498092 0xbdc17481f0930f)) (q (w 0x262e19182a29313 0x263613381010fa9 0x19324c7c5ad09e9 0x264644d81f10662) (w 0x193e32785a50ca1 0x1e6a328c3650ee1 0x114043479b880a 0x264e2e088c4810f))))) (q (q (q (q (w 0x21924cac5d50f09 0xb2c05548658b82 0xb2e2e9887e8157 0x203a43fc47d12bd) (w 0x170c436480f8222 0x23762e188dc90db 0x23ca286c5d50a19 0x148c4c048f38b92)) (q (w 0x23062ef88c092bf 0xfb23ecc0ed0fb1 0x170433b43ed896e 0x25c629389708cef) (w 0x1a338c671000d 0x19bc00346698cd2 0x19be35781e8800f 0x7a2357c6b103d1))) (q (q (w 0x1aec13241e98d6a 0x99635e82648d63 0xed235ac6d10769 0x1b5c1da46bb8da6) (w 0x1b4636c83b48d7b 0x13421dac6db0769 0x1bdc26846d38de6 0x134637a84d08daf)) (q (w 0x180236cc7050c01 0x1c1c30046db8e12 0x1a1638086848c03 0x19ba352c7010d49) (w 0x1c0435a466f8e02 0x1a7e381869e8d6b 0x1aba334c7030cd1 0x1c0c35846af8e06)))) (q (q (q (w 0x1aee38186ba8d63 0x1a82340c6ff0d01 0x1bfc35446a18dfe 0x1b2e37f86ca8d53) (w 0x1b3a369c6ff0da5 0x1bf400346cf8dfa 0x7a637e81e8800f 0x1a6a35ec6fd0d79)) (q (w 0x1bbc371469b8dde 0x1bb637786ec8dc7 0x1b42338c6ef0ce1 0x1b2436346d18dde) (w 0x1a8e36486a28d8f 0x1ab2349c6c90d25 0x1b2434146ad8d92 0x1b2646082a28d07))) (q (q (w 0x19da377c5a10f45 0x14f427a46778a72 0x126c2d986f38c3a 0x1bd62e48449089a) (w 0x1bde12f825d10a9 0x70c37ec5df0a2d 0x1c0610886288dff 0xf542d787038ab2)) (q (w 0x1ebc2e2844b0892 0x1c1e12d827e8e0b 0x25f2384c32f1015 0x1c9a3d1c2470a7e) (w 0xe1c33547af870a 0x230622e84610842 0x1d424c0c19f0515 0x70400749978a5e)))))) (q (q (q (q (q (w 0xf5438186249333 0x14c44be4703888e 0x261e101898692fb 0x113a4cdc32106b1) (w 0x8e4045499d86ba 0x9c143499f845a 0x138c2c686169343 0x107420d88529347)) (q (w 0xa140c784e4934b 0x10f421b80af0b26 0x26a62598478934f 0x205a4d5c83f04fd) (w 0x205e3158629040e 0x174c2df847b0bd9 0x26be301864c935b 0x94e129824d03e1))) (q (q (w 0x236a4d8c0e50cd5 0x12cc32449b384d2 0x10a443449b58aba 0x2b2434c605097e) (w 0x4f4135842b021a 0x1c34549b78192 0x153a07bc0f71373 0xa622a7c6d10df2)) (q (w 0x26ee07286f984c6 0x26ba4dec4d90b31 0x26ba4dfc5d9098e 0x165c14c49c18bb2) (w 0x131c19589c09387 0x37422549c18cae 0xf661ec8628938b 0x271e267855f0a05)))) (q (q (q (w 0x11ca4e4c591052d 0x195c4d749cb81c6 0x273e036808a939b 0xfbc2c249d180f6) (w 0x26c607489b093a7 0x13824eac117001d 0x17dc4a149d78a7e 0xb8635f82e093b3)) (q (w 0xd6c1a983250cb9 0xc5c0f486c493b7 0xdea4eec2b1062f 0x56422783d7004a) (w 0x16624efc5cd01ba 0x17ec30d49e184c2 0x27962ec865293c7 0x18ea4f3c32b0ca5))) (q (q (w 0x27244f4c21b043a 0x253a4e4c21b0432 0xcdc4d7494f8666 0x86c10c829c93d7) (w 0x27be0fb861c93db 0x185a4f8c2d513c5 0x131c3a649f391a2 0x27de01c850693eb)) (q (w 0x20824fcc4cf09c5 0x27da4fdc5c705e6 0x6c27249f7806e 0x27fe26784e093fb) (w 0x28062e382f31189 0x280e14685b10c51 0x281618485ff0c79 0x280a503c3c909c1))))) (q (q (q (q (w 0x133c4fb4a038b8e 0x282e211844e9413 0x1862506c53d0c49 0xac00748d191a2) (w 0x4e63488138941f 0x1932348c1f913dd 0x37422749ef8cc6 0x12cc2384a118846)) (q (w 0xefc1e188789427 0x284e1bf8a12942b 0x215250bc5ff0c75 0x1b1418c4a1985ba) (w 0x287621184789437 0xeea50fc41b086d 0x288e2588a218952 0x11c2512c6070c59))) (q (q (w 0xf4c1bd4a2786fe 0x334514c44b089a 0x131c3ab400b8016 0x108c23d844a9457) (w 0x12fc26283ba945b 0x28c608a87d4945f 0x194a519c6550fc9 0xfd42084a3587fa)) (q (w 0x28e62d8828a946f 0x28ee071837f08f1 0x28f623c85b30a2d 0x187251fc2f10509) (w 0x26841444a4185a2 0x290e11d85769343 0x1e82522c3d91465 0x10ac0074a478bee)))) (q (q (q (w 0x292e03781589493 0x293606e82eb0511 0x15e2527c07b0115 0x152c2704a5187ee) (w 0xf541bd4a5386c2 0x295e1c183a694ab 0x152e2a5836b0f19 0xa5a52cc05103b9)) (q (w 0xa6a52dc30b0362 0x19c44d88a5d836a 0x140a52fc6b70d66 0xa921f3c3e707c6) (w 0x17e430d4a618376 0x299625e846e94c7 0x1444533c4cb0a25 0xe72534c5cf0c62))) (q (q (w 0x1a2c0794a6b87fa 0x38c1514a6d800e 0x29c6068828894df 0x192a539c55f0fb5) (w 0x16fc2264a758aee 0x10be21785b894ef 0x234253cc4b308b5 0xd941d44a7b8a7e)) (q (w 0x257601f895c94fb 0x210a53fc2db14f5 0x14f4270484385b6 0x2a0e03f81649503) (w 0x2a162dd865b0bd9 0x2a1e084883b08e9 0x11d423983fb0739 0x140a544c5d30856)))))))) (q (q (q (q (q (q (q (w 0x194a1c1c5610706 0x4c2545c5b10f36 0x19b2030c0cf00c2 0x22a336c53309a6) (w 0x11d2546c07f0456 0x1244ca4a8f8846 0x1f1a024c2670baa 0x17aa3e3c2f9095e)) (q (w 0x18e2548c5d10a66 0x3ac19d4a938aca 0xed44608a9581ce 0xfb41f94a978daa) (w 0xb9a1f6c5650702 0xcac1aa864f0462 0x26ba1f9c8a702fe 0xd942724a998b9e))) (q (q (w 0x2a7626785231537 0x2a7e0c2825306a5 0x259a550c53f0b09 0xd9421d4aa380b2) (w 0x2a9e02c8918954b 0x10ea554c0d912dd 0x1a441a64aab90ee 0x123c21c469185ba)) (q (w 0x134c2dc448f8916 0x17dc2cc4aad8b7a 0x111c014844a955f 0x2132559c5bf1563) (w 0x9ac5074ab580ca 0x2ade22782850512 0x18ea55cc0dd05e2 0x96c2cc48a39146)))) (q (q (q (w 0x193c11e816c9577 0x2afe17c8628957b 0x1ee2560c1a10509 0x11d23dcc42308fa) (w 0xbe43154ac38bba 0x2b1e0c18132958b 0x1e0a564c4eb089d 0xbdc31347838b8a)) (q (w 0x2b2e2a985c30c06 0xd1a566c6a1032d 0x1640944acf861a 0x2b4e0c1835495a3) (w 0x11d623983fb08e9 0x2b562e9847b08e5 0x2b5e0c080670261 0x113254cc6551531))) (q (q (w 0xd221e9c44b07a6 0xc343d04ad985b6 0x11bc025847295b7 0x44c1c9847095bb) (w 0x108c23d8adc95bf 0x10042bc4ae18ba6 0x2b8e28b85110392 0x2b6a572c11308f1)) (q (w 0x290c3264adb8bee 0x17c0f04a438c92 0xe4e1c9847895cf 0xd4a574c6310cc1) (w 0x14f43c14aeb8f82 0x16942d78adc95db 0x2bc607f813095df 0xa2a579c2f11581))))) (q (q (q (q (w 0x156a57ac5cb0342 0x134c2794af78426 0x1f1e2e287c695f3 0xa62450c2dd1141) (w 0x2bf612d8afb861a 0x103c2c44aff81da 0x8442ad4b01848e 0x2c162148adc9607)) (q (w 0x9f2583c5370bdd 0xa41424b0985b6 0x13bc43683790c42 0x16ec0d082cb09e6) (w 0x2c36071829a9617 0x1f7e06b847d0fbd 0x2472587c1c303bd 0x176c47a4b118baa))) (q (q (w 0x16ec32a85ec91eb 0x138424d8a0c9627 0x2c5619282a2941b 0xa9a58bc2db13b1) (w 0x70c1544b198b6e 0xfc0208a869637 0x96413f4a878bc2 0x99c2e5828a963b)) (q (w 0x684062828a963f 0x4040984b218b96 0x144c49c85169647 0x2c7e0d08b1e964b) (w 0x13ca593c0e31315 0x16dc41e4445888a 0x2cae3d4829a9653 0x29224d9c3311365)))) (q (q (q (w 0x17742388473072e 0xe5c03d87ec9493 0x2cb611885788fdb 0x2cbe0d08269050d) (w 0xa923fcc2490ff1 0x175c2884b318bbe 0x14542ee839a9667 0x122c1da4b358a26)) (q (w 0x177c43e4b378792 0xc44189880090fb 0x141c11181b69673 0x134c37f4b3b8a06) (w 0x185c1e283a6967b 0xe0a59fc545081a 0xbbc51243838a4e 0x2f419d4a2583e2))) (q (q (w 0x2844894b41816a 0x3b43d482989227 0x2d0e15f81f08f53 0x2d1631486250422) (w 0x186400c833b166d 0x2d1e13e861b04fe 0x7625a4c1010545 0x9fa5a5c027003e)) (q (w 0x10a453246f78dee 0xb7c30d4a658bb2 0x2d3e2418132969b 0x96c12f801d14d9) (w 0x2d4621a827f0506 0x18c0cd825103b9 0x2cf629a8b3c96a7 0x1872566cacd0d65)))))) (q (q (q (q (q (w 0x10142bb4b5583fa 0x2d5413e4b57847a 0xec22f4b5585be 0x25ba5acc0f10536) (w 0x126c4234b5b81aa 0x37c4c04b5d889e 0x45c40149818b9a 0x2d7e2d080ac9007)) (q (w 0x2d860dd83330545 0x2d8e32984b308b9 0x117249ec1c71279 0x16dc14547dd8fba) (w 0x1fb602e87ec96cb 0x193a5b3c00906f5 0xde25b4c55d0966 0x16bc23c4b6b87aa))) (q (q (w 0x12cc4944b6d8ca6 0x2dc60c18aea96df 0xb962e582e5165d 0x2dce28983fd0735) (w 0x2dd6082805f0261 0xe6a5bbc55d0b09 0x9b41524b79838a 0x2df62ea85ee96f7)) (q (w 0x2dfe1ee82130ab1 0x18a25c0c0bb0871 0xe1444f4b83895e 0x2e1e2d7844e970b) (w 0x19c493c24b124d 0x2e2e2fe85989713 0x236a49ec5df1279 0xd743364b8d84da)))) (q (q (q (w 0x2e462e985ee971f 0x4da488c1031221 0xac1bc4b9380ca 0x2e5e2e28b82972b) (w 0x16e25ccc3d706f5 0x2bda306c1410c1a 0x16ec5194af787ba 0x28b62df8a2c9467)) (q (w 0x2b2a56ac42315a9 0x173c5894acb8cae 0x1f7e2e687de9627 0x25fa508c5cd1421) (w 0x1484504497f8a42 0x2ab62e88aac9413 0x1fb2401c5e11005 0x172c59747ed8226))) (q (q (w 0x1fd62cd87f4965f 0x1e8a4e3c51f138d 0x14844fc47a38a5a 0x2e2e6800a93f3) (w 0x2a222a5c49f0a95 0x180c5224a89801a 0x29362e68a4c948b 0x2ae255bc5cd156d)) (q (w 0x14ac4eb4ab98b9a 0xfb625b83ec9737 0x27ba585c5391615 0xedc20949ef8bae) (w 0x169c28c4413882a 0x9ac59044158a2a 0x2e213800a8a2b 0x285228cc6551489))))) (q (q (q (q (w 0x102c1f64a158782 0x280c2d78ac887db 0xbfc25786290c56 0xac52a4a4581ba) (w 0x280c31585af089e 0x12bc06e82ff102a 0x4543964a038b8a 0x2c865bf81589593)) (q (w 0x64c1404b7f8c56 0x2e7e20c8866973b 0x1e2a5d0c5d50bd5 0xe1417a4ba381da) (w 0x1084073845e974b 0x176c4f54ba7870a 0xac4159829693d7 0x86c43785049753))) (q (q (w 0xe14281486f843a 0x4925d6c4cf1757 0x164c21c4baf81da 0x2ece073845c9763) (w 0x2ed602f81c103bd 0x2ede08380fd001d 0x2ee635d86e70975 0xd842a0c54109c1)) (q (w 0x10a423c43618b26 0x98c14d4bbb8bb2 0x22f421b4bbd81de 0x6c50c48bd893e) (w 0x286621c84370c36 0x2efe332867f017d 0xe043e483e50755 0x2f0e2b884149783)))) (q (q (q (w 0x2dc25e2c5710ca5 0xa1413481990ff2 0x2f1e06b85cd0512 0x218e29f88631285) (w 0x146a5e3c2f1178d 0x2142497c5d7125e 0x3c45df4bc98caa 0x26925e5c0ed01de)) (q (w 0x151421c843d06ce 0x88c2c44bcd8c2a 0x163c5494bcf8432 0x25560e189549527) (w 0x16142c481f90a9d 0x2f4616e861a8a9f 0x54c11c820f1685 0x83e0b487fd02a2))) (q (q (w 0xa6414b803701e9 0x17f425a86388473 0x2f4e3d3863a9687 0x20025eac36d0875) (w 0x18ba5ebc4b5096e 0x16cc227462f84ba 0x14e43b74bd98b3e 0x174439b4bdb8a6e)) (q (w 0x6e25eecb7d0bde 0x6da5efc6710d56 0xaa25f0c6710d56 0x14d42894be38f3a) (w 0x7c25f2c4d30386 0x16c430382a90376 0x173c39e4be78b4a 0x6da5f4cba10bd6))))))) (q (q (q (q (q (q (w 0x2f225f5c6b30d52 0x14e45884bc98b9e 0x2a6e2678a9a9623 0x2fb62e785d10ef1) (w 0x21c25f7c381074d 0x11ca5f8c1b10626 0x2fce21585e1021e 0x2fd60f0802103b5)) (q (w 0x562420c5b11081 0x1e625fbc2130422 0x1e6613e827f0032 0x16120d4c1a909e1) (w 0x2fe62b2863907ca 0x14bc21d827b09cd 0x15ac2844bfb86ca 0x2d0436983870366))) (q (q (w 0x6ce40083b50daa 0x2ff625b838108b5 0xe141c38b410dad 0x30060c8827c97ff) (w 0x17740e283970a2d 0x30160dd88829807 0x301e2ea82a3054e 0x1c261518c050e11)) (q (w 0x214a602c32f0ca5 0x177c58d4c0986be 0x16b42da82ce9637 0x96c07682989817) (w 0x303e0e1851a981b 0xe6a5cacb9509dd 0x1342884c118082 0xe5c5724c138a26)))) (q (q (q (w 0x305611181b895cb 0xaa260bc39b0a35 0xc145234c198212 0x307605d81249837) (w 0x2002513ca270a11 0xe141d34c1f8a8e 0x10561bf84149843 0x2392611c0ed1655)) (q (w 0x1662612c29b0b2e 0x33c0984c278c6a 0x30ae077845c9853 0x2392470c8e1052d) (w 0x11ca616c0ed1386 0x16345d54c2f9076 0x23e2618c55f0f42 0x2f45ce4c33870a))) (q (q (w 0x30de00c8194986b 0x138e0fd81ff09c5 0xa8a61cc1030261 0x16ec4194c3b8212) (w 0xb6c1a348338b9e 0x30fe08a82a2987b 0xaa2620c3051691 0x168c1524c438202)) (q (w 0xe34078893a988b 0x312635086b2988f 0x127430b4195832a 0x20ec23c4c4b8bf2) (w 0x16ac1434c4d822a 0xc145374c4f8b36 0x3146026839c94df 0x1862629c5631001))))) (q (q (q (q (w 0x3b447c4c558bee 0x31661c28c578abe 0x1f8262dc0bb1549 0x317605d87e186ca) (w 0x2eb2485c5d31215 0xe144e34c5f8abe 0x275e26789d698c3 0x133c29f836509c1)) (q (w 0x1e042c98baa98c7 0x319e1918c3e98cb 0x271a634c0bb1355 0x34c0994c6b86fe) (w 0x31be023839c98db 0x26c2638c3051819 0x97413e4c7380ae 0x2ec1b289aa98eb))) (q (q (w 0x31de50486709357 0x31e61b2849d143d 0x2cea63dc25f01ed 0x133c504845901da) (w 0x9bc08589069413 0xc2450b4907884e 0x17e4245861698fb 0x17ec16b861898ff)) (q (w 0x320e0fb88009903 0x1612642c245068d 0x128a643c58903f2 0x309235ec6bd0dc2) (w 0x1b8607680350066 0x4ea612c4871039 0x1abc353413b8572 0x32261e0858a8573)))) (q (q (q (w 0x186400e8547032d 0x1612645c2831286 0x32362a286170782 0x323e1f283e9074d) (w 0x1e3a15cc2b90371 0xc2435b478f831e 0x17644f34c91861e 0x25064a087a093cf)) (q (w 0x2f3a45ec4191179 0x36c47d4c93881e 0xa8c0d7850891f7 0x325e0d7829c992b) (w 0x2d3a64cc1f504f9 0x16342824c9b81a2 0x327e2af8929193b 0x19aa614c0651851))) (q (q (w 0x120c09a4ca181e2 0x311e0da8c469947 0x329610f82270a09 0x22424dcc9b90471) (w 0x1940984ca784b2 0x32ae1b3843c9953 0x1f4a636c18918d9 0x9ec27247d386ca)) (q (w 0x32b643388ab0b26 0x32be1f783e50b11 0x117a658c17311a9 0x32ce54a833b071a) (w 0x1f6a50fc48b143d 0x12dc22d8cb587d6 0x123c37284a2996f 0xf1422f845b152a)))))) (q (q (q (q (q (w 0x32e620c84390876 0x298a1d9c3b30945 0x31e41da4a63893a 0x153430c4cbb8676) (w 0x1b741f486b48a9b 0xf1424784a31972 0x32e620c84390876 0x12d459c84e30a99)) (q (w 0x32f62fd86188a9b 0x18ea65fc2f311c5 0xe840924cc1861a 0x330e20c843b08be) (w 0xcea662c2470b15 0x1de2663c3b5070e 0x332615485df0bb6 0x1b0617181e90d81))) (q (q (w 0x1e2415882270629 0x992665c8470fb6 0x22f41da42658ce2 0x333625a84b70bee) (w 0x333e16c81910505 0x89c1da86c70629 0x1b1e4c68732862b 0x214a668c2d51979)) (q (w 0xa9a429c3670702 0x25d440c4cd3864a 0x72c28b4975993e 0xc6c19081f0993f) (w 0xed266ac2a70643 0x18fc31e83eb0bfa 0x214c5ff8b8a99af 0x2d420c836506be)))) (q (q (q (w 0x336e2a984f499b3 0x18f2027c07b009d 0x134266ec5ff0562 0xe041c28cdf8da2) (w 0xab2671c59919c3 0x127436a4ce58bb6 0xb5c63a4ce7893e 0xece1d783b298eb)) (q (w 0xeaa03cc22500f1 0xe1c42942258062 0x27ac399485386be 0x1af41e48c8899d3) (w 0x33a6674876c9913 0x3226657848b1911 0x1d0a669c5b119a5 0x194a675c76d0cae))) (q (q (w 0x3bc04f4cd399a6 0x33be077845e99db 0x1b5c2cc82bb0db5 0x1b6e12d88710a12) (w 0x1a2c1f480f308bd 0x10645a08007076a 0x1c8a345c0b5017a 0x1dac39987431402)) (q (w 0x1dac6758ce89403 0x1c52674c4b3096e 0x3bc37c46c78d8e 0x33ae00983ac8df3) (w 0x29b2149c2930b31 0x2abc5dc4cf1812e 0x117c04d83e919c2 0x2782557ccf1177e))))) (q (q (q (q (w 0x25c05f49e18bf6 0x6c1da868312b6 0x33ce0c1871499c3 0x1db248ac9150261) (w 0xd4a363c7230d8e 0x4441514cf58482 0x2f4445e880099ef 0xfa45dc4cf993e2)) (q (w 0x33f618586b699f7 0x24de4d189370c39 0xb82308c6111379 0x2ce45dc42e18cde) (w 0xf745fb8558937b 0x180c2e381590c5a 0x3440bd83dd85fe 0x33fe19b8b3097ef))) (q (q (w 0x34063908b810e25 0x340e3958b810e39 0x24da682c0bb0e45 0x96c5ac49378a7e) (w 0x2ee41f289d29a0f 0x34266838b4093a7 0x1d9248dc37f1235 0x1ed45cf80af15e6)) (q (w 0xd6c127879095e7 0x341438a4d0b86aa 0x2bce3da8af31a0b 0x2d8a029c0530755) (w 0x38c07f85ab0f36 0x4fc0b4816b059e 0x95412787f91136 0xcac0c483530492)))) (q (q (q (w 0x117c07189148f37 0xf1c5dc83e907ca 0x10dc30d861d0922 0x1064259879b05a2) (w 0x2bcc05781890ed6 0x25a416886f2922b 0x1bce0d085cb1582 0x8961f2822508bd)) (q (w 0x24563da89150ed9 0x1d1429a895b0e8d 0x14f4520828c95e7 0x2bcc27984f10b6a) (w 0x1cb4076843706ba 0x1c4c3a580af163e 0x106468085cb0342 0x1ed45cf89150e8a))) (q (q (w 0x1c2619b87089483 0x16c43264af38202 0x176c08083370faa 0x2b5c545816c9a03) (w 0x2dd408083370faa 0x158c2844a8b8bb6 0x2ffe5ff84d10362 0x1664248861313a5)) (q (w 0x1e6416b86b317fe 0x341c5aa866b0ce2 0xd7c545872d04b6 0x20dc05a801b0966) (w 0x10dc1ae86f30e42 0x1d2c3a280af0832 0x29045cf89150e9a 0xebc1d884ba8c27))))))))) (q (q (q (q (q (q (q (q (w 0x184e30987b48e43 0xfce259865707e5 0x184a3a6c0bb0e29 0x1fe41a943f387e6) (w 0x24563fc83588c27 0x195c17c832b15a5 0xd5418d87f893a7 0x1fe44cd431b86b6)) (q (w 0xc6e18d82e91312 0x7c21f9c3f30ed9 0x38c4c2499b8672 0xfce1f987429483) (w 0x343638f80bb0e21 0x1c3c39380b31965 0x10646844cb38832 0x19ac07889ec9a13))) (q (q (w 0x343e18586f90696 0x1c5a348c6910d6d 0xcf43314d1190ce 0x343c4f886909a27) (w 0x2cee4fb8b3a8d23 0x4da545c17b1515 0xb6c30e4d0f8906 0x345e38f873b1a2b)) (q (w 0x22f430e83410f4d 0x1cec37987348f4f 0x10dc1e387a68de7 0x164413e47a78832) (w 0x1c6c449870e9a33 0x346e0bd8b4e9127 0xd943794d1d8202 0x10dc1ae87b5015e)))) (q (q (q (w 0x117c5e586f38832 0x10dc00d8bb907d2 0x347e3da841904ea 0xb4414281a11131) (w 0x34863da80af0c36 0x10da691c4191a21 0xe8620c845f0742 0x16740f8833111b5)) (q (w 0x96450c8289042e 0xd0414e82990076 0x348c05983a1024e 0x6646908bcb08be) (w 0x186c16882850342 0x9d41f989f118fe 0x106421b801b015e 0x1dac68f84910f6a))) (q (q (w 0x4c40288bc09a3f 0xfa45e5845e9a43 0x10dc00d82751a47 0xa72692c7b50832) (w 0x19fc01d866f0616 0x1b5a5dfc0bf177e 0x136427f8d278d72 0x1be45de85990616)) (q (w 0x2f2c22f8bbf0136 0x2ee42488c7f17a2 0x27c43798d25177f 0x10dc00d827507e6) (w 0x1bce08d87b50832 0x14d43bb8bcb12b5 0x6842e5896909e6 0x347c379873b0ca2))))) (q (q (q (q (w 0x6c1ae80af04ea 0x347e3da8419086e 0x1e9c37486ed0d21 0xebc00d8bcb0976) (w 0xebe20c84370762 0xec620c835f086d 0xa743b9803b1975 0x49c14283410342)) (q (w 0x2ee453183a105a2 0x2cc47280ed07d2 0x1dfc39e86f30e3a 0x2bc1f983b11a3e) (w 0x1ed420c84370036 0x117c08f83aa8763 0x348a348c3e907ca 0x1ed420c84370036))) (q (q (w 0x88c1cf85888de7 0xd1414e803b1432 0x298c1d081270682 0x2be21d0cbb90922) (w 0x14d439b471d8a6a 0xfa41f784f10a06 0x63c26f8bb90e6a 0x298c2c8858d04fa)) (q (w 0x345c16d853d0c36 0xec421b835d0e3e 0x1e623bfc41907e6 0xb6c5aa827d09be) (w 0x2d4683825b1a2a 0x1e9e20c84370872 0x2cc47280ed0741 0x10e421b870f0de6)))) (q (q (q (w 0xe861f989f10832 0x46c5df84191a45 0x6c3bf87a70742 0x27c420c8439086e) (w 0xeba1d0c3f30762 0xe841e38d171a2a 0xfcc1d884370872 0x7d41a343a18832)) (q (w 0x13421d7c27d0f32 0x180435985990362 0xa541d782d305b2 0x117c32884d70db6) (w 0x10645dc83e907de 0x96c39086710cd6 0x13fc0dc46018de2 0xd344be81748db7))) (q (q (w 0x9f43cc81f503fa 0xb6435b46f384b6 0x296c379877f85a6 0x166432884d709a2) (w 0x19c434b86010922 0x3424683825b0cd6 0x1cec39480bb016a 0x10e421b801b0742)) (q (w 0xe8620c83f30762 0x2ee21d8cb1f1a21 0x1ed420c86018d22 0x6645bb8c048ca3) (w 0x17d42ed82d1050a 0xf1c45e87730c3a 0xec4328836b077e 0x1ed405784b3163e)))))) (q (q (q (q (q (w 0xec61d08419086e 0x2c7c5cf898d0ee5 0xec41d087b5015e 0x1ed405789368763) (w 0x1946085800e877f 0x1dcc3ea86918222 0x172c142819f077e 0x2bc30d82d10512)) (q (w 0xec424882670f6a 0xfbc55043b18742 0x10dc1b58bb907ca 0x14d438c43bf8832) (w 0xfbc0c7850309e2 0x2ee429e827d07d2 0x16442c68d1505b6 0xd74449870f0e2e))) (q (q (w 0xec420c83f3086e 0x1ed420c8601077e 0x1ca637887208c03 0x1cee1bf8b3d1966) (w 0x1cec22f8a950e51 0xf1c68a870f0e4a 0x6c1d083bf0c02 0xfcc3da8419086e)) (q (w 0x135c45c43bf8762 0x224c05d8419086e 0xfcc3da83bf0922 0x256c39346018762) (w 0x10641bf8459167a 0x87c284470f8e4a 0x90c2bd84d10696 0x99450c83ab0b32)))) (q (q (q (w 0x47408f80eb0ce2 0x2ec300870f08be 0x124463f88930166 0x27c41d08291077e) (w 0x1ed420c84370036 0x89208fc3b107e6 0x298c3458bb907d2 0x89668a82db078e)) (q (w 0xec42598a8b0e55 0xe8408f87b5015e 0x10dc08f811b044a 0xa441f984190f6a) (w 0x117a08fc76b0742 0x26ba112c0f1070e 0xa2c42c85ab0672 0xe860d085c71582))) (q (q (w 0x193c1d8cb5702d9 0x26440f885d70662 0xf1e19c8abc877f 0xe844b4862109e9) (w 0x1d942e381a11582 0xd7405784b30eda 0x10645cf8439086e 0x341421c411f823e)) (q (w 0x15621d0c419023e 0x564316806d00de 0x175c19c8bc48c03 0x7c4038800e8e1f) (w 0x5640a9813f027a 0x1c9e078895a8e4b 0x16a394cb9f0ec9 0x1cae6578bc1048e))))) (q (q (q (q (w 0x1c8a1dfc3c7077d 0xb6435943c7823e 0x16645ff86f305a6 0x19ac3958bb90922) (w 0x96c68486f10e42 0x19c433286950cf2 0xf1c05a84191a0e 0x6c399872909ae)) (q (w 0x10641f98439086e 0x1ed21d0c3a10236 0x12cc54543c79a0a 0x47c1e387b5015e) (w 0x2bc68e43c78742 0xe841e38d030872 0x10642298431023e 0x2b045fb411f8bc6))) (q (q (w 0xa921d0c0d105fe 0x664197800f0382 0xbfc4408885118a 0xf1e2e385db04ce) (w 0xfa438a82f50e65 0x47c24f848b1772 0x89433543f38ed6 0x1ba421d80b90166)) (q (w 0xfa435e84bb078a 0x122c20c871505ea 0xfcc399860f023e 0x127c1d0876a87e7) (w 0x47c245849b1772 0x34469043a187e6 0xfa449180e302f6 0xd221d0c3f30742)))) (q (q (q (w 0x68438e43f385aa 0x14243b346958b96 0xfbc15281af0386 0x176c5dc833707d2) (w 0x47c245849f0dd3 0x1daa379c3a104ce 0xe861d086f3078e 0xf1e245849f1771)) (q (w 0xbd41f486f3823e 0xbbc125808a8e43 0x1a40a8815902ba 0x1ca603f808a82bb) (w 0x1c8a395c1c316ad 0x185458e43a18742 0xfbc24585850dd2 0x1c8439983c707ca))) (q (q (w 0xe8413a87151a0a 0x20321e3c11f093e 0x32a400743e5820a 0x4f40a380830dd3) (w 0xcac0b4816d05ce 0xfa422f879b01c6 0x5ec25984190de6 0x2d446474147878e)) (q (w 0x117c16d811b1a0e 0x212a390c41907d2 0x1ccc545833707ca 0x51c3a186f30e42) (w 0xe8408f84b3078e 0x1be409d8cec828f 0xa0421d801d0cd6 0x1064683825b1a12))))))) (q (q (q (q (q (q (w 0x3b4661413b8d26 0xa0c1a28c88878f 0x5c00e8ce90252 0xf142458cb90d7a) (w 0x34141e384190876 0xe8413a811f0e2a 0xbbc3924693828e 0x1b409f81f08de7)) (q (w 0x1c86177815902a6 0x1f440b6872b0ca5 0x176c080817b066e 0x1a4c25987330c06) (w 0x10ea349c1470ed6 0x12ec1e286f11682 0x1b7a392c48b1772 0x1c941d986e50276))) (q (q (w 0x1a4c20c8d070916 0x47e1d0811f028e 0x199426f81fd09ed 0xa0c2c8801d0c32) (w 0x3ac0738c6904fe 0x1b6c2cc413b8176 0x172c0d088c4828f 0xccc19681f08743)) (q (w 0x1af41e2843a8d27 0x184e09f86128db7 0x1db2392c05f1945 0x2f4678411f823e) (w 0x1cee1fe86488e57 0x23123cdc17b1935 0x132453a47a78332 0x34042d881c3101b)))) (q (q (q (w 0x176c19b87d50fa2 0x1cae01c872a9103 0x1d92104c2090c55 0x1c52442c723163e) (w 0x4f410748939746 0x38c3f38732841f 0x3a3f3c11f0f16 0x1eba45cc0c901b2)) (q (w 0x38c22d87d10386 0x10643f3871f0f16 0x1c7e08f8893023e 0x178c22984310f35) (w 0x1c3428a800e8f37 0x1c3602f806700ca 0x1e6e3c580e30f35 0x1ebe26084c90775))) (q (q (w 0x1c8c08f879b0e3d 0x1d9c59e87648e3f 0xdfc1c283650f37 0x2e8c399843b08b6) (w 0x47c20c87151a0a 0x212a38fc71f04ea 0x114c2188b4f0e4a 0xb6460047258bc6)) (q (w 0x38c0bd87248fcf 0x47e08f871f0f16 0x38c3ec87cf1015 0x1c961378b1a8e3f) (w 0x2c6a08fc11f0ed9 0x90c1a547cf84ce 0x25640f847d98616 0x87c0dc493785de))))) (q (q (q (q (w 0x26365de86f912b3 0x27c6396882d0e95 0x258253ac0ef10a5 0x250c45682d1086a) (w 0x1c4458f87170a7e 0x12d46634961815e 0x2e405988bd096e 0x2a2e08f85f712c2)) (q (w 0x2a2c22f8a951999 0x17dc20c89610172 0x10d44a24961823e 0xa1438b818f115a) (w 0x17dc17880af1582 0x2a2e3098152915b 0x2cc05c82250675 0x25846668419115a))) (q (q (w 0x2bd43a24aa1823e 0x9642ca829d0a9a 0x2e419d8b590076 0x1c4c07688e50166) (w 0x2bc4b08ccd1542 0x17dc45e84b70832 0x1f04309454d823e 0xa140a9819912c3)) (q (w 0x106421c849b05e2 0x10c0b44aa182fe 0x10e4b087c102d6 0x146c1ca8c1103b1) (w 0x18ec39b855d038a 0x313c1a98305148e 0x10c0cc824f12c6 0x17dc2598453001e)))) (q (q (q (w 0x203c0074abd85e2 0x32406c8abd15eb 0x1534550811f02fe 0x2a841e387149543) (w 0x54a2a6c7430a9a 0x15343914aa192c2 0x13bc168885a8a9b 0xf6c12a807690b7)) (q (w 0x1f04550814f06a6 0xa140cc819f12c2 0x2a86178817f07b7 0x1daa55ec743015e) (w 0xf1c4fdc73313f6 0x28c3f74af98e2a 0xbcc0cf800f0ff2 0x203c1918267197e))) (q (q (w 0x5fc399876b1402 0x153455e87ef95f2 0x153655e8715078e 0x1d0a55ec1c119ed) (w 0x51a2a6c7230a9a 0xa6414d86350626 0x1b0c6738cca828f 0x25c45680b90cd6)) (q (w 0x18e41f5878b0072 0x106408f845b0bee 0x1b0c5d188ac8d87 0x2bc4fd46c3823e) (w 0x1b0e2a686c31126 0x18442cc84fb09a1 0x18e466e8cbd056e 0xfac18a44fb8bee)))))) (q (q (q (q (q (w 0x29d420c845b0c72 0x18e41f586d109f6 0x127c24e843b08b6 0x17dc3c487b50f16) (w 0x1fbc18ac11f0832 0x1534449854d0d86 0x6ec17587f489f7 0xc1407182a30f0a)) (q (w 0x2bc4f887890f16 0x7c2308cba30e5a 0x3c0dd80a3059e 0x1a4c5f38abd0546) (w 0x99c46289a10332 0x20ba051c82d0b8e 0x28c17e88590d26 0x762051c78b01c6))) (q (q (w 0x28c3a542cf80a2 0x2e8c3968611062a 0x153408f84fb0e26 0x60c1ed40a38e46) (w 0x28e05180d105e2 0x83a17ec05f15e1 0x28c3a1420f81f2 0xc5612787c08147)) (q (w 0x1c8a1edcad306b6 0x17c0ec40a38146 0x140460a44fb837a 0x15361868bd3053a) (w 0xdb421b82451911 0x1aec33486af199a 0xec0dc86a70d5a 0xa74280822304c2)))) (q (q (q (w 0x106422f8bd30532 0x10ec00983a88c23 0xd9c60446c386ce 0x1fbe1e086bc8e5b) (w 0xdb421d840d19d5 0x6e435386bb0cd2 0x17f41f585010446 0x1fa4077863f11c2)) (q (w 0x106422d8039061a 0x29821b6c11f0f16 0xa2c17586930b36 0x99c0cf8787051e) (w 0x1406088800e87d7 0x1a443e783850ecd 0x1f3c3b3489387d6 0x1ab422f8a0901c6))) (q (q (w 0x20b43b58ccd1126 0x224e08f8419110a 0xec33486a70a99 0xbd44dd829d0172) (w 0x1ccc18680ed078e 0x47c05187151126 0x2cc05c833a85eb 0x1f3c4168776878f)) (q (w 0x20b6396843a8a9b 0x1be425b84b50c21 0x216a308c11f061a 0x216e2e5828512d2) (w 0x1cb2449c3c1074d 0x1c5466180e701d6 0x2bc21d84b7096a 0xbd617a811f0832))))) (q (q (q (q (w 0x3244456c5670c75 0x1b4421a8bd119f2 0x1862470c5f7117a 0x2abc16884d71132) (w 0x83c00780110f0e 0x5ec08d84b305fa 0x2541f5800e9133 0x44107800e87d7)) (q (w 0x22645ba83eb017e 0x17dc259845f070e 0x83e0bd84b50236 0x25c0798001017d) (w 0x238421b849b041e 0x22f425b84b50832 0x333434786830bee 0x47c05182f50236))) (q (q (w 0x68429a885a841f 0x256c44288bb0e6e 0x1c321f5c41906ca 0x1441b283ab081e) (w 0xfac07184590262 0x17dc107843b02f6 0x83e17a811f0832 0x10c41d680511a1d)) (q (w 0x1af41e085e308a6 0xc41d443eb82f6 0xfaa1d4c38708be 0x47c25b84b5086a) (w 0x153a341c20f05ea 0x117c2cc839f0c66 0x19fc05f80970136 0x1b4435a8ce109a2)))) (q (q (q (w 0x12dc25a835f06ca 0x6c10782f50236 0x106408f8683086e 0x1ccc1b288848137) (w 0x83e3498b48817f 0x26c05fc0bf0875 0x664349409b8832 0x26a1cfc859118a)) (q (w 0x10ea04dc2f501a2 0x106439686c31796 0x28c08f830d0df2 0x26c308845901e2) (w 0x47c05184b5096e 0x1a246738a188137 0x17dc3c480f3061e 0x106422d8039140a))) (q (q (w 0x139a17ac11f0f16 0x2d0c2cc84d10af6 0xfac1d686b1091a 0x643438673086e) (w 0x29b407983670026 0x116c1c28039140a 0x2ff43c5809705ea 0x26c08d811f0832)) (q (w 0x127467140f38146 0x1cca1f5c4190bee 0x3cc05f448d910a 0x2a5205fc0d10832) (w 0xbd424e83b50172 0x25c21b85f7117a 0x47c3c584190876 0x2bc2a6873281e7)))))))) (q (q (q (q (q (q (q (w 0xbd620c80e30876 0x134638887cf0e31 0x1e2c1c280f305e9 0x47c20c8bfd08b6) (w 0xbd636b8b8a81e7 0xd944298a9504ca 0x134407980e706ce 0xe40718a05070a)) (q (w 0x26c3c5841908b6 0xdb405f811f0146 0x26e39180a30136 0xf041d680511645) (w 0x10ec057868b02f6 0x12d404d84190752 0x10ea051c11b023e 0x26c13a84191a0a))) (q (q (w 0x6fc0e286f2817f 0x2fc051873281e7 0x1fda051c419086e 0x7f413e40bf815e) (w 0x18ec2be834684cb 0x186448b8c910753 0x7c2268c5f705b6 0x5a22a6c693116e)) (q (w 0x32522a7c2e70c26 0x27a41a34611860a 0x6ce26c81b28c27 0x212c40784d10e85) (w 0x22f4368817b169e 0x178c22984310bee 0x40425b84b50136 0xf1435e44d9823e)))) (q (q (q (w 0x18ce08f84b7096a 0x18cc3da80af1a35 0x114c218810109b2 0xfaa26cc0a30bc6) (w 0xfae1b2885304be 0x9dc16b81b30b31 0x211c3da8887169a 0x9de26c87328367)) (q (w 0x322a26cc97b0a9d 0x159c2c3454f85b6 0x330c07184d88d07 0x1d0c38a832302fe) (w 0x9dc25984350a9e 0x3334351809b0bee 0x12d40d980a3023e 0x17dc45e80a3096e))) (q (q (w 0x6ce20c809b023e 0x6ce0d986330145 0x6cc20c8b810e29 0x1a0a0d9c09b04ee) (w 0x185435b84d993d2 0x330c09d82df05ae 0xf1435e86d10bee 0x6cc3888d0d1702)) (q (w 0x26c13a841904ee 0x28c08f84b7096a 0x2f43358ce68147 0x4ee21d8437016a) (w 0x10ec22d80bb0e55 0x28c04d84190f16 0x2fd40d681da8367 0x153e02f800e84ef))))) (q (q (q (q (w 0x1e6a319c947026a 0x106422d837f070a 0x1ccc05181b306ca 0x4ec24e83ea8147) (w 0x10645fe85f7117a 0xfae0fd81968367 0x166436b8bfb1801 0x18d418886af166e)) (q (w 0xa6435386ad043e 0x11641c281470536 0x51e25b825b0832 0xcec39688930769) (w 0x51c22f86c301de 0x26c05184191a0e 0x51e08f84b7096a 0x1b5c2a1819109cd))) (q (q (w 0xc4c18885990d66 0x96c35e8cd70bfa 0x21c460a863e88b7 0x2240fb8c988a87) (w 0xc4c18880790d66 0xf2c1d6805b0a86 0x1a9c0bb845b0782 0x19a433e86970cf2)) (q (w 0x2f4684866b0cca 0x2ff41b6825b0876 0x1f2408f81b3070a 0x1e2c07784191a0e) (w 0xbd203cc0a30136 0xd9c1b2872d0676 0x47c5fe838500f2 0x1f2420c8d0704b6)))) (q (q (q (w 0x28c04d878b01de 0x1e60a380a31746 0x47c25a84b70e59 0x10e405a8d07086e) (w 0x26c051841900f2 0x22466c87c88113 0x96c03c84370872 0x26c08f84191a0e)) (q (w 0x92417340798146 0xbac3498a608113 0x17542e0828911ae 0x2dcc28b409b84ce) (w 0x24d428b40a38a6e 0x13c457b802c823f 0x5de03c8768828f 0x24e20d9c0eb0ce1))) (q (q (w 0xbac3d342f58476 0x14021b6c3330d26 0x5dc04d80c901b2 0x26c1b689948137) (w 0x26e39181770b82 0x2dd21b6c071029d 0xbd437f43cb82f6 0x16d415185370f3a)) (q (w 0x223a17ac5d50552 0x67446e445b8a6e 0x18d624d861c8a03 0x26ca33cc0af0fc1) (w 0xa2233ec1f11136 0x9ac064813d16be 0xf0e1e183a68d07 0x2532344c05d13a1)))))) (q (q (q (q (q (w 0x154c0f8468b85fe 0x258c46e81f08d1f 0x78c1158859165e 0xb444a146a383be) (w 0x1e3c2fb80d1050a 0x14dc2b88a688d5b 0x1ac44ff87668d63 0x25a41b2876d0a7e)) (q (w 0x5dc068828505d6 0x19f6175867c8d87 0x1ab6356878f0d85 0x29c2361c0650a9d) (w 0x1b5e17581f104d2 0x19da356c6ad0ed5 0xbf44b4800f00ca 0x1d940bd81a10a2a))) (q (q (w 0x213c27746f381a2 0x1c363b2853909e6 0x1ab635686f302ed 0xa12379cb6b09dd) (w 0x2b9a395c0d105d6 0x16d428980a30462 0xbfc36b8a71037e 0x63c54d87668daf)) (q (w 0x14642ac8a328f1f 0x1ab43c7868a8f37 0x6642e086d68f1f 0x157428946d78a6e) (w 0x114c36b47a78c76 0x5dc356868b0f1e 0x1ab417f87f48daf 0x19e63b286790dae)))) (q (q (q (w 0xa144b4862109dd 0x1a8e0d086a28c43 0x1a8a36bc86d06f1 0x19e429c85150d86) (w 0x76a33cc6ad02ee 0x1c62356c1bf0496 0x1744583478f93ae 0xe1447287148f93)) (q (w 0x1ccc24287c90ece 0x26c20c84530862 0x26e33c81770b82 0x2daa33cc211109d) (w 0xa627984ef0052 0x1f3e2d385ab0516 0x7c23fac21703e1 0xa2414282690332))) (q (q (w 0x1a22429c2eb109f 0x6c4282468984a2 0x151460f45058ac6 0x26e04d872290b7) (w 0x80405180090359 0x167c2cd81df03c2 0x6fc2bc8510910b 0x1744051839b111f)) (q (w 0x22ee50684369133 0x215a462c5750ca5 0x5cc3d248e186f2 0x6843e7888c8f4b) (w 0x2de4289494d8a72 0x2b044b1802892f7 0x25362e0894c9343 0x166421d827909c9))))) (q (q (q (q (w 0x26ce25b87ea84f3 0x2342309c30f0c25 0xb6c4e8c53f06ca 0x4924f8c09b13af) (w 0x70c17a49fb80aa 0x28362b7839a9413 0x28660b68b570ca5 0x2bf407880ef075d)) (q (w 0x28ce12d82db061a 0x10d41da840b17dd 0x127413f809b1682 0x26c12d82db093e) (w 0x29b60e180a2886b 0x301a46fc8df09e5 0xb6c3834a758d26 0x26c4eb8764952b))) (q (q (w 0xa8c322879c9537 0x3a557c1c31636 0x14dc5574935926a 0x2a6e54d876a95a7) (w 0x114c21881010909 0x2b9e2de853916fa 0x30a2578c051017d 0x1941064af982f6)) (q (w 0x13cc277800f07aa 0x1f545da85b504de 0x14e44618709033a 0x344c54d8ae70b7a) (w 0x2df42298431090a 0x344c54d85bd0a72 0x1c3410381e29187 0x3c26981a309de)))) (q (q (q (w 0x261407f80f90ece 0x16f429c85ef0256 0x38c57e876d0b9e 0x9fa386c09b09ae) (w 0x9d43868ae79a0a 0x96c16d8a9b1a26 0x1c3604d88c30e66 0x4c438580511231)) (q (w 0x2c1e0bd884b15ae 0x96c02f80bf04fd 0x13ca58ec09b05b6 0x134c051835d039e) (w 0xe1421a8767086e 0x212c5838131070e 0x1db42e7817b163a 0x135c20c84531466))) (q (q (w 0x2b9c04d85bd0a72 0x9d4399825b0e1a 0x26c16d8a9b1a26 0x8ac0e641cf9186) (w 0x1daa115c1e303be 0x5ec55a41cf839e 0x1c361738352886b 0x230e53a882f049e)) (q (w 0x4043a183230306 0x57c0a94a9b82ee 0xd440214a8b9516 0xb445454043849e) (w 0x106443389d10936 0x68c269867495cf 0x179c2f48ae70eca 0x261421a87671096))))))) (q (q (q (q (q (q (w 0x3c032818301c6 0x5dc3a180ff01f2 0x1cb409d4435839e 0x12dc25a80ef01e2) (w 0x17dc20c8929130a 0x215c1db88988277 0xd741b2876509a6 0xbf4028870b12ce)) (q (w 0x1d9c229813115ae 0x19d604d876d0276 0x302c3f9804715c5 0xd441a7804312c2) (w 0x7140f0824f0ff2 0x17a433a884b025e 0x1d9c0c185e70bca 0x1d0c32c876d0276))) (q (q (w 0x2a6c0bb84350e66 0x212a021c09b039e 0x1f0c563804780be 0x73c21a87430086) (w 0x46400480e08087 0x127440041198142 0x14e448e4435893e 0x17543f087650bcb)) (q (w 0x1d9a2f4c0790ed2 0x261433ac7651296 0x5fc2f4811915ce 0x34142298431090a) (w 0x38c03c876904ea 0x10c0e787430136 0x137626e843a8233 0x19d22f4c3231185)))) (q (q (q (w 0x10c44c28c5d090a 0x3b403c876908a6 0x5fc2f487330e2a 0x10c08c87690e86) (w 0x10e0e7809b00f2 0x1e402187bf0ef5 0xd3c5bd4043839e 0xcc445b41198ff2)) (q (w 0x1c240f58880839f 0x17a60b988fe869f 0x29b233ac3330559 0x215e088877b8baa) (w 0x2e82440c37f14f1 0x17c244cc5390b7a 0x38c61948b78a6e 0x23fe2fa89429187))) (q (q (w 0x70c3bd895d1109 0x14dc22d859f0baa 0x221662e809a8ef7 0x1dea48ec14102a1) (w 0x317c3b3477b9132 0x38c1a749618eda 0x1e3c4b08767130a 0x9d4229877b06ca)) (q (w 0x1d940bb80430136 0x1e3e02181771132 0x5dc44c88850ec9 0x1db23c7c78f0086) (w 0x16f42f585cf1466 0x25863b287330a72 0x2582458c5391161 0x26c021817713e2))))) (q (q (q (q (w 0x1e3e3b587430f1e 0x60c1ed8089114d 0x27c61738d0a92c3 0x1e3c02189610e29) (w 0x27c60c489f08f1f 0x27c4194824906b1 0x6b65fa81ac8653 0x1e3a051c5d10145)) (q (w 0x1d921acc09b18ba 0x4ec3b3478f9132 0x1d942de845b0e66 0x10c0bb83590f1e) (w 0x14e43b2413b8136 0x17ac2e7876c8f1f 0x4ec3c787650b7a 0x10e1ac81770086))) (q (q (w 0xb44182817106a9 0x3b43ca82990f3e 0x10c3b5413b84b6 0xca60c483288087) (w 0xa621acc1b510a9 0x27c6186825b01c6 0x16340d78c410f41 0x157c1c28bab0a12)) (q (w 0x67412881d89467 0x26a107c067041e 0x224c21b4a6d95fa 0x11645a0872d076a) (w 0x12dc20c8a6d01e2 0x29b604d80b5096a 0x10ec21c835f0d79 0x183c20c8a6d14f3)))) (q (q (q (w 0x29b625a84b70086 0x19a4353830d0a85 0x1e2c07780f1017a 0x150e20c87810136) (w 0x9fc14082d9032d 0x2b1e19f85889537 0x23a2571c30719f9 0x2b9e2eb85710672)) (q (w 0xbdc17487c11229 0x237a174c18307b6 0x1fec2698535031e 0xd3e080834e85ef) (w 0x1d9a1edc1fb0d81 0x1db40808a091466 0x12dc20c86da8d83 0x1b0413a8d05096a))) (q (q (w 0x183c0bb86550eda 0x106421c809b0086 0x195436082751a0a 0x1b6e0bb80430136) (w 0x1ccc32a8a6d0ed9 0x10c30787bf0db6 0x24fc15446db82ee 0x157c46e85b5099a)) (q (w 0x282453a8767033a 0x1d9429c878b01c6 0x17543608715110a 0x5dc02186550eda) (w 0x134c36b46c18db6 0x2f6c0c787650e3a 0x1e043b387fb0fc2 0x16ec20c843115f2)))))) (q (q (q (q (q (w 0x2e8c38a878b01c6 0x1b6c36087330a86 0x183c04d87bf0eda 0x150e02181770caa) (w 0x1d9a360c45b0ecd 0x16ec2a1845b130a 0x25c236bc04302ee 0x2fc033870b048e)) (q (w 0x116c3b386d701c6 0x150c02181770b76 0x1c5c62f87188daf 0x1b5c68688990ef6) (w 0x150c0bb827508a6 0x1b5e536809b0176 0x1e0436dc5bb0d81 0x5dc02184190e3b))) (q (q (w 0x1cca36bc6d70a86 0x2a9438b478b9466 0x1b6c3c587111132 0xd142c547178832) (w 0x1dec62e876e8f17 0x5dc13a84531132 0x116a442c09b0a86 0x10c0bb85bb0a86)) (q (w 0x1b5c38b88850e6e 0x221602181770a86 0x261407380eb1059 0x12dc25a8717110a) (w 0x150c0bb80430832 0x10c20c871d0dae 0x1b0236bc54302ee 0x16ec20c8a6d0f02)))) (q (q (q (w 0x1b5c2a1804302ee 0x9e42fa88ba8d83 0x9e620c8365099e 0x1dec38c834f0ef1) (w 0x116c39b46d788a6 0x17b236bc5bb0dae 0x2fb436b811b090a 0x1b5e2dd84530862)) (q (w 0x9e444c834f0ee5 0x10c42ea85ed090a 0x9d436b85bb08a6 0x22c413c87348bdb) (w 0x16ec2f6873d0b9e 0x5dc04d82750dae 0x17b636085430086 0x9e236bc2ef0c51))) (q (q (w 0x22c43b242798b76 0x1db413c85cf0e2f 0x5dc2a186c10db6 0x10ba021c09b0086) (w 0x2012217c0ab027a 0xba43a146c1890a 0xd5236dc7150a86 0xc560bf88a7062a)) (q (w 0x26c05d85430275 0xb4421688b08277 0x1ed43ca87450936 0x2ec2dd813b04f2) (w 0x1d9c04d85430db6 0x4ee2dd854308b6 0x46c09d86c10e65 0x114c2dd85430db6))))) (q (q (q (q (w 0x8b440b413b8862 0x100420282c684f3 0x125c49542c78ae6 0x15e411b823b047a) (w 0x11740718974885b 0x1b6e56587908d83 0x180c3258401135d 0x16d42d988248e33)) (q (w 0xb1c216471d801e 0x10b605082a8858f 0x10da39ac2370545 0x1cf624d861f171e) (w 0x14742dd87bd0bd5 0x17443b3477b8276 0x4ee09d877b0a4e 0x4ec3b4417782ee))) (q (q (w 0x1dee29587648277 0x5da3c8c5710a25 0x1e209dc13b0a62 0x14a403c41778a62) (w 0x15662ac862c900b 0xfae46583eb0f29 0x1e42416c1a11341 0x1e462eb81f1118e)) (q (w 0x2f8a254c4a90c51 0x2e340f848858bbe 0xcc6198899a9133 0x23a2109c213029d) (w 0x1a4c36448bb8aee 0x1a3e303868e91bf 0x226248ac7af13d5 0x226631685530d26)))) (q (q (q (w 0x24fe2a884b10c49 0xbbc314868f0c55 0x22ee38c88ba8d1f 0xbbc0f885570c55) (w 0x19d60e3867492e3 0x8262a9820911b9 0x1a4c0f8826d0a19 0x2616121877e91bb)) (q (w 0x7c24cdc5711279 0x158462949a1839e 0x4041d888f4935f 0x82446f43b1866e) (w 0x177c33a420989a6 0x20c11e8c168ceb 0x16ec28c4083810a 0x146625e8bba810b))) (q (q (w 0x2d6a46fc2671301 0x14b41b0498184ce 0x27ae2e58a4486c3 0x25da49fc5c3127d) (w 0x176c60249778a4a 0x28f62ee8a3c9413 0x30ba522c5e11899 0x16ec3cd4acb8bc2)) (q (w 0x1a3e2e1868e8f37 0x20b23e7c59b0f9d 0x8d4041482d8b96 0x8d60d8886e8107) (w 0x263238fc2910e3d 0xc4450b486f800a 0x285e0bf8a8a931b 0x201a44cc5c31131)))))))))) (q (q (q (q (q (w 0x2952545c5c705fe 0x113c2758ab70012 0xa242d8862d0b6e 0x37414285c7095e) (w 0x27ac50144eb85fe 0x280e2918bac93d7 0x1c7a55bc17d0d11 0xbbc44c471f8c62)) (q (w 0x5760be815c9133 0x10a09bc187026d 0x14040f84b078a3a 0x226644c85ad0c0e) (w 0x1db258ec52d0085 0x2c8e09d8b071066 0x2f72597c17315a1 0x22625a0c5bb0a4e))) (q (q (w 0x126c0808a7503d6 0x1d9409d8b070f6a 0x114c5838b41090a 0x1ccc09d84310fc2) (w 0x1d9a3dac13b0086 0x149c3b2872305ee 0x1f843da85bb0832 0x121217bc13b0086)) (q (w 0x1f3c31085ef025e 0x16ec35181a1129a 0x18843f087648c43 0x4ec583843108a6) (w 0x50421742f785ee 0x6bc16385128283 0xcf457e888901c6 0xb1e26985d10c62)))) (q (q (q (w 0x10be2d285b10559 0x26a17bc2f70ed1 0x7fc2c3409b8a5a 0x1a4c4b6854c8f6b) (w 0xf661ec87e48a9b 0x1f8626483391189 0x134c299856f14d1 0x226668282f68fcb)) (q (w 0x23162dd8ba10e65 0x4ec462851d0bd9 0x1e042938a6c918b 0x1d9c09d88c50832) (w 0x231659185bb08b6 0x5ec07982fd0145 0x106422984d30e7a 0x231417b8899015e))) (q (q (w 0x2be438e850081e7 0x1cdc08083cb14ea 0x226417b80af01e6 0x1474293852d0eca) (w 0x1d92079c13b0bda 0x14b40bd8767058e 0x4ec14884530a4e 0x2c8c07980430a3a)) (q (w 0x10e391813b1132 0x114c310809b0ec9 0x2c1c02182750862 0x216442740438276) (w 0x10e02187688137 0xa9a079c3411199 0x10a09dc5a70b6a 0xdfc49142c782ee))))) (q (q (q (q (w 0x1dcc290877885ef 0x14863f887668797 0x26a2d3c1010275 0x167c314409b8b8e) (w 0x64c37b45ed8b5a 0x2072310cccf0506 0x2b1238ec0cb084e 0x93440b4737895e)) (q (w 0x1c043d9473d86ae 0xeea380c5c50c06 0xd2a252c4a50956 0x32443b9c349130a) (w 0x1a406d81588f67 0x213e040816c8fe3 0x20a641487f1001d 0x17142a8837309e9))) (q (q (w 0xd5413c835a90b3 0xd5629b8ba084f3 0xd6e0e18ad305e9 0x7c244cc1e91435) (w 0x2d4c349422d845a 0xa943d2870b0d22 0xbd442b80e30b6a 0x1da43a185371066)) (q (w 0x1ccc0e185df08a6 0x1bfc33a893885eb 0x18a42f685b10a26 0x1fd2419c1c30bbe) (w 0x5643bf813f00e2 0x4406d867102a6 0x57606d815c8feb 0x196c1aa48c580c6)))) (q (q (w 0x8c50781d886ab 0x1fe45a58487089a 0x42c34885b704da 0x203c191898b054a) (w 0x1d5422981c30bbe 0xd56163868d06aa 0x1ce4226c65b08b5 0xb1c34682f506aa)) (q (w 0xd56163874e85eb 0xd34094824114b1 0xd0431d876c8e73 0x8ec21780e30246) (w 0x144c37f855d1272 0x12bc31485ed0bea 0x407c1c30bbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(20,73753035317191154599231637),(33,139096274690133),(35,10268876937),(36,1121500773102297223),(39,7305658333200229924999),(41,468418346409402375),(48,720660063086321797),(60,66527433515093),(65,9076838540038198648975),(66,1148557009912176828),(67,113260906021007),(68,12953559217),(77,139100369043604),(81,9187519004480455884934),(85,100067639189659),(95,84122706968597),(97,84122639843460),(121,4538191810746502094868),(123,3173083187703512612868),(140,9482734445510197125286),(143,609136625549358419929361334407),(155,972861642084851848),(156,216060074876946),(157,124807321936022),(160,5071211541165059901782640270147739),(162,1126021967399051411),(163,623991905946860888497117528197),(174,76472675617367470992588933),(187,8120885333),(202,2140056525022651785220),(212,8707908163811694452869),(214,70126110063690805182513317),(217,14942254526617757040644),(231,1148539963320828054),(244,220455974060076),(260,633901773232535033667653132438),(261,779213455983067284),(262,1135037413796184200),(263,1031424931123110033),(265,8744603462786767601812),(272,30239925592079),(274,47834259185671),(277,8560325178182092259462),(278,105015844151468),(281,1107986125795221654),(282,468430989786751023),(284,84023517582450822507331602),(297,106115355779217),(306,490925348289396781),(315,8560316169884131492006),(316,77380587606836832525320352),(322,103366241058964),(327,12148121733),(329,4501446951832817950759),(337,104465886920854),(341,382835107532316694),(348,3763397025106856566790),(355,16979255381),(357,136904768676053),(358,9076897086833086128283),(359,96768164659209),(368,2361457992901419450412),(370,125907034923189),(371,12953559214),(372,140754468479129),(373,12685058222),(375,16980091054),(378,76473081171000469009907737),(379,109407246131222),(382,87971199090823),(385,9298023808193998979227),(394,17181450428),(395,4648867771589467684908),(397,1153060605781270688),(400,106115691372716),(404,140754602696857),(407,140200551833772),(408,17114325164),(413,224851335888900),(423,140754602614937),(426,16980279383),(428,255033179546521786635035754500),(429,1157562008935522454),(432,6778675277),(438,6936754982421592703109),(449,6913015887),(457,74357129229057803783684231),(463,9335151484621754376366),(464,125906699346101),(468,4686022493804511608892),(471,247607655189311302961954177030),(472,77078245408419437031456921),(473,191323345494095),(474,224306412503116),(479,9445881505701604622486),(481,490949539155984452),(483,1842018978516606982),(485,9371981942711529709673),(489,9002984002601856114836),(492,77380661434362020106969276),(493,4575080794195117850661),(494,77078356079875580388180116),(498,104465886814343),(499,468430992672694351),(501,88255274563518880117104644),(502,8523538511),(504,1107986125593690175),(505,562985691710447648),(521,1712272),(522,1071984270166507591),(534,9076622340864584360083),(535,1130507972356915350),(538,37782363340203724858834988),(546,604184865318429941228973097109),(548,990910679573102740),(550,1139547611298848961),(552,9261364524272049627284),(557,140754200461543),(568,999917878962077846),(570,9076770979996205965462),(571,1112492474335928453),(582,81370571784244),(583,52232909922324),(587,76774685648313290471948430),(594,139103053717710),(596,9445872513900344991932),(613,1121523314164293758),(616,1819524076835184693),(620,572024230133956655),(622,3726688205987186515988),(625,468429893160902701),(629,16980287669),(632,1062977070777794724),(635,1747451633954234372),(637,792729752691744903),(640,1139538264443338925),(642,468430992672481327),(646,1121500773102272665),(650,125906229338259),(652,1148538315932745878),(656,126459139006569),(672,468429893161033796),(673,141294224203861),(677,68726255427661),(678,8191178622027588354193),(679,84122438541444),(684,626473226745166383067648458924),(692,38387490413869084560539692),(723,124807321936025),(754,136905708314840),(756,35738154639377),(758,1153060608063275196),(760,140754200363224),(761,192970331111500),(768,5132068673496403010081378203238545),(774,5152356035465265054677792481231003),(776,55313890766044538136477759),(777,572024227247915055),(784,30527775292244086690578438),(789,1153060608667254972),(791,382838957635182617),(793,972865490711134354),(794,121504424362044),(807,1153061708313116862),(808,100615448477828),(818,213856219611140),(819,999903581619536019),(820,216055242866692),(821,218254266122244),(822,1121526065091354820),(823,213858904293420),(824,222652312633348),(825,3318039),(826,1040432131183337622),(827,9298280535366078734472),(828,138554371514557),(830,140199880671404),(832,3252501),(833,103366240944275),(834,3186967),(836,95118494408839),(837,139100368961689),(838,139104663568468),(839,1153060608197492910),(840,12282159236),(841,12819292332),(842,127008962543797),(845,3318049),(847,3219749),(848,3252517),(849,1139538264442970248),(850,3186983),(852,3252519),(854,1044962118888358033),(855,216057927548972),(856,1148554809681133743),(857,217707194990636),(858,213861052039244),(859,222105241501740),(860,224854020571180),(861,216060075294796),(862,558497487125069900),(864,55313042188794999373226066),(865,10268852361),(867,69272856854552),(868,1040435979809554582),(869,3252549),(871,3285319),(872,222657145061452),(873,218259904036963),(874,217709342736460),(875,9445872513900345000110),(876,14757962780698666025018),(877,1148557008569901247),(880,391843405828792327),(881,3318109),(884,5903647236803349594246),(886,3318111),(887,8744716073670656098485),(889,604184865318429938479120285828),(890,567041827846159126976353247292),(891,18135842856281024290144260),(892,47832917008403),(894,8560329705973257527462),(895,1044962122311188663),(896,9445881522747256512685),(897,42540427933790804668009347026909831378),(898,77380587534779240031101076),(899,32989040254996),(900,140200014872726),(902,869299193499730080),(903,1148555359436914863),(907,140754200477796),(908,9445881522749001294014),(910,139102718173331),(911,77075773310452154306338839),(912,9335043388883304874129),(914,127005875159187),(915,463918595878346759),(916,6494042131851214160008),(917,99517480599705),(918,3320796782121629925382),(922,1076464776828543126),(923,1153060608667197633),(924,574454354700755277803952480276),(925,77380661420849020725223623),(926,5192923329947298464133601450786961),(934,83568588398613),(953,1819489987746766880),(957,15301812329),(959,1819489987679658030),(960,56631157776466),(961,1139548160517644476),(962,1107989974220185750),(963,12617949317),(964,69827377741886),(965,3984965138267337367585),(966,563009333223923780),(967,16712015972),(968,9408884439714182414508),(969,69825297276990),(970,382838957366747161),(971,9408812373322977894598),(972,30225359338372845508116486),(973,9408979025202096079020),(974,1071984270166614182),(975,391843406298685460),(976,69827176489022),(977,68726255263761),(978,35735805804561),(979,609136625549358410580089585726),(980,423386197889835033),(981,117107988676740),(982,108308875313222),(983,17114587340),(984,34088551882774),(985,14905541204447678791712),(986,495453137709432877),(987,9408839395470833500310),(988,140202162692249),(989,10268893316),(990,141304224751680),(991,141303955292224),(992,12953575596),(993,972883632652992648),(994,495453140528439366),(995,140204712829121),(996,136905574113496),(997,544996034964226096),(998,972861642218995776),(999,9113736533434378395812),(1000,140200014823574),(1001,468429892288667684),(1002,140200014921878),(1003,968378385771675798),(1004,35737819275296),(1005,69827377872990),(1006,572017632124526614),(1007,990910129817165977),(1008,1148555360443424943),(1009,69827377872958),(1010,1148554809681158351),(1011,454899300049502253),(1012,572024229194113079),(1013,572025878461554743),(1014,127008022601863),(1015,558497487125094478),(1016,8117526762517664243845),(1017,855768601864618126),(1018,36558090502844581021869254572473729030),(1019,84122707067016),(1020,12953534641),(1021,30240126828564),(1022,999883789940473998),(1023,9335178535359059820653),(1024,3320765255823988736044),(1025,118209782366343),(1026,66527366406229),(1027,134153036538003),(1028,1098995419684708499),(1029,1148522370866495638),(1030,633902378359595182180152098990),(1031,23386858736340961564350118046313901980648229511188),(1032,7305734894393693896839),(1033,468429891147554852),(1034,1153060609606779061),(1035,77380587606836832189685934),(1036,69825901346878),(1037,1108020210789826710),(1038,1139529467276443796),(1039,14832804046),(1040,1098981675453816980),(1041,105015844151461),(1042,945853788350218387),(1043,945856537129287827),(1044,544757999522261818376765710470),(1045,1071984270166769847),(1046,1044961021859954869),(1047,104465886994582),(1048,604181237950540163048856125588),(1049,42540448223628048370938122683463164054),(1050,1107991623487602838),(1051,10805780544),(1052,571992890495336480),(1053,116010759012502),(1054,1148518522240155798),(1055,46733808001044),(1056,1153060608667254963),(1057,563005484933062709),(1058,6493974569610265034885),(1059,69827377725500),(1060,571992890495352870),(1061,10268876934),(1062,972865490711019653),(1063,8191286718314249896081),(1064,9445881522749001547998),(1065,134152566718612),(1066,2140029502323630850052),(1067,9187519004480456024215),(1068,9335083949870810767524),(1069,4612176960270029504558),(1070,563017030878896181),(1071,91812912316438),(1072,32989040255012),(1073,563007134804443172),(1074,1121496924677243028),(1075,55531511914578),(1076,16980336855),(1077,140202498285778),(1078,9335097462319832735908),(1079,1324114371378864147),(1080,34088551882790),(1081,55531042111558),(1082,81919790981188),(1083,486445941139333188),(1084,3984965149814021595204),(1085,9076897063191639670932),(1086,75566866777478066511241399),(1087,968391031027835033),(1088,122608901873746),(1089,100617327853740),(1090,8781695141205171814550),(1091,69827377856604),(1092,571992890495377446),(1093,76473634987712128990462130),(1094,1153058410315186357),(1095,628947897455209185316794056871),(1096,90713266470932),(1097,468425493705179204),(1098,9445881521099734106327),(1099,8523373159735077953688),(1100,4648863265240792809516),(1101,140204578291884),(1102,562985691106377760),(1103,423386198426705945),(1104,68727664549933),(1105,4686036011750017957937),(1106,12953575613),(1107,17181450416),(1108,83015275585544),(1109,55531511914516),(1110,69827176153135),(1111,69827377799260),(1112,140754200477925),(1113,4612068860133533720601),(1114,999905232900243598),(1115,140754200355032),(1116,12147925126),(1117,77380661434359820144066734),(1118,563017029469773901),(1119,9076653868811292082326),(1120,1787980734951243780),(1121,680104023852638295),(1122,9335043410323177611397),(1123,127006076666023),(1124,990895284665188492),(1125,382836208453320729),(1127,4612100396326712680473),(1128,4612172464368527114300),(1129,73753035317191154129543332),(1130,35738288914449),(1131,1098977826827509908),(1132,382835108740366361),(1133,1126004373065261234),(1134,1121496924207546521),(1135,117110270763141),(1136,623995532835148849703758168196),(1137,869298094457880736),(1138,391858252256043033),(1139,869299194305052817),(1140,9445881522749001547966),(1141,105007051751446),(1142,30240126844950),(1143,9002984002601855197205),(1144,391851654179504153),(1145,8560320698775009263749),(1146,1148555359906676919),(1147,238708374114467845),(1148,4058752127208035762198),(1149,1031445275444158597),(1150,990895282853150867),(1151,137997098721340),(1152,7674638263316085088398),(1153,1121531562716471449),(1154,75566940623001156706558099),(1155,14295687315),(1156,7600851279873414643848),(1157,1121530463204860057),(1158,990912327162527892),(1159,752170961121763381),(1160,118761685459092),(1161,999887088206897294),(1162,1153061709319602359),(1163,68727664451629),(1164,57179302404104),(1165,109411541114962),(1166,990912325283381388),(1167,1121531562716496053),(1168,73753035317191154129739940),(1170,9002984003701568995476),(1171,936844940499099784),(1172,69827176489054),(1173,1121523316177813670),(1174,8117414164280642797713),(1175,77077544414117043620905126),(1176,972895730301067411),(1177,495453140528439334),(1178,9076694401208206639236),(1179,9335043388884110278804),(1180,139654017376430),(1181,3837386685926659637270),(1182,8781695141208258961583),(1183,1153060609606852813),(1184,4685968447862754295870),(1185,68727664844860),(1186,563007134804508708),(1187,972865490711134341),(1188,972894630654935133),(1189,136904701681880),(1191,8781474434586324025489),(1192,9076843046387409543207),(1193,56631157776406),(1194,1148544911525994674),(1195,103366240018453),(1196,1324114369768120326),(1197,56630687973398),(1198,9076843046387410083975),(1199,56631627538470),(1200,17181450393),(1201,124807187701924),(1202,108308875313160),(1203,57179168186376),(1204,124806717800596),(1205,495453140528324646),(1207,1031423832416747653),(1208,9445872497405053059246),(1209,1040435979809628310),(1210,6752183940747769995358),(1211,572023680378134576),(1212,1107986125593821247),(1213,609138438975003871660595593415),(1214,66527701630993),(1215,544992186539229222),(1216,1031424932129742981),(1217,6494006103054195196039),(1219,1148555909729329329),(1220,139101174472878),(1221,106115154362518),(1222,69826370822199),(1223,9261364533069014925476),(1224,9445881518899099713708),(1225,1121499673590669476),(1226,1121500773102297238),(1227,1026937271394050132),(1228,100616522317956),(1229,9408884439714383716527),(1230,9003002017000365129797),(1231,7047444454062500708488),(1232,9408839372378203226262),(1233,4612172464368527310884),(1234,3136320334185749331972),(1235,56826191711672146827321412),(1236,9076766473646993752159),(1237,454910295635566617),(1238,140754200223957),(1239,4095641104608263618604),(1240,1787959290313760772),(1241,4686035992509705363511),(1242,9445881521099733065823),(1243,14429888659),(1244,212944427136656475319624056836),(1245,34088551653395),(1246,28715308981103267223625772),(1247,1153061709319692478),(1248,140204712845505),(1249,45633893752854),(1250,9003002018649834406069),(1251,69825901404230),(1252,69822679752751),(1253,9076798002144061571095),(1254,9408979023552426025150),(1255,6494033124651959435400),(1256,563007134804647996),(1257,140204712665241),(1258,968374535333232772),(1259,4612154448319676424245),(1260,69827377799228),(1261,76171477090080292401971360),(1262,4648867771589669011500),(1263,68916889244808477129744544),(1264,563003834994483255),(1265,68725651243067),(1266,9408965508355497582782),(1267,9408965508355497582785),(1268,69827176046639),(1269,140754468642997),(1270,30239858483222),(1271,631425591586668718407416283326),(1272,680113367083835445),(1273,4612172464368527310916),(1274,1004420927289540672),(1275,468430992672219143),(1276,544994935452770340),(1277,13745371906055),(1278,3837377684772437008389),(1279,486445941273698372),(1280,738658512905093172),(1281,60480052568151),(1282,69825297129531),(1283,3837377684776262672452),(1284,9408965508355497320620),(1285,9003002018100078477460),(1286,9408915964910768808070),(1288,990910129817288885),(1289,972895727079120967),(1290,468429892288651341),(1291,990898033511293076),(1292,631424986976103888759909777558),(1294,9076798001594171441302),(1295,52232909922372),(1296,139103053660364),(1297,16980353230),(1298,9335151509363248971948),(1299,549710667369743584149977751590),(1300,73752887684684622807072900),(1301,1004420928631717972),(1302,1121517267924459668),(1303,14967038156),(1304,140202162446514),(1305,6752197451546652106839),(1306,77078245480477032680317118),(1307,14027423943),(1308,1130537659036631188),(1309,9076798001593969074199),(1310,70126220933327874010955926),(1311,106115020128404),(1312,83020040822869),(1313,77380661420849021262217422),(1314,999917328065290406),(1315,69827377815614),(1316,8523395679932774531204),(1317,8117490733720645304465),(1318,117110136520878),(1319,6493974569610130817159),(1320,139654017458350),(1321,563007134804754509),(1322,130307430326404),(1323,468430991464718404),(1325,463906499438460975),(1326,463901001544548359),(1327,2089231806845254059076751080964100),(1328,1107989974220161199),(1329,68725584339004),(1330,1148538315999994054),(1331,616568497283720817802066059390),(1332,9408961004756541432034),(1333,131407076188294),(1335,100616454529047),(1336,1098981675319574681),(1337,69827377815646),(1339,9187451443338951557268),(1340,4575197900981179891732),(1341,563007134804508732),(1342,468429892288561160),(1343,4612154448318535573557),(1344,1067410293070250052),(1345,7010550965915685666961),(1346,1139547611432943809),(1347,7969961814377993674887),(1348,9187514495383337353363),(1349,16980025491),(1350,6457112614906776092808),(1351,9076770979996407218326),(1352,1153058410180960485),(1353,69825297277007),(1354,562985691240636436),(1355,28413077566733106960080900),(1356,1148557009912316094),(1357,88255274473445787856699396),(1358,56631627522084),(1359,869299194305134737),(1360,12953493652),(1361,57179168251921),(1362,55531042127892),(1363,57179302469649),(1364,125906229543045),(1365,3984965149813551693844),(1366,9224493560170953719986),(1367,9482774999350541475990),(1368,9003002018649834406021),(1369,9187469459386929922181),(1370,118757994471557),(1371,11611021447),(1372,8117526774614507036806),(1373,549493036112338997),(1374,12752183431),(1375,9445872513900345000129),(1376,125906699329684),(1377,8523368657784919343254),(1379,4058752114562175590461),(1380,968379483134885942),(1381,8191327264456335212694),(1382,3689610048812018343940),(1383,571992890830938160),(1384,17593863929873),(1385,9482775008696390312086),(1386,1121518367436087446),(1387,84122707067025),(1388,562985691710398496),(1389,572025879065534519),(1390,9076798002144061571207),(1391,999917878962151559),(1392,1121518367436087431),(1393,1819489987813892140),(1394,9076838537839242788999),(1395,1153061709319823535),(1396,141303888740479),(1397,869298093988085920),(1398,1139548158973935725),(1399,1130525566757953671),(1400,84122706026505),(1401,140200014872729),(1402,106115154198660),(1403,16913375373),(1404,10268885125),(1405,571992890495352854),(1406,571992890495377430),(1407,4685864843627626668057),(1408,60480119382033),(1409,138554371571901),(1410,9076798003793396162695),(1412,562985691106394148),(1413,77682819084263437972988085),(1414,83016819294246),(1415,1044962119425228936),(1416,136904567357623),(1417,140204713124056),(1418,1148524020133838998),(1419,572025878931316789),(1420,1108001519562055830),(1421,127005875388566),(1422,55531176370241),(1423,125906363785364),(1424,8744783632612264771732),(1426,76775866388575340004229286),(1427,106115154362391),(1428,1148533915738488982),(1429,423386197419933718),(1430,139654017433777),(1431,35735805788177),(1432,1040435979809603750),(1433,9408911461862038323398),(1434,71939646596776409689276550),(1435,1837528577726980174),(1436,38386715538020300621275180),(1437,88859885128367218314625047),(1438,127008962560183),(1439,563017030610559046),(1441,69826371084375),(1442,77380587633871626241040558),(1443,2535603286540910613948541442342918),(1444,104465886920857),(1450,563000534513369133),(1451,16040902799),(1452,391858251249369095),(1454,604179122219675351011686326332),(1456,12282355862),(1457,631424986976139899957829845014),(1458,1098994319703179412),(1459,125358017388679),(1460,1153061705090981983),(1462,631423777755100336306609701014),(1463,122604070322279),(1464,869298093988085913),(1466,824246703007891591),(1470,1121530463204868279),(1471,77380587534779238151618708),(1473,9445872513900344942780),(1474,463922444504588313),(1475,9261364524271848161428),(1476,936844940499165329),(1480,1121530463204868311),(1481,972865490711117957),(1482,604186074354943536047022768325),(1483,1153060609606721724),(1484,125357547167876),(1485,563016480653590596),(1486,454892702778163205),(1488,1153058410180968631),(1490,463918596079673369),(1491,56630687506451),(1492,33539064520742),(1493,495453140528414807),(1495,391843405828882440),(1496,54432000286740),(1497,423386199231766547),(1499,118207768879236),(1500,567505785891438668),(1502,47832447107091),(1505,9408884439712303276198),(1507,117110941851801),(1508,1148557009912447198),(1510,37782953636014083765600262),(1511,57179973738535),(1513,572017629976780822),(1514,382851053470777349),(1515,38386900045993434027507756),(1516,1022438075987951764),(1519,3763342978061292322820),(1520,1992455546985175367684),(1522,1108016365720871095),(1524,9445854496202494558262),(1525,2140065532221906542598),(1526,136905774579814),(1528,572013781216305199),(1529,999917878961954963),(1530,127555161342085),(1532,572024230133956687),(1537,1044962122311327879),(1542,391847256133115929),(1543,9076870067985174806711),(1545,9076870068535266394247),(1548,9076766458802244731033),(1549,105011884302439),(1550,382835107062530056),(1552,468430991934488644),(1553,423386197419933721),(1554,76473708639573287577518228),(1555,4685914399718014181426),(1557,423386199232012307),(1558,391851654649405465),(1560,572014334193623102),(1562,454910295165779973),(1563,1315079681447600149),(1564,968361891083747464),(1565,968378385771577497),(1566,562985691710398512),(1567,118210252169382),(1568,100616455266367),(1569,1107986125593821337),(1570,1108020211259728038),(1571,468430991934283783),(1572,161082346160172),(1573,68726725238869),(1575,135802303979684),(1576,126457663250599),(1578,69827377856572),(1579,38387232159450402956697625),(1580,4685941425714160394265),(1581,454910297111961625),(1582,454911396824915993),(1584,69825901404247),(1585,563007134938996821),(1586,495453140528382039),(1587,118210453495974),(1588,382843355748802585),(1589,109409930633317),(1590,972894630453649558),(1591,126457663250575),(1592,860235361274994713),(1593,1787959290313760777),(1594,68723436593188),(1595,122408203811973330150506500),(1596,68726255476821),(1597,25993897608793307228454916),(1598,69826370871355),(1599,68726725271643),(1600,68726724976693),(1601,27203708975711765798461486),(1602,35738289143853),(1603,60480119504941),(1604,558503534774689840),(1606,563017031013433421),(1607,57180980633668),(1608,1819524072808636460),(1609,57177759080465),(1611,91813382119446),(1614,554003234286264358),(1615,74357498236005667501957255),(1616,14647106637931078631428),(1618,468430992672546863),(1619,98417364082708),(1621,50583239294981),(1622,31435797966661147397955637),(1623,57180980633648),(1624,35738288857105),(1626,572025878461669447),(1627,572025877991931983),(1632,572024230267854903),(1634,486445939729899537),(1636,6752310062980900307046),(1640,68726725025851),(1641,631423777755100324211444867222),(1642,9076667379610442629270),(1645,76473561133181838197891236),(1647,3763586205431351590988),(1650,9408695262138332397718),(1651,1783494178157273166),(1655,391858252256043027),(1657,12953329688),(1658,869299194304921649),(1661,567505785891422279),(1663,1148544910854865062),(1667,391858251249393671),(1674,563009333223759925),(1676,67623992074276),(1683,3763586205429203845164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722154,get4 s2722154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5440786031705 0x1bfc48d8832901f 0x12bc31485ed0c06 0xd54407827f0b2e) (w 0x774031869086ab 0x1c2c177824b0cea 0x9640c7873902e6 0xd54168827f0506)) (q (w 0x91464843558386 0x1d0c1aa87228bdb 0x774103878286ab 0x9b41408791031e) (w 0x180c0e182590b6a 0x14439cc1c3107a 0x203e091812901c6 0x1ce441485b512b9))) (q (q (w 0x12bc0e185df107a 0x1ce446286908e73 0x203c0b881730e16 0x165c4404739895e) (w 0xbbc13f870f1786 0xb1c3a7873905a2 0x23ca39cc6030386 0x1c8a407c4d30346)) (q (w 0xd542f186610e72 0x1d3a1aac74305ea 0xd5616383550b8a 0x3c349819b161d) (w 0xdea39cc1110216 0x16bc2238ab112e2 0xab433a832d168a 0x1c0c420437b8bbe)))) (q (q (q (w 0x19841bd85b10b6e 0x18b21bdc5e3095e 0x12bc2238ab114aa 0x9642db827f05a2) (w 0xdee1bd8603107a 0x3c38584af02b9 0x48c092817300a2 0xdec07181110216)) (q (w 0x1d3c39185c50386 0x178c1638453090e 0xdee3bf862082bb 0x6ca414c3410c41) (w 0x2e741a0812301ce 0x17b41a641b384fe 0x14d40ae45ed8692 0x204a0aec2f506aa))) (q (q (w 0xbd60c98b9d06d2 0x230420f83610da9 0x5743a1435588ba 0xa0c16888e282bb) (w 0xc6c08c81d9031e 0x48c092817100a2 0x1c8c0e185df164e 0x5c272415d82ba)) (q (w 0x17b40f2877e8637 0x139633881e58f66 0x13a0aec15d0e65 0x97413f45ed80ba) (w 0x5760ae87148f67 0x2f4c2ae84151859 0x10560768c9701da 0x87c02a81fb0571))))) (q (q (q (q (w 0xa6c5d787070562 0x3b412d87fb0532 0x57427c87231027 0x20ce2108bde82bb) (w 0x20ca41ec0cb11f9 0x1ea4595845d0626 0xb6438347a981da 0x5760ae87149067)) (q (w 0x1b5a440c03b08c1 0x1e9a36bc5c5095e 0x16962d285ad0bea 0x121c382c4af0e09) (w 0x1a4410447a788a6 0x12bc3d38535101e 0x8260ae80af0e66 0xeea3d3c40d0b11))) (q (q (w 0x8243a748c186e6 0x262a104cae9058e 0xbe425781c3142e 0x2bc163874f0e66) (w 0x1d3a104c20902ba 0x2f7c6838417184a 0x3b414d82c708a6 0x2bc606831304b6)) (q (w 0x82427c80b1016e 0x22043d4420982ba 0x1c8a3d4c0ed1656 0x8c39c42098412) (w 0x28c2da8bd91662 0xd6c0e186910222 0x16ec22987331742 0xd6c5d040a38a6e)))) (q (q (q (w 0x2bc051435b8a6e 0x1d3c257820902ba 0x2bf43a140a3858e 0x28c07685bb089a) (w 0x12a41dd40a38412 0x28e05187228413 0x1db43858ae70e41 0x15c45b14881895e)) (q (w 0xcdc40e8721082e 0x1984243870b0c06 0x12bc2ef84531102 0x28c057817102e6) (w 0x1094460488182ba 0x1c6440e84490e0a 0x1db42438701065e 0x1c0625785df08a6))) (q (q (w 0x15c42c282ef15d9 0xe8c0e1851b0aba 0x16cc22f812706fe 0x180c298881d082e) (w 0x1c043308769090e 0x2bc22985df1102 0x1d0c399815d0146 0x1c163e3876c8e03)) (q (w 0x121c40e83371631 0x2bc22985df0eda 0x1c04071873302ba 0x2f7a380c0a30e0a) (w 0x894606829b0616 0x121c3a1881d082e 0x2dc05784f908a6 0x96c076815d0162)))))) (q (q (q (q (q (w 0x1d3c05187010e0a 0x2b9c36b415d858e 0x5141dd46d78c06 0x1fc19c823e828b) (w 0x1c062b881bf0496 0x1db2440c17d0e42 0x13245e448c58146 0x195436b48cd8ade)) (q (w 0x82236bc15d118a 0x2b9c46682ef010a 0x1d5c32a86030b76 0x57405182c70dae) (w 0x5762ae88f48147 0x2f7a104c0a30e45 0x2b3c44480f10486 0x103c02946d795fa))) (q (q (w 0x1a5c1c3817500a7 0x30433f86810cca 0x12d420f845c82eb 0x1a5e10487148d03) (w 0x2316332867f0181 0x1c82466c4211855 0x12bc440472182fa 0x238e06986969103)) (q (w 0x1c2a392c0fb0e49 0x5c40c3830511aa 0x3a47ecb7507ca 0x40439288fd15f2) (w 0x262a392c8e30d2e 0x1d0c471c1010386 0x232392c6970e4a 0x6436b48fd80f6)))) (q (q (q (w 0x3bc12d870704fa 0x13a422746d795fa 0x18ac5bf85af0b4a 0x12bc36b82d10c52) (w 0x19840d780d302f6 0x13e419e8889061a 0x2ce2274c76d0b8a 0x169625a86370f4e)) (q (w 0x3c1ae8427089d 0x144032840f075a 0x171456b81310e16 0x34c25785310306) (w 0x181c3ff897c8daf 0x90412a87f90e16 0x169431b87b48f4f 0x11841c38bde8b4b))) (q (q (w 0x33d42d247ff919a 0x1e9a2d2c30505a2 0x12bc17481d906a2 0x1ffc2d2827d031e) (w 0x3c18981af0022 0x3e409582990536 0x14c41f686d701c6 0x60c12d85c509f2)) (q (w 0x3a174cc6d0257 0xba407c83519726 0x1d0c06981830256 0x1d0c0c180d305fa) (w 0x1da43b6873309d2 0x4ae39286970e46 0x2d22174c0af1339 0xc8436442fd8386))))) (q (q (q (q (w 0x4ac24087c88643 0x1d3c274c6970b8a 0x7a436c45a5858e 0x16a42db82a48daf) (w 0x180c19c8b448db3 0x17142578abe8e4b 0x1ffe20f87808f4f 0x2c405b86e10ce1)) (q (w 0x49c18583070d6e 0x3b460687e70246 0x1c143a146e184b6 0x246e5b488f88e0b) (w 0x15cc0e483950a35 0xe562ae88f88393 0xbd22b9c5a9089d 0x15cc47442f5816e))) (q (q (w 0x188c270872506ba 0x5922b9c5c50a7a 0x163c36042c18582 0x163c3c046239252) (w 0x72c59846c19252 0x248e1e684108e4b 0x24a625780dd07b9 0x25362578b210f05)) (q (w 0xe2e2b0838b0f89 0xd52475c1af11d5 0x3bc65043558702 0xc2c18382b892db) (w 0xdc24c2c7b10536 0x26761d583a7002e 0x2314507c42119dd 0x19a250bc385188e)))) (q (q (q (w 0x5c02d867b141e 0xe1462383a70756 0x16e2d6851a802f 0xcea17ec33705f9) (w 0x2a8233dc0b70162 0x64c18d4a0f81ba 0x6ec4a7431b91ee 0x286e1bf8508929f)) (q (w 0x13840c7835d1061 0x1714316853d13f2 0xf342764831899e 0x24da52ac411079e) (w 0x2966069817b095e 0xbb413486ef0b71 0xbb630185d70f22 0x1bbe1c2830d1859))) (q (q (w 0x1c12435c42510d5 0x256a536c76518c2 0x15cc31449c39386 0x15ce30185c50c4a) (w 0x5e123857f002d 0x157406984af0ae5 0x1d9438a84cf1406 0x11645e945738a42)) (q (w 0x157c4e3830d0c7e 0x1d9453685730eda 0xd3e1a787328ae7 0x15cc1a78c610ed9) (w 0xed21a7c7650e2a 0x256c35c841f06c2 0x25322b9c295060e 0xd1c1a582d102e2))))))) (q (q (q (q (q (q (w 0x280c4af80170ae6 0x34c26785050716 0x1d9412d87e70e2a 0x15ce2758722802f) (w 0xcf43308603002e 0x12cc4a940178bc6 0xa8c32980e30c53 0x15740d783370bb6)) (q (w 0x180c3b28a0312be 0xd3c33080170e66 0x29b4290833d0bc6 0x19c44b68a5c802f) (w 0xd3e1838ae30d66 0x18fc2c684590a05 0x157c1868bd30c76 0x280e0fa897688b3))) (q (q (w 0x3c41780cd0135 0x20be46f8abd0d22 0x17144178333073d 0x2c405b86708667) (w 0xd043f3827f15c6 0xe7e62386e104b6 0x1b8621080e716c5 0x24cc3e2838d17c1)) (q (w 0xaec15b8598905f 0x1b1436a8319083e 0x1182003c0070cd6 0x1a15bc0eb071a) (w 0x130437083bb077a 0x176c18286430992 0x2eca003c76d0e66 0x57441742bb8842)))) (q (q (q (w 0x32943b680070633 0x20a2003c733099e 0x1c18dc31b016e 0x32941c582b70576) (w 0x6ca003c39f099e 0x20ba0d9c25f0162 0x6dc35581b30636 0x329449987c5071a)) (q (w 0x12cc00341b3899e 0x6cc2ae88e90ca6 0x180c1cf87330bb6 0x20c2003c3050eda) (w 0x1c8c25782ff01ba 0x1db430180070367 0x6ce60681b2800f 0x5c4300894f05dd))) (q (q (w 0xd1c1a480af0482 0x19c42ae877f06f6 0x32c438582bb105e 0xc6439942bb8e66) (w 0xad424986d68633 0x27c3f3859904fe 0x1084073825f0162 0x183c15d84b30632)) (q (w 0xbd43b68603099e 0x20bc259815c813f 0x27c0028001056e 0x6399876d0c06) (w 0x158c1778aed0b0d 0x12bc00082170486 0x1db430181b30b8a 0x419987228003))))) (q (q (q (q (w 0x180c00381b30e66 0x148453680170eda 0x31843b240018eca 0xe3447c40018002) (w 0x6450b400781d6 0x5e12d870704fa 0x24dc2048b890e15 0x14f42a9858b12fa)) (q (w 0x5c168833f0f06 0x34c163817b095e 0xddc00740178e2a 0x6742a9890509ea) (w 0x180c2e28af30b4e 0x1ccc04fc3e50bb6 0x180c38a8305002e 0x17b451b8926802f))) (q (q (w 0x1dc007893700ce 0x20f40ac85510aa6 0x5ec25787830fea 0x6bc1d780e305a2) (w 0x34c37c8c471386 0x39e26b825b10e2 0x39c3998337013d 0x1c543b68603002e)) (q (w 0x5e29880010e0a 0x27e47c82950a11 0x6bc4c540e78abe 0x157c47c850901c6) (w 0x39c61840eb870a 0x1d0c1c280eb0e66 0xc3439940e7802e 0x16340d787a1041e)))) (q (q (q (w 0x2c045d585090e16 0x438a83850abe 0x25da00bc0e7002e 0x1a9c12286bb0a92) (w 0x142401b81b717d6 0x2d0c1c283ed11f2 0x39e18783090abe 0x194c007823109f5)) (q (w 0xeec22784c106ee 0x171419c87e1094a 0x57422c876c82bb 0x26c2d585b10b6e) (w 0x21643a1848d0516 0x6845e380d712d2 0x171438a87230a2a 0x4294801709ae))) (q (q (w 0x39e0738c30802f 0x1f7427f8455184d 0x1f1c3b6855f013e 0x3b4606825b0536) (w 0x3ac382415d8e86 0x3ae3a1815d0e66 0x23c45d781af059d 0x1fe456080af070a)) (q (w 0x68417282f31402 0x183c3a180eb0e46 0x111c20687ac81d7 0x105c20f83ef1772) (w 0x256c4a9848711f2 0x1bbc2f18453070a 0x12bc08d85c501da 0x1a443e8415d81d6)))))) (q (q (q (q (q (w 0x23ec0d9c00f0382 0x178c22984870e3a 0x12bc0ae87330236 0x6dc073876c836f) (w 0x1cca073c0eb02ba 0x14a407340eb8666 0x103402b83aa81cf 0x39c00b415d8cd2)) (q (w 0x57437340018002 0x107c1f784bb1772 0x311c47288f908c2 0x5e5d3838501da) (w 0x1db2000c0010ecd 0x4aa073c74313a6 0x1c545e380e70c62 0x39e3a180010bc6))) (q (q (w 0x822095c25511cd 0x4073811b09d6 0x57617e873281cf 0x64c25988cd02e9) (w 0xd34383827d0e1e 0x253412382d105de 0x96c0bd88810e16 0x1c8c3b280e7058e)) (q (w 0x34c3b686030236 0x11820bac0010d2e 0x5d40ae41b786aa 0x57600086970eda) (w 0x40ae86310b49 0xc3420a415d89d6 0x1d94297815c82eb 0x82604b88c482bb)))) (q (q (q (w 0x13a43c881ef14b1 0x134c29a85010d2e 0x1a8a107c00102ba 0xbb212fc5150a9e) (w 0x5d407542b58b8a 0x97c38a82b50eda 0x83c0d0869509de 0x14d4407850101ce)) (q (w 0x40ae84d30b8a 0x1cdc0bf8b208003 0x18f2073c4af05f2 0x9f2075c5ff0622) (w 0x1a9c0c986af05a6 0x3c43f381b917be 0x96c43886f90532 0x5d61fe857682bb))) (q (q (w 0x10bc23c82370a1e 0x176c326864f0b5e 0x2b4c40d8be8841f 0x18fa12fc1c30a6e) (w 0x2b2c18282b58966 0x168423742b78546 0xb9620b84788577 0x20d2176c0b70cd5)) (q (w 0x14f442e42f58baa 0x19ac67388c485fb 0xd9429189fe8633 0xcce56e839c8637) (w 0xcfe0938a3b0755 0xc402b825b18f5 0xc6091812904fe 0x3112026c04d0559))))) (q (q (q (q (w 0x10c34643558b36 0x14f443b40438ebe 0x31a4168862b0876 0xaee2cd82ba873f) (w 0x21aa1f2c3f70821 0x149c61043ed894e 0x15bc1c88b32882b 0x151c29f8798885f)) (q (w 0x49c009812288b3 0x6d41c688f0891b 0x13cc01181dc871b 0x14cc28844c18346) (w 0x1f5a274c5d109a6 0x27b41a544eb8646 0x984019885489eb 0xa6414e848d024e))) (q (q (w 0x1cba14ec9bb09ea 0x13ca246c731058e 0x8ec44244f58a66 0x13ee0f581c70d92) (w 0x145647c89b508c1 0x1c2a106c0230419 0x15262c48523881e 0x63c2c882fd09e1)) (q (w 0xa0e16d828304fe 0xbf616380010e9d 0x16962e786551175 0x26722d3c3c51125) (w 0x198a2c1c53f0b06 0x17b6329864f0c06 0x2f4a2f9c5f30971 0x18d42244601861a)))) (q (q (q (w 0x1a361b9855a8c6b 0x137e1ae84df0c69 0x2c821f3c3e714ad 0x18d6258862d0aa2) (w 0x96c05a80bd1371 0xffc2028b6c8d47 0x1422355c16d0bb2 0x10e21c4c1b50712)) (q (w 0x1b1605a86bb883a 0x23e2364c3f50739 0x1b5e2af8a4714de 0x1b860918c730251) (w 0x1e52377c9651415 0x228c567470585a2 0x153239bc5f7061a 0x19d417747ad822a))) (q (q (w 0x11e233ac8410c56 0x151430b47c7898e 0x103420585f28faf 0x2cc05c86708feb) (w 0x2e644785168167 0x26b240dc47b14ed 0x1b40a748298cb2 0x20c60578948905f)) (q (w 0x245c16f81911a31 0x139c13d88d0906b 0x117a420c365154a 0x15943ed48558b1e) (w 0x163c4334565995e 0x41400748598c2e 0x2c433440fb81f6 0x1f4e3e9843690d7)))))))) (q (q (q (q (q (q (q (w 0xfe604983f90115 0x22418a48778316 0x44c0074089914e 0x9c40d4881821a) (w 0x335240dc4230056 0x100423748839106 0x11c2447c5dd0a22 0xbb2449c3fd0802)) (q (w 0x43c4ea42ed8162 0x129c43b83ba9147 0x7e41a64877895a 0x3a409348a783fe) (w 0x134c37e48bb80aa 0x23a612d8b0891cf 0xc0e0a8830302b1 0x13d23f7c40b0fdd))) (q (q (w 0x247a27ac5bd09a6 0x12fc46048fb88fe 0x2416253844a897f 0x134c5f68a6709d1) (w 0x247e589876a89d3 0x3b4611895108c1 0x252602888a8924f 0x22124a7c47f0f91)) (q (w 0x13ee23484fb1272 0x1b5a4a8c8811491 0x11e236bc509035e 0xf5410649658206) (w 0x8360d184ef09e6 0x2a4213bc1eb04ed 0x15743ed49778b7a 0x1836166860c9317)))) (q (q (q (w 0x2b24cec13f029d 0x2c141ce49b584e2 0x178423c49b994ca 0x15433549d3822a) (w 0x1a9c4ac49d580ae 0x1f8a4f6c29b0532 0x25024ffc55f1922 0x27dc52e49418abe)) (q (w 0x176436d87189403 0xa7c23c46db8cae 0xdfc281429f8b6e 0x1c6620b859308de) (w 0xe9c1d68035071d 0x1eb60be87ac871f 0x285e26985351805 0xaa251bc3971585))) (q (q (w 0x28ee2f0826f021e 0x3a0cac4e30329 0x138e5708ad50142 0x139a51bc113146d) (w 0x129c48e4a4983f6 0x23e03d808e923b 0x93412982e71191 0x17241bb8a0a849b)) (q (w 0x2d1411d885084a7 0x28b2464c6030c9a 0x108c23d8ab309c6 0xe4e089839294af) (w 0x119e23184670ca5 0x140252cc23b0af1 0xde252ec4d30a6a 0x2aaa1bcc02507ae))))) (q (q (q (q (w 0x21aa1ebc3650a7e 0x16c4152486b816e 0x1f0a532c5db0ca6 0x80c11647c38206) (w 0x543fd422d857e 0x28d247bc8f7016e 0xab251ac39b07f6 0x177c0e3893d0476)) (q (w 0x99c15f8288927b 0xafc0548972857f 0x25ca052c5cb014a 0xb0c16488210142) (w 0x134c2ef80a50b72 0xa2050c5cb04ce 0x13bc108828d019a 0x134c0e381f1034e))) (q (q (w 0x29605085cb04ce 0x177c05282670859 0x13bc108828c814b 0x24f2054c5cb034e) (w 0x29405481f10216 0x28613384d30142 0x172c0d5802912dd 0x177c0e5811e814b)) (q (w 0x284007826709a6 0x29613384d3014a 0x3c0d588f3001d 0x134c28981cb023f) (w 0x6ae2ef80a50142 0x69c054843f09e5 0x24e4323832f0b72 0x1bf4025893d055a)))) (q (q (q (w 0x99c269811f0396 0x177c05280a10b96 0xe5c64f40a18356 0x10a444540a58bbe) (w 0x47e51d800e8153 0x69e2e581a719b5 0x2820d5c48908e1 0x230427640a18a6a)) (q (w 0xea442e41c78b92 0x208a0e5c2db0bee 0x14cc274426d84da 0xafe08e8348855b) (w 0xb0e14c89590535 0xb26657840d0be5 0x19c444383630785 0x15ac2b486b70b4e))) (q (q (w 0xd1c0fc861886c7 0x13f414b41f985ba 0xd8c22b826113c2 0x1e2437c89c3096a) (w 0xd8a1d4cc47070a 0x18dc4668781083e 0xe1462383a90622 0xea609f816a86c7)) (q (w 0x1132021c5bb0085 0x14d440743c38b76 0x10fe2e988fa885b 0x2022156c4f90559) (w 0x454275444d8b9a 0x13ae258897089d3 0x1aaa276c52f14f9 0xe4444745698992)))))) (q (q (q (q (q (w 0x15360be854c8c8f 0x18d2355c5271861 0x174412f46358c06 0x1bf61b287d284bf) (w 0x303a0c5c18b0499 0x16042c1424d8bbe 0xe7e05d839e8b07 0x175c32788eb0a25)) (q (w 0x202666f85988fa7 0x172c34a81a10de5 0x7f443046f389a6 0x221a407c2df18aa) (w 0x1ad436e885b0942 0x17e4245861a8d6b 0xa76122829c8dbb 0x1d02410c30d1072))) (q (q (w 0x1cfe3a4873f02ee 0xa623a4c11b19e5 0x1d4a159c2b30562 0x32d241cc2c70002) (w 0xf143eb485b87d2 0x222e5ec84f28faf 0x1422447c2ef0f05 0xaea466c21f044e)) (q (w 0x157c58043338666 0x23ee51a892e91d7 0x3122286c26f0a19 0x125a49eca9b05b2) (w 0x20c11d839b0096 0xd3a1cdc93907fa 0x46c242434f94b6 0x25662ce8a38892f)))) (q (q (q (w 0x2eda4b8c5a116c9 0x1cb24b9c1331726 0x10f421c841b083a 0x270e2578a108e5b) (w 0x10f455283c91349 0xdd422443c986ca 0xcce2d0833293c3 0xa4412f84691679)) (q (w 0x226c329425f8c62 0x226c43e45778aee 0x143c329487d83e2 0x168c3164a3588f2) (w 0x131c331820e9473 0x1422533c115066e 0x23341a58219043a 0x2336185866e843b))) (q (q (w 0x21cc552837f05c9 0x21ce02b83ac85cb 0x18624fdc0e913f5 0x1e2e20685450f16) (w 0x1c8a1ffc3ff18dd 0x6f400742f385e6 0x29be1cb892e94db 0x29d62eb86090c99)) (q (w 0x17fc13083110579 0x258c2228284857b 0x5dc3a844458b9a 0x16a443d45ff8002) (w 0x62c39447518b42 0x129c486418b85ce 0x52454182e6894f 0x22b4400414982fa))))) (q (q (q (q (w 0x24363c4863b07de 0x29de3c98a931671 0x8a23d5c0db0f55 0x8842b581b1046a) (w 0x23dc4d8456b8626 0x8a64e4822894fb 0xf6a4f1c2d713c5 0xa6c14c82b3043e)) (q (w 0x16e02d86529507 0x1ec414d821f06b1 0x100c0b2435984b6 0x43c007440382d2) (w 0xfc01e82a2821f 0x2a4e64088009523 0x1d3a54dc5c91415 0x1d72555c75900f2))) (q (q (w 0xbf43ac48399072 0x17fe2ff875a9563 0x29442bc84051201 0x844109440583d6) (w 0x5b2105c20b09de 0x14cc37942118096 0x15e6169862e8427 0x13ea1adc85706b5)) (q (w 0x2c4459e835b04be 0x14cc26985bd0386 0x1d6434b865e84bf 0x18be163875889f7) (w 0x17c212fc25f0e65 0x215c52c84690c8a 0x1bfc2898b1b07fa 0x17442cf85a306aa)))) (q (q (q (w 0xd6a3adc1c30a6e 0xd6e2da86ff08d2 0x17445578645054a 0x14dc5d08b7d0386) (w 0xa941ad82a290af 0x14dc5be81c30ba2 0x10040e18a4486b7 0xd6c11d893914b2)) (q (w 0x1562522c75b10ae 0x26c14384430402 0x8b4242865f09f6 0x2e840e185d10232) (w 0x16b452c83b716fa 0x8ec49c86ff0b6a 0x97c3ad885706b6 0x194204dca450a6e))) (q (q (w 0x26c5fa81e1007a 0x1bfc2da8b1b0386 0x215c1ad823b1272 0x2c6c08085370eb6) (w 0x8ec49c86ff0b6a 0x1d6c1ad853710ae 0x7c46b84fa8137 0x42c39c8693126a)) (q (w 0x4045d081c30232 0x1d6c5be835b08d2 0x194208cc5d10a6e 0x14dc0e1811917ea) (w 0x22143ce83370096 0x1d6c1ad809b1056 0x3a04dc5370386 0x216208cc7f1107a))))))) (q (q (q (q (q (q (w 0x196422d42018a7e 0xbfc3c3800e8477 0x26c399425f9516 0xd6e2df87c88137) (w 0x1ae21e8c3d107c9 0x126c68a444385ba 0x13ee2e087c888b7 0x1a5458580230ced)) (q (w 0x134c2e8888d0de6 0x33414640238a66 0x9240ed40cd84d6 0x14fc4f94559837e) (w 0x108c23d84468ca3 0x37451f46778b7e 0x11ec1ad46958e46 0x214c4b486b086b7))) (q (q (w 0x2782379c5c101ba 0x273a39cc3bb103e 0x16d4358475b8102 0x170406e88530512) (w 0x134c10682128f3b 0x572109c5e70a6e 0x131c4a8415d8432 0x1c54481874e8433)) (q (w 0x19c22f3c5370ba2 0x1f9c57180f10032 0xa6c5de827d04fe 0x2a4a078c25b10e2) (w 0x150c4b047e7922e 0x1c542f387650a5a 0x2e41cd897a9057 0x8344708749076e)))) (q (q (q (w 0x1c5441585bd09a6 0x179c21883c30ba2 0x1c52415c5370eb2 0xca641586590652) (w 0x179c4bb8b1d0ec9 0x215e58e85e69057 0x5040bd87bb02d1 0x84c32286430c82)) (q (w 0x134c4a5820d055a 0x174442b87650b7a 0x10c429b809b0522 0x197c31887150bce) (w 0x183c3ac87431056 0x27643b641418652 0x84e317876a82d3 0x1a8a0a0c5e70282))) (q (q (w 0x10fc38a42ad806e 0x97a194c1410a6e 0xad4237425f8fda 0xab414b42b5861a) (w 0x2a62156c25b0532 0x16ec25e80a9058a 0x181c1388aac8153 0x9c09b825684e3)) (q (w 0x1945fa81df0336 0x11cc26580fd001e 0x29a4358864308de 0x168419e85d10eda) (w 0x167c601847f0be2 0x9da09bc537129e 0x95e49c8b2d0a1e 0x2e412b890f0a25))))) (q (q (q (q (w 0x167c4a587230ba2 0x4dc04d86310a6e 0x253c2cf85a10c8e 0x14dc194871508fe) (w 0x10cc42041378282 0x14b429f865107ae 0x4de09b874284af 0x4dc0c4884b12e5)) (q (w 0x11fc4a7859f1806 0x4de29b81410e2a 0x3a0a0c62f0e9d 0x269c39140c7818e) (w 0x251c063813284ef 0x108c0c18103146e 0xb162128904818f 0x14fc46884df10c5))) (q (q (w 0x109649084f48653 0x5aa219c6551191 0x20ba0b5c07f0672 0x4f40b5867d05d6) (w 0x4f40b744cb8192 0x137e4ae88fc82df 0x109227dc4fb0e45 0x4da212c53309a6)) (q (w 0x8c24bc4fb092e 0x97c385450f8e46 0x1c8c09b852d1546 0x143c3b2874f06ca) (w 0x214c0cf86ac84bf 0x26dc3f688b9001e 0x1c2c39185c10a6e 0x1d9412f876b0f46)))) (q (q (q (w 0x97e24b850f0e86 0xf5c4a282d112ad 0xf5e296836513a2 0x130c42844978e46) (w 0xbac391450f8ade 0x179e2b9825e85d7 0x17c63b2852d10c5 0x17c2317c2d10f39)) (q (w 0x18bc379818f0342 0x14dc2e8888d0cbe 0x1c8c12f85e70ed6 0x179e3918a0f04bf) (w 0xe6e28b839b0a25 0x46c22985e70909 0x1efa2f3c4fb026e 0xcf42e8888d07ae))) (q (q (w 0x179c3ac847b0e9e 0x14dc12f872309f6 0x97c011876484bf 0x13ec2f3875908f6) (w 0x236c3fc40238e46 0x97e0bf87c106a6 0x46c13a80a30eb1 0x19b2051c023026e)) (q (w 0xf5e29984d3172a 0x3a27dc61f12ed 0x1304234846302de 0x2cb452c80b9047a) (w 0x1e4446381f1166a 0x16ec2e88a5d142e 0x5be051853309a6 0x2e42318a230931)))))) (q (q (q (q (q (w 0x174421480a9059a 0x181c29984d30b76 0x9c2054c0a302de 0x10940d1800f0856) (w 0x5bc50b80a90776 0x55a054c0a30b76 0x8dc0f882ef027e 0xa41db83d70aa6)) (q (w 0x68c27a83790b76 0x24ac50b842b001e 0x4dc08d88970a22 0x11ec29984d30ba2) (w 0xf5c27d80a90146 0x2a423d85bb076e 0x2c3423c40b98146 0x14440d784010172))) (q (q (w 0x14cc05488971256 0x96c08d85d109a6 0x11ec09b809b0046 0x11ec3a740a98146) (w 0x3a427240b98146 0x10f20b7c2ab01ca 0x2ec29683651912 0x9c64d88afc847b)) (q (w 0x1acc2b3823d0c7d 0x5bc18682d3068a 0x2ec14081930322 0x1d0c13889ab04b6) (w 0x1d9414083c30326 0x8c12d80b90176 0x2a430781370136 0x2e626388c88153)))) (q (q (q (w 0x2e438280851441 0x16ec09b809b0046 0x2a43b686550a1e 0x288a05cc5d10146) (w 0x2a43b686550a1e 0x23220b7c0a30ba2 0x195405c816f1456 0x28c23d80a90eda)) (q (w 0x1f22051c5bb0ba2 0x1562051c0a30b76 0x7ac0df8249035a 0x28c12b876a8153) (w 0x2e63b283650046 0x83447088910849 0x10c4051809b04b6 0x16f409b80230176))) (q (q (w 0x2e605c853309a6 0x1d6405c835b0e9d 0x15443589ec8173 0x3b412d81270246) (w 0x4dc05c84f902df 0xe6a0c8c0230136 0x8c12d85d110be 0x4dc05c80ed08a6)) (q (w 0x18c429984d30136 0x6b411d876c835b 0x137c00741ad8b7a 0x155425683030196) (w 0xfb40e383bb15ee 0x1d3c52a870b085a 0x2bfc3ca876d0fca 0x6b43a182db02e6))))) (q (q (q (q (w 0x1d942de84d30a66 0x8c13a809b0ba2 0x2e40c881710146 0x18c01641ad826e) (w 0x2adc09e800f06ea 0x1c1c057830302a2 0x15bc1dd84ad00de 0x1c2c3b683ed14d2)) (q (w 0x2c240b98aff031e 0x8c12d8275067a 0x6440b880a30136 0x5a20e3c1370172) (w 0x6b40e387430476 0x217c59241698b7e 0xb6c3a1823b0152 0x96c13a85d102d2))) (q (q (w 0x2e404d80ed0046 0x16fc0d684d7026e 0x12142a188b68153 0x114c08d80a90e9e) (w 0x6b429681370172 0x93c63883528153 0x1db44ec82d104be 0x5c4011809b0476)) (q (w 0x16b409b80b90322 0x6b405485b50b3e 0x64622d802282d3 0xb6c38382e909c1) (w 0x1d0c0c8852d0a7e 0x133462e874f02d2 0x26c054859f0b66 0x14fc01180b9026e)))) (q (q (q (w 0x28c3b58537035a 0xb7c13286188047 0xaec39d83328137 0xf044d740a38b3a) (w 0xa0a054c5870b16 0xc1c46640b986ba 0x5a610381a8826f 0x1c8a0c8c55d1755)) (q (w 0xc7446d41a985e2 0x295a0d6c2f104d2 0x272c3d841c796de 0x434333420d882e) (w 0x8ee0bf832b098e 0x49211ec4c9109d 0x2e1a12fc057016e 0xc4c35a42658b3a))) (q (q (w 0x1f8c4c68c8d096e 0x9c62fb8b430fb6 0x16542c984dd11b1 0x10436442838176) (w 0xffc03689010116 0xdd448e83ba8083 0x5f440f80691416 0xb6c68c885c8557)) (q (w 0x37606e87228577 0x1c8a068c0d10e45 0x12f44dc42cd932a 0x9ac39142e98772) (w 0xbc62ce898e84d7 0xc761c2852918ad 0xd3442e81f51a31 0x20b2199c2d9114e))))))))) (q (q (q (q (q (q (q (q (w 0xbec39143458a6a 0x6960d2872285f7 0x9ca0ccc1990e45 0xa1c391427384ea) (w 0xa2e1458722850f 0x1c8a147c28f0e45 0xa24391435b8f0a 0x35e06b87228513)) (q (w 0x1c8a146c28d0e45 0x1e1c3914285850a 0x38613a80e086f3 0x1c8a06cc0d90e45) (w 0x31439140c98192 0x35606a8722818b 0x1c8a06fc0df0e45 0x171c39143b78b82))) (q (q (w 0xf062e687228773 0x1c8a1e1c5cb0e45 0x99c391419f833e 0x9a6134872284cf) (w 0x1c8a0d0c1a10e45 0x205439142ff85fe 0x10964c9872287af 0x1c8a22dc87b0e45)) (q (w 0x9d4055446390ca 0x11de23b87228157 0x1c8a24cc87f0e45 0x8cc39144c191ae) (w 0x13364b787228467 0x1c8a26ec9630e45 0x26dc39144df92d2 0x1396508872289c3)))) (q (q (q (w 0x1c8a27ac9df0e45 0x2934391400b8016 0x126024872289f7 0x1c8a299caa90e45) (w 0x2c7c39145379572 0x15663ef87228aab 0x1c8a2c5ca710e45 0x237c39145ad93d6)) (q (w 0x171e62787228b83 0x1c8a2e5c9810e45 0x19f439145cd9172 0x179e34187228ba3) (w 0x1c8a1d0c3a10e45 0x2a8439143dd87ba 0x18be39587228be3 0x1c8a320c7cf0e45))) (q (q (w 0x201c39146438d16 0x194654587228c8b 0x1a5a333c9290e45 0x10fc391466d84ea) (w 0x9d613a8302887f 0x1c8a181c44d0e45 0x28439141a7834e 0x11364ac87228143)) (q (w 0x1c8a33ec9c30e45 0x1d44391468392e2 0x111622287228d17 0x1c8a066c0cd0e45) (w 0x271439144cb8996 0x6b60d687228d2f 0x2e721a2c3450e45 0x1d4a1b7c36f107e))))) (q (q (q (q (w 0x17ca351c7550046 0x17dc31d878907de 0x1ac604088448d5b 0x31fc15889e91905) (w 0x1f8c62a8bf90b0e 0xac62fb8c8d0fb6 0x1d722f6c5d70bd9 0x16e2351c6a3058e)) (q (w 0x1742364c60b04d2 0x13ca379c2eb125a 0x176450e470589be 0x110e16a84428e47) (w 0x17dc3c481f917ad 0x103c095870a8e57 0x1d0c4c485310b12 0xb1c3b5473b8ed6))) (q (q (w 0x86c113873a858f 0x1cee1828217061e 0x1d462cd85ab0515 0x99a3c2c52718c5) (w 0x24cc0d782a910ba 0x1e1e29f855f0bee 0xbba27bc13709ed 0x18943138a230fc2)) (q (w 0xbfc2c547898c06 0x88c11388708b17 0x17ec29f8acc8447 0x17ee30d8b550c3a) (w 0x316a3c8c269125d 0x12c026479d934a 0x1efe34982a2809b 0xcea3e4cb030509)))) (q (q (q (w 0x694146433b806a 0x88c31d41a585f6 0x1f7e2568a4a8f9f 0xeba219c5cf0865) (w 0x7f42c347e58df2 0x91616c824504fa 0x31a213ec0bb165d 0x2e616d80bb0172)) (q (w 0xab2403c40b0b09 0x98c2cc42ad8176 0xdc3d84263883a 0x21d4146403790e2) (w 0x163c5b78718902b 0x181c0d647198abe 0xdbe05e836e835b 0x17d42c68a810c59))) (q (q (w 0x7fe0ff8a488c0f 0xf8e1d683e309d9 0x14a276c6150879 0x281c3ce40538076) (w 0xd941418193195a 0x20ae0cf82848f3b 0x1aaa416c5f50f41 0xd941cf46ab861a)) (q (w 0x232c1f3879c873f 0x133c50083651356 0x16bc40e479d84b6 0x1404b8984905f) (w 0x10844ad409784b6 0x23121a7c34f052a 0xd3e623834f0df2 0x1f3a210c683089d)))))) (q (q (q (q (q (w 0x36c15547cf8626 0x1b4445089fe8557 0x188c64684b5096e 0x2f5a311c55f0bee) (w 0x29cc6468c7d061e 0x17dc450855f148e 0x157c64e87a0861f 0x20fe477861a8f43)) (q (w 0xeb41d380130675 0xcee18681ca8027 0x19921d3c46b19c9 0xb0a235c0e501d2) (w 0x11ac4768c1d0066 0xce1f5869d0d4a 0xb0e2898a0d0a2d 0x145e39781770e61))) (q (q (w 0x1b4a019c25b0065 0x1b5426d83190e4e 0x218442e884714c6 0xb6c2fb88bd1576) (w 0x26cc05a80bd0832 0x1fca05ac2db0e0e 0x21e0bd8403010e 0xa2218cc40f1989)) (q (w 0xa2a201c59f0b6a 0x30e2062c0c504d6 0x3442f844db8306 0x17c64a3854e8b3f) (w 0xa22332c0d51055 0x1b5a352c59d0b62 0x150a369c55f070a 0x8c3b380890a4e)))) (q (q (q (w 0x1b5e32c876c8a87 0x40c3e18a890be1 0x17c623f80230306 0x11fc01180fd1511) (w 0x150c2f8875881fb 0x17c638186248a87 0x1c1a2a1c5430e9d 0x3fc1a84625907e)) (q (w 0x120463680d301f2 0x21c207cc1830a86 0x176444a415d82ba 0x1cec45643518c06) (w 0x82600c82088a87 0x1dd2381c7b1006e 0xbaa393c5270a62 0x1cbe13382a50376))) (q (q (w 0x3a39dc2670fa9 0xcdc2ed872f06f2 0x44639d81110216 0x13021bcc07b1021) (w 0xfc34982a90b36 0x18ba01fc2671522 0x4c401087510466 0x356080817101aa)) (q (w 0x1a2c01f8827001d 0x116a01fc0d10262 0xfa345c3b70baa 0xfe06a810102e2) (w 0x1c5206ac2671005 0x200c007417382e6 0x13841ad8693051e 0x1cbe13385e1022a))))) (q (q (q (q (w 0xa3c2f38ab7001d 0xd6c119869305d6 0x179e3bd807886b7 0x13342f385c10e9d) (w 0x99c1ad869101b2 0xac5ae874e86b7 0x11dc3a885e705a2 0x99c34880d9099a)) (q (w 0x1d9a015c5a90b36 0x2ac43b585df0c46 0x1cbc3ac876d06b6 0x44401f81730e16) (w 0x2d8417583a088ef 0x177c01584770a42 0x1d64558876b06b6 0x5cc385872f0eda))) (q (q (w 0x260a015c03f0222 0x1b400784251046 0xcb406c80c905d6 0x1a2c15482330d26) (w 0x99c3b485d5059a 0x5cc385802b02e2 0x2a341524111807e 0x1a434982eb0042)) (q (w 0x36426082890516 0x1da434883b70baa 0x99c0b9870b0222 0xae015803f02e2) (w 0x123201fc60307b1 0xeea088c7310002 0xd12119c4bd0986 0x27dc09242a58352)))) (q (q (q (w 0xd7c36a872d13aa 0x10f42478383083a 0xb362988bb10872 0x182178c2f10c59) (w 0xf2418d4061830e 0x176408187c6865b 0x3361e080cc868b 0x1a8a1adc4c515bd)) (q (w 0x5cc385435f9072 0xe2e28f838a82e7 0xa7a1e4c0230b49 0x42c413429f8b56) (w 0xf6606d87388217 0x143a23bc3c10d2d 0x1764174448d8bae 0x10ce2dd843285d3))) (q (q (w 0xb1a247c3b90b15 0xf0c38244c1917a 0x143e01189ee899b 0x21da08cc17d0231) (w 0x22940a4452180d2 0x31e23e80c68293 0x17b2051c59b0145 0x175c161458b8046)) (q (w 0x166e2eb8a348587 0x62a2d2c5f70c25 0x5f43794185830a 0xf8e29783e28317) (w 0x160a2e0c5c50be1 0x14a41b145458a8a 0x160e28f878686c7 0xd2a138c07904e1))))))) (q (q (q (q (q (q (w 0x684279429d853a 0x16f448545e78786 0xc6c27689aa8bdb 0xb9a276c0bb06ca) (w 0xc8c15183530376 0x97c5ef45f1822a 0x47a309c03b070a 0x178460c411f80ca)) (q (w 0x94403180928c47 0xf04146468b80d6 0x167406c81a48d2f 0x15c42c541a58b62) (w 0xbec1b646a38672 0x3640ad833102be 0x2cc35d867081b3 0x181417c84a882bf))) (q (q (w 0x1a74001819686db 0xb64339866f01ea 0x9fc140877f05a6 0xa5c1568299036a) (w 0xffc4b2400384b6 0x131c50c816d0b5e 0x3d60bd81030bb2 0x1724010801f1115)) (q (w 0x862b08806803f 0x3b447284ff11d9 0x14d427742978b26 0x24ea254c5c909a6) (w 0x41af44ff870a 0x65a000c4530cda 0x97463a827f0032 0xd7e34f86af05ae)))) (q (q (q (w 0xa8a302c19b03b1 0x321208bc1c1022e 0xe409242d985b2 0x20dc0a94035806a) (w 0x29ea01cc2d105b6 0x42a092c7650ef6 0x50c4da410b8856 0x17b629c85ec8287)) (q (w 0x138a337c4c715a9 0x210c3a144e381b6 0x3c1bb87651052 0x126c2718925021a) (w 0x173c2638add14ae 0x138e33784230b7e 0x52c385814d02d5 0x6943d186970ba2))) (q (q (w 0x36440d89e50b62 0x37433784d71452 0x1e5c1fe84c30b7e 0x138c23b84ad0776) (w 0x36601182e90846 0x3643b285390595 0x20a43a140d98ed2 0x112206cc76901b2)) (q (w 0x2c520a5c4ad06e6 0x289a082c1050382 0x25d415b84b3035e 0x284c4a0414d8abe) (w 0xddc24c416b9032 0xb2e0d0828a856f 0x2a3a174c3fb18a1 0x1cca1fdc5d318d6))))) (q (q (q (q (w 0x47a15ac04b056a 0x9ac16544778386 0x4d2165c3c10016 0x2e4a023c133008e) (w 0x11c07f87bb1096 0x29043b340ff82f6 0x3fc240874f0046 0xaa413681e08267)) (q (w 0x9bc4cc41e18546 0x18ba136c7d50fa2 0x340f681eb04e6 0x7b605f8a94801b) (w 0x16f40f18203050e 0x257c3b242038a72 0x73402f800d0406 0x1d0c0118767035e))) (q (q (w 0x12043a782c701f2 0x1ccc0f5813301fe 0x19c48c870a801b 0x1d9c293838500a2) (w 0x1e8c38541cd8046 0x76429c82510eca 0x9b400681cd03be 0x1d3c16380f90e86)) (q (w 0x3609980ff0902 0x8c3b386ab0e65 0x343b680f90e86 0x17ac4e3878e8407) (w 0x1d9c15485a30cbe 0x12662ea876d0046 0x7040078c1b0a19 0x343b682030932)))) (q (q (q (w 0x8c3b3838501f2 0x1d3c16384530282 0x3609980ff0902 0x9a41358a6d03e1) (w 0xb1a101c0d10516 0xedc10140b5816a 0x9ae0dd88dc8407 0x1d0c08d80b50405)) (q (w 0x3fc240874f01f2 0x2d6006826b0e66 0xb02101c1ed058d 0x9a41458287025a) (w 0x1160de804503e2 0x114096c0c5001d 0xcc40e68203076e 0x9ac39980b50eda))) (q (q (w 0x12043a780f90e86 0x116006813301fe 0x14e405ac4970ec9 0x314007805f03be) (w 0x12043a782c7076e 0x1d0a0dec04501fe 0xb1c0e680f903da 0x4cc07f84810e9e)) (q (w 0x1efc39941bd837a 0x4cc0068045037a 0x11654e8764801b 0xa8c34981bd833a) (w 0x63c01187670e66 0x3e44748742839b 0x68402241ed858e 0x1d3c011876703da)))))) (q (q (q (q (q (w 0x340c780ff0902 0x7340de826a83db 0x340c781ed0e66 0x12043a780230ece) (w 0x112006c13301fe 0x8c3b3818f0346 0x3407f84810e9e 0xd742078414808b)) (q (w 0x78c12881690e16 0x4ce01187670a72 0x77a0b4c785058d 0x1d9429c813304d6) (w 0x1d3c011876702d2 0x3403280ff0902 0x5a43b24133808a 0x114099822b0a72))) (q (q (w 0x1d3c006800900ca 0x8c3b380ff0902 0x157c3088940801b 0x2ac4187876a808b) (w 0x3fe229800d0ed2 0xd8c099c09f0fc5 0x1dac399880f070a 0x343b484531562)) (q (w 0x28cc07f87430b3e 0x3fe00687690a52 0x72a0b4c1a303bd 0x6f63b381c31882) (w 0x70c2ef82671885 0x1d9a0e6c0ff0ece 0x7340de874311c6 0x114c558876b01fe)))) (q (q (q (w 0x2d1a0dec00d0ed2 0x3ac18882d70df2 0x5920e6c25b0bee 0x16ac3e081f10106) (w 0x4f40a180ad0416 0x4c402f800f084e 0x14d421687bb01a6 0x1ccc19d87430306)) (q (w 0x114c558876b037a 0x1d9c269800d0ed2 0x20e3a785c901fe 0x3143a88c13001d) (w 0x134c29a842d0342 0x33042ae80d70b92 0x1d3c041859f0e86 0x1ccc07f87670bee))) (q (q (w 0x114c558876b037a 0x2432041c00d0ed2 0x7e425a880904c2 0x167c3a1830d0fd2) (w 0x17dc26080ff09ae 0x1ccc0418419196e 0x1da4558876b037a 0x349a056c453001a)) (q (w 0x1f3c6838abb039a 0x106465b80ad101e 0x3fc2fb84d70106 0x2ac43b581bd0e66) (w 0x20e006876908a6 0x19c40c9836909cd 0x3fc041876510de 0x1f3c35986a90d6e))))) (q (q (q (q (w 0x6f4399880f0bee 0x343b48ab10ed6 0x20c3b2852f08a6 0x7c2056c00d0ed2) (w 0x4fc03883530492 0xe40ac800f060a 0xbc01b80d3107a 0x10d4168874f015a)) (q (w 0x14fc30b8c550936 0x1f3c40780830eca 0xcec3a181830bee 0x343b48ab10ed6) (w 0xbe0de873308a6 0x14bc5ce819313f9 0x216c2c9846112da 0x1acc0178cb7096e))) (q (q (w 0x96c40780830eca 0x6f439985f70f9e 0x343b48ab10ed6 0xdc5a3402f88a6) (w 0xc4416b84b70df2 0x17dc12d802f01d6 0x2ac43b581bd0e66 0xbe006876908a6)) (q (w 0xa1201cc2d50e6d 0x1f5c29584e7031e 0x159c2fb872b0a7e 0xe439b82d101a2) (w 0x167c3a1830d1982 0x1ccc0418765005e 0x2ac43b585f7037a 0xbe006876908a6)))) (q (q (q (w 0x1db414281990ba1 0x1b1a01cc217005e 0x1c6017811b0522 0x85c06882eb0071) (w 0x296c0ae83ae8073 0x96c01b83470df2 0x212c37440838616 0x1f540e0826f015b)) (q (w 0x5c418281010546 0xb6c121889d068e 0xe416d80830e66 0x114c558876b0e86) (w 0xbc3b6800d0ed2 0x63412a870c8073 0x14c42c4840f0e16 0x1da4182821b044e))) (q (q (w 0x20e01c8217001a 0x25ac0d788c31629 0xe4017876d0ac6 0x1d9c00687690a52) (w 0x167c0d8887081d7 0x3ac39940ff8ece 0x3ae041803901fe 0x3c12780650c09)) (q (w 0x16d42db826f10fa 0x255408281c30b46 0x4c4069848281ff 0x14c464941438f9a) (w 0x38c0a180670e16 0x1ccc43887b10306 0x167c04180eb01fe 0x1da410b8039067a)))))))) (q (q (q (q (q (q (q (w 0xbc3b68453001a 0x7400d87fa8073 0x16144ee84588037 0x1bec438856d190e) (w 0xe1c00d866917be 0x259c04a83ab0702 0x3c3858531081e 0x14402f806500ce)) (q (w 0x96c27c833d0072 0xbc2298ab10ed6 0x20e00687690b3e 0xcf407181830285) (w 0x3ae041800d08a6 0x14fc41a8c81062d 0x1d9429a816882bb 0x60c0a187bb02ba))) (q (q (w 0x167c558876b067a 0xe407582990ed2 0x167c017845304b6 0x4c2075c083001a) (w 0x23b407181831096 0x20c07581af038a 0xb5c3d940838b3e 0x117c1f4845c81d7)) (q (w 0x16c42da88fa8287 0x4140e181eb03de 0xc942eb80ff12aa 0x1db422980830e66) (w 0x18a45324083805e 0x2c540718385072a 0x1d9c017876d064a 0x2cfc4de40ff8106)))) (q (q (q (w 0x107c1f7809b020b 0x256c04f846110aa 0x114c558876b0532 0x167c006876904b6) (w 0x5a60418767070a 0x294c3738b5506bd 0x17e45dc84bb0b4e 0x2ac43b584570b32)) (q (w 0xbc006876908a6 0x1d9c1c2859f0072 0xb5c22c418d8106 0x26c59f87e7135e) (w 0x6343c0858f083e 0x1da4558876b0ac2 0x167c01c8453001a 0x13f40418767070a))) (q (q (w 0x167c3b381b504b6 0x1ccc041816901de 0x26820c6c1af01fe 0xb441a9824f0492) (w 0x1634259809b0f32 0x6343e2850318ca 0x38c077832b0306 0x96c0da838502d2)) (q (w 0x2ac43b580ff0e66 0x1db4006876908a6 0x20c3b3859f005e 0x343b48529035e) (w 0x1e6204dc0830ece 0x21c45de822513ba 0x25fc19e8039005e 0x167c2c689170b2a))))) (q (q (q (q (w 0x14a41c285070b26 0x114c558876b0136 0x20c3b3800d0ed2 0x176c1928cd281df) (w 0x12cc07180ef0e66 0x15742c9878112b6 0xbc3b6896b0a0e 0x343b485290136)) (q (w 0x20e0418767070a 0x38c01787d10ed9 0x70c27f87668137 0x75409640ef835e) (w 0x30f202fc05f00ca 0x151c63a88e91132 0x2cf43b340ff8576 0x1e42a28bab06fe))) (q (q (w 0x343b48ab10ed6 0x3fc2c0857d08a6 0x16542a386b90d9a 0x2c2415d8c750e66) (w 0x1dac01c802f11d2 0x20c3a184531562 0x186207fc00d0ed2 0x25ac59d857d0b1a)) (q (w 0x6bc3b380ef070a 0x78c0ec851d0a6a 0x1da4558876b0e66 0x19c1208453001a) (w 0x20c3a182470e16 0x4dc01b87e481df 0x2a5400c81970d3a 0xd7c35380ef04b6)))) (q (q (q (w 0x1dac16d803903ea 0x20c3a184531562 0x3fc0c7800d0ed2 0x1ebc1df40ef8eca) (w 0x1c2c034806f0f76 0x7cc2a3827512fa 0x642fd849b09ee 0x1db412d8a95015e)) (q (w 0xb6c3318039005e 0x5c461e876501fe 0x2ac43b580ef113a 0x1d0c229800d0ed2) (w 0x203432640ff8106 0xa8c0f585b10386 0x176c08087091016 0x30f418280ff0e66))) (q (q (w 0x1d0c017876d01de 0x1da455886630ed6 0x3be006808308a6 0x3fe0d082fb0509) (w 0x8dc0ec805f03b5 0xcc40f8864b0462 0x113426f86c901fe 0x1db40d086830ea2)) (q (w 0x1da45588663005e 0x20c068800d08a6 0xbe3b280ef0786 0x63c1ae849b0841) (w 0x135c43181250c3a 0x3441e0853f0a56 0xbc29580790e9e 0x1da42298ab10ed6)))))) (q (q (q (q (q (w 0xd3c15c40ef801a 0x3bc31080f1106a 0x16442c7801d16b2 0x46c4a18863024a) (w 0x334403c84d70072 0x1d0c017853f0a56 0x114c558876b0106 0x6da077c00d0ed2)) (q (w 0x128463f836912da 0x63c4a289a3078a 0x34435986e5050a 0xb4416d82dd0886) (w 0x334403c803901de 0x1d0c017853f0a56 0x114c558876b0106 0x1cca077c00d0ed2))) (q (q (w 0x26a038c0ef00e2 0xe2c0a187670386 0xf142c785f91002 0x29fc68a885d106a) (w 0x14ac668803900e2 0x20c3a1802f0a7e 0x1da42298ab10ed6 0x360778733001a)) (q (w 0x664007832f0091 0x36c0a0402f833e 0x1b64227403988a6 0xf2425583750376) (w 0x12632a8337122a 0x17ac278861f17b1 0x1c629c88f306ee 0x5042f180430091)))) (q (q (q (w 0x1c2024c03908a6 0x1db463087650346 0x8c3b380390092 0x114c0a085e30086) (w 0x1a4402240398baa 0x9b2021c3850a4e 0x12601c80458d22 0x1db2038c05d149d)) (q (w 0x1d9c01c80490086 0x7840ef40398046 0x1405886f68087 0x1264e08ab0800b) (w 0x6aa041c25506ad 0x1eda04dc39d0e46 0x2fca077c47d176e 0x76a078c93105d2))) (q (q (w 0x67446940ff831e 0x182c1dd857103e2 0x193453a864f0b3a 0xf44045412589a6) (w 0x2d5c3e582410122 0x131c1d8412d8aba 0x1b412882148283 0x180c0a04143833a)) (q (w 0x5ec39985e30cc6 0x4d413786c28283 0x4440bd81010faa 0x178c33181410906) (w 0x4461f883488203 0x26a0a0c6710ee5 0x11c42db83fd009a 0x131c19b847311ea))))) (q (q (q (q (w 0x1224301804d8bb6 0x178c33181150bc6 0x198c55881010e66 0x343ac41018bc6) (w 0xcdc08a820e82d3 0x2aac3998101098e 0xf9c19641018a62 0xc267836506de)) (q (w 0x636156825b14b6 0xeb20c9c3050559 0x10ec00a841b0fde 0x2f400d87fb087a) (w 0xc1401b818c802b 0x1d9c229811b01ea 0x4043a787430a62 0x66432140bd82d2))) (q (q (w 0x944198418d8662 0x676580870a832f 0x27940c081ab8aba 0x131c08185d91432) (w 0x180c0c6800d0eb2 0x3d43ac41818a62 0xce4317418d801a 0x125c3b281a1031a)) (q (w 0x1d3c3a181810ed6 0x26ec0a040bd817a 0x1e7400a893c8283 0x296c3ca88b30af2) (w 0x1d9c3a187150e9a 0x404298825b0e9e 0x1041984015817a 0x131c2ec84711432)))) (q (q (q (w 0x9640cf828c8083 0x44c14c85cd001e 0x1020c0c4e101c6 0x6360c08a19032e) (w 0x18d403483e50119 0x49c2e6800f00a2 0x28645ab80e30226 0x17641dc86030ca6)) (q (w 0x5f426384e105fe 0x224c1758180832f 0x17643248a430aea 0x194c0cb81aa837b) (w 0x180c26385d90a62 0x9040be8040832f 0x32c41a581810e16 0xee417f8197060a))) (q (q (w 0x29ac23740418c06 0x193432785af15de 0x2bbc00741978bb2 0xc1419881bd034a) (w 0x28e33180a3032e 0x178c26384e10082 0x1e43ac87430e2a 0x18c04640418a62)) (q (w 0x1624007840900d2 0x28642ae8b570226 0x176418283430ca6 0x634046c4c702e2) (w 0x176430183b905fe 0x28c27084c702e2 0x1040b984c709c2 0x1d3c3a180790eb2))))))) (q (q (q (q (q (w 0x40405e8489002a 0x42a00ac5e30a62 0xd62020c6c3025e 0xc1c57184f718ee) (w 0x23a416d83330692 0x8430a8bb08147 0x1f41dd40bd8706 0x1f6047809100de)) (q (w 0x2b8c35980b30dc1 0x23e18583411176 0x2f343968c4b0151 0x10ea054c9fb017a) (w 0x42405640b3874a 0x5419580f4815b 0x4542d8804c81eb 0x122400a873309d2))) (q (q (w 0x1daa026c5e301ea 0x9242e841019382 0xcac0bf8353049e 0x40400a410b8352) (w 0x2a411a84348203 0x27ec05e82df0e5a 0x1c543a6879501d6 0x40402687670216)) (q (w 0x5600a853101ea 0x1d3a026c063001d 0x6244264015802a 0x14c403c87588153) (w 0x563a78015017b 0x21c412881af03b1 0x48a07ac3050662 0x1acc058810194fa)))) (q (q (q (w 0x154c0a1412f94be 0x1e2be80068287 0x2e6c00e85050329 0xdac2a0418d899e) (w 0xd742da8814832b 0x14f41e184f109de 0x14fc0c689f8832f 0xa8411681d8831b)) (q (w 0x1d9c4028758834b 0x65e16881968357 0x1fec07582df1599 0x1c406141bd8e0e) (w 0x19c030806d0262 0x2bc4172406182f6 0x184385840f12ce 0x131c38781cf03e2))) (q (q (w 0x1d941b2817b0206 0x178c33186030bae 0x8541e7841080c3 0x30e036809307f2) (w 0x1820e6c5b30689 0xfa0eac5350a3a 0x1c1c2d083bb05a2 0x142c15683450a32)) (q (w 0x12344df8351060a 0x275c3b5810308a6 0x14740ea87430eca 0x106c3f7403f8a6a) (w 0x2fc1728aa5087a 0xd944eb8103098e 0xfc0eb87430eca 0x147429a87330e2a))))) (w 0x3f8bae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334737114967692730421),(1,17115838899642535859787111778115502104),(2,18135842856281024625795076),(3,32947065971184570260987911),(5,1026939476591665204),(6,1253463),(9,15089905070640688439314),(10,140203169316985),(11,4649047937566741291033),(13,37936842579973),(15,70126147137343280271925381),(16,59380608065615),(17,2040039),(20,73753035317191154599231637),(21,100609676443681),(23,9408960974515474677812),(24,3173110225794890932244),(25,30831298131823994318561284),(26,39034340671495),(27,34088551882759),(28,139104932520023),(31,42373868739075129285037049040328892440),(32,977399328921559177),(33,9076843019995104592008),(34,17114259588),(35,118757994471574),(36,140204712665209),(38,80274080735366),(39,7305658333200229924999),(41,57177222029319),(45,631423777755140872551546732710),(47,1099006412451815476),(48,349852647022891568722095053355350991110229),(56,792721505079361671),(60,66527433515093),(62,65894131807253458274287751),(65,9445602264933595349137),(66,1148557009912176828),(67,7010514933820064710800),(68,2097345),(70,42374213537562509587596398279120117793),(71,210469454047647889211141750809),(75,30830006724629745713192979),(77,5172628536712087457319983414165638),(79,33249297426088228964261943),(80,127008962437172),(81,2535600813078204044553334200352772),(82,8560329705974398378119),(84,972883632652877957),(85,100067571884085),(86,7932924198398115070086),(89,382851053739212809),(90,125352714870836),(92,70126146709430938135601177),(94,14362288213),(95,84122706968597),(97,56826007555014423200538760),(98,1098968479300739124),(99,1040449725718339737),(100,10000425012),(102,959370085729984564),(104,10268876852),(106,118209782014004),(107,117108257234996),(108,9408812373323178549368),(110,14295408692),(111,117107988668468),(112,7822104116319625445429),(115,9445872501803636498580),(117,68723436593172),(119,77077212323192368895565956),(120,8486475169635688046739),(121,4538191810746502094868),(122,77076068395338829545267253),(123,3173083187703512612868),(124,16711688345),(125,100615582834820),(126,136903627317395),(127,127555161341989),(128,14646962521644095184916),(130,20771662145631199498253904029243858988),(133,17114341428),(135,968374535333134468),(136,74355690216353873346920480),(139,118210252169351),(140,990909028627521670),(143,7932924201696649879686),(146,5192928282312361408478013262774462),(149,106115624304785),(150,591804857916650812887263928400),(151,17114986961677228093904426062370250756),(153,314474552969101674194122883127),(155,1751935993403334700),(156,216060074876946),(157,124807321936022),(160,160950945486684018971259224068),(161,1139536612423999633),(162,9224371956932157210771),(163,623991905946860888497117528197),(164,869298641998848141),(165,1031443076219510932),(166,65289927183382874245890151),(174,38085775458777997355950126),(175,14942277077601376845828),(180,1753241),(181,65289927034751440615432254),(183,3763527634444456558617),(185,83572547919905),(186,131407076188334),(187,8120885333),(192,73752407943203821999022132),(194,8117436691073865973896),(197,9408830365177337749556),(198,2535600813381837659176576070639668),(200,1076417492459208791),(201,7047043592457938182165),(202,468429893161099341),(203,574473395282612384192801513524),(204,11611185204),(206,79172220026945),(207,11074052148),(208,15369281588),(210,7047507517102942773384),(211,9335083949869669654580),(212,12953559092),(213,126458199482453),(214,139101174456372),(217,140200014659716),(219,454915245249576964),(222,37782621459499023270576132),(227,75263749806794124725010535),(228,9076838540037728886919),(229,572025876515373109),(230,1148542713979256985),(231,1148539963320828054),(242,1819524072808554528),(244,220455974060076),(255,468429891147636781),(256,68726255485013),(260,3099219650765100589062),(261,604184865318429917036160434324),(262,609133602681357466565870018613),(264,8191250689517230866567),(265,14362312789),(268,1148544913069760644),(270,3837386676580475330592),(272,30239925592079),(273,61026586763311),(276,38387453335714109019439118),(278,12819341489),(281,140202699579596),(284,84023517582450822507331602),(285,140202162528403),(286,9408771827179080302737),(290,4058752106315032969261),(294,1071983720075411639),(297,8449599695888791535749),(299,563005484463325237),(303,29138736037893),(305,549493036313665555),(306,1130524467044843668),(307,12282388532),(308,12550823988),(312,38388007003778938716217399),(313,837769598262722613),(314,623988277804234894565006475317),(315,56823350899569048402034740),(316,77380587606836832525320352),(318,382841706011369489),(321,454917993894682649),(322,103365100077108),(323,1098981675118133300),(324,1098981675118002228),(325,1098976176620339252),(326,9002857882567748780084),(327,11610923060),(329,4501446951832817950759),(331,3800475183379724541977),(334,2398355982997856133142),(335,8191322751510859112615),(337,104465886920854),(338,1040457422232625204),(341,9002979499001959817349),(342,3173222820734921252885),(344,572025879535648872),(345,33539064520726),(346,40878142403238244066141886547762200641),(347,8449577176787116400692),(348,3763397025106856566790),(350,571990141984759834),(351,2398355985746165424149),(353,77077581330138584218648710),(354,1098998720098902164),(355,8322211925),(356,3837350658779982209072),(357,972894627433701428),(358,36573806500514264542027796),(359,96768164659209),(364,35738289086509),(368,2361457992901419450412),(371,12953559214),(373,12685000756),(374,1787958190802116614),(375,16980091054),(376,626471413061293559543624073380),(377,139101174472756),(378,1121502422369714326),(379,109407246131222),(382,16979533911),(383,16980090932),(385,117110606028852),(391,4686036001857164992577),(394,17181450428),(396,59380607754257),(397,59380540940373),(398,4686017986907825692697),(400,1040437629076996246),(404,65289853238766847010840636),(407,140200551833772),(408,17114325164),(409,562985691106353184),(413,572025876515315765),(415,4990022472863264538348699038982152),(426,134702926586022),(429,118761685901447),(432,6778675277),(438,1153060609204117697),(444,7305734894393895223431),(445,122105234316143551899140102),(449,6913015887),(452,495453140528062471),(453,56631627538511),(454,463918594066161671),(455,98531291680774055686422596),(457,9076798001593970188423),(461,628947897455209185317330665632),(463,633901772789241148368142901273),(464,125906699345972),(467,631414407583770546413858341030),(468,999903583431557262),(473,191323345494095),(474,224306412503116),(475,16712114228),(476,16980549684),(479,9445881505701604622486),(480,16443416628),(481,16443547700),(483,1842018978516606982),(485,9371981942711529709673),(488,16040730765),(489,9002984002601856114836),(491,1153060609606778932),(492,981903480318443653),(493,4575080794195117850661),(494,77078356079875578978795572),(497,4464566976134622248968),(501,88255274563518880117104644),(502,17114554581),(505,562985691710447648),(508,7637744768020833730696),(509,616559429491437867762830860389),(511,15436669071),(513,124807187431476),(514,9372022446524028158097),(521,1712272),(530,1121499673590530100),(534,127008962683013),(535,9408884439714182652111),(537,1148557009912316124),(543,1121523864993734708),(546,70126147123832480853164084),(548,990910679573102740),(552,9261364524272049627284),(556,37782953523410348447776774),(557,9076897063189559279668),(561,1121496923536261172),(563,77078245444445487419154622),(565,1751930493294796804),(570,9076770979996205965462),(571,8523364136589280223366),(583,139100167544884),(587,68726255427636),(594,139103053717710),(595,986405429000274068),(596,1062976521022120100),(607,8449613206687674122437),(613,9408839364679943987252),(614,8560320682279046381620),(616,1819524076835184693),(620,572024230133956655),(621,968380033025605768),(622,124807187562548),(623,124805576818740),(624,14429610036),(626,990910129817288756),(628,118210453495986),(629,1153060606586601646),(630,4612149944720048955417),(634,68916889244808477129572404),(635,30225543850852327656562692),(637,117109935161396),(640,1139538264443338925),(647,77078319285472674836906174),(650,5192928283521803164900275335512086),(651,963886880704634934),(656,66801010715975157009154181),(657,1179729),(665,125906027847732),(667,8117526774614506651700),(673,572025330585247791),(676,79172220026928),(677,68726255427661),(678,999899734134145169),(679,84122438541444),(682,125906363514932),(684,990910129816936500),(690,572025879132758064),(692,9408807865323961450646),(693,4685941425712012869679),(697,16980287540),(699,631423777459952426178917548204),(700,382841706414252057),(705,609121813219249712527043240001),(709,9408911461311678251198),(717,5172633488774476053746941877870742),(719,12953264180),(722,572025876515356719),(726,140754468642868),(736,633901773896604304574244364498),(739,135802303840308),(741,1031424930250530868),(742,10000318516),(744,140199410892852),(754,136905708314840),(755,1044961022799544372),(756,35738154639377),(758,136904567349401),(760,968380035039101088),(761,427891448395448396),(767,1139536064412590180),(768,572017630178107414),(771,626471412470813048267707555908),(774,628949711360505988119847649435),(777,215423027224516386338524807186),(785,968374537145335961),(786,4949442797771026957728874957824053),(789,1153060608667254972),(793,972865490711134354),(800,9113736533434378256436),(801,139099228020788),(802,134153036259380),(803,70126220951342823417462991),(807,1153061708313116862),(808,16979746868),(818,103364361756724),(819,9408979013656217124916),(820,216055242866692),(821,218254266122244),(822,1139537709519003701),(824,222652312633348),(826,77380587570814084632207510),(827,1121517267924459716),(828,138554371514557),(829,1842001386330562566),(830,1139528917520515124),(832,69825095983126),(834,3186967),(836,95118494408839),(837,936843840987472005),(838,9298226492169678004396),(839,1153060608197492910),(840,12282159236),(841,12819292332),(842,117110941712436),(845,3318049),(848,3252517),(849,1148544913472225455),(850,138001326964788),(854,4686035994159442657342),(856,7637744768020833697925),(857,217707194990636),(858,314474552231141825508559765550),(859,222105241501740),(860,224854020571180),(862,558497487125069900),(864,69825901346903),(865,10268852361),(866,50583239565331),(868,77078097897519442973646900),(869,3252549),(871,3285319),(872,222657145061452),(873,6752080356856828846167),(875,141303955857534),(876,116011228913830),(877,9408979014206107541697),(878,68725852823612),(881,3318109),(886,3318111),(887,604181238024403678541959004168),(890,567041827846159126976353247292),(894,468429892758446116),(895,1044962122311188663),(896,140203236122769),(897,25389729855899471699968021),(899,32989040254996),(903,1148555359436914863),(907,140754200477796),(908,74356907868083282623914067),(910,139102718173331),(911,77075773310452154306338839),(912,1139531663681945745),(913,9408839394920943370390),(914,1040435979809603719),(915,16644882537),(916,6494042131851214160008),(922,1076464776828543126),(926,5192923329947298464133601450786961),(927,1117010369560707136),(932,12953329817),(934,83568588398613),(936,135800693096500),(941,7637744775168665985160),(957,15301812329),(961,1139548160517644476),(964,9445881522749001597164),(965,4612235514761699663905),(966,563009333223923780),(968,631419243840446817494164095028),(969,69825297276990),(970,382838957366747161),(973,9408979025202096079020),(975,391843406298685460),(976,572014334193418278),(977,68726255263761),(978,35735805804561),(979,1153060609606721729),(980,38387158331941710465277956),(981,14295408774),(982,999917327058567313),(983,17114587340),(984,34088551882774),(986,495453137709432877),(988,140202162692249),(990,141304224751680),(992,12953575596),(993,972895729965277320),(994,495453140528439366),(996,9298226478422493921332),(999,572024226576769071),(1000,140200014823574),(1001,5192928279894509769247105644683286),(1003,68727664648261),(1004,35737819275296),(1005,69827377872990),(1006,572017632124526614),(1007,7859236316688711581841),(1008,1148555360443424943),(1012,572024229194113079),(1013,572025878461554743),(1014,127008022601863),(1016,8117526762517664243845),(1018,52232842821713),(1019,84122707067016),(1020,12953534641),(1021,30240126828564),(1022,999883789940473998),(1023,56631157809239),(1028,302088200883787143912926838834),(1029,1148522370866495638),(1031,572025875844210733),(1033,3763527634444456501268),(1035,77380587606836832189685934),(1036,69825901346878),(1038,1139529467276443796),(1039,14832804046),(1040,4685765758936722645014),(1042,945853788350218387),(1044,1148554808607285441),(1046,137997232955454),(1047,1139548708931281044),(1048,972894630654484501),(1049,292764215905984532),(1053,116010759012502),(1054,990909028627644563),(1057,563005484933062709),(1058,6493974569610265034885),(1059,69827377725500),(1060,571992890495352870),(1061,10268876934),(1064,9445881522749001547998),(1066,67625804152854),(1072,32989040255012),(1075,55531511914578),(1076,16980336855),(1077,1769943792292634630),(1078,9335097462319832735908),(1081,468418346275250181),(1084,3984965149814021595204),(1086,631423173033954123608812273836),(1088,14429642884),(1089,9076667379610174193814),(1091,69827377856604),(1092,571992890495377446),(1095,1139548160517644462),(1100,4648863265240792809516),(1101,140204578291884),(1102,562985691106377760),(1103,423386198426705945),(1104,68727664549933),(1105,118209782145156),(1108,83015275585544),(1109,55531511914516),(1111,69827377799260),(1112,140754200477925),(1114,999905232900243598),(1117,30238717452295),(1119,9076653868811292082326),(1120,1031444175731146949),(1127,4612100396326712680473),(1130,35738288914449),(1132,382835108740366361),(1138,391858252256043033),(1139,8560329707622524969126),(1140,562985691240636452),(1141,572014334193442833),(1142,30240126844950),(1144,391851654179504153),(1146,1148555359906676919),(1147,247727118711201797),(1148,4058752127208035762198),(1150,7674566190327542120583),(1151,137997098721340),(1152,7674638263316085088398),(1155,14295687315),(1156,7600851279873414643848),(1160,118761685459092),(1161,999887088206897294),(1163,68727664451629),(1165,5192928265382676990855906528378902),(1167,140204444418172),(1169,14027440325),(1171,609136625549358370994986082329),(1177,495453140528439334),(1179,9335043388884110278804),(1183,1153060609606852813),(1185,68727664844860),(1188,83022322073625),(1190,76473782489599975722582164),(1192,1040453574210543748),(1193,56631157776406),(1194,1148544911525994674),(1197,56630687973398),(1198,9076843046387410083975),(1203,57179168186376),(1210,6752183940747769995358),(1212,1107986125593821247),(1219,1148555909729329329),(1221,131400163369054),(1222,69826370822199),(1224,9445881518899099713708),(1227,1026937271394050132),(1229,9408884439714383716527),(1230,846779545021481100),(1231,7047444454062500708488),(1233,4612172464368527310884),(1236,9076766473646993752159),(1237,454910295635566617),(1238,140754200223957),(1240,1787959290313760772),(1245,34088551653395),(1247,1153061709319692478),(1248,140204712845505),(1251,69825901404230),(1252,69822679752751),(1254,9408979023552426025150),(1257,999917328870719671),(1258,218254735982601),(1259,4612154448319676424245),(1260,69827377799228),(1261,76171477090080292401971360),(1265,68725651234869),(1266,9408965508355497582782),(1267,9408965508355497582785),(1272,680113367083835445),(1274,1004420927289540672),(1277,30238247649287),(1281,4686017989657678422053),(1282,69825297129531),(1284,9408965508355497320620),(1285,9003002018100078477460),(1290,468429892288651341),(1292,631424986976103888759909777558),(1293,896276805966422054),(1295,52232909922372),(1297,16980353230),(1298,9335151509363248971948),(1302,1121517267924459668),(1303,14967038156),(1304,140202162446514),(1308,9335178530961013309619),(1309,118209782268051),(1310,70126220933327874010955926),(1313,77380661420849021262217422),(1315,69827377815614),(1323,1121518367771648213),(1324,139654017433791),(1325,463906499438460975),(1327,2089231806845254059076751080964100),(1328,1107989974220161199),(1330,9408911456361728368806),(1331,9408974521051840512183),(1335,631419243840523382536120090759),(1337,69827377815646),(1339,38386863166019934989246508),(1340,4575197900981179891732),(1345,37479061866044756433608726),(1346,1139547611432943809),(1347,7969961814377993674887),(1351,9076770979996407218326),(1352,104465886683271),(1354,562985691240636436),(1355,28413077566733106960080900),(1357,8449599695888791928980),(1359,869299194305134737),(1361,57179168251921),(1362,55531042127892),(1363,57179302469649),(1368,16980295801),(1369,9187469459386929922181),(1370,118757994471557),(1379,4058752114562175590461),(1380,968379483134885942),(1384,17593863929873),(1388,562985691710398496),(1389,572025879065534519),(1394,9076838537839242788999),(1397,869298093988085920),(1402,106115154198660),(1403,16913375373),(1405,571992890495352854),(1406,571992890495377430),(1407,4685864843627626668057),(1408,60480119382033),(1409,138554371571901),(1410,9076798003793396162695),(1416,136904567357623),(1417,140204713124056),(1419,572025878931316789),(1426,76775866388575340004229286),(1428,1148533915738488982),(1431,35735805788177),(1432,1040435979809603750),(1435,1837528577726980174),(1439,563017030610559046),(1450,563000534513369133),(1451,16040902799),(1456,12282355862),(1459,125358017388679),(1464,869298093988085913),(1474,463922444504588313),(1480,1121530463204868311),(1483,1153060609606721724),(1484,125357547167876),(1485,563016480653590596),(1486,454892702778163205),(1490,463918596079673369),(1491,56630687506451),(1492,33539064520742),(1500,567505785891438668),(1511,57179973738535),(1513,572017629976780822),(1514,382851053470777349),(1519,3763342978061292322820),(1522,1108016365720871095),(1528,572013781216305199),(1532,572024230133956687),(1542,391847256133115929),(1545,9076870068535266394247),(1549,105011884302439),(1562,454910295165779973),(1563,1315079681447600149),(1565,968378385771577497),(1567,118210252169382),(1578,69827377856572),(1580,4685941425714160394265),(1584,69825901404247),(1587,118210453495974),(1596,68726255476821),(1604,558503534774689840),(1606,563017031013433421),(1607,57180980633668),(1619,98417364082708),(1621,50583239294981),(1624,35738288857105),(1632,572024230267854903),(1636,6752310062980900307046),(1640,68726725025851),(1650,9408695262138332397718),(1658,869299194304921649),(1661,567505785891422279),(1663,1148544910854865062),(1667,391858251249393671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa0eac19b001d 0x73c43483bb00c2 0x14c438a810302f6 0x2a52030c4c70d46) (w 0x198c3b581250326 0x73c35181f10a02 0x134c2178103098e 0x5ec22985d70bc6)) (q (w 0xe440e641258e86 0x33c1be4193885e 0x814209815907be 0x1841dd8251040e) (w 0x7c417781931446 0x40c26381cf0e1e 0x275c3b5860310d2 0x14c40bd81250eca))) (q (q (w 0xfc39987430e2a 0x4410c403f802a 0x23c263820c80c3 0x7ec2eb8579154a) (w 0xcc05d87fb0f2a 0x178c08d848900c2 0x1ccc3a1801509f2 0x5a438a403f807e)) (q (w 0x1d62067c03f011f 0x33c05d81259026 0x5427c803f0a2e 0x42423b8042807f) (w 0x14d426980a50386 0x1c5408487d0814b 0x33e01f80150386 0xcbc43e85b7074d)))) (q (q (q (w 0x266c26985c30a02 0x64e0e1853511ce 0x14d40c980b90ed5 0x94406140b9802a) (w 0x1b7c4ea83e28327 0x107420d84a30d7a 0xd945528195087a 0x14c43b2828313ae)) (q (w 0x11ca05cc0bb0172 0x2e44fa8ac91652 0x178c067811b0912 0x70c14885d70c62) (w 0x10a01fc015007e 0x239c161895d0096 0x70c2eb84d30a6a 0xfe01f80bc8087))) (q (q (w 0x2e619281c3187d 0x194c233846d0269 0xd4c12781d31136 0x144c28881bf05ce) (w 0x1cca05ec1890bae 0x2e601f80150172 0xd4c09582410a91 0x2f42ae857105ce)) (q (w 0xcac29a84d30312 0xd9412b40bd8a62 0x1c540308032819f 0x33c3b280bd0912) (w 0x178c05c80490ed6 0x12601f801509f2 0x147407182f70dfd 0x255403c82a30b6a))))) (q (q (q (q (w 0x1ccc3ac83250386 0xfe024803f002a 0x5a438a874d0249 0x5427c8049007e) (w 0x744537800e807f 0x199420182690332 0x34424786510c86 0x12601f801505fe)) (q (w 0x3c0f885711825 0x199420182690332 0x34424786510c86 0x1dac02485d705fe) (w 0x1f22024c03f002a 0x13bc279802907aa 0x134c29a81a10786 0x14f41ae878c80c3))) (q (q (w 0x6841e184ef09e6 0x64c2e840b989a6 0x864351819f00c6 0x1c2c26382ff02fa) (w 0x1c543b283651546 0x1dac29a851d017b 0x1b2435181f0819f 0x21b41dd84bd0852)) (q (w 0x134c0d08501085e 0x2f2092c3b90bae 0x122406781250a62 0x5401f80490bc6) (w 0x94404940498ed6 0x2e2049c17d00da 0x7ac0c540b98a6a 0x126c18c855b0e16)))) (q (q (q (w 0x2e42f3853d07aa 0x6841e184ef0052 0xfc00a84d30a6a 0x14c43a180490c1e) (w 0x126024803f016a 0x249a05ac1c319fd 0x127424f88e519f6 0x134c05080b90e66)) (q (w 0x1e420c851d0ef6 0x1d64558808f0ed6 0xfc00a85d70c62 0x5601f810b0092) (w 0x19fa01fc2510eb5 0x640608703026e 0x543a74049812e 0xcd439a8a08802b))) (q (q (w 0x5d414f409783d6 0x25c151880b13ca 0x16dc2cd40978b62 0x28c408a85b10fa2) (w 0x2f626e80288173 0x4ba060c7b90029 0xc1c329855d048a 0x23dc45d8141060a)) (q (w 0x462067c25b14b6 0x17643f082ef0726 0x49625786030846 0xc14046810d1431) (w 0x3d2046c1710bb2 0x28643fd805d031e 0x1ec4071811d0136 0x5c40b98125011a)))))) (q (q (q (q (q (w 0x178c3b38715019e 0x180c29885d9002a 0x3043998743098e 0xfb409288c0811b) (w 0x33e333809b8cfa 0x1e0c1ea85750775 0x37417f818b07da 0x3d625786030cfa)) (q (w 0xdfc1d188a90e45 0xc1407a8652825f 0x3d626386030bb2 0x5f409288c107b9) (w 0x19f406e84af07da 0x176419f80590e16 0x1d9202cc4c70846 0xd2c2bf87c50136))) (q (q (w 0x103c097870b01ea 0x166263801500b2 0x1640b880cf02e5 0x543b38715098e) (w 0x198c04685310182 0x240204dc7430bc6 0x2041fb833104a2 0x33e521864d0c92)) (q (w 0x12026c05d0099 0x1dac16d80a30666 0x1d9c04688f70fb2 0x1606087150e66) (w 0xcfc028817d0259 0x1574580870b0ece 0x261c048408d8a62 0x2bc146817d0147)))) (q (q (q (w 0x684093812300a2 0x1f142848765052a 0x1c2c0468409025e 0x16c42ae8b571602) (w 0x1764182864d0c9e 0x541e084c70846 0x23629887330ece 0x68402680c3077d)) (q (w 0x38c3b284e102fa 0xb440c682410e16 0xd2c46a83f3053a 0x1643b5808d0692) (w 0x131c3b3809b000a 0x14c406087150e66 0x2dc27b87b0800b 0x2a544748943023a))) (q (q (w 0x24202cc8a105b6 0x126c204818b0462 0x193c30d8b57025a 0x3740b883050682) (w 0x6640c9408d802a 0x3d619c833105d6 0x5b420480a30301 0x3d43278b57025a)) (q (w 0x164265804d011a 0x16742fa86030ed6 0x140b88173019e 0x1d9c3998715098e) (w 0x1d0c04d80c10bb2 0x15740be819c800b 0xcdc08a88f51432 0x299c30185310bb2))))) (q (q (q (q (w 0x1d0c26380050bc6 0x3c0378070800b 0x2a202cc2ab0776 0x108c23e80ef00ca) (w 0x1960028715002a 0x93c124832b0aed 0xffc19588b4811b 0x2182025c39d0096)) (q (w 0x56429d82d101fe 0xeec06d807304a6 0x44c0bf83ed001e 0x1ccc47681af021a) (w 0x11e407185e3103e 0x108c002808d0096 0xe72025c5d9002a 0x9ca046c3ff0422))) (q (q (w 0xff42dc8479014e 0x273442884d5063e 0x180c36d85c50cae 0x1ac204dc4230bb2) (w 0x26c3b540a3809a 0x26e00a80050096 0x19ac4f18b550d65 0x6f412980b10936)) (q (w 0x87c0da815d0eca 0x4406d87b111da 0x8ec2b4800f01c6 0xcac1c9876702fe) (w 0x18c404d873304b6 0x19419e84230bb2 0x12e00a80050096 0x4542ec8097054d)))) (q (q (q (w 0x12c002832500cb 0x462002c0050216 0x14f418c870b0fda 0x12bc38782ef111e) (w 0x5400286030e86 0x26440f980488097 0x23a416d87070d46 0x10c438d87110e26)) (q (w 0x178c33184f9002a 0x143c47f84f68093 0x2b6408e87b0812f 0x26c18280968137) (w 0x2dc351899103e6 0x1dac47482db152a 0x30402487430e66 0x12c33180050bb2))) (q (q (w 0x16a024c5310bc6 0x1ec44768305035e 0x15bc1c8847901c6 0x12e00a84230bb2) (w 0x3c06d837504c9 0x56202dcae50476 0x3c17380db00e6 0xfb411d870f0776)) (q (w 0x108c2ec817f15ca 0x140258015103e 0x182402d83ba80e7 0x1ccc025881f00e6) (w 0x1402484230bb2 0x9bc0074049802a 0x228c23c8ce5072e 0xeea025c1c30bb2))))))) (q (q (q (q (q (q (w 0x36c505837507da 0x3c2ab814480b7 0xcd41978397111e 0x1764451804b08f2) (w 0x16c25286030846 0x12400285c5094a 0x1242f18a67002a 0x12c1c889d28097)) (q (w 0x12400a80050846 0x12c19280b88097 0xeea024c049000a 0x207c272800f06ea) (w 0x176457284e107da 0x5402480050846 0x1ac128808a8097 0x101c007841300c6))) (q (q (w 0x56c0b18331021a 0xe4423c856f0726 0x12c2b7858b0bb2 0x12e00a80050846) (w 0x100c0e283970f21 0x207c29b81990512 0x108c34a81a901ba 0x15bc4f3405b8782)) (q (w 0x6a406e805b0d4a 0x12c0248005002a 0x1264d888ec800b 0x12025c8c11535) (w 0x35c1e94005898e 0x16e1e0842308fa 0x16d423c84010a35 0x4240e186231076)))) (q (q (q (w 0x4c2039c3910bba 0xf6c383408b8212 0x155c10a40978ff6 0xa9c13780ac8137) (w 0x1b0a053c5e1022e 0x2a626d8153027a 0x2b618982230c7d 0x93c12481151105)) (q (w 0x10f400d86688173 0xdc11c82ad0d0e 0x18fa060c6c504b6 0x319a067c63901e6) (w 0x4fc04340ef8386 0x9541248b2503e2 0xbe42808b710f82 0x13143d6408789a6))) (q (q (w 0x15442a988690776 0x16bc180862681e7 0x3fe263843281eb 0x40c23f80fd0c65) (w 0x16c451c40fd82f6 0x17602e8378822f 0x196011833700c9 0x12fa08cc693117d)) (q (w 0x24fc1194125898a 0x170430184330caa 0x11ec21186030caa 0xfec45182b4824f) (w 0x4943b2876d0abe 0x28b455987ab024e 0x108c52b867708f6 0x1d3c01187670ba6))))) (q (q (q (q (w 0x29cc3b641278936 0x1dac011876701b2 0x1d3c52b84b308f6 0x2062093c49b024e) (w 0x27c40b5412d8966 0x16ec5c8412f861a 0x50a09ac7650a72 0xc1409641378602)) (q (w 0x2424026813d02ca 0x1544512824b00fe 0x11940be8a2f098a 0x1c5413e870b026e) (w 0x9f43d6870a825b 0x13c00741418e2a 0x2424048806907ea 0x5b409e804d133e))) (q (q (w 0x1fc125817d02ce 0x3c0d181dc809f 0x13c0868113009a 0x382048c5390496) (w 0x55404080691226 0x7c42a8813f0776 0x2441778937144a 0x22240d7886902fa)) (q (w 0x4dc09681410e66 0x1d9409a827d0e16 0x126c38a85bb0862 0x532048c0230ece) (w 0x4ba070c51f022a 0x384399412d8a3e 0x58415340e1825a 0xb4429e811702aa)))) (q (q (q (w 0x206208bc9ab0636 0x1bc08b8733061a 0x12cc2328a2f02fa 0x1d9c13e870b0ba6) (w 0x30a08bc7150046 0x4f4026800f004e 0x5f4390815500e2 0x1b4128830103d6)) (q (w 0x134422800e804f 0x1fc027810d0226 0x6bc29e8a250496 0x1eb439988890636) (w 0x1c2c08b817d004e 0x16ec04880e104fa 0x1c5424d80230ece 0x13c07f876c809f))) (q (q (w 0x13e09380fd0936 0x1c5a036ca950e65 0x197c39981150b06 0x174c19e863115b6) (w 0x24601187670ed6 0x1db4263806500d9 0x13c3b5874d0122 0x462027c0fd024e)) (q (w 0x4ec15185010376 0x13e027876880cb 0x1ca2036c5d30bc9 0x11a420340918496) (w 0x8c420984c502da 0xd5c39e83bb045e 0x5fc31583270aa2 0x3fe17c836d0d1e)))))) (q (q (q (q (q (w 0x126c17c817f04f1 0x13c3a185bb0cb6 0x4662fb81c6822f 0x1d92093c04f0e85) (w 0x2a3c1bf8767138e 0x28b43d585e50226 0x174c011849b08f6 0x8c53987668227)) (q (w 0x23414f82a2825b 0x5fc191811505ea 0x17cc259802307c2 0x127c24e812d08a6) (w 0x1e5430a8020811b 0x17cc3b385270e66 0x127c24e845314e6 0x1dac04680230ece))) (q (q (w 0x49c08987150e9e 0x13b43b24021822e 0x1dac414874f1162 0x1d9c3b686d71382) (w 0x174c01087430e2a 0x3a010c04f0046 0xdc2027c7ab04a6 0x10b4007401d803a)) (q (w 0x23621185dd15ca 0x1fc403480630309 0x5240a8406382fe 0x5fc065813d107a) (w 0x44e0bf85f08197 0xdc400e80b70501 0x860108768803b 0x21a08bc36710e5)))) (q (q (q (w 0x21e29a85dd0206 0x8601080fd0ed1 0xc4c1108bcf0451 0x178405c811281fb) (w 0xb5c16f86b28173 0x92c17788168227 0x9c3d684c500b2 0x5f425785c510d2)) (q (w 0x11e41ff87fc804f 0x166081842b027a 0x40c26d88250d85 0x2442093c5ab0b52) (w 0x26740f8412d81a6 0x30a09ac09105de 0x4d417782510336 0x1532061c0690122))) (q (q (w 0xe44262847901ea 0x177407986751446 0xbe432d831481e7 0x1ef417c831481eb) (w 0x45403241358e86 0x19629c85d30d26 0x3a09ec30d0559 0x15e452f40c38186)) (q (w 0x20cc0d8825b1376 0x194399830d1112 0x11ec3a787150176 0x32ac3b280230ece) (w 0x1c2c05d8765026e 0x11ec3a7871504fa 0x1c543a780bb1156 0x1db43b4847b0042))))) (q (q (q (q (w 0x1cca032c769026a 0x2ec38380b98172 0x44a09ac8cf0e86 0x2e41f58bf10d42) (w 0x1d0c1008527022e 0x4aa05cc135119e 0x2e4207870b1836 0x233c3a1813505a2)) (q (w 0x1c543a787670ed6 0x1da423d80230042 0x22c2032c76d00ca 0x154c3c440b98cb2) (w 0x16ec2e989bf0662 0x22ac3b2412b8caa 0x11ec3a7874d0256 0x2e446787428257))) (q (q (w 0x4ac3b588ab0eca 0x8438a874f0e9a 0x1943b4847b0ba6 0x149c296876e80cb) (w 0x4d601187668257 0x1d3c09bc74d1155 0x1db40708764827f 0x2a1403681350e86)) (q (w 0x2c4c3b480650ba6 0x1d92070c0650ed2 0x1dac036876d115e 0x1b406c876a80db) (w 0x1da4010806501c2 0x194010806c8283 0x1d3a032c76901c2 0x1b605c8743119e)))) (q (q (q (w 0x1b43a781370ec9 0x50403287150ba6 0x1da401080e10ed6 0x1b6293812e80cb) (w 0x1b439981090299 0x1d9c3a1876d0a4e 0x19407c847f0046 0x210c3b5406d8ed2)) (q (w 0x1b458987430eca 0x17b407c847f0042 0x11d2010c0650ed2 0x1832032c00f020e) (w 0x1674228406d8156 0x3862b7881e8157 0x2a5207cc27b1345 0x1b7425d86e710d6))) (q (q (w 0x222083c38d05b6 0x50631881378cba 0x25320a1c60f026d 0x564216802504ca) (w 0xb41ba8410804b 0x1a2c035819b07f2 0x149c62c402d84a2 0x149c369406b8e66)) (q (w 0x5263698732828b 0xe14099c55f0265 0x4d401c806a829b 0x1ccc259889e80d7) (w 0x1db401c83850866 0x1d6409a84af00d6 0x8fa01cc0210ed2 0x92c048807d07a2)))))))) (q (q (q (q (q (q (q (w 0x5f419883a903e2 0x1ae0be868900f6 0x36c034802d04e9 0x23c01c876a80f7) (w 0xe1428a40398042 0xb1c01c874e80fb 0x51a01cc0210eb2 0x36c0d18377003e)) (q (w 0x5460108758803f 0x14820aac90715e9 0x18e12a8063009a 0x5520adc1350ed1) (w 0x532031c90700c6 0x56c29381490a4e 0x2220a4c03902a2 0x1da40a487430dae))) (q (q (w 0x6cc026807a8293 0xe4307817d120e 0x30342b0809e80f7 0x149c1c28adb020e) (w 0x41e0118767013f 0xf840d9881f003d 0x1b743b68bb9120e 0x1ccc0a2860f0a72)) (q (w 0x1d9c0108759020e 0x52416d87690046 0x1b745dc401f8072 0x51400f87650716) (w 0x843ac81070e66 0xb6c3b480230ece 0x6ca00fc0390292 0x241c0be83bb0146)))) (q (q (q (w 0x904123870b07da 0x7c051c3bd069a 0x41c39981450eda 0x1d6401c814905b6) (w 0x1da401187670042 0x2441d481f0803f 0xb403480818102 0x1ec0d9881f01b6)) (q (w 0x514026876d066e 0x5cc04f8733120e 0x46c259801f02e2 0x1d9c01c8149067a) (w 0x843ac87690046 0x51c4a4813a803f 0x14e40d1837709e6 0xe2c54b409f8b7e))) (q (q (w 0x4406d809f0eca 0x183c48383370366 0x227c39986c10eda 0x8c3b38385003e) (w 0x1da401c80210eb2 0x227c39987ff0146 0x1b043b6838505b6 0x1da40118767003e)) (q (w 0x843ac80390292 0x1a42648080813f 0x13440f80db005a 0x241c19b807b0366) (w 0x5c40b98b850e66 0x7c360876d013e 0x1d9c0a4833d0236 0x843ac87690046))))) (q (q (q (q (w 0x7c010808e803f 0x2c445d28732803f 0x1da409a874f0eca 0x7c010811b090a) (w 0x31843b3402d82a2 0x20618d874e80f7 0x7c01687670a7e 0x23c3b480230072)) (q (w 0x173c05c401f8042 0x14d40df8a3c8043 0xeec3a388810722 0x172443480ff024a) (w 0x94c1b984af0d1e 0x172421184af089e 0x5fc105868c805b 0x134c03684f309de))) (q (q (w 0x1d2c3bb85dd0a6a 0x108c14885c9005a 0x1d140738770805b 0x121c057802d0073) (w 0x63c12d827f0bc6 0x1e9a016c01f10c2 0x2bc3a08761105e 0x112c257876a813f)) (q (w 0x108c05780390b92 0x96c13f802d013e 0x49441e808c805b 0xbe40bf84af09e6) (w 0x19843b3853509a6 0x7c2f1865d0b8a 0xe6430818f0eca 0x16a40bf81c50735)))) (q (q (q (w 0x134c38e881d001e 0x1d742ff8535085a 0x198432e8039090e 0x96c13f80af0bc6) (w 0x2c0c0ab4039803e 0x13bc220837315ee 0x14d4269806d09e6 0x1d9c2e484230bba)) (q (w 0x2bc430818f0522 0x121c307825b04fe 0x27e3b2801f0bc6 0x108c29a84d30c8d) (w 0xb1446087590ece 0x9fc05785c90dea 0x21840c7809f04b6 0xb63b28039005a))) (q (q (w 0x215420b86250ed5 0x87c5ef803b1a0e 0x3b460684870536 0x172401684530002) (w 0x218400c85e309ae 0x7c12d827f0162 0x562016c7650003 0x108c012844f1732)) (q (w 0x2ac417c8025895e 0x27640bf876b0b8a 0xb43a1876d0ece 0x96c13f80af0002) (w 0x32a000c715003e 0x2544385810d0882 0xd740928aa3011a 0xa043ac818f09e6)))))) (q (q (q (q (q (w 0x14d4298825b1026 0x17243b384d3085a 0x724027402d803e 0x12bc49b883d0096) (w 0x129c26985350a02 0x20c03b40398bba 0x54c0a787c1095a 0xe432e806d0416)) (q (w 0x7c2f184230bba 0x1724269842d0a6a 0x1dac31b82708073 0x1d645588c0d0f52) (w 0x2bc05b817f0072 0x1d9c3b28531005a 0x7c14887430eda 0x6e45d4402d85a2))) (q (q (w 0x19a417186a703ce 0x2a0c23580e50d7e 0xae4024403983f6 0xb5c3e781130077) (w 0x2e740fd80390bee 0xe612d89fb0502 0x2ac201dc03b0d65 0x5e2012c5c5004a)) (q (w 0x1a6445d829b00a6 0x44c0f4803b1362 0x203c2fb82d70f9e 0x2dc0bf80250ed6) (w 0x1db43b38039015e 0xb426b852f0e86 0x96168801f04b6 0xb612d822301f9)))) (q (q (q (w 0x600080250e29 0x1034259841b14ed 0x6c08b89510876 0x1d640fd80330022) (w 0x5dc3ca88d90072 0x1db43a687670a62 0x4244825b0e9e 0x638a801f0bc6)) (q (w 0xb22008c2bf04fd 0x27240568bcf0922 0x4416982b90a86 0x222419d803705b2) (w 0x14c41868afb15fe 0x1c5400f825b0eda 0x7f450140018002 0x9fc00c80b114be))) (q (q (w 0x4600f825b10c2 0x96c294856b012d 0x6600f855f131a 0x185455182cd0039) (w 0xac40bc8c8d0a7e 0x40400c85f714e6 0x1a6c35986cb0022 0x15ac2af898d0d6e)) (q (w 0xbb400f825b0a52 0xe2412d856b0d66 0x7c2af898d0a52 0x6e0fb87b48033) (w 0x1dac2fa8b970911 0x2b6c660812f0cc2 0xb4400d8019067a 0xc744c687590022))))) (q (q (q (q (w 0x178c3b6855f0ad6 0x7c000852904b6 0xd41d540018e2a 0x178c0a1401180aa) (w 0x63c16781288033 0x241c013401b8502 0xaa412c801a803b 0x2b4438580e304aa)) (q (w 0x6e0e185df0246 0x4dc00f80ef1561 0x1a3a012c01f0bc6 0x1a424d87650122) (w 0x1d3c007815f154a 0x1fb40be8095013a 0x14402b80f7003a 0x4409481230e16))) (q (q (w 0x1bba008c733165e 0x19c42e284af00aa 0x2ec05b80b10e9e 0x2ac42988011015e) (w 0x106c0594011803e 0x743a780bb0252 0x103420786d10e16 0x2ac439980110816)) (q (w 0x1eb2008c66d003e 0x2f941cd84b3080a 0x5f43ed853509a6 0x904385857d0eca) (w 0x22742f48c5513b2 0x794008876b05b6 0x1d0c2f186610eda 0x7c0e185df004a)))) (q (q (q (w 0x3ca008c0010e66 0xe7a013c1150b86 0x9c3b2813f0936 0x14c4558801d0e9e) (w 0x2cdc4c54027803e 0x1d9435c856517ca 0x169448b83090686 0x17dc0e58c5513b2)) (q (w 0x9c3b582db108e 0x19843a1801102e6 0x178c3b385df004a 0x1db429880010e66) (w 0x286c14f4011803e 0x25d415184b3035e 0x157c19184e9022a 0x7c2988ab1004b))) (q (q (w 0x943ac40278e86 0xce00f85310da6 0x1d0c01980270ed5 0xc41d28ac6804f) (w 0x5ac05d81290876 0x454244874f0e32 0xbf4558801d0bc2 0x157c580870b0bc6)) (q (w 0xce00f80270a62 0x1b7464680bb0941 0x17dc1878a730062 0xcc3b582db108e) (w 0x7c29881e50dc6 0x33a018c0270abe 0x2ec21c83431912 0x12243a7871902d6))))))) (q (q (q (q (q (q (w 0x2ac400e85e1022a 0x157c00f85e30ed6 0x1bb42b284b8803b 0x29cc26886dd0686) (w 0x7416d8a47061e 0x2c04330870b0062 0x442af8027067a 0x178c399876d0a62)) (q (w 0x638a8001003e 0x2aa008c5b70e49 0xfb4287806b0f56 0x3ac41889e2803b) (w 0x111c00887aa804f 0x168c39240118892 0x4622480110f56 0x14fc194849b01f1))) (q (q (w 0x1b643b280af0896 0x10c192801b06aa 0x14558876b0a62 0x248a00dc1c3003e) (w 0x9c0f88093007e 0x241c0be804d055e 0x86c38588990e02 0x227419985e90692)) (q (w 0x1ccc00d874305b6 0x1d6400a863102de 0x7c0028ab10ed6 0x107c5dc401b8ece) (w 0x2394230840b081a 0x23b410f86130756 0x3b460680b10242 0x9e00f85311026)))) (q (q (q (w 0x15c42c382e719e9 0x6dc2598a650aba 0x1d94071853f04be 0x14c402183250546) (w 0x14558876b0eb2 0x72018c1c3003e 0x23f200ec64f01c2 0x1bc008800f079a)) (q (w 0x13243d7881f07b2 0x241c19b804d003a 0x198c3a1817307da 0x9c39981c30062) (w 0x54318801b02e2 0x2ac43ac85e3090e 0x1d9c00f8001000a 0x107c59f83b48023))) (q (q (w 0x239433d88550706 0x22ec076879f052e 0x6e1c2801f0a62 0x7600f80630029) (w 0x974668800708b1 0xccc10e83491132 0x743a182db113a 0x1dac318801b0e66)) (q (w 0x2a9c3858ba71562 0x14c40028759070a 0x245c0824007803e 0x254c42a8383083e) (w 0x3b4606829711ca 0x6e1c2801f0a62 0x9642cb871f12b5 0xeac2bd8618803b))))) (q (q (q (q (w 0x47409088f910aa 0x276c168801d04fe 0x1c2c2f1874304aa 0x1ccc2988385154e) (w 0x1d64558876b0036 0x760b8801f000a 0x9e1c2891b12a5 0xe641ec805d001d)) (q (w 0xcdc01380e3047a 0xcf433183ed120e 0x540038171003a 0x1c2c27c85e3090e) (w 0x1ccc2988385154e 0x2ac43b580110036 0x7c00080050eb2 0x17f43fa40018e2a))) (q (q (w 0x7c2a1802d015a 0x2642498138800f 0xaf450286a70e0e 0x1c15c81b905a6) (w 0x212418682d9006e 0x4c378400784b6 0x287c2f984b9081a 0x543b64011991e)) (q (w 0x143b64013803e 0xbf43b5401b8eb2 0x1c1c0fd87fa803b 0xdc09e8208804f) (w 0xc3457e8a9510c2 0x543ab402d85b6 0xce298801e8063 0x40238ab501f5)))) (q (q (q (w 0xe60b48000806b 0x5c446a81870e15 0x9341cb884b0116 0x16d4361830514b2) (w 0x1cc3118a3b0546 0x1400081c30212 0x1c399403b803e 0x1d9c01c8b170076)) (q (w 0xcc00f801b0eca 0x7641cb81d48077 0x2964361824f049a 0x30ec51d83210b6a) (w 0x70c08480730c46 0x10e000801f000a 0x2023c0c70001 0x26a453b40498e92))) (q (q (w 0xe5c20b83610836 0x2bc4258027154a 0x1c2a013c5dd0002 0x12e028806712ce) (w 0x9e00080270261 0x9a027c1030001 0xd94025804f0092 0x10c39980470e9e)) (q (w 0x1d9c3b2803b0e86 0x400f80390036 0xb400340278066 0x1ccc019801b0236) (w 0x5a43b385dd014a 0x1e00f80270002 0x7c0b480050031 0x21c3b540198002)))))) (q (q (q (q (q (w 0x1400387430032 0x7c01381690ece 0x34c00040078002 0x40068006804f) (w 0x1274356403b89f2 0x9c4884043893e 0x9e01c800108fa 0x29e2023c47d0259)) (q (w 0x98c2fe80c10766 0xdec33886e3083a 0xab400184cf186a 0xc342b580370e9e) (w 0x9c000811b04b6 0x1ccc01c8453000e 0x114c00f801b0e86 0xb439940038072))) (q (q (w 0xe422980010236 0x114c00d80030e86 0xe019801f0072 0x1b0c2588a2f00b1) (w 0x2bc05f80a9024e 0xe401d809705f2 0x40c1876b067a 0x15ac027855f131a)) (q (w 0xe4229800704b6 0x7c00385290032 0x114c00d803908a6 0x1ccc001801f0072) (w 0x188c65381d88007 0x22c05f884b0382 0xe4001817b0212 0x10400040198002)))) (q (q (q (w 0x1c2a013c0030072 0x9c00c825111d6 0x29c01a87430d26 0x4001810902f6) (w 0x1e01c8453000e 0xe4229801b003d 0x2003c033000e 0x6600380390f86)) (q (w 0x2a1c36180f1023d 0x4001803b0032 0x9400940198072 0x1c001803b0ece) (w 0x401c801908fa 0x1f7c1dd40018066 0x1d440324003894e 0x11f406b81a10596))) (q (q (w 0x1e00082b70846 0x5aa009c525002d 0x157c186860101c6 0x7e33085ac8033) (w 0x9600085730ed5 0x15ca00fc001003d 0x125458240278002 0x1d4406283bb001e)) (q (w 0x1c23e8559056e 0x40d083c301ae 0x2022003c00100b6 0x1ad4130829908ae) (w 0x13ca016c4b50bee 0xf0c29a84a90cf2 0x40d080250c1e 0x1c5400381688067))))) (q (q (q (q (w 0xd60448742800f 0x23201bca47061a 0x179c1ea80cd145e 0x134c29a84a90066) (w 0x940d080370ece 0x18c432e87590002 0x1a52019c0250c1e 0xcc00d40378002)) (q (w 0x14d42b787d28067 0x1e2c016403989a6 0xc343f588210ace 0x3b42fb831d04e2) (w 0xe43b3402d8a62 0xb43b680170f5e 0xb140a583bb07c2 0x10c41e184d701ba))) (q (q (w 0x4012853101da 0x121c30787430cc6 0x9401984530236 0x40d08037000e) (w 0x2a42003c7330ed2 0x7040ed81df045a 0x406e8554802f 0x3743a84007800e)) (q (w 0x400381a10bca 0xdcc58184ee805b 0x183c1e184cd09be 0x111406e8001004a) (w 0x1c0d08539005a 0x6bc4bc40078002 0xb60cb8886804b 0x40d086430ed5)))) (q (q (q (w 0x401688468067 0xde00081ac805b 0x1c1e180bd0509 0x40d085390002) (w 0x138402681e28073 0x17bc17584850496 0x68429c80390c82 0xee00080070786)) (q (w 0x40d482ff0cbd 0x12600082868083 0xa3a025c0010515 0x4144404f8002) (w 0x14e000828480a3 0x37a02ac00101b9 0x41db40578002 0x16e00083b880b3))) (q (q (w 0xf0a02ec0010781 0x413340638002 0x19e000826880cb 0xbfa034c00105e5) (w 0x41eb406b8002 0x1ce000842480db 0xbaa03bc00108b5 0x423140838002)) (q (w 0x22600084dc810f 0x9da045c00109c1 0x427a408d8002 0x2e000800a8123) (w 0x13ea049c0010351 0x429940958002 0x26600085c6812f 0x174204ec0010b95))))))))) (q (q (q (q (q (q (w 0x4170409f8002 0x29600086408147 0x1912053c0010c85 0x432840a98002) (w 0x2b6000843e8157 0x69a058c0010605 0x405040b38002 0x2de00080c88143)) (q (w 0x173205cc00101a1 0x424b40bb8002 0x2fe00081a0817b 0x1a92060c0010b3d) (w 0x40cf40c78002 0xae000802a8193 0x312065c0010331 0x402f40c58002))) (q (q (w 0x33600083a080bf 0x42a067c0010aa9 0x401740d18002 0x34e0008c36805f) (w 0x18206ac00101a9 0x415240618002 0x18600380608003 0x35e2fe848b0c79)) (q (w 0x1c3a780430059 0xcc38a402d861a 0x291c03087668067 0x1d0c18680330c1e) (w 0x30a019c7150182 0x14d43f6804d0052 0x1d9c045817d09a6 0x122465880190e16)))) (q (q (q (w 0x1c03185e30a62 0xcc18680bf0236 0x1da403580388053 0x148c2c240298052) (w 0xbc43e0853d153e 0x10e41ae849b0166 0x12242af87190876 0x401c87670e4e)) (q (w 0x26402480af00ce 0x1d0c034808900a6 0x1d3c03180bf0052 0x1dac019811b000e) (w 0x6429a87668003 0x14c405f8453005a 0x1c2f184890002 0x197401a80330236))) (q (q (w 0x430786310bc6 0x14e402085ea8003 0x43b485d30072 0x1d3a000c63100c6) (w 0x1c000875902ee 0x121405285e48033 0x1da429c80bf000e 0x600081690032)) (q (w 0x1bc433483c717a9 0xfa42f984b90dce 0x16342c785fd0a06 0x18ec4dd881901d2) (w 0x1d5200cc55f17a6 0x6c3b440298062 0x1da2018c001005b 0x1c014803102ee))))) (q (q (q (q (w 0x17b438a40318002 0x17a43854033811e 0x46c01c82d10076 0x1db401980210e86) (w 0xb2000c0310002 0x1cca006c715001a 0x38c08840018002 0x33416880650246)) (q (w 0x401580cf015e 0x274062800e8043 0x1c5400080bf00c6 0x3a015c00101aa) (w 0x33c0328097016e 0x406a80318002 0x5e00b80308067 0x42f080210055))) (q (q (w 0xae003874e8043 0x8400080a10355 0x5a010c7690056 0x2fc01080178a72) (w 0x1cfa010c001019a 0x406680070126 0x33400b80330042 0x4c2000c001017e)) (q (w 0x2e40bd80c90a9e 0x1e08180a70116 0x17406a87ab00ed 0x12a00bc1150bc2) (w 0x8602e80570192 0x242015c0470e29 0x22bc4a1849b05a2 0x7c3b5817d0bee)))) (q (q (q (w 0x108c0158cb10e16 0x1ccc3a78759061a 0x1d0c00086310eca 0x1d4a00bc017003f) (w 0xc140d781c30f42 0x265c08a82a70552 0x1942f080170eaa 0x5e3ac8001003e)) (q (w 0x34c11c86850d39 0x1bf42cb841d03fa 0xd9421b843d10f2 0xae2a586ac803f) (w 0x7c06b80070ed6 0x1c5418687650a5e 0x31e401540078002 0x2854367838e803f))) (q (q (w 0xfbc25c86bd0dd6 0x35c30387e91982 0x16c1b2830d0936 0x5c00387328057) (w 0x10f40088792800f 0x1dac035802b10ce 0x26ec00c8365003e 0x1d94399877b061a)) (q (w 0x1da40008017000e 0x13c34940078e86 0x45404582a7001e 0x4606a85e100ca) (w 0x2baa003c759000e 0x14a00bc09302fe 0x7e00780198192 0x62015c027026d)))))) (q (q (q (q (q (w 0x1c2007c00f00ae 0x7a00cc06f04aa 0x2c4007401f8176 0x18c4015874e801f) (w 0x504003402b800e 0xeec00c870a8063 0x12241b2835b1546 0x5fc0458869003e)) (q (w 0x10c406087150eca 0xac018877b00d2 0x663ac8001000e 0x5c03a80cb0135) (w 0x21a41ad87f90776 0x9c0608489006e 0x1d7c03480ab003e 0x1e01880070032))) (q (q (w 0x21c03b80c9021d 0x174c02c80d50176 0x14fc4d68080802f 0x1d643b3876b0cbe) (w 0x1c01186310eca 0x20b431640198002 0xac24d808c8057 0xd94186831b0a7a)) (q (w 0x5c035874f0e66 0x1d942968059004e 0x1d0c00080230ece 0x5e00380190eb2) (w 0x126c08c80bd0e9d 0x1d943b3876b115e 0x3d400080070046 0x1e3ac8017000e)))) (q (q (q (w 0x5e3b4802300f5 0x40038765003a 0x1a445b080948033 0x1ccc010c0650042) (w 0x165457d80a2804f 0x1ad43eb8b9b03fe 0x23c07686810566 0x27645fc843108a6)) (q (w 0x14ac003853f09b2 0x400c85f70eca 0x11541494027804e 0x4cc3ee8933148e) (w 0x157c26780190bee 0x1da401187670a3e 0x23c0768765004e 0xae000800708a6))) (q (q (w 0x644998025148d 0x8c3b3851f0abe 0x1ccc2ea80650eca 0x401387690056) (w 0x5c29580788033 0x1d9400380190e9e 0x43b240078002 0x66003801a802f)) (q (w 0x3200dc0070059 0x1c009400d800e 0x1da400d800d0e66 0x19419a8a608027) (w 0x84009401b8bb6 0x1e400887628043 0x8401480150796 0x4003801309f2))))) (q (q (q (q (w 0x6c03280948023 0x2ec04180528043 0x44022877c804b 0x92013c0070026) (w 0x6c01380090192 0x1c00980110efa 0x46003876c8013 0x1c04001803f013d)) (q (w 0x1c2c168817d009a 0x1e9400580550652 0x46c243801d0eca 0x4400a8019000a) (w 0x1d9c0008531001a 0x3400c80ed0012 0x52001c7690e66 0x1600387790042))) (q (q (w 0x12c0d2803d0f55 0xcbc02e80cb0092 0x33245988011002a 0x19400480050386) (w 0x1dd2002c0070006 0x194002877d016a 0xe00380090006 0x23c08180b90fed)) (q (w 0x17c056808e800b 0x160018059000a 0x7c422787e1103d 0x14406585b700ce) (w 0x173c02c80c700a6 0x1600287148013 0x1ccc3b380ed00f9 0x11ec30186550eb2)))) (q (q (q (w 0x8c095891f0ed6 0xc00885cf000a 0x22005c74f0002 0x15400787df16ce) (w 0x362004c00102fa 0x8fa006c5e308f6 0xce403f824b0322 0x133c09580090106)) (q (w 0x43b280230ece 0x1e8c478870b035e 0x1d940068759070a 0x1401187330ece) (w 0x400580030022 0x16dc1c940058e9e 0x288c06582330092 0x1b43cd8085003e))) (q (q (w 0x1642e9806b0156 0x400186550c06 0x14109876b0eda 0x2f400b4001800e) (w 0xba000c0050002 0x16404180730152 0x44000801b0006 0x880d10e86)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h64 h78 h79 h92 h100 h112 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722154 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R u101 Z1998 101),(R Z3129 u53 53)⟩,⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2265,Z3415⟩,⟨(R u79 Z544 79),(R u78 Z1546 78),Z2613,Z3866⟩,⟨(R u79 Z808 79),(R u36 Z1770 36),(R u56 Z2872 56),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1141 21),(R u57 Z2080 57),Z3199⟩,⟨(R u65 Z434 65),Z1384,(R (R Z2351 u14 14) u48 48),Z3491⟩,⟨Z576,Z1584,Z2649,Z4035⟩,⟨(R u84 Z924 84),(R u36 Z1822 36),(R u121 Z2933 121),(R u84 Z924 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2154,Z3239⟩,⟨(R Z481 u14 14),(R u85 Z1481 85),(R u79 Z2424 79),Z3602⟩,⟨(R u79 (R u78 Z648 78) 79),Z1609,(R u56 Z2765 56),Z4069⟩,⟨(R u84 Z970 84),(R u37 Z1907 37),(R u121 Z2976 121),(R u84 Z970 84)⟩⟩,⟨⟨Z178,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3315 u112 112) u120 120)⟩,⟨Z509,(R Z1521 u14 14),(R (R Z2562 u58 58) u178 178),Z3746⟩,⟨(R u79 Z766 79),(R u36 Z1724 36),(R u56 Z2812 56),Z4131⟩,⟨(R (R u84 Z1040 84) u92 92),Z1958,(R u121 Z3041 121),(R (R u84 Z1040 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2011,(R u121 Z3143 121)⟩,⟨(R Z377 u136 136),(R Z1337 u92 92),(R (R Z2275 u100 100) u112 112),Z3425⟩,⟨Z548,Z1557,(R (R Z2619 u59 59) u179 179),Z3872⟩,⟨(R u78 Z815 78),(R u36 Z1775 36),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1154 u151 151),(R u121 Z2102 121),Z3207⟩,⟨(R u65 Z447 65),(R Z1391 u92 92),(R u78 Z2365 78),Z3501⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1588,(R u36 Z2655 36),Z4048⟩,⟨Z928,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2937 121),Z928⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z1213 84),Z2165,Z3258⟩,⟨(R u78 Z491 78),(R u85 Z1488 85),(R u79 Z2428 79),Z3613⟩,⟨(R u78 Z705 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2769 56),Z4076⟩,⟨Z981,(R u37 Z1913 37),(R u121 Z2980 121),Z981⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1268 121),Z2205,Z3319⟩,⟨Z520,Z1530,Z2579,Z3753⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),Z2823,(R (R Z4138 u48 48) u112 112)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),Z3095,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3166⟩,⟨Z404,Z1341,(R u37 Z2290 37),Z3443⟩,⟨(R u79 Z555 79),Z1566,Z2641,Z3924⟩,⟨Z901,Z1808,(R u57 Z2925 57),Z901⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),Z2117,Z3211⟩,⟨Z462,(R u21 Z1449 21),(R u78 Z2375 78),Z3519⟩,⟨(R Z612 u92 92),(R u79 Z1595 79),(R u56 (R u36 Z2664 36) 56),Z4055⟩,⟨Z954,(R u37 Z1875 37),(R u121 Z2941 121),Z954⟩⟩,⟨⟨Z141,(R u84 Z1220 84),Z2169,Z3262⟩,⟨(R u78 Z497 78),Z1500,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨(R u78 Z719 78),Z1647,Z2796,Z4116⟩,⟨(R u84 Z1019 84),(R u101 Z1935 101),(R u121 Z3027 121),(R u84 Z1019 84)⟩⟩,⟨⟨(R u78 Z290 78),(R u121 Z1280 121),Z2218,Z3325⟩,⟨Z532,(R u78 Z1538 78),Z2590,Z3757⟩,⟨Z777,(R Z1737 u33 33),Z2850,Z4146⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R Z3103 u92 92),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1130 21),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z411 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2325,Z3472⟩,⟨Z562,(R Z1579 u15 15),Z2645,Z3933⟩,⟨(R u84 Z920 84),(R (R Z1812 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u84 Z920 84)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z474,(R u21 Z1461 21),(R (R Z2404 u15 15) u48 48),Z3525⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1599 79),(R u84 Z2688 84),Z4062⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1895 101),(R u121 Z2945 121),(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u36 Z159 36),Z1235,Z2188,Z3297⟩,⟨(R u78 Z502 78),Z1511,Z2547,Z3668⟩,⟨(R u78 Z723 78),(R Z1657 u92 92),(R (R Z2802 u117 117) u120 120),(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1939 101),(R u121 Z3037 121),(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1296,Z2222,Z3351⟩,⟨(R u79 Z539 79),(R u78 Z1542 78),Z2594,Z3816⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R (R Z1760 u97 97) u100 100),(R (R Z2856 u117 117) u120 120),Z4153⟩,⟨(R u21 Z1080 21),(R u101 Z1988 101),(R u57 Z3111 57),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z3132 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2270 u100 100) u112 112),Z3420⟩,⟨(R u79 Z545 79),Z1548,(R (R Z2615 u59 59) u179 179),Z3868⟩,⟨(R u79 Z809 79),(R u36 Z1771 36),(R u56 Z2875 56),(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R u121 Z2093 121),Z3204⟩,⟨(R u65 Z437 65),(R Z1388 u92 92),(R (R Z2353 u14 14) u48 48),Z3496⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1585 79),(R u36 Z2650 36),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u84 Z925 84),(R u36 Z1825 36),(R u121 Z2934 121),(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1191 56),Z2156,Z3245⟩,⟨(R u78 Z486 78),(R u85 Z1482 85),Z2425,Z3609⟩,⟨(R u78 Z650 78),Z1614,(R u56 Z2766 56),(R (R Z4070 u48 48) u112 112)⟩,⟨(R u84 Z971 84),(R u37 Z1908 37),(R u121 Z2977 121),(R u84 Z971 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u57 Z1251 57),Z2201,(R (R Z3316 u112 112) u120 120)⟩,⟨Z512,(R Z1524 u14 14),(R (R Z2563 u58 58) u178 178),Z3747⟩,⟨(R u79 Z767 79),(R u36 Z1725 36),(R u56 Z2813 56),Z4132⟩,⟨(R (R u84 Z1041 84) u92 92),(R u37 Z1959 37),Z3052,(R (R u84 Z1041 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z3144 121)⟩,⟨Z400,(R Z1338 u92 92),(R u37 Z2278 37),Z3427⟩,⟨(R u79 Z550 79),Z1558,Z2626,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u78 Z817 78),Z1782,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),(R u121 Z2106 121),Z3208⟩,⟨(R u65 Z449 65),(R Z1392 u92 92),Z2372,Z3505⟩,⟨Z600,(R u79 Z1589 79),(R u56 Z2658 56),Z4049⟩,⟨Z929,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2938 121),Z929⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1214 84),Z2166,Z3259⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),(R Z2429 u112 112),Z3635⟩,⟨(R u78 Z707 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,Z4077⟩,⟨Z982,(R u37 Z1914 37),(R u121 Z2981 121),Z982⟩⟩,⟨⟨Z285,(R u121 Z1271 121),Z2211,Z3321⟩,⟨Z521,(R u78 Z1532 78),Z2586,Z3754⟩,⟨(R u79 Z774 79),Z1729,Z2824,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R Z3100 u92 92),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3167⟩,⟨Z405,Z1352,(R u37 Z2291 37),Z3449⟩,⟨(R u79 Z556 79),Z1571,Z2642,Z3925⟩,⟨Z903,Z1809,(R u57 Z2926 57),Z903⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2124,Z3225⟩,⟨Z463,(R u21 Z1452 21),Z2382,Z3521⟩,⟨(R Z614 u92 92),(R u79 Z1596 79),Z2675,(R (R Z4056 u48 48) u112 112)⟩,⟨Z955,(R u37 Z1879 37),(R u121 Z2942 121),Z955⟩⟩,⟨⟨(R u36 Z148 36),Z1222,Z2170,Z3263⟩,⟨(R u78 Z498 78),Z1501,(R u121 Z2516 121),Z3663⟩,⟨(R u78 Z720 78),(R Z1653 u92 92),Z2797,Z4117⟩,⟨(R u84 Z1021 84),(R u101 Z1936 101),(R u121 Z3028 121),(R u84 Z1021 84)⟩⟩,⟨⟨(R u78 Z291 78),(R Z1282 u81 81),Z2219,Z3326⟩,⟨(R Z533 u15 15),Z1539,Z2591,Z3769⟩,⟨Z794,Z1755,Z2851,Z4147⟩,⟨Z1076,(R Z1983 u167 167),(R Z3104 u92 92),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,Z3473⟩,⟨Z565,Z1580,Z2646,Z3938⟩,⟨(R u84 Z921 84),(R (R Z1813 u97 97) u100 100),(R u121 Z2930 121),(R u84 Z921 84)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z475,(R u21 Z1462 21),(R (R Z2406 u15 15) u48 48),Z3555⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1601,(R (R Z2694 u100 100) u120 120),Z4063⟩,⟨(R u84 Z967 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2973 121),(R u84 Z967 84)⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3303⟩,⟨(R u78 Z503 78),Z1513,Z2548,Z3670⟩,⟨(R u79 Z756 79),(R Z1658 u92 92),(R (R Z2803 u117 117) u120 120),Z4125⟩,⟨(R (R u84 Z1037 84) u92 92),(R u101 Z1940 101),(R u121 Z3038 121),(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u79 Z331 79),Z1305,Z2252,Z3352⟩,⟨Z541,(R u78 Z1543 78),Z2606,Z3820⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1761 u97 97) u100 100),(R u56 Z2862 56),Z4165⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z3112 57),(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1105 85),(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨(R u79 Z346 79),(R Z1335 u92 92),(R (R Z2271 u100 100) u112 112),Z3422⟩,⟨Z546,Z1553,(R (R Z2616 u59 59) u179 179),Z3870⟩,⟨(R u79 Z811 79),(R u36 Z1773 36),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),(R u121 Z2096 121),Z3205⟩,⟨(R u65 Z441 65),(R Z1389 u92 92),Z2361,Z3498⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1586,(R u56 Z2652 56),Z4042⟩,⟨Z926,(R u36 Z1831 36),(R u121 Z2935 121),Z926⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1197 56),Z2158,Z3246⟩,⟨Z488,(R u85 Z1484 85),(R u79 Z2426 79),Z3610⟩,⟨(R u78 Z651 78),Z1620,(R u56 Z2767 56),Z4071⟩,⟨(R u84 Z972 84),(R u37 Z1910 37),(R u121 Z2978 121),(R u84 Z972 84)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1256 u17 17),Z2203,Z3317⟩,⟨Z515,Z1527,(R (R Z2565 u58 58) u178 178),Z3749⟩,⟨(R u79 Z771 79),(R u36 Z1726 36),(R u56 Z2814 56),(R (R Z4133 u48 48) u112 112)⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),Z3084,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R u56 (R u36 Z2023 36) 56),(R Z3155 u117 117)⟩,⟨Z401,Z1339,(R u37 Z2284 37),Z3428⟩,⟨(R u79 Z551 79),Z1560,Z2630,Z3910⟩,⟨Z820,Z1785,(R u57 Z2923 57),Z820⟩⟩,⟨⟨Z87,(R u85 Z1157 85),(R u121 Z2109 121),Z3209⟩,⟨Z455,Z1393,(R u78 Z2373 78),Z3506⟩,⟨Z604,(R u79 Z1591 79),(R u56 (R u36 Z2659 36) 56),Z4050⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2939 121),(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1216,Z2167,Z3260⟩,⟨Z495,(R u85 Z1493 85),Z2488,Z3641⟩,⟨(R u78 Z713 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2771,Z4078⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),(R u121 Z2982 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1274 121),Z2214,Z3322⟩,⟨Z522,Z1533,Z2588,Z3755⟩,⟨(R u79 Z775 79),Z1730,(R Z2832 u53 53),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R Z3101 u92 92),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1128,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3178⟩,⟨Z406,Z1358,(R u101 Z2304 101),Z3469⟩,⟨(R u79 Z557 79),(R Z1574 u15 15),Z2643,(R (R Z3931 u48 48) u112 112)⟩,⟨(R (R Z904 u17 17) u20 20),Z1810,(R u57 Z2927 57),(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2135,Z3227⟩,⟨Z469,(R u21 Z1455 21),Z2394,Z3522⟩,⟨(R Z616 u92 92),Z1597,(R u84 Z2677 84),Z4057⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),Z956⟩⟩,⟨⟨(R u36 Z150 36),(R u84 Z1225 84),Z2181,Z3291⟩,⟨Z499,Z1504,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3665⟩,⟨(R u78 Z721 78),(R Z1655 u92 92),Z2798,Z4121⟩,⟨(R u84 Z1031 84),(R u101 Z1937 101),(R u121 Z3029 121),(R u84 Z1031 84)⟩⟩,⟨⟨(R u78 Z293 78),Z1288,Z2220,Z3327⟩,⟨(R Z534 u15 15),(R u78 Z1540 78),Z2592,Z3773⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1756,Z2852,Z4151⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),Z3105,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,Z3488⟩,⟨Z566,(R u79 Z1582 79),Z2647,Z3939⟩,⟨(R u84 Z922 84),(R (R Z1814 u97 97) u100 100),(R u121 Z2931 121),(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,(R Z1470 u157 157),Z2420,Z3560⟩,⟨(R u79 (R u78 Z645 78) 79),Z1606,Z2753,Z4064⟩,⟨(R u84 Z968 84),Z1905,(R u121 Z2974 121),(R u84 Z968 84)⟩⟩,⟨⟨(R u84 Z173 84),(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3311 u112 112) u120 120)⟩,⟨(R u78 Z504 78),Z1515,Z2551,Z3742⟩,⟨(R u79 Z761 79),Z1712,Z2806,Z4126⟩,⟨(R u84 Z1038 84),(R u101 Z1941 101),(R u121 Z3039 121),(R u84 Z1038 84)⟩⟩,⟨⟨Z333,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,Z3385⟩,⟨Z542,Z1544,Z2607,Z3823⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1762 u97 97) u100 100),(R u56 Z2863 56),Z4166⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),(R u57 Z3117 57),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1106 85),Z2009,(R u121 Z3138 121)⟩,⟨(R Z349 u69 69),(R Z1336 u92 92),(R (R Z2274 u100 100) u112 112),Z3424⟩,⟨Z547,Z1554,(R (R Z2618 u59 59) u179 179),Z3871⟩,⟨(R u78 Z814 78),(R u36 Z1774 36),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u121 Z2100 121),Z3206⟩,⟨(R u65 Z446 65),(R Z1390 u92 92),(R u78 Z2362 78),Z3500⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1587 79),(R u56 (R u36 Z2653 36) 56),Z4043⟩,⟨Z927,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2936 121),Z927⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1202 56),Z2164,Z3252⟩,⟨Z489,(R u85 Z1487 85),(R u79 Z2427 79),Z3612⟩,⟨(R u78 Z703 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2768 56),Z4072⟩,⟨Z980,(R u37 Z1911 37),(R u121 Z2979 121),Z980⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1265 121),Z2204,Z3318⟩,⟨Z516,(R u78 Z1529 78),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨(R u79 Z772 79),(R u36 Z1727 36),(R u56 Z2815 56),(R (R Z4134 u48 48) u112 112)⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),Z3090,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1110 85),(R u56 (R u36 Z2030 36) 56),Z3158⟩,⟨Z403,(R Z1340 u92 92),(R u37 Z2287 37),Z3430⟩,⟨Z554,Z1562,Z2639,Z3923⟩,⟨Z883,(R Z1791 u33 33),(R u57 Z2924 57),Z883⟩⟩,⟨⟨Z88,(R u85 Z1158 85),(R Z2112 u97 97),Z3210⟩,⟨Z459,Z1447,(R u78 Z2374 78),Z3517⟩,⟨Z606,Z1592,(R u36 Z2661 36),Z4054⟩,⟨Z936,(R u37 Z1873 37),(R u121 Z2940 121),Z936⟩⟩,⟨⟨Z139,(R u84 Z1219 84),Z2168,Z3261⟩,⟨(R u78 Z496 78),Z1496,(R u57 Z2490 57),Z3647⟩,⟨(R u78 Z718 78),Z1641,(R Z2778 u53 53),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u84 Z1018 84),(R u101 Z1934 101),(R u121 Z3026 121),(R u84 Z1018 84)⟩⟩,⟨⟨(R u78 Z288 78),(R u121 Z1277 121),Z2217,Z3323⟩,⟨Z528,(R u78 Z1536 78),Z2589,Z3756⟩,⟨(R u79 Z776 79),Z1732,Z2849,Z4141⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R Z3102 u92 92),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3471⟩,⟨Z558,(R Z1577 u15 15),Z2644,Z3932⟩,⟨(R (R Z906 u17 17) u20 20),Z1811,(R u57 Z2928 57),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨Z473,(R u21 Z1458 21),Z2399,Z3524⟩,⟨(R Z617 u92 92),(R u79 Z1598 79),(R u84 Z2682 84),Z4058⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1889 101),(R u121 Z2944 121),(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1232 u120 120),Z2183,Z3294⟩,⟨Z501,Z1507,Z2541,Z3666⟩,⟨(R u78 Z722 78),Z1656,Z2799,Z4123⟩,⟨(R u84 Z1034 84),(R u101 Z1938 101),(R u121 Z3036 121),(R u84 Z1034 84)⟩⟩,⟨⟨(R Z296 u69 69),Z1294,Z2221,Z3328⟩,⟨(R Z538 u15 15),Z1541,Z2593,Z3774⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),Z1758,(R (R Z2855 u117 117) u120 120),Z4152⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R u57 Z3106 57),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1140 21),(R u57 Z2076 57),Z3198⟩,⟨(R Z429 u137 137),Z1381,Z2346,Z3489⟩,⟨Z567,Z1583,(R u56 Z2648 56),Z4034⟩,⟨(R u84 Z923 84),(R u36 Z1819 36),(R u121 Z2932 121),(R u84 Z923 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1180,Z2152,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u14 14),(R u85 Z1475 85),(R u79 Z2421 79),Z3598⟩,⟨(R u79 (R u78 Z647 78) 79),Z1608,(R u56 Z2764 56),Z4068⟩,⟨(R u84 Z969 84),(R u37 Z1906 37),(R u121 Z2975 121),(R u84 Z969 84)⟩⟩,⟨⟨(R u84 Z175 84),(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3314 u112 112) u120 120)⟩,⟨Z505,Z1518,Z2560,Z3745⟩,⟨(R u79 Z762 79),(R u36 Z1723 36),(R u56 Z2811 56),Z4130⟩,⟨(R (R u84 Z1039 84) u92 92),Z1957,(R u121 Z3040 121),(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2259,Z3412⟩,⟨(R u79 Z543 79),(R u78 Z1545 78),Z2610,Z3854⟩,⟨(R u79 (R u78 Z806 78) 79),Z1765,(R u56 Z2869 56),Z4167⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),(R u57 Z3118 57),(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
