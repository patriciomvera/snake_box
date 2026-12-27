import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2721028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (lf 6912532487) (lf 13289160840) (lf 13429788191944845393964)) (node (node (lf 11342520453) (lf 13087408144) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 14027432081) (lf 17181909238)) (node (node (lf 10268876933) (lf 105565196386356) (lf 10268876933) (lf 10268876933)) (lf 136901614280873) (lf 1810525) (lf 141304224751809)) (node (node (lf 10805797007) (lf 139653010145376) (lf 10805797007) (lf 10805797007)) (lf 1581121) (lf 1013431976714698912) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (lf 828759099802173604) (lf 5436448837) (lf 13503584176538449985582)) (node (node (lf 11745239183) (lf 117657945423896) (lf 11745239183) (lf 11745239183)) (lf 11879702673) (lf 14430134419) (lf 17114816731)) (node (node (lf 5838659603) (lf 117660629778496) (lf 5838659603) (lf 5838659603)) (lf 12819325083) (lf 123709890928845) (lf 3326211)) (node (node (lf 53330676293657) (lf 17047576702) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595480224) (lf 57731139018789) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 1695823) (lf 17248690353)) (node (node (lf 7674638256168252850316) (lf 1597475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 120960574849172) (lf 1153060609606910140)) (node (node (lf 1261021641035644936) (lf 876611) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472891) (lf 69825498701903) (lf 3522833)) (node (lf 15100813457) (lf 11953940561512599404548) (lf 57731273252903) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 1220629) (lf 17046683683) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 1108007568553853078) (lf 9445881521099734106302)) (node (node (lf 1794203) (lf 138552693194836) (lf 1794203) (lf 1794203)) (lf 4362592315) (lf 14967070935) (lf 3293467)) (node (lf 10773348923200854310916) (lf 14430101703) (lf 197919140266084) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 745549) (lf 16980484301)) (node (node (lf 11342651529) (lf 15771762704) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 15101206673) (lf 17181909176)) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (lf 136902151184537) (lf 53332555767885) (lf 17249018081)) (node (node (lf 12819062935) (lf 138553766936676) (lf 12819062935) (lf 12819062935)) (lf 1441187619047702560) (lf 1153045214430625952) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (lf 828759099802157192) (lf 7315497029) (lf 17114718415)) (node (node (lf 13892968591) (lf 10201423896) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 51132995510293) (lf 2072701)) (node (node (lf 118207768879251) (lf 12885778496) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026805) (lf 15101305037) (lf 3514795)) (node (lf 1581217) (lf 565315) (lf 13134550210374361710628) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 6375989319) (lf 1153052362329948336)) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 1540282755446358038) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 2031811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557138605) (lf 12913288357932669026382) (lf 3178773)) (node (lf 303139) (lf 15369674949) (lf 13208364209916567371846) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288719399) (lf 1513254010252525584) (lf 2056371)) (node (node (lf 29138736029701) (lf 1376323) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163456660) (lf 8255152219) (lf 9408965512754617893054)) (node (node (lf 12684894363) (lf 126458199326806) (lf 12684894363) (lf 12684894363)) (lf 69823350956079) (lf 17114587351) (lf 3309861)) (node (lf 99517145063557) (lf 14430036103) (lf 893035) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 1679555) (lf 139104127590573)) (node (node (lf 11611021453) (lf 10200834072) (lf 11611021453) (lf 11611021453)) (lf 35737416622097) (lf 5704933395) (lf 8389615675)) (node (node (lf 14295670933) (lf 12080472116) (lf 14295670933) (lf 14295670933)) (lf 1116998273120764056) (lf 12839492374438441861196) (lf 9482770506747171569856)) (node (node (lf 999887088542466190) (lf 16644882534) (lf 999887088542466190) (lf 999887088542466190)) (lf 141300197744817) (lf 8634112179769926238370) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 14832771277) (lf 140203773452463)) (node (node (lf 82208726765350394861289480) (lf 139648178307096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12953460905) (lf 12544200348022960848916) (lf 1711436586065690684)) (node (node (lf 14429642899) (lf 139650862661696) (lf 14429642899) (lf 14429642899)) (lf 68723839311925) (lf 16980353237) (lf 3211529)) (node (lf 15100813465) (lf 1614019) (lf 129757741859012) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 14966989007) (lf 1007699)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 122609976631495) (lf 1720444884832075838)) (node (node (lf 828750302635278472) (lf 17047249022) (lf 828750302635278472) (lf 828750302635278472)) (lf 139101174472877) (lf 15101321435) (lf 3408153)) (node (lf 1351843) (lf 125908377182341) (lf 13208364209366475784230) (lf 3260747))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 10182836929063844724740) (lf 15033761888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 170428463464470) (lf 14967087323) (lf 141304359002305)) (node (node (lf 12684894357) (lf 138552827412566) (lf 12684894357) (lf 12684894357)) (lf 12953575611) (lf 53332690051153) (lf 3162411)) (node (lf 125906229502117) (lf 127008023044231) (lf 1941739) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 1925327) (lf 69826438291503)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 14430150867) (lf 114248139091603012690067514)) (node (node (lf 47830433718291) (lf 139650057355316) (lf 47830433718291) (lf 47830433718291)) (lf 8254890043) (lf 15101305051) (lf 3227907)) (node (node (lf 999903581216882830) (lf 2031851) (lf 999903581216882830) (lf 999903581216882830)) (lf 141300197695649) (lf 59930162520133) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 13758931085) (lf 17248936145)) (node (node (lf 114909770817673) (lf 12080930868) (lf 114909770817673) (lf 114909770817673)) (lf 3959857203) (lf 120960574963908) (lf 141304224653533)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 11658900736126696767532) (lf 53332690034775) (lf 3293453)) (node (lf 10805780625) (lf 1613893) (lf 1892455) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 13893165199) (lf 679987)) (node (node (lf 12013723795) (lf 2031651) (lf 12013723795) (lf 12013723795)) (lf 1387141674136010772) (lf 1108007568553951430) (lf 141304358985951)) (node (node (lf 155037179535378) (lf 126458065109076) (lf 155037179535378) (lf 155037179535378)) (lf 16980091061) (lf 140202833862863) (lf 3162395)) (node (lf 1351717) (lf 56630151012359) (lf 1108016365720846502) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 11275468816) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122137102) (lf 1712333) (lf 17114783975)) (node (node (lf 117108257235091) (lf 1925288) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 14967070931) (lf 17249067233)) (node (node (lf 990895282853200020) (lf 15033262176) (lf 990895282853200020) (lf 990895282853200020)) (lf 17114341567) (lf 1585320401457250336) (lf 3309867)) (node (lf 8412526040113556504708) (lf 14027366537) (lf 1941613) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (lf 10847144907794593103878) (lf 13960265864) (lf 16980484325)) (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 1843409) (lf 140754200477880)) (node (node (lf 12147957909) (lf 12080144436) (lf 12147957909) (lf 12147957909)) (lf 136901614280857) (lf 53332555817045) (lf 17249050849)) (node (node (lf 14966595739) (lf 126459138850916) (lf 14966595739) (lf 14966595739)) (lf 35738356260913) (lf 1153045214564941984) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 6241787981) (lf 17114718439)) (node (node (lf 13892722831) (lf 123155503644696) (lf 13892722831) (lf 13892722831)) (lf 106114751766697) (lf 14698569875) (lf 17114816699)) (node (node (lf 5838659591) (lf 123158187999296) (lf 5838659591) (lf 5838659591)) (lf 12550824091) (lf 139103322218709) (lf 3350935)) (node (node (lf 53330676293649) (lf 16913465468) (lf 53330676293649) (lf 53330676293649)) (lf 9445602264933327044768) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 5436465223) (lf 140753462198480)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 1761367) (lf 1153060609606779068)) (node (node (lf 1261025489527685128) (lf 1925187) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685107381) (lf 69825364451415) (lf 3358995)) (node (lf 15101075617) (lf 14295867589) (lf 61029808365607) (lf 3211591))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 1712209) (lf 2023603)) (node (node (lf 29138736029715) (lf 17046986878) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (node (lf 14698111123) (lf 139652204838996) (lf 14698111123) (lf 14698111123)) (lf 69823350956091) (lf 17114587355) (lf 3326235)) (node (lf 99517413531813) (lf 15503843527) (lf 24160051302) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 783718705347707014) (lf 745551) (lf 16980484269)) (node (node (lf 6198790635083801870468) (lf 16644177936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452239) (lf 1728595) (lf 2056315)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 136901614182553) (lf 68725987057749) (lf 17249018049)) (node (node (lf 14966546583) (lf 139653278580836) (lf 14966546583) (lf 14966546583)) (lf 11806208975238779502624) (lf 6913040483) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 5167947789) (lf 17114718383)) (node (node (lf 927837190414786694) (lf 15771828248) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460909) (lf 1531274456545771588) (lf 68727732019293)) (node (node (lf 10268893319) (lf 15772155968) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 16980386013) (lf 3547567)) (node (lf 1843361) (lf 581699) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 7449731143) (lf 140753461969072)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 33538661834773) (lf 1540278906820018198) (lf 69827243532351)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559221) (lf 12913288357382577635406) (lf 3326229)) (node (lf 319523) (lf 14295801989) (lf 13208364209916567371814) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 15101206735) (lf 1859795)) (node (node (lf 46730922074117) (lf 1597608) (lf 46730922074117) (lf 46730922074117)) (lf 4228276263) (lf 6376087635) (lf 141304359002361)) (node (node (lf 14832378011) (lf 14362173526) (lf 14832378011) (lf 14832378011)) (lf 8523341883) (lf 17114587343) (lf 3326245)) (node (lf 125906229469349) (lf 15503777927) (lf 909419) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 13758505101) (lf 10939990040) (lf 13758505101) (lf 13758505101)) (lf 35737416605713) (lf 6107619411) (lf 8523833435)) (node (node (lf 117110136283269) (lf 15772057652) (lf 117110136283269) (lf 117110136283269)) (lf 1116998273120665752) (lf 12839492372788973043788) (lf 3162371)) (node (node (lf 999903581619568790) (lf 138553901154406) (lf 999903581619568790) (lf 999903581619568790)) (lf 106115557171377) (lf 1876069) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 15906513101) (lf 140203773255855)) (node (node (lf 82209907429036952849072140) (lf 1376291) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879653521) (lf 1531274456545656852) (lf 1711436586065559612)) (node (node (lf 14429642887) (lf 14227767363) (lf 14429642887) (lf 14429642887)) (lf 68723839311917) (lf 16980353229) (lf 3227913)) (node (lf 12953329809) (lf 1630403) (lf 129757741858980) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3277179) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 16040730831) (lf 1007667)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 122609976631447) (lf 1720444884831944766)) (node (node (lf 828750302635262088) (lf 117661971955796) (lf 828750302635262088) (lf 828750302635262088)) (lf 16980123837) (lf 123710025162959) (lf 3424537)) (node (lf 1368227) (lf 8412670172895966150788) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (lf 7449468967) (lf 123709085573265) (lf 17114800375)) (node (node (lf 10182981044251920580612) (lf 15302197348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 170427658059798) (lf 14832853203) (lf 17249067257)) (node (node (lf 14832607393) (lf 139652339056726) (lf 14832607393) (lf 14832607393)) (lf 140200686117051) (lf 53332690051105) (lf 3195179)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 1958123) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 1794243) (lf 69826438094895)) (node (node (lf 25839664226311) (lf 10201096216) (lf 25839664226311) (lf 25839664226311)) (lf 11879702697) (lf 14698586323) (lf 17114833147)) (node (node (lf 1677910023) (lf 12885450816) (lf 1677910023) (lf 1677910023)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3252619)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 59930162520101) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 15906611405) (lf 17248936113)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 120960574963860) (lf 141304224522429)) (node (node (lf 10330320810210796666888) (lf 15033172035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11658900734477227950124) (lf 69825498701915) (lf 3293455)) (node (lf 12953329817) (lf 55531042086981) (lf 57731273482279) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 12013756563) (lf 2031779) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 999917328870719638) (lf 141304358887647)) (node (node (lf 155037179789339) (lf 14227955796) (lf 155037179789339) (lf 155037179789339)) (lf 16980091053) (lf 15101321423) (lf 3195163)) (node (lf 55528894341157) (lf 56630687883271) (lf 1071983720075411622) (lf 3244369))) (node (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 14027432081) (lf 17114783959)) (node (node (lf 12147925139) (lf 2031784) (lf 12147925139) (lf 12147925139)) (lf 106115288703129) (lf 16846151899) (lf 17249067201)) (node (node (lf 990895282853200012) (lf 15772418144) (lf 990895282853200012) (lf 990895282853200012)) (lf 17114325179) (lf 1585320401323032608) (lf 3326251)) (node (lf 1368103) (lf 13960265924) (lf 68726792429645) (lf 3277149))))) (node (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 13960249480) (lf 15906676941)) (node (node (lf 10268844169) (lf 123154966773776) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 15101206673) (lf 140754200477880)) (node (node (lf 14295441557) (lf 13087703092) (lf 14295441557) (lf 14295441557)) (lf 106115288604825) (lf 68725987057755) (lf 17249050817)) (node (node (lf 10805764239) (lf 15772450916) (lf 10805764239) (lf 10805764239)) (lf 35738356260897) (lf 9445746397716005126304) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (lf 828755251310133384) (lf 7315529805) (lf 16040911055)) (node (node (lf 11745222791) (lf 125354526933016) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 8043744303020015894674) (lf 16846119099)) (node (node (lf 10256777027746147745798) (lf 125357211287616) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 9224227824150620029082) (lf 15101305045) (lf 3416479)) (node (node (lf 1319065) (lf 17047683198) (lf 1319065) (lf 1319065)) (lf 9445602263833815416992) (lf 13134568226422340206660) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 6376005711) (lf 140753462198448)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 52232641372183) (lf 1139548160517701820)) (node (node (lf 1261025489527668744) (lf 1597547) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021045) (lf 69825364418639) (lf 3391763)) (node (lf 123708011454617) (lf 15369609413) (lf 56631493189671) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (lf 8707709976289488437388) (lf 53331750412305) (lf 2056419)) (node (node (lf 46730922074131) (lf 12080971828) (lf 46730922074131) (lf 46730922074131)) (lf 828761849185206420) (lf 1794139) (lf 9445881521099197104318)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (lf 4362592303) (lf 140202699579599) (lf 3178789)) (node (lf 95119098552453) (lf 13893165191) (lf 24160051300) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 1207006484530044932) (lf 138548129792016) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8781505959783715618958) (lf 5839167571) (lf 8523849851)) (node (node (lf 12147925125) (lf 125356405981236) (lf 12147925125) (lf 12147925125)) (lf 864792845361676440) (lf 68725987057741) (lf 141303956119745)) (node (node (lf 14966546575) (lf 15435915366) (lf 14966546575) (lf 14966546575)) (lf 1441187619047604256) (lf 106993846205060452603936802) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 7315628109) (lf 16040714415)) (node (node (lf 44532435656713) (lf 16644243480) (lf 44532435656713) (lf 44532435656713)) (lf 11879686289) (lf 1531274456545771540) (lf 68726792364093)) (node (node (lf 14429659287) (lf 16644571200) (lf 14429659287) (lf 14429659287)) (lf 68723570860085) (lf 139103053717709) (lf 3383707)) (node (lf 10805780625) (lf 680003) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 3020201997) (lf 7449862223) (lf 140753327751344)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 828750302635278484) (lf 16913031292) (lf 828750302635278484) (lf 828750302635278484)) (lf 139101174472885) (lf 123710025195735) (lf 3277079)) (node (lf 417827) (lf 15369543813) (lf 13208337187768711561254) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 1712335) (lf 1859763)) (node (node (lf 46732801155093) (lf 14228455508) (lf 46732801155093) (lf 46732801155093)) (lf 4228177943) (lf 6376087579) (lf 17249067261)) (node (node (lf 12684845197) (lf 15772336214) (lf 12684845197) (lf 12684845197)) (lf 8523341871) (lf 9371954918371161194702) (lf 3211559)) (node (lf 125905424130181) (lf 127008023109831) (lf 876643) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 1695939) (lf 1957999)) (node (node (lf 112711552868493) (lf 11275534360) (lf 112711552868493) (lf 112711552868493)) (lf 1369121227842879504) (lf 5839151123) (lf 8523833403)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 123709890978005) (lf 3187075)) (node (node (lf 999903581619568782) (lf 139653412798566) (lf 999903581619568782) (lf 999903581619568782)) (lf 141300197728441) (lf 59930430972003) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 82209907429036952849055752) (lf 1376419) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 121510330785989) (lf 14020088513050138345532)) (node (node (lf 963853893275631750) (lf 14228676692) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570810925) (lf 9298167940976811344076) (lf 3293449)) (node (lf 15100813457) (lf 1728707) (lf 125909249589412) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3309947) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 14966972615) (lf 811091)) (node (node (lf 12013707411) (lf 1335403) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 118211661586583) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 12685058221) (lf 140202833862871) (lf 3490073)) (node (lf 1466531) (lf 1630279) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 11342520455) (lf 83572547584016) (lf 11342520455) (lf 11342520455)) (lf 4228243471) (lf 14027448465) (lf 16712130791)) (node (node (lf 10268876947) (lf 15436415078) (lf 10268876947) (lf 10268876947)) (lf 170428463366166) (lf 16846135515) (lf 141304358969569)) (node (node (lf 846764701211852940) (lf 125359358771296) (lf 846764701211852940) (lf 846764701211852940)) (lf 12953575599) (lf 1585320401457348688) (lf 3244331)) (node (lf 6641602578041397330052) (lf 14027382981) (lf 1925347) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 101716705222793) (lf 1053962173398220994) (lf 13503584176538450182222)) (node (node (lf 1216014783430647814) (lf 13087473688) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751783057) (lf 14295916691) (lf 16980599003)) (node (node (lf 47830433718279) (lf 13087801408) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 14832853205) (lf 3260675)) (node (node (lf 35736342700049) (lf 16913358972) (lf 35736342700049) (lf 35736342700049)) (lf 9445602264933595545776) (lf 55531981545509) (lf 3506487))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 14832738445) (lf 17248919761)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483379) (lf 117112082825364) (lf 139104127525053)) (node (node (lf 10330320810210796666888) (lf 15033983072) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187765) (lf 53332690001999) (lf 3326223)) (node (lf 15100813465) (lf 55531042021381) (lf 61029942616135) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 14966972559) (lf 2056439)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 1108007568553951382) (lf 141304358887615)) (node (node (lf 1269907) (lf 15772319828) (lf 1269907) (lf 1269907)) (lf 9298023808194401697964) (lf 17114603743) (lf 3244315)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 1108012517094375590) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 105562780467216) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 15101206733) (lf 16577781975)) (node (node (lf 14295408787) (lf 16912810108) (lf 14295408787) (lf 14295408787)) (lf 136902151184565) (lf 14967070875) (lf 17249050873)) (node (node (lf 990895282450497676) (lf 16644833376) (lf 990895282450497676) (lf 990895282450497676)) (lf 17114325167) (lf 123710025212065) (lf 3359023)) (node (lf 3154436103) (lf 114362498449544) (lf 68726792429613) (lf 3211615))))) (node (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 647245) (lf 15906676909)) (node (node (lf 11342585993) (lf 126453501706256) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 1712273) (lf 16712122552)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (lf 136902151184553) (lf 68725718605909) (lf 141304224555201)) (node (node (lf 12819112087) (lf 16644866148) (lf 12819112087) (lf 12819112087)) (lf 1441187619047702576) (lf 1153045214564843680) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 828759099802173576) (lf 6241755205) (lf 16040911023)) (node (node (lf 13892706439) (lf 126454038577176) (lf 13892706439) (lf 13892706439)) (lf 11879686313) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 126456722931776) (lf 10268893331) (lf 10268893331)) (lf 1548349) (lf 139103322218701) (lf 3449251)) (node (node (lf 1319057) (lf 139654889193596) (lf 1319057) (lf 1319057)) (lf 1597507) (lf 13134568226422340206628) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3506547) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 7449747535) (lf 130857723101360)) (node (node (lf 1204243) (lf 14227767331) (lf 1204243) (lf 1204243)) (lf 837768498751226002) (lf 1540282755446358086) (lf 1153060608667254972)) (node (node (lf 101715631349911) (lf 2031683) (lf 101715631349911) (lf 101715631349911)) (lf 16980091067) (lf 12913153249393756520526) (lf 3522835)) (node (lf 1335331) (lf 13758931077) (lf 61029808136231) (lf 3260743))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 53331750395921) (lf 2056403)) (node (node (lf 46732801122323) (lf 12886278208) (lf 46732801122323) (lf 46732801122323)) (lf 846776247694688404) (lf 6376104027) (lf 9445881518900173848766)) (node (node (lf 14698111123) (lf 125358687682646) (lf 14698111123) (lf 14698111123)) (lf 8523358271) (lf 14967038159) (lf 3227941)) (node (lf 125905692598437) (lf 15503909063) (lf 1925227) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 1695949) (lf 139104127590605)) (node (node (lf 9731940485) (lf 139647641436176) (lf 9731940485) (lf 9731940485)) (lf 1450033) (lf 6107603027) (lf 8389615707)) (node (node (lf 14295408773) (lf 126455917625396) (lf 14295408773) (lf 14295408773)) (lf 1116998273120764072) (lf 68725718556749) (lf 17248821441)) (node (node (lf 855771900466610318) (lf 15772467302) (lf 855771900466610318) (lf 855771900466610318)) (lf 1441187618913386528) (lf 15504023779) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 14027432133) (lf 140203773452495)) (node (node (lf 44533509398537) (lf 138548666662936) (lf 44533509398537) (lf 44533509398537)) (lf 106114751733905) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 118207768879239) (lf 138551351017536) (lf 118207768879239) (lf 118207768879239)) (lf 35738221977645) (lf 14832804045) (lf 3178761)) (node (lf 12953329817) (lf 811075) (lf 130307497435301) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 14027448519) (lf 1007715)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661720085) (lf 12617996332616565440534) (lf 1720444884832075870)) (node (node (lf 828746454143238280) (lf 17046683715) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953559213) (lf 140202833862875) (lf 3375385)) (node (lf 811043) (lf 125908377247941) (lf 13208364209916567142438) (lf 3244363))) (node (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 14027448465) (lf 1728691)) (node (node (lf 46732801122309) (lf 14362673238) (lf 46732801122309) (lf 46732801122309)) (lf 170428463464486) (lf 104576584825608357357961242) (lf 141304359002337)) (node (node (lf 14832607387) (lf 16644751446) (lf 14832607387) (lf 14832607387)) (lf 11732696719620923932718) (lf 1843297) (lf 3309863)) (node (lf 99517413499013) (lf 118211393151111) (lf 1007723) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 101716705222821) (lf 1794255) (lf 69826438291535)) (node (node (lf 13758472325) (lf 98966247473176) (lf 13758472325) (lf 13758472325)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 8255135803)) (node (node (lf 1677910035) (lf 138550545711156) (lf 1677910035) (lf 1677910035)) (lf 4094124083) (lf 139103322218715) (lf 3195139)) (node (node (lf 999903581619536014) (lf 2031723) (lf 999903581619536014) (lf 999903581619536014)) (lf 141300197728433) (lf 57731139264549) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 15906480325) (lf 17248936173)) (node (node (lf 114908697059465) (lf 12080021539) (lf 114908697059465) (lf 114908697059465)) (lf 434227) (lf 121510330671253) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 11658630518499585720364) (lf 1826911) (lf 3326217)) (node (lf 15101075617) (lf 1859779) (lf 129757741613220) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 16040714439) (lf 811059)) (node (node (lf 10403111059) (lf 1925283) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 122609976533143) (lf 14093884496544365527102)) (node (node (lf 155035032051730) (lf 125358553464916) (lf 155035032051730) (lf 155035032051730)) (lf 139100905971885) (lf 15101321431) (lf 3522841)) (node (lf 1859747) (lf 56630687948871) (lf 1108016365720846534) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 10939924496) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 15101206733) (lf 16712130775)) (node (node (lf 99516071190675) (lf 1376363) (lf 99516071190675) (lf 99516071190675)) (lf 1396149972701069334) (lf 14832853147) (lf 141304358969537)) (node (node (lf 990879889287708812) (lf 126458870415456) (lf 990879889287708812) (lf 990879889287708812)) (lf 140200686117039) (lf 1585320401457348640) (lf 3260715)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 2056427) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 9731956871) (lf 116558433779736) (lf 9731956871) (lf 9731956871)) (lf 12953460911) (lf 14698602707) (lf 16980598971)) (node (node (lf 5838675991) (lf 116561118134336) (lf 5838675991) (lf 5838675991)) (lf 12685107355) (lf 16980353243) (lf 3293443)) (node (node (lf 53328528744465) (lf 17046683755) (lf 53328528744465) (lf 53328528744465)) (lf 9445602264933595545760) (lf 59930430971973) (lf 3522871))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 15906480269) (lf 17248919729)) (node (node (lf 7674638247921714299016) (lf 548899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 417811) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 1261025489527685140) (lf 15436636262) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953559227) (lf 69825498701911) (lf 3457297)) (node (lf 12953329809) (lf 11953868503918561476612) (lf 61029942616103) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 16040714383) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 1108003719927611542) (lf 9445881521099734106334)) (node (node (lf 1532059) (lf 16644735060) (lf 1532059) (lf 1532059)) (lf 1564735) (lf 140202699612375) (lf 3277083)) (node (lf 10773132750418740527108) (lf 12027736546106338197510) (lf 1108016365720617126) (lf 3342675))) (node (node (node (lf 10268778629) (lf 9664225296) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 123709085556881) (lf 141303956299961)) (node (node (lf 117110136283283) (lf 17047027838) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 990895282853150860) (lf 138553498501216) (lf 990895282853150860) (lf 990895282853150860)) (lf 1144019871287689390) (lf 1153045214564942032) (lf 3457327)) (node (lf 6912598055) (lf 114362498449544) (lf 13429720636300764741676) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131a34cc5ef0d31 0x1b124d4c3d70a7a 0x213440249ab8a62 0x4fc2bb88058ea6) (w 0xba24d6c0ed0a16 0x7be08681ef06aa 0x26be08681e905d1 0x13224d8c68d0da5)) (q (w 0x96c0ba49b3891a 0x194425549b584b2 0xddc12049b78d5e 0x1944369437386e6) (w 0x1cc03f801a86ef 0x26ee42e88129373 0x1d3c39687ed0999 0x10e404c49bd8286))) (q (q (w 0xadc07682d2937f 0x19ec2b284d89383 0x271643487ec9387 0x1d3c4e3c8690f29) (w 0xadc09f82f11393 0x216a4e6c0ed1397 0x274640189cf90ba 0x17ec28685770d5e)) (q (w 0x1c543b281e093a7 0x2aa4eac0090e26 0x47c09f49d78516 0x276e4e2874e93b3) (w 0x194c17849dd8992 0x1e744f0c6d313bf 0x1fd4393872910da 0x154420e49e38fe2)))) (q (q (q (w 0x196426449e58ab6 0xe407e801a93cf 0x12ea4f4c4b90976 0x1a6c35f49eb8cce) (w 0x27be24684ac93db 0x219a4f8c67b09b9 0x27d642c89f390d2 0x27de093812b0035)) (q (w 0x136e26d866109c1 0x27e62a984e187c2 0x44c4fdc3cb0979 0x24b418588e693fb) (w 0x280637589ec93ff 0x248a501c3010d0d 0x1afa502c7010dfe 0x6c40a84a078cba))) (q (q (w 0xdc41ba82409413 0x282e0d7815086e3 0x1b0a506c58b0b91 0x12ea507c69b0de2) (w 0x21a43f04a118216 0x24b250ac7ed1427 0x196a50bc97d036e 0x1eba420c72d1082)) (q (w 0xc244ff4a1990ba 0x1bdc375892e9437 0x269c3808930943b 0xc1c3444a1d943a) (w 0x288642887cc943f 0x27fc50d830511f5 0x286e34d86c293ff 0x219c511c8691001))))) (q (q (q (q (w 0x1a22513c579144b 0xc0c47d4a298dd6 0xdf41204a2b85fe 0x28be3758680945b) (w 0x1a22518c84d0f1d 0x28d63848a338602 0x24b251bc3e900c1 0x28744d189a50de2)) (q (w 0x208c41f87f29473 0x28f64e3878a9477 0x200c51fc85d0fc5 0x1c943c682d49483) (w 0x288e51187ec9487 0x219c36a4a45898e 0x1772523c8010e5a 0x20244034a4987ce))) (q (q (w 0x1e32526c7b51497 0xf9c26f4a4f9432 0x226418388ac94a3 0x1b3a529c9ff112a) (w 0x218c3594a558d1a 0x296642687e494af 0x1fa4394879105a9 0x29762ab84dc94b7)) (q (w 0x1e9252fc6510d9d 0xf0c25c4a61909e 0xa8c0f1822894c7 0x299e34686d094cb) (w 0x28ac472830b1229 0x1ca43da838c94d3 0x29b634d86c094d7 0x201e2bd8a6b100d)))) (q (q (q (w 0x1b4a535c3e909b5 0x29c63468a6f86ce 0x286a539c8690f59 0x21443ad4a758dde) (w 0x29de3d6838c8eb7 0x1b4453cc8670e5a 0x29f60d2815094f7 0x63a53fc9c70f59)) (q (w 0x198c1714a81834a 0x2a1615182409507 0x9c613a827105dd 0xe92543c3c30981) (w 0x6940c84a898562 0x2a3624185889517 0x25ca547c2b705a9 0x1b1a548c6730cee))) (q (q (w 0x29fc1c64a938c06 0x2a5e085814e952b 0x2a6648c810b12c5 0x10343bc87ff0fa5) (w 0x18ac1204a9b845e 0x19dc3424a9d8be6 0x2a8616182e2953f 0xac41ce4aa381fe)) (q (w 0x2a9e1f4801a954b 0x1b0a554c1e305d1 0xde41d14aab869a 0xc9c3614aad835e) (w 0x8bc391877a955f 0x2ac61bb84c68ef7 0x902559c3590d85 0x6940a54ab58d3e)))))) (q (q (q (q (q (w 0x40c0828906956f 0x2aee08a8a7c9573 0x107255ec5310975 0x100a55fc51d0a5e) (w 0x1e32560c401085e 0x252400d4ac390ba 0x1824363494991b6 0x20243c84ac58a66)) (q (w 0x12ba564c7e9158f 0x2b3615b8acb94b6 0x2b3e40b883f0fcd 0x137a568c5a9095e) (w 0x3f42604ad387d2 0x37a56ac3c30a5e 0x29cc4334ad782ba 0x29e653c86d495b3))) (q (q (w 0x1fa256dca4f071d 0x2b242574add9012 0x2b86180868295bf 0x892553c3b3154d) (w 0x29aa571c1d103a6 0x4144764ae58a9a 0x2076434881c95cf 0x23fa574c30b14f9)) (q (w 0x1a4c3694aeb8616 0x2bbe32c84ae95db 0x161a3bcc779045d 0x25f2578c1b10aba) (w 0x89a579c8f10616 0x14ac5594af58412 0x2be622b863495ef 0x107257dc4370c85)))) (q (q (q (w 0x115457ec4f1086a 0x13fa57fc5870b12 0x1b520b1c4a302c6 0xa9c3264b018c2a) (w 0x1322582c60b1607 0x24e44fb4b0786ee 0x27da584c12d119a 0x89a4fbc9351192)) (q (w 0x29fc1c44b0b8562 0x1cb43ca82f2961b 0x2c46169878b161f 0x27a2518ca3110bd) (w 0x213442f49e9957e 0x2c4e51886b2957f 0x130258ac4f50ce1 0x6c29783c3021e))) (q (q (w 0x27a424d849d083a 0x2c662978a86962f 0x130258dc49b083a 0x26e41e184050862) (w 0x26e624d849d083a 0x107428d86130c8d 0x12ec1e183c907ea 0x26e61d989b9097a)) (q (w 0x2c7608480f90035 0x52a4dcc3b31372 0x66c1c74b1f810a 0x2bf425d4b21851e) (w 0x1a9a57ecb1d097a 0x8ec11c84fb0db2 0x2c8e4e38858963b 0x2c9624c8afd09b9))))) (q (q (q (q (w 0xd9c3598b2305dd 0xc0c4834b238d1a 0xd9c1774b27913e 0x2cae3d683889653) (w 0x2cb6140827b0735 0x2cbe1b38b0d05dd 0xe2450cca1910b5 0x2cce08081529663)) (q (w 0x63c22a84fd0ad9 0xf8c4dc4b35832e 0x17562ea805f03a6 0x19c24dcc3c90b69) (w 0x44458d46a58d4a 0xb4a4f4c1d313d2 0xf8c58b4b1b8cb2 0x22ac02f81d30766))) (q (q (w 0x10345108836966f 0x1fd45584b398c3e 0x1e74393872910da 0xd9c29f82ef0f32) (w 0x2cee42687f09563 0x2cfe2638b3d90da 0x2ac4329865914de 0x1a6c36f4ab18a7e)) (q (w 0x21b442687989683 0x2d0e36982ef0f33 0x1dd45a2c84b0e31 0xd5c1204b478012) (w 0x2d143e74b49868a 0x1ac25a2c40d0012 0x216c3594b4b8bf2 0x27443594b4d8e4a)))) (q (q (q (w 0x2d4615b82d0969f 0x131a5a9c84b0f9d 0x147c27f4b558a7e 0x183c2d84b5782c2) (w 0x2d6e1b3838c96b3 0xbba5aec60f0b65 0xd6c1204b5f856e 0x2d8e0bf8b61868e)) (q (w 0xdfa5b2ca250da5 0xc860cb81910642 0x37a390c7230e41 0x18fc11447238586) (w 0x2d9e18081eb0b66 0x204c25586550b49 0x15d2409c7250fc6 0x2dae4388b699496))) (q (q (w 0x1fd25b6c9c510b1 0x2dc63ce8b6f9012 0x6c550c0fb1541 0x1a2c3694b73935e) (w 0x1acc1c289b096eb 0x200442c886d0aee 0x1fb43f8872d0e4e 0x1a342858b77898e)) (q (w 0x226445888af0a7e 0x123438586f30dfa 0x227c1ea83e71142 0x12345bb4b37966e) (w 0x55a5bbc50b0d1a 0xd9c5af40cb8196 0x2de61b38b4282af 0x2cdc5bdc6750d01))))))) (q (q (q (q (q (q (w 0x2df634686b2966f 0x15ea5bfc1d905a9 0x216435949d193a2 0x15dc52683889703) (w 0x291652285769707 0x1aca5c2c48d098d 0x293c1c44b879662 0x10725c4c2d3149f)) (q (w 0x192c322844f0c1a 0x2d3c2bb4b8b8766 0x192c12b8642969f 0x2e3e5118576971b) (w 0x2e463218b8d0c25 0x2e4e13d82130415 0x1ac25cac6a30481 0x2dc41794b979432))) (q (q (w 0x47c15b84cd1733 0x1d5a5cec53f1737 0xd3c1b847578e56 0x2e7e0d483a50746) (w 0x9041b8833f073d 0x2e860d48b9f0546 0x217a5d1c4630af5 0x1abc2598ba594b2)) (q (w 0x16cc2da85f90772 0x1acc32884ac974f 0x1c9c394885f0fd2 0x223c7c78f0f22) (w 0x270238cc71b0e32 0x1f94256471b864e 0xb4c42f86590e4e 0x2d523f2c78f0d66)))) (q (q (q (w 0x1fa624684ad142a 0x191432584330c25 0x2eae0af81929753 0x23ba5d6c3270d65) (w 0xcc43f24baf9562 0x1dec41e4bb181da 0x2ed62fc86469767 0x191a5dbc4290d5d)) (q (w 0x3842594bb988c6 0x1e7e395879e9777 0xd0c5dec2070481 0x3b45474bbf86aa) (w 0x1cae3958792951f 0x1aba3c9cb47045d 0x1e3c1694b478bf2 0xcc40768bc18ca6))) (q (q (w 0x239c4728bb19762 0x1dd63ba822e9787 0x1abc5e2cba50959 0x2f2632785a4978f) (w 0x2dca3e7c7cf0819 0xd0c1204bcb8696 0x286435b4bcd86aa 0x2f3e37989a09433)) (q (w 0x12ac5e8c6510d65 0x2f4e39287e310b6 0x2f5637986fd134d 0x158c5ebc16109fd) (w 0xc0447e4bd98d42 0x2efe5df88fc97b7 0x2f763c6885d0ea1 0xb525efc25905c5))))) (q (q (q (q (w 0x2a545944be181da 0x36c1634a9586ce 0x2f8e3298a6e81b7 0x1cb43ca88671652) (w 0x2f9e0af832497cb 0x1b4a5f4c6110b65 0x28fc3a84beb8ca6 0x2fbe28484aa97db)) (q (w 0x1c4e38a87130011 0x23f238ac30116e5 0x1f8c2564b73860e 0x2cb410547e38e4a) (w 0x684497834b1796 0xb8a596c1d30336 0x2cb409f80e1177e 0xad45ed899d03a6))) (q (q (w 0x1ca43a7879d05e6 0x132c3f687f50e5a 0x7ec1ea83b3023e 0x25c459b848d00be) (w 0x27143c54b2d87ce 0x27644ed84ca977f 0x6844edc48d023e 0x245c07683d51797)) (q (w 0x2cdc1f38971165a 0x2f6c5b9892e97b7 0x7ec5ce8a1c96e7 0x2dcc5e586750d06) (w 0xf54596891701da 0x2cb61f38971166e 0xadc5b9cb990995 0x14fc5bb4bcb823e)))) (q (q (q (w 0x2ec4385892096ef 0x2f2e2468bca97b7 0x2a6a5f8c6f31231 0x1abc35985e904a2) (w 0x73432982bd06ca 0xea429e85390842 0x15dc2bd82f305ea 0x200442c879d0956)) (q (w 0x1fd439687290fc2 0x142c08f84cb0fda 0x2e525f9c1a1091a 0xf545f94b958bee) (w 0x2fb409f4bf383f6 0x2fb42564bf5895a 0x194c5d682e297ef 0x12b417980e1056a))) (q (q (w 0x1ca43f088590f3a 0x132c3f687f50e5a 0x24c448c82fd023e 0x12340fd8bf30de6) (w 0x20d2394c3d50a16 0x111c30f833714c2 0x94418a85e904ee 0x1acc35789b10d9e)) (q (w 0x200442c886d0aea 0x1fb43f8872d0e4e 0x1a3429f8b7716aa 0x142c2dc83d50e52) (w 0x7345f04727891a 0x158c37447298392 0xf545e587268e5b 0x142c5ed472783f6)))))) (q (q (q (q (q (w 0x2cdc1f38b7b0e4e 0x298633a8a02906b 0x2dec39388351212 0x23bc59b83e7165a) (w 0xf9c5968b7b0e4e 0xee42554727966e 0x1d4e4268752906b 0xe3409f8b2d8f62)) (q (w 0x1c9e37e87269797 0x2f6e29f8b8f16a9 0x1b825f9c48d17e9 0x74c5c94bf98d36) (w 0x2fee2468b549727 0x1a025fec35f05e9 0x239a393c6750e4e 0x29cc3f64bff95c2))) (q (q (w 0x30061f3895294e7 0x384601c5010975 0x301e38088e6980b 0x27a2604c4630809) (w 0x23e402f83b307c6 0x302e400857693d3 0x132a4f4ca6113d1 0x2cb40a14c0d8cb2)) (q (w 0x2e1a608c38f181f 0x1c525c3c68d06ce 0x1c560e98207179a 0x257402f83b311da) (w 0x258a4f4c72713d2 0x512609cb9d0de6 0xf546094c1581d2 0x27a44838b3703f6)))) (q (q (q (w 0x1c9c600872716f6 0x74c1d98b168e4f 0x304e4b68c0180be 0x304a60bc15d02f1) (w 0xf9c3938b9d07c6 0x2cde1ea81fb166e 0x2e7616986530d65 0x1c96392878d10b6)) (q (w 0x1d623c6c7af0711 0x2f3c6004759909e 0x216e59b872707c6 0x4fc3aa8ac705a5) (w 0x13345118578958f 0x2cde1e884c09447 0x115436c84fb0ad9 0x23bc29f88fe89f7))) (q (q (w 0x2f3e1bd86e88db3 0x27a442d89131801 0x1c9c33a83e30d02 0x218c3c88b9c8e4f) (w 0x27a6526857a90b7 0x1a1c526ca690e4d 0x1dc05e4b9d8cea 0x306625286709827)) (q (w 0x5e25bcc2b716f1 0xf545d74c1b82c2 0x1a1c18586eb11fe 0x1c9c1f386750d02) (w 0x69459a4baf83f6 0x1e741798115166b 0xadc5fd87f51012 0x23fc5d78921123e))))) (q (q (q (q (w 0x8ec14182810baa 0x2e4c375820b0462 0x1a1c340830b0612 0x19d40e981fb07ce) (w 0x1c9c2b7805f07aa 0xc2c47e4b9d973a 0x2e7433a87270d0e 0x2ebe1858686973b)) (q (w 0x53260ec30b0d11 0x3842564c1f834a 0x308e52782d09843 0x30962d38acf0959) (w 0xa0c14081a5032d 0x74c343830b0416 0x19d429b8c2780be 0x36c5404c298e4e))) (q (q (w 0x309c2688b1d0ce2 0x82c11c82830502 0x17c0e986870616 0x2482268c2c90d52) (w 0x1344343830916f2 0x2eca268c68d03f6 0x9dc32d861f039e 0x94419682cb088e)) (q (w 0x15d436789b10bd2 0x21b442386af0d66 0x213440488591002 0x1fb43f887f510d2) (w 0x1a342468bfb0fd2 0x16e461484d10a16 0x1c9c2e983d50cea 0x2de448f44d1973a)))) (q (q (q (w 0x7ec59286870612 0x2ac448f47e983a6 0x2bf434389530612 0x7ec3f4856d09f2) (w 0x17c1d983d503a6 0x82a3f4c4550ade 0x1fa411dc23b175e 0x17c33a81d3184e)) (q (w 0x13445ce868d0e4e 0x1fb624c84dc8fd3 0x2c923f8c95d12da 0xa0459a83b307da) (w 0x1a1c185820b0506 0x15bc02f867503a6 0x66c5974ab18e4e 0xa0c1408331032e))) (q (q (w 0xc24105891f056e 0x1fc455886870616 0x13443f485370a7e 0x17c33a81d303f6) (w 0x1752268cb9d0e4e 0xc2c5c9820b0462 0x17c33a81d30d0e 0x1a9c60c45d58e4e)) (q (w 0x49c0ca82c702c2 0x8e41418281025a 0x74c18581470416 0x175434382c90d52) (w 0x174c02f83b30cea 0x51e2688b9d0e4e 0xb1c18582390415 0x13e409386710d0e)))))))) (q (q (q (q (q (q (q (w 0x135c22a84fb0ada 0x51a26bc05f03a6 0x74c26884d70476 0x15bc2e9805f0cea) (w 0x1c9a0a3c2c90e4e 0x19d4343814715d6 0x103451087fc828f 0x304a268c54b0477)) (q (w 0xc7c1ae44d7811e 0x2f3a18fc17704aa 0xa0c055435d8d46 0x13e604481528157) (w 0x152e0d284fb8616 0xbdc2e9cb710995 0x51e37981468bab 0x2932393c3030d0d))) (q (q (w 0x1a0433a8687028e 0x28f416941478cea 0xe3453f82f48fd3 0x28862ab85808fe3) (w 0x1e2c4e08b1712c5 0x47c179879510d2 0x7ec1f383e312e6 0x268402f83b303a6)) (q (w 0x269c38689310662 0x2dec0a389810dfe 0x2bac3434795856e 0x1e5633a87951162) (w 0x1e5448c871511fd 0x1e564d0805f0766 0x2552526c07f0809 0x51c4bd80ed1802)))) (q (q (q (w 0x7ec19882b71622 0x1bdc49186eb12fe 0x2dec3ca86f5028e 0x2ac438a890a9563) (w 0x25ec02f83b3023e 0x1e5437a814711e2 0x2bcc343471596f6 0x19d41f187151146)) (q (w 0x2dec3ca86f5028e 0x2dec3ca86f512ca 0x1b5a38ac3e7028e 0x30a3cac5c90c9e) (w 0x21344364ab18142 0x19d4384868295d7 0x205655f881495e7 0x2afe24f854d09b1))) (q (q (w 0x12b257ec4a109bd 0x90250ac9b3142a 0x1b8a588c33f069e 0x2fdc09e4b178aba) (w 0x2c965e286b2963b 0x173c59aca3b0995 0x185c30c8a9a96f3 0x2e7632a85cc9727)) (q (w 0xb925d9c05102a1 0x2f160838153005a 0x195c40488250b99 0x1fd626585d50fea) (w 0x149c5e7c4770b11 0x12c45d286b497ef 0x1692258c3bb0bf6 0x2bac4104acf959e))))) (q (q (q (q (w 0x219e50988669043 0x2796482891313c9 0xe7c1d282ab06e1 0x208e41f88229427) (w 0x1622575c5570b0d 0x1fc5994c018a52 0x205e41f88169827 0x30660a8802b0299)) (q (w 0x1a22613c6750d0d 0x40c1744c298e12 0xe9415483709857 0x2e742654c2d873e) (w 0x30be1ea85cc973b 0xba2618c52b0d85 0x1b02619c02b005a 0x14c2ee4c358c06))) (q (q (w 0x30e643586d0986f 0xb8261dc6650dc1 0x19b41724c3d8cda 0x3106241864a987f) (w 0x1762390c7210011 0x19f42ee4c438cf2 0x311e04f80c2988b 0xb92624c4830c99)) (q (w 0x162c2e54c4b83e6 0x313e1f58402989b 0x1eda5efcbdf05c9 0x122406247b78f72) (w 0xce019817e98a3 0xb9425e83c903ed 0x3156241840298a7 0x315e0db83710745)))) (q (q (q (w 0x16c262cc5230975 0x160a62dc605078a 0xd041204c5d8a6e 0x163c2eb4c5f86a2) (w 0x28562468a1498c3 0x2e52631c02f0979 0x319637386e30c56 0x1a2c178835f0dc5)) (q (w 0x2d4c3de4c678ca6 0x31925a9c3c1081a 0xaac1d24a2d945a 0xdec3714c698692) (w 0x1b9a635cb950482 0x275a372c6e50cba 0xd44df445f88be 0x2ae02b80aa8dcf))) (q (q (w 0x1a9a163c1d5058d 0x17cc31a46a78bee 0xfce1d983f28c6b 0x12922c8c3b70b21) (w 0xec41e944a5876a 0x82e0e9820a87a7 0x184a106c1d30419 0x7440fb46138be2)) (q (w 0x7d60e881f483ef 0x2be20fcc1d103f1 0x19dc34049bf8be6 0x36e19180da93af) (w 0x1802191c6770d0d 0x17a42ff46018bd2 0x80e0e582028bff 0xf0224bc3ad092d)))))) (q (q (q (q (q (w 0xeac1ee43c18752 0xf7e1d583de87bb 0x18820efc1c903bd 0xea41df46218bd6) (w 0x18762f5861c877f 0x163230fc5eb0c3d 0x7240f0458d8bda 0x2bd603a8af483c3)) (q (w 0x135a532c2f914c9 0xec457f41b98372 0x8d611a8b8a89af 0x12c20d9c1b31859) (w 0x17ac5c944b18a1e 0x27560e489d495f3 0x2238fc71f0011 0x1c7400447178e2e))) (q (q (w 0x1c763a180ce8013 0x33a3a1c745019d 0x1dc411740cf8e8e 0x1d1e3b9822e8e8b) (w 0x9e2117c777045d 0x1dfc13c47718efa 0x1dce3d0831a84f3 0x103218dc7a30635)) (q (w 0x1f3420647778f96 0x1dfe3e8840c8efb 0x10323d0c7d30819 0x1f7c24b440d8faa) (w 0x13be3fc84ee892f 0x16323d1c80d0b19 0x210c32d458d901e 0x1f36422865a8f97)))) (q (q (q (w 0x196a3e8c8490cb5 0x214c34c465b908e 0x1f5642b86988fa7 0x1c7234cc8550d31) (w 0x21a43b8471d90d2 0x1dce43487728ee3 0xc6a3a1c85d0e85 0x2174277431b90ba)) (q (w 0x1f2e42e87ca89df 0x9e239fc83f0e7d 0x21343e64279907e 0x1d5640487548f9b) (w 0x33a3a0c7b90e81 0x213c3a240cf8f72 0x1dde42787768e8b 0x1d1a38bc8510e2d))) (q (q (w 0x21443be474790a2 0x1e8e42887a28efb 0x1d9a399c84b0e65 0x212c3de47679096) (w 0x1ef642587c48f73 0x1efa3e2c84b1055 0x20e43e347bf9072 0x2641c80088f8f)) (q (w 0x1dfa117c839045d 0x1ffc39a477f9072 0x1ce63ff87388e6b 0x1d8239dc7ff0e75) (w 0x1ffc3e047618ffe 0x1c7e3ff871e8f83 0x1cf23d0c7ff0f41 0x1eac3b5473d8f56))))) (q (q (q (q (w 0x1d8e3d587628ed7 0x1d2a39bc7ab0e6d 0x1eac3c4474b8f56 0x105620a801a8f13) (w 0x6a1dac3b50035 0x230400d43b18762 0x1f7e4a2801a8f57 0x6a1d3c3a70035)) (q (w 0xedc00d43b38766 0x1046208801a876f 0x6a20dc41b0035 0x24d400d47f991d6) (w 0x202648e801a8fff 0x6a406c94d0035 0x24e400d480f92a2 0x20e649f801a9057))) (q (q (w 0x6a41fc89d0035 0x241400d4843927a 0x6e440801a908b 0x107200cc0190839) (w 0x4420e4847918a 0x5600a841c8023 0x164220ec8d7108d 0x75406d459183ae)) (q (w 0x71e0e387aa81b7 0xe9a3d5c8d50fbd 0x75c1db43a79186 0x16360e7858c876f) (w 0x1fe23d1c1cf0f45 0x23243ff47df916a 0x1ffe45e88088ff3 0x203a404c8df1019)))) (q (q (q (w 0x2334415480d91c6 0x20ae4698838901f 0x210a41cc893107d 0x22e4422483f91a2) (w 0x6e43b801a9087 0x130424e83cb0769 0x1012422c5230976 0xb40fb48478792)) (q (w 0x2522424c2e517be 0x266400880150032 0x120c1e684049097 0x213e3cf82f0909b) (w 0x94c0fc485190e6 0x214e1048af5044a 0x7ac42ac2c305c9 0x21760f482e490af))) (q (q (w 0x1304508849d0761 0x21de4f189b290d3 0x2ea440c2b505e1 0xb8244ec27d050e) (w 0x193c35748c1806e 0x23164dd89cf0b4e 0x235e248848f1689 0x514475cbed0965)) (q (w 0xba40ec85a8920b 0x12cc25580e10caa 0xb4a48eca3f1376 0x24d65618a3f15de) (w 0x1b1c36182571569 0x1f965e087e484af 0x90249cc69b0dc5 0x1c6214ec2a9053a))))))) (q (q (q (q (q (q (w 0xd7c1cd42a9822e 0x24fe29d8aec927b 0x2f9a066c0cd02b1 0xaf43c949458582) (w 0x158424f8b56929b 0x4c406f49518d3a 0x57416180df8942 0x28942bb4ab581f6)) (q (w 0x140c29d893f15db 0x2bfe15f82f095df 0x140c2554b57822e 0x140c29d85769717) (w 0x2f0633d89389727 0x12b2616c59d0f95 0x200451f89f306ee 0x212a1bbc5771006))) (q (q (w 0x1a7c3614c6d8abe 0x31c607d894898df 0xcee19d822f0f4d 0x1bc42b483791781) (w 0x31ce0d3887c9783 0x1b0a63ac1110975 0xf844e14c778876 0x31e62968a629387)) (q (w 0x31ee2b385611095 0x4400a80190ffd 0x31fe32982ee98fb 0x268400880151019) (w 0x23c03d80c49903 0x311e0378c469907 0x312642c3790741 0x24405d4c8788de)))) (q (q (q (w 0x46c1544c89813e 0x29ae0998a6a8553 0x20043cf89f313c1 0x142c2bd49e19016) (w 0xcde3d283369917 0xc541b7822f0f51 0x1e962f786ae86df 0x2b4a3d4c49918e9)) (q (w 0x159c26d4ad38266 0x323e34886b2991b 0x2522648c67b0dd1 0x2522649cc83188e) (w 0x1b4264ac1310266 0x12aa64bc26b04da 0x325a64cc3ad0752 0x31fe135826918fe))) (q (q (w 0x1e02642c6fb1909 0x1ddc3eb4c9b8e8a 0xf9c26c477788d2 0x1bb45a047d78cfa) (w 0x1e263c4840c993b 0x327e135826905e9 0x1ada3d2c5e90f49 0xeec4094ca1848e)) (q (w 0xcac64748138bf6 0x328e0d48c84991f 0x3132652c04b0b99 0x512653c26d04d2) (w 0xeec46b4ca981d6 0x32ae64c84ad0966 0x32b6224844d0b91 0x1e12652c0491949))))) (q (q (q (q (w 0x195c17847858e32 0x31161f38c44995f 0x11a2658c6230c95 0x12ea204c40b0812) (w 0x17ac3674cb38932 0x10b42d24cb58bde 0x32e61f385d6996f 0x121c1ff4cbb8c46)) (q (w 0x32fe2fc86be997b 0x15042bc84470d9d 0x330e1b183889983 0x1aae355859b1081) (w 0xec25e4cbc90d61 0x182c0fb4cc58076 0x331e07082e683ef 0x2942650c2491941))) (q (q (w 0x1d5409f4cc98932 0xffc21c83d29997 0x33160e88cc4999b 0x1b4263ec92b18f9) (w 0x182c5364ccf8d2a 0x2340584cd186ae 0x2c664183d2811b 0xeca669c6ed1435)) (q (w 0xaac1d04cd58032 0x1bec1bc81a918ca 0x1e8441885fe99af 0x336e41e861e99b3) (w 0x330a3c9c3330f25 0x1bb46684cc38656 0x4400a880e99bb 0x324a66fc96d0032)))) (q (q (q (w 0x2f7c6294c93834e 0x314e4fe82c301fe 0x212c23c83c307f9 0x136426f855f009e) (w 0xfa424c867b1386 0x338e24784aa99c3 0x33963a987b10711 0x212a596cb2d0289)) (q (w 0x1b12673c5330a3e 0x31ec26d4ce98d3e 0x2f8c1784ceb992a 0x16925f1c9c713e6) (w 0x17ec21086af102a 0x1f5e24c87d6902b 0x2fa676c6150d9d 0x902677c0c5030a))) (q (q (w 0x1a7c2ee85d7050a 0x1b1c361860b0cca 0x33ce1f3840299e3 0x33d623684791095) (w 0x2df267bcac51095 0x1a7c3604b319662 0x2bb657689b099f3 0x177a67dc4450aed)) (q (w 0x182c3604cfd8c4e 0x2d3a67fc2411692 0x546624d018d1a 0x341633285d89a07) (w 0x341e37986230dbe 0x51c36f86650bad 0x341e3798d070c46 0x3192684c79f104d)))))) (q (q (q (q (q (w 0x2e5c1c44d0b86fa 0x150429d87a0972f 0x50c4e482f49a1b 0x150429d87ce9393) (w 0x18941f185de8a77 0x2e2e2478b8a9a1f 0x32064d080191901 0x1b52688c6f313ad)) (q (w 0x15a44a74d1390e6 0x1bf41ac8ac49a2b 0x15842b38c7c9a2f 0x346e3758a6c9a33) (w 0x15da68ec5010aed 0x119c2bd4d1f8a16 0x902691c5091a43 0xb82692c2ab053e))) (q (q (w 0xdca693c1d503a2 0x19ac2ee4cd199a2 0xc9c5e94d2989c6 0xd2c693491d923a) (w 0xf841f48cd49a57 0x1eb44e382f099ab 0x34be07f83b29a5b 0x1012698c49913f9)) (q (w 0xee46044d33878e 0x34de1f384da9a6b 0x34e61f0856709b1 0x100269dc06f0805) (w 0x2f8a69ecac107a6 0xa141054d3f86ce 0x15e2105c5dd0bae 0x100a6a0c11513c2)))) (q (q (q (w 0x12ca037c06f090e 0x17d42c84d439482 0x100c01783fa9a8b 0x35261e983fa9a8f) (w 0x29de1b38d3f14ed 0x12f26a5c9c705e9 0xc9c35b4d4d81fe 0x15dc52084ac9a9f)) (q (w 0x230646082e29483 0xff263bcc771a35 0xf1e03d83c708f6 0x2aca6a8c6151899) (w 0x28fc5f74d538a02 0x1a9e27a86a697df 0x1b3a6aac4a10769 0x2e42512c577144a))) (q (q (w 0x14b44f64d578c52 0xdf437049ed8c12 0x2f341714d598c56 0x1bcc3404d5b8222) (w 0xb826afc6731abb 0x198c36088c103ee 0xc9c66341f78cba 0xe32663c389027e)) (q (w 0x24ca653c365194e 0xa6c1204d619932 0x358e323835d054e 0x15e26b2c2090445) (w 0x188c6b14cad995a 0xf043e088309ac7 0x2b7425545ff8bfe 0x169432887c19032))))) (q (q (q (q (w 0x359e21085fb102a 0x28fc2fd83bb136d 0x33ec2bd49b7939e 0x326e64d829499f7) (w 0xbba654c0671951 0xbca6b4c36503fe 0x1c7c1548d6b8402 0xf726b6c7790eea)) (q (w 0x17226b7c5c90402 0x32b42e4c4470886 0x35c63118646995b 0x17326b9c293071d) (w 0x13621ecc3d90402 0x188c2eb4d758abe 0x32ee33d8cba9aef 0x35e61de80eb0965))) (q (q (w 0x1b242eb87150bb1 0xcc43584d7b8ce6 0x35fe38586889afb 0x161a6c0c10305c5) (w 0x36162ad8d8388d6 0xfca6c3c7cb10d5 0x41c0a94d8988aa 0x4ac3ef4d8b80fe)) (q (w 0x1c0c35f4d8d824e 0x364630186be9b1f 0x30da35ac5fb0d69 0x18143264c3780a2) (w 0x20044e284c89b27 0x365e32884c89b2b 0x2fe26cacd950aed 0x1dc0a94d998de2)))) (q (q (q (w 0x3676050818e9b37 0x26ca6cfc7010d09 0x1bcc3444da1938a 0x369603983b49b47) (w 0x1f7a6d3c67311fd 0x36a6093812b00ee 0x1f7a6d5c12b02a1 0x13c0a94dad824e)) (q (w 0x19446ca4daf829a 0x1bec5564db1969e 0x36d661f85b49b67 0x1eee38987bb0781) (w 0x3124e8c9d10d6d 0x7c42d94db78122 0x19d43414db98c0e 0x3d408087de9b77))) (q (q (w 0x175c0a385d89b7b 0x36fe3798682828f 0x137a6e0c58f0b61 0x3ec3ef4dc38932) (w 0x44c07f87de9b8b 0x372637e86829b8f 0x372e2fc84630c91 0xcfe19f829d173d)) (q (w 0x37361a98531141d 0x51a5b2cb650aed 0x37226e7c6750b1e 0x1732503c603140e) (w 0xcfc0d94a3b9476 0xcfe33989388367 0x12e26e4c6f70dc5 0x36843a74dd18792))))))))) (q (q (q (q (q (q (q (q (w 0x208641086d09b43 0x26ca6e9cacf095d 0x4346254dd58a6e 0x37160868dc49897) (w 0x141429c84931b29 0xccc650838e9baf 0x2d5c0ff894c9943 0x161a4a6c2f505e2)) (q (w 0x13ac2564dd98906 0x47c26544eb89ce 0x2a2617c8a889bb7 0xb4a6eec30b11d1) (w 0x332c3c84ddf856e 0x378634687ca9997 0x12ea6f1c70d0b05 0x23a26f2c4b90072))) (q (q (w 0x37a648d8de7860e 0x240c6f5c30111d1 0x23ae475813e9bdb 0x32626f7c12d09b9) (w 0x68409f4c998a16 0x37ce4f184ce9be3 0xe9a6fac1c31235 0xd9c4f14df781a6)) (q (w 0x37743424df98a7e 0x37f60d885829bf7 0x37fe1d683ab1bb5 0x2aaa700c6ff1bf9) (w 0x2b241694e038e02 0x381e31586e49c0b 0xa2e372828b032d 0xe9a704c9c516a9)))) (q (q (q (w 0x120c2bf4e0b820e 0x43c1e584c09c1b 0x2eb65d682e69c1f 0x3846069810f074d) (w 0x2caa709c4890b09 0x253c34683671082 0x16042bf819b0df2 0xcc415b83af075a)) (q (w 0x23c0508b629657 0x175a5b1c9431186 0x19e43178e1587c6 0x19e431186de9c2f) (w 0xcc44208b809c33 0x2e061d783ad056e 0x23a270dc67d1971 0xeac2654e1d8112))) (q (q (w 0xadc6f04e1f875a 0x358e33c8d629bc3 0x388600c8011074d 0x1be45784e2388e2) (w 0x389e1e484bc9c4b 0x7d2714c67d09bd 0x6bc0a64e2b84ba 0x38be044814e9c5b)) (q (w 0x388a528c67d14a1 0x34c7054e2388fa 0x38c61f384009c17 0x38ce314856b0dc9) (w 0x1b026a4cd471a91 0x38d6308869b06a2 0x160271bc76703c1 0x38e62ab81ab0906))))) (q (q (q (q (w 0x26e271dc84f0fed 0x14046694e3d8b1e 0x1b0c6ac8b609c7f 0x19cc4a188c30a62) (w 0x278a720c69b0dd6 0xeac08f8b550a7e 0x14c46f24e43875a 0xe9c72189370932)) (q (w 0x3906720894f06ce 0x39164618e111089 0x391e0d28ddd02a5 0x42429884c1005e) (w 0xeac08a8df29c93 0x392444d4df3875a 0xe9c722893b1c82 0x39166f588c09c83))) (q (q (w 0x2bc0344e4986b2 0x1cd409280ed120a 0x31fc11787790e9a 0xbc434a857b065e) (w 0x21044018389071a 0x28fc3db879f13e6 0x2f6c25587eb0fc2 0x250445f83ad0756)) (q (w 0xea400380050006 0xe15b8367075e 0x4b449b853f1be5 0x21fc08080770296) (w 0x66c0d081a31136 0xd9c72489030006 0x19cc6fd40059236 0x182c12040078dd6)))) (q (q (q (w 0x24e4193837d1a36 0x1cac68a89c102be 0x12ac4ed87eb126e 0x684724890301da) (w 0x19cc37580071136 0x230c1d58005129e 0x246c1d483ad1286 0xeb43458840800b)) (q (w 0x88c4744007875e 0x55c1c681fb051e 0x1b0c375894f06ce 0x27040318327000e) (w 0x1e7c3ab872b028a 0x1fac3f081d90f6e 0x68407684af159a 0x1e15b83a9075a))) (q (q (w 0x24da39ac6fd128d 0x23a45fd830b153e 0x1a6c4a787cb0fde 0xeac39a86c30d16) (w 0x226c15b83af075a 0x2a7a39ac947000e 0x1a6c6ac49059bba 0x2fec53983889be7)) (q (w 0x183c0084a7386ce 0x2fe431886330b22 0x1a6c1be86bf0ce2 0x1294539894f0ce6) (w 0x250c1d58905126e 0x129649980071136 0x24dc0968ddd0299 0x1294375894f14e6)))))) (q (q (q (q (q (w 0x1c44d81010756 0x52a252c9330a02 0xe1c3d68be3022a 0x1bac5fc459186ce) (w 0x9fc2c8894f0ce6 0x2d8c44e80bb051e 0x68c2b9887f00ee 0x2d840b68169094a)) (q (w 0x226c0808735064e 0x14047248903000e 0xe9c4a188c3000a 0x251c48d8e411266) (w 0x10cc008400582c2 0x27020b4c5890ab6 0xea41d680ed15be 0x156c5fb8010894b))) (q (q (w 0x240c252889b1c02 0xc9c0d5852b06b2 0x160a252c6ff1286 0x14ac36381ab02d2) (w 0x24ec25286ff1286 0x5847208933000a 0x1648d83a7128e 0x23a20b4c6ff15ed)) (q (w 0x36c1ac8deb135e 0x161d38947000a 0x23a206dc2fd1181 0xe941cf827d1742) (w 0x1c044a188c302d6 0x9f412b44a586a6 0x12940d48b9f073e 0xd4c38089431186)))) (q (q (q (w 0x164a380051bce 0x23a2252c72b1035 0x6bc1cf4591943e 0x137422a84de8e6b) (w 0xc240e2814c90ff 0x241633b84dc913b 0xb8a539c1ad163d 0x1bfc6184adf8606)) (q (w 0x21043c582d296c7 0x2f8e17e82e29743 0xcfa618c7cb0f2d 0x574002433f8dd6) (w 0x12ec21a84bc800b 0x384403f8e469bf7 0x27ea700c947074e 0x15ea720c3a71c22))) (q (q (w 0xf2c26085011812 0x1d5c400814300c6 0x47c6ed87f7138a 0x6847208499126e) (w 0xe9c70883ad0756 0x302649d8e011136 0x1bdc6e4845b0dc1 0x1a34178894f06be)) (q (w 0x1fdc3f787cb0f3e 0x47c4818ddb056e 0x14bc49b80db0022 0x199c337849902de) (w 0xeac25e84c10cc2 0xf2c1d783ad1286 0x38444a58c091236 0x14700889b074e))))) (q (q (q (q (w 0x36e0ae8161128e 0xc0417188c11bed 0x1acc481832711d2 0x34e2604c2b5056e) (w 0x39126e4c9470cee 0xadc3598903064e 0x1f8456e884110c6 0xeb46fbc68d1932)) (q (w 0xed4337850b075e 0x351a700c8c30942 0x6260c486e908a6 0xcc4708cd2d0711) (w 0x38040c4894e9c83 0x144a584d309aa 0x19dc06d89331276 0x12841da8667128e))) (q (q (w 0x13820c4c8c31b92 0x37dc4a744d38aca 0x12841da818909a6 0xeb44618dc90cde) (w 0x24ec2858947075e 0x144a580db1266 0x30244204189926e 0x252c1d783ad0d1a)) (q (w 0x134e56e88630fc2 0x28b206ec0dd13e1 0x2c0a26ac9431186 0x135430688e908f2) (w 0x4433b815f0de6 0x250c06e84d5874e 0x37406b84d481bb 0x142c4a184d3129e)))) (q (q (q (w 0x252c49d8c99126e 0x134c68a40dd9266 0x24ec2858c9901ba 0x37649b894b1266) (w 0x372269c3e71581 0x36c4a381610312 0x387444d40dd800a 0x32643f089c51bfe)) (q (w 0x62457488e88313 0x387c08a8dff1136 0x252c64c87e1138a 0x24ec06d893301ba) (w 0x388a06dc005128e 0x361400840dd9286 0x10c44a1815d074e 0x1bd40d88af10b06))) (q (q (w 0x30641d341898aba 0x246c44e830901a6 0x131c5b7887114e2 0x155c0d8818b126e) (w 0x62e1d683ab0a6e 0x2e0428080dd1655 0x1a34181890301bb 0x37634680dc89ab)) (q (w 0x53406b8d8b074d 0x3744818e0b0362 0x13860c584d589aa 0x246c184870d0d09) (w 0x252c0c4894f09c2 0xc2438686888313 0x138426a891a89c3 0x624339894f0316))))))) (q (q (q (q (q (q (w 0x361c53841899296 0x15744a7818b8d1a 0xadc1d783ad0a6e 0x251c0b0818889ab) (w 0x133a0c4c0db000a 0x13546f6489d823e 0x19dc6ff89369187 0x21b459d89f18d0e)) (q (w 0x1a24386891b14e2 0x37a44618a2d8a6e 0xeac44e48c3945a 0x155c49b489d875a) (w 0x2dbc574c89d145b 0xebc1d682b70cb6 0x196a578c5370d1a 0x1a341d783ad056e))) (q (q (w 0x30a45b78ded1607 0x27c46f589469813 0x226c002894b1812 0x27c64a380db0312) (w 0x37448d870d0b21 0x58446189f11206 0x36c002894b128e 0x1a02002c1891136)) (q (w 0x62637a80dd8ce6 0x251c06d8005129e 0x24dc6f58a9e800b 0x6d60da858681b7) (w 0x230e26c805d09b9 0x1c0d085010005 0x19dc343830b1136 0x1c0448d86ff1276)))) (q (q (q (w 0x280c481400393ae 0xe33b8003000f 0x19dc0018a2f129d 0x19dc24c88c28007) (w 0x24cc00188e893e3 0xcc44e0400393e2 0xcc437b891a953f 0x1cac58189c1129e)) (q (w 0x3b425787eb15ba 0x1a046f683a9075a 0xc4a586770d0e 0x226a001c9f11266) (w 0x1a1c00183a99bba 0x62c68a40038cee 0x14dc1d783ad056e 0xc4748677000e))) (q (q (w 0x246c6f383228007 0xacc11140038006 0x2c0e37e8680800f 0x37ac3434c098cee) (w 0xc604894a9833 0x127c00a4003800a 0x2b0426f84db08a2 0x14402d86770806)) (q (w 0x345609984e29933 0x372633b87090d01 0x137a6eec6030b65 0x19d46834de980b6) (w 0x37b629b8e0c9a0f 0x15fa16ec2dd0b65 0x1a2c3e54df78ab6 0x382e33086809c03))))) (q (q (q (q (w 0x2caa70eca3311d1 0x13545c085010906 0x13563468e1d1206 0x135626a85911235) (w 0xbc43ce8b6f1bfd 0x23a4185889b023e 0x387448182b706ce 0x24dc49d87090d12)) (q (w 0x13dc6f14b2b8006 0x36145fb801509fa 0x2cac48d4de3836e 0x250c26a894b1bc6) (w 0x16002893b0e12 0x1426ac0dd129d 0x253a002c93b0e12 0x390c1d44b2b9abe))) (q (q (w 0x253c6f3891b06ce 0xea634486810ce6 0x378e0028003126e 0x29c26f3c11f0285) (w 0x253c48d8e1d8a7e 0x2d5459e86f30e16 0x1bcc37e894f1296 0xb4a59ec3ad0756)) (q (w 0x2cf46f14e1f81c2 0xe0018937000a 0x2af2002c49918f1 0x378e24c8b3d820a) (w 0x1012711c3710735 0x39161e98e4388da 0x251a723c56714d5 0x29c0cb40038006)))) (q (q (q (w 0x392e15b87ca9c93 0x522726c55714d5 0xf141fe4e4f8256 0x1302729c4771ca3) (w 0x2b9400a4e558792 0x127425d4ae593f2 0x388600a8e209caf 0x388267cc60319f1)) (q (w 0x9f43244e219286 0xfa47298ae49cb3 0x389a572c073025e 0x163c2da4e53893a) (w 0x39762ad85809cb7 0x12ba72fc7071555 0x15447104e059c0a 0x2e02731c55b1cc3))) (q (q (w 0x1fc1fe4e658d1a 0x19f41f385de9ccf 0x39ae0d885809cd3 0x14a438481b10b11) (w 0x227408f8e3a9cdb 0x253c1b38a2d056e 0x37d429b889b0aba 0x39b4293857f0b12)) (q (w 0x1352516c9470e12 0x252c4a3870915e2 0x1c2451685290afe 0x13564a38e6d1136) (w 0x28b628085211ac1 0x28fc51681ab0b11 0x39b444d889d0fde 0x2ba206dc53701b6)))))) (q (q (q (q (q (w 0x246c538886d1676 0x1bfc386894f1296 0x226c29b80db0dea 0x6ac2c040db9cda) (w 0x36c516c529113b 0x36e4a384d51206 0xadc26ac36705e1 0x246c578c11f15d3)) (q (w 0xc04183889b1206 0x253c49b88e90616 0x1f443cf86730cee 0xadc1d783ad0d1a) (w 0x6d62ae81b49ac3 0x252c6face65129d 0x399628085231abe 0x3b44ed8dc9126d))) (q (q (w 0xc1c48d8e651266 0x251c1d5889b11d2 0x37ac0de89030336 0x36c731857f0b0e) (w 0x1c244a38689128e 0x127c46140db928e 0x37ae28c84fe9187 0x251c3848681128d)) (q (w 0x13fc28b894a9cc7 0x1a244818e211ac2 0x36c0018a3308d6 0x253c330865d11d2) (w 0x1c244a38e630ce6 0x11447304003928e 0x36c23b80db0006 0x36e18486888007)))) (q (q (q (w 0xb426b0c33105a1 0x344a710c1d91586 0x12845284d138f3e 0x82c64c85dc9cc3) (w 0x1b5264cc3e70cee 0x163c64c4a27944e 0x306633b8c189cc7 0x252c346850b1701)) (q (w 0x1c2c37e894f1236 0xc49d86811abe 0x1bcc6fa891a9703 0x19dc5c04df58e16) (w 0x32ca5c0cc191206 0x1f44280872b1c3e 0x252c34683311bea 0x1c2c37e894f1236))) (q (q (w 0x2e0449989d71abe 0xeb460c8903056e 0x14fc0c54b81875e 0xc49d83af075a) (w 0x2e0449b8b2b056e 0x212604488488317 0x53c33086631c4e 0x45439383030216)) (q (w 0x2cec6ff84cf1136 0x2ddc538893310da 0x240c6af894f0a7e 0x24ec1d683ab0316) (w 0x62e5c089370006 0x24dc00183a91275 0x62c4a586fd1702 0x246c38585908007))))) (q (q (q (q (w 0x24c06240038006 0x2fb40a0418b8902 0x133e17e86828753 0x30d22c8c3591525) (w 0x192a44dc69b06b2 0x2e063168b2b88da 0x306632684530c89 0x326a6f9c6ed1be5)) (q (w 0x251a45fc941117e 0x14c425c40038006 0x326e1e483fa9283 0x13726fac62d0c89) (w 0x13726ffc49f0ac2 0x38ac2d84e1f893e 0x39963358e2b8b6a 0x394a736c4830809))) (q (q (w 0x1cc0a840f981f2 0x39be3818a929ca7 0x1a6c30186ed0d7d 0x16942808cbe9ce3) (w 0x120c0448404997f 0x39d608582e49ce7 0x39de0f580f705c9 0x53a73cc08902a1)) (q (w 0xcc41c448499092 0x1ee03d83fc9cf7 0xf4a1fec11f14a5 0x39f61fd8d47086e) (w 0x355a73fc0ed13b1 0x355e37c840f08e2 0x1fe2740c9e705e5 0x257400a80110032)))) (q (q (q (w 0x25161bd89449d07 0xa841208b95179a 0xfc46aa4e85855a 0x355633e84db09ba) (w 0x2cbc59185731685 0xb82743c3670d1a 0x2a12744c1eb0582 0xa6c3224a85852e)) (q (w 0x3a2e3638b610c4e 0x3a36103829b044d 0x12de01c84b707a5 0x1032747c6790bad) (w 0x3322748c42d09ce 0x19e42ef4cc98cfa 0xec0fa4e938c46 0x16cc2d882591d2b))) (q (q (w 0x2a4c35f86651d2f 0x89274cc6fd0c06 0x289274dc22904f6 0x33a2512c50b0d1a) (w 0x1c82674c24116c2 0x2f4a74ec0e701de 0x6441c4e9f8a16 0x3a864558011002a)) (q (w 0x271c08f89e705e1 0xc741204ea3938a 0x1b0c35f82611d4b 0x35416d82c69d4f) (w 0x943908e9085b7 0xb4435982d30d62 0x19ec24f8d749d53 0x3aae0958ab69aeb)))))))) (q (q (q (q (q (q (q (w 0x1dd2531c52114c5 0x93c35b4e379c6e 0x273c561833505a2 0x3abe22183de9d5b) (w 0x3ac61b3853f160d 0x3582759c3011165 0x1a626b0c1c9039a 0x1f44594eb58f42)) (q (w 0x71e0278127038e 0xc2471681af02a6 0xcc45278d609c5b 0xc2c4594a4f916e) (w 0x53c04488b29d6f 0x54a75cc0e11d6e 0x22dc1818ebb834a 0x238437588dd1ac2))) (q (q (w 0x2b0c71688bb1d62 0x21cc3ce8b6f0f2e 0x7340e582f30f3e 0x358418188b69d7b) (w 0x1bfc0d888dd02a6 0x1e5c5618ebd119e 0x72c09688cb05e6 0x45471688bb039a)) (q (w 0x71e0708eb9038e 0x1332716c5011429 0x339409f4eb987aa 0x173659a85cc99cb) (w 0x8a242ec11310b9 0x297c2644b358112 0x3af60db8a8894bf 0xbca75fceb30d11)))) (q (q (q (w 0x2e642644ec1823e 0x3b0e24c8e269733 0x3b16311867917f1 0x32e275fcebf11b1) (w 0x1bf475f4cb98b1e 0x1e643684ebf91b2 0xc8a764c3671d8f 0x199c2714ecb9d66)) (q (w 0x3b3e0708ba69d9b 0x1f2a768c7ef1bb5 0x73e0e781cd091a 0x3b02759ceb31851) (w 0x39d2760c1cd0396 0x1b3a73ac6870cc6 0x133a769c68d0a7e 0x45454b4ed58dee))) (q (q (w 0x22cc17b88c70112 0x21cc435879f039e 0x1a3429f836714de 0x72c1818d5f11c2) (w 0x233c76588cb039a 0x73e75f88dd1d66 0x21cc7588d5f11c1 0x3b043ce879f16de)) (q (w 0x232c0e78891023e 0x73e75988cf1d96 0x73c45d82fd1afd 0xbde28589ee839f) (w 0x138a4f7c20719f9 0x12746294a97822a 0x33f60d78e2298a7 0x388e17c833d1d11))))) (q (q (q (q (w 0x22da0e7c1cf11b1 0x35fa6b0c1cf1ac2 0x22cc46c8eb3860e 0x35865618d611176) (w 0x1a02595c6291655 0x22ca75fc6730dee 0x1e5c7604ecb860e 0x3adc46c4ed79ac2)) (q (w 0x3b5e76b8eb79122 0x23840ab870b1175 0x236434386890ce6 0x72c6b087971dae) (w 0x35ea6b0c1cf116e 0x28f47604d7b8c46 0x73c45b81c9151e 0x20d628088349daf))) (q (q (w 0x3b6638181bd1519 0x2240a44edb8a56 0xf5423183fa9dbb 0x3b5c75b4edf8772) (w 0x224275bc8d90d12 0x73439482d5038e 0x1ca60e788b70392 0x1ca43c589c702ad)) (q (w 0x23840e788b70396 0x3adc38086eb1176 0x1ca66b088dd11b2 0x3b0445d84e11121) (w 0xb643c589c702ae 0x12ec470832701c2 0x197433086730d86 0x72c37f85230d02)))) (q (q (q (w 0x231c0e788b70392 0x13866b088dd0e52 0x1a2275bc5310d85 0x358446e87011d96) (w 0x3ade1938eb69d97 0x2ca43cb8ac305a2 0x72c32e867311c2 0x73c45b81c9039a)) (q (w 0x358446e8729118e 0x1ca63408ecb1176 0x3ac2463c667097d 0x47c3cf8df910e6) (w 0x238476588bb1d82 0x358446e87290dd6 0x1e5a270c4e1119e 0x7340e58b291486))) (q (q (w 0x71c0e788b70392 0x1bac47084e11122 0x22ec6b088dd0e52 0x1cac41341c79d96) (w 0x72e18287348393 0x52a0e6c2991561 0x71c46c44e18112 0x1ca62288588838f)) (q (w 0x2d5239ac6930f95 0x22de66084430ca2 0x16220e7c1cf149d 0x2af2527cc491642) (w 0x6840e74b2181c2 0x23841b3889111ba 0x357c18586fd119e 0x22cc19189d71b92)))))) (q (q (q (q (q (w 0x22ea0e3c1c71196 0x10020e3c1c71d66 0x71c45941cf87aa 0x224628587e4838f) (w 0x39820e3c1c711b1 0x114c31a48b38252 0x193245dc6450c9a 0x2b12465c60908fa)) (q (w 0xebc2c648cf86a6 0xebe1d787a28b1b 0x241225bc435096d 0x1bc471a47a38932) (w 0x23763768ec491b3 0x233a470c6731da9 0x19d40a348cf8e0a 0x241633b8a5c828f))) (q (q (w 0x226a503c6fd140d 0x17a4748489b8dda 0x330617f8e7694bb 0x314a6b0c3031ce9) (w 0x143c4db4c53802e 0x31de34d8c76936f 0x214a20cc4191aad 0x42c43448538016)) (q (w 0x2056211881490d3 0x359a668c6fb19a1 0x197c2ef4d578a1e 0xb0c66045db8bb6) (w 0x31de3758c768bbf 0x204a429c07510a5 0xe469e48138a1e 0x21c4454cc18802)))) (q (q (q (w 0x1d44a44d6791f6 0x34457e4e3591f6 0x10d421c817a95fb 0x140c284840c8873) (w 0x164629585909cc3 0x2aca681c0191a05 0x39d6298811113d6 0x1eea73bc1dd05a9)) (q (w 0x1bbc5a047bb838e 0x2b2656482d89d23 0x2aca760c11f1429 0x239a762c69d0a3e) (w 0x1bf43444ecb8602 0x3a02765cecb1dab 0x1a22740c9c7138a 0x12942d44ed78606))) (q (q (w 0x120c2c244a585aa 0x36866d0813e9dc3 0x71c14a88bf0f09 0x182c1ab86c68f0b) (w 0x22fe17f8d8086af 0x2d126c0c1190991 0x26cc263811907ae 0x1ff42a44b45838e)) (q (w 0x44c69745498efa 0x12aa697c4bb0ffb 0x1c843dd840d0a0e 0x2edc2554ee3838e) (w 0x2ede4e78a3f0a1e 0x12ac35980270f25 0x71c4e78a3f095a 0x1c4c3a480f08f27))))) (q (q (q (q (w 0x41c6cd40f1838e 0x3b9631886e89b37 0x3b9e0958127107d 0x3a1e15b83311d0d) (w 0x2d02394c7290b05 0x48c0784ee98dd6 0x1612775c11f0242 0x2c5a23ec47d0a52)) (q (w 0xccc3594b1786f2 0x35ce0ce8d729ddb 0xadc696cd2d070d 0x97c7524eef86ce) (w 0x2a2c0bb8179050e 0x124092425f8326 0x3552092c2f105de 0x5c00685570262))) (q (q (w 0x19f41f38abe9d4b 0x1ee1e5807a957f 0x2a6a778c7c907bd 0x3bce0e385430a8a) (w 0x15da77ac66b097d 0x2be2211c5790846 0x71c3894af9838e 0x260e380088e27)) (q (w 0x235a38bc1c70e2d 0x71c39048d7838e 0x1c660e387188e43 0x1de238fc1c70e3d) (w 0x71c3bd4779838e 0x1dd60e387748ef7 0x1d1a3a2c1c70e89 0x71c1174747838e)))) (q (q (q (w 0x32ae0e38caa845f 0xcea54dc1c71535 0x71c1b7433b838e 0xaa60e382a886df) (w 0x25326b6c1c71ad9 0x71c754494d838e 0x3a760e38e9c9d53 0x25220e3c1c71c6d)) (q (w 0x1bf44b04e3781ea 0x3d408089489def 0x3bee1e584009df3 0x3bf638f876f0405) (w 0x1c7c3bc4eff8b7e 0x1ddc1498a9a9e03 0x3c160768b889e07 0x1cba783c6350c8d))) (q (q (w 0x3ba2784c0690e26 0x13a475a4ee98ce6 0x3ad651f87cb1956 0x3c2e29c85031481) (w 0x3c3633986751329 0x20fa787c11f1b41 0x25ec00c8011002a 0x182423c86429e23)) (q (w 0x1f2c16580f09e27 0x9c2cc80c90096 0x1acc35784c71366 0x273c59d84ad0956) (w 0x3b4c435886d147e 0x14fc24680030d1a 0x3c56390840c8597 0xeec064804b0886))))))) (q (q (q (q (q (q (w 0x131c4d98575004e 0x2cec52584ad0956 0x21ac4368871147e 0x3a8278bc53f091a) (w 0x2d7a78cc5330a3e 0x7fc30c836d1d8e 0x5f40c1817e9d8f 0x98c130817e8307)) (q (w 0x2ef60e98bbc84c3 0xb44169802513a9 0xb3e16785ac93ab 0x1f3a078c0c901e1) (w 0x187a78dc53d0a72 0x4242604f1d84da 0x47c1784f1f8796 0xac447c4f21856e))) (q (q (w 0x1f3c3de83de9e47 0x34561f88d149e4b 0x532793c2730405 0x3440a94f2981ea) (w 0x2be43684f2b82a2 0x3cbe3ab81409e5b 0x1332798c11f1d01 0x1c847784f33823e)) (q (w 0x3cd64d5899c9de3 0x376a79bc1d90b65 0x16c279cc2f30cb2 0x1f2a74ac5b31d2a) (w 0x4040a44f3b892a 0x3cfe09084c89e7b 0x2eca6ccc6791b31 0xc9c1734bb380b6)))) (q (q (q (w 0x12ac0138eea9e83 0x17402c83209e87 0xe406983b29e8b 0x68408f8a7681a7) (w 0x37e42664a778a7e 0x51c4cc4f478a7e 0x3d262fa85f312f6 0x19d42ec82131851)) (q (w 0x23e42fa85f31332 0xacc4444f499e92 0x40c0a44889833a 0xcc479a4f4b8112) (w 0x3cd62f885f7064e 0x3d2a7a6c6410809 0x940ef4f4b85fe 0x92c12885a69e9f))) (q (q (w 0x3d4e16182e09ea3 0x26627aac673145d 0xcbc3bd4f579abe 0x1c244bd4f598652) (w 0x19dc4b68a771eb7 0xa3c7aec6890d0e 0x35b27afcf231256 0x271c5618f619cee)) (q (w 0xca4197811703fe 0x273454a87ad0f5e 0x250c2f3838d1e0a 0x24ac7a4898f051e) (w 0x222407682b71e46 0xc042d98913130a 0x17d42f88f5f042e 0x3472444cf231256))))) (q (q (q (q (w 0x3544bd8cb30342 0x19c44828537058e 0x25b433b84990f46 0x1ed408a811f1496) (w 0x244c79a83871dde 0xa3c2fa823f0bee 0x356791892b06ce 0x257406a83011eb9)) (q (w 0x24ac14783671112 0x3c8c4cc8f571342 0x54c0b982e281ab 0x35840858a110432) (w 0xc2c34386630cc2 0x29c42a28ea8858f 0xadc4a185e70d1a 0x179c37e899c8bcf))) (q (q (w 0x48c4f98ac3139e 0x3bbc3d687af0242 0xb1c4898f35070e 0xa3c191896d06ce) (w 0xc2c3448f231256 0x179e1858ed4858f 0x22264cc80d51156 0x80430b8e9d14b9)) (q (w 0x29bc16986b116fa 0x2b0c4e78b5f0da2 0x1eb43d789c713e6 0x1a341b382b7070e) (w 0x22244ce89058662 0x263c495828f1286 0x2684163895d1e92 0x26647ab80d51156)))) (q (q (q (w 0x40c17242c79e46 0x8640818eba9113 0x198c16389131112 0x354455830b0d0e) (w 0x142c5d840d59332 0xf6c0918b9c8433 0x35606a88f8858f 0xb82444c1a10719)) (q (w 0x17c1f949438cc6 0x261602f8de892f7 0x2e763db828f16b5 0x3c8268ec30b11f1) (w 0x3543224b0d961a 0x1c2c322c5f10be6 0x37a637e86449ac3 0x37e44f388510da9))) (q (q (w 0x3aa629f811f06ce 0x2da275dc30111f1 0x29c425d88710a02 0x24ac343810b0cc2) (w 0x37a43238463133a 0x17c42f980d51ac2 0x2684191896d0a7e 0x27cc5384f239b46)) (q (w 0x257428585751002 0x118c4ce892b1e46 0x3546b08de90c8e 0x25b429f85f10be6) (w 0x17c66d189a10646 0x23e416881d90441 0x3a1c43981fb0e56 0xcc406a8a71056e)))))) (q (q (q (q (q (w 0x24ac191896d0a7e 0x26846f4899d1ac2 0x34742f889131b46 0x55a06ac6451eb6) (w 0x1bcc32245f183f6 0x279c2e38b4291f3 0x3aa429f8df91e8e 0x3d6c68ec11f06ce)) (q (w 0x19d433b898f12da 0x23e44d0868d0d0e 0x26746b0892b0c8a 0x3c8e06a88ab1bd2) (w 0x1a3468e4ebb9d76 0x51c4c780d51156 0x17cc47c89a10bea 0x35844958de9133a))) (q (q (w 0xb6c6018b868be7 0x25b424c8671047e 0xcc410c895d0be6 0x19fc2fb8ebb1226) (w 0x24ac0d0899d1e46 0x26842fa80d51156 0x358432288f91bd2 0x214206ac6451eb6)) (q (w 0x29c411fc9e313ce 0x173a2f9c367023e 0xc9c16945cf9a12 0x17de29f8f328beb) (w 0x77a322c5251441 0x141c67147698ed2 0x22ae2a2840c90a3 0x1aba47cc50f0d5d)))) (q (q (q (w 0x1c82489c68f09ce 0x1dd2495c119023a 0x2a6a4aec0690e66 0x68473d496d8a12) (w 0x26760768ec0931f 0x26863bf87fb0a21 0x3ce2601c449084e 0x338e08f80450086)) (q (w 0x1db22d6c1df0b59 0x35cc0344d098e8e 0x342668482029ac3 0xd8e1b483630ef1) (w 0x80a6f4c48d176d 0xbc2604ebb8eda 0x2cde0878b369e47 0x15e2755c06b1d55))) (q (q (w 0x193c2e54bb99772 0x3cd603e8f3c9e67 0x1c62690c50d1a41 0x8041634f398246) (w 0x494004874c858f 0x27c24380c28013 0x1d360778718824b 0x132a06ac0d51331)) (q (w 0x2666495872107b6 0x12aa57bc70315ed 0x1a265bc3bb196e 0x27c1f94f3d833a) (w 0x11661ff80c308b2 0x1b927a4ceaf098d 0x17f43584f578df2 0x3d761dd84aa9eb7))))) (q (q (q (q (w 0x31f27afc0031de1 0x1b3a7b1c5190a52 0x1c0c2c84f658d16 0x3d9e1b386d08b23) (w 0x2d4a7b4c4270f75 0x132c0a084490046 0x12bc21389b309d6 0x3b827b5c48d095a)) (q (w 0x1e9a7b6c6f90aba 0x1e9e19c822f845e 0x31927b7c5c70da9 0x103266bccd7069e) (w 0x150c2a2868d1bd2 0xcbc0ed82d89ee3 0x3cf60228f3c9ee7 0x3b827adc3331eb5))) (q (q (w 0x6ac7b64f758df2 0x1a6c3768ab29edb 0x17bc2f688409567 0x112c349840c9eef) (w 0x1b4a7bcc6d50da6 0xf027bdc695062a 0x109c28887fb0f7e 0x143c28387ce8783)) (q (w 0x1efe30185b68a23 0x1a5e3ba86971081 0x3da62568f69095d 0xc6627483190fa9) (w 0x1aba04ec2750139 0xbec17442758ca6 0x1f5633285b089d3 0x3a427bec6cb1081)))) (q (q (q (w 0x2bfa748c6790c62 0xafc7be8aff8242 0xdce06a83729efb 0x135a120c0d50481) (w 0x3541b844d781aa 0x2e7e06a8b9e86e3 0x2d825d4c0d51751 0x3545e64b6181aa)) (q (w 0x2c4606a8b10979b 0x284a5c8c0d51721 0x35462b4a1381aa 0x317e06a8c5e98af) (w 0x31aa5a4c0d51691 0x3540084c6b81aa 0x95e06a82568023 0x5214ec0d50539))) (q (q (w 0x35400c401581aa 0x33c606a8cf08033 0x356a67fc0d519fd 0x3546b14d5b81aa) (w 0x349606a8d249ac7 0x3352668c0d519a1 0x3545724cd581aa 0x6ce06a81b295cb)) (q (w 0x3262753c0d51d4d 0x3545424c9981aa 0x3a2e06a8e8a950b 0x3a12731c0d51cc5) (w 0x3546744e8581aa 0x97e06a825e99d3 0x340a67ec0d519f9 0x3545de4d0381aa)))))))))) (q (q (q (q (q (q (w 0x2ef615e884081ab 0x2ef27bfc1271011 0xc5a94bbd8d22 0x3e0e00888429f03) (w 0xcda7c2c3650ef1 0x3dc3ff43378e8a 0x3e2600c88089f0f 0x3e2e23b846b1901)) (q (w 0x284a639c1a918e5 0x2de27c6c34b0e1e 0x3af25bcc3db0402 0xa6c5e64ebd8696) (w 0x31a462b4f8f8452 0x36d27c8c70f0562 0x18ac5884db583d6 0x1bec15886e51946))) (q (q (w 0x547c14ca386f2 0xa8c1b94f838032 0x16ca7c9c39f074a 0x27527cac1e70c0e) (w 0x181c2db4f979d5a 0x353c1734f9983ce 0x16d42db866d0bf2 0xe6a6a7c4ab0772)) (q (w 0x6a47cdc371150a 0xba417181e30582 0x3e7617c88e301c2 0x1f7a552ccd11549) (w 0xe8a668c0110032 0xd441a08373150a 0x2a927c9c6f11f26 0x1bc61a68d270de2)))) (q (q (q (w 0xc1467e81e70451 0x3e7e1a68a88954b 0x381a7d0cd5918d5 0x3e8e5a48e0786fa) (w 0x31aa7d2c37d0481 0xba433181e31be6 0x2a743744fa785c6 0x1de254ec6690582)) (q (w 0x1ada7d4cc8f1942 0x194c1684fab8662 0x225c19886b29f5b 0x547c44faf915e) (w 0x9141c34f898022 0x80a7d8c2d113aa 0xbc417983650b8a 0xcbc3bc4fb3898a))) (q (q (w 0x3b44854fb58652 0x3eb43594fb79146 0x3ee60448c549f5b 0x3eee0ea81d105c9) (w 0x1b92145c37d0515 0x6ac2c24fbd86fa 0x243407688a49f7f 0x4540e784ca9f83)) (q (w 0x19e41be8ee4839f 0x3f0e28f8f109dcb 0x3e8e3768fa319a5 0x13e27e2c1ab1ee9) (w 0xacc1134fc78206 0x142c28785489f93 0x1940a14fcb89ce 0x3d4080883e9f9b))))) (q (q (q (q (w 0xa6c15382409f9f 0x9027e9c2231fa3 0x6bc7c94fd582be 0x3f1e0de8fc69f27) (w 0x2caa7ebc08914f9 0x6947a54fd99fa2 0x193413f8b489e97 0x182423c8f130d82)) (q (w 0x3f4431586489fb7 0x1b0421883451692 0x192634d86090d7e 0x2d827eec37b0649) (w 0x24c062817f0532 0xf4c22c4fdf88f6 0x57412f4fe19906 0x3ec086883884bf))) (q (q (w 0x13be34784ee9fc7 0x1c627f2c07507fd 0x76c1684fe7877a 0xca43bc4fe9865e) (w 0x546684feb93aa 0x362c6d78dac99a3 0x110c2064dad829a 0x15e45c984231256)) (q (w 0xeac29f813901d6 0x65402a81928887 0x3e6e0af8f9a80ab 0x1567cd837100a9) (w 0x2d2a7f6cf9b02f1 0x2625a5c5b3064e 0x5d41cd843d055e 0x3fb67cd83711fda)))) (q (q (q (w 0x30927cfc7071f3d 0x3af2612c5010bf2 0x2a141144ebd8e1e 0x393a711c1eb1c46) (w 0x49c12f4e4f80e2 0x3fbe151837084bf 0x315a0e5c1cb074a 0xd061a88341150a)) (q (w 0x2a1607280eb0e41 0x2d2e1748c3f1695 0x282212fc01704bd 0x162c65b4a098112) (w 0x7e261fc9bb147e 0x315e64180c504b6 0x88a127c24f05a1 0x3c741c34ff18c76))) (q (q (w 0x11c42c24f1d8da2 0x325c1c34ff38e06 0x3fde1588b9e9feb 0x3fe66c886030fa9) (w 0x3c9e5af8f270da9 0x1c643ba836d1ef1 0x3dec014824b0e42 0x3ff62a88ea09ff7)) (q (w 0xb5416984271ff5 0x3fee00182b7095e 0xe8239ac58b0e69 0x110c2634fff9a4a) (w 0x12345b78a4b1366 0x94612883368887 0x1acc357831504ee 0x1a3428589b114aa)))))) (q (q (q (q (q (w 0x286e3758a1a866f 0x2fa2800c2431535 0x13c09a41e783ce 0x400e174822501a2) (w 0x40167e88e35044d 0x401e46d815f01ae 0x264804c0871f91 0x401c0ba8179087a)) (q (w 0xa0c1408194887b 0x49c0958948a017 0x21c45388336a01b 0x26cc3f78b6f139e) (w 0x38456843378a7e 0x403e17082e303b2 0x359c0ce8c0f0711 0x2f3414d822700c6))) (q (q (w 0xf4a607c8db064e 0x1741ff84398872 0x10f406881351c6a 0x26bc801900703c6) (w 0x6ac08a8483181e 0x130c2538fc7115a 0x2f32801c3670b26 0x34406b82e32016)) (q (w 0x400c02d81350586 0x6ac45685f30a6e 0x35e26188db1f8e 0xd2c4d78aa91fd9) (w 0x285c46d8f90826b 0xcdc4be80d7125a 0x189c2ec40d7822a 0x3e4628c884a9553)))) (q (q (q (w 0x303c1418281032d 0x40127f6c8db179a 0x400e46d815f02ba 0xba411280fb1c69) (w 0x10e42005005935e 0x3ec71a89491e8a 0xa1c1bf82c105c6 0x6ac80181910326)) (q (w 0x1b242c984a7135e 0x17cc29b8fed0702 0x6ac7e388ad023e 0x3f9c257428786ce) (w 0xf6c3e58a85057e 0xdfe51f848d0b16 0x26441048aa11291 0x2dbc3e784cb06fe))) (q (q (w 0x1e5c3ce88131ee2 0x26bc14381fb05ea 0x14dc2a185451fda 0x3f1c456811f0be6) (w 0x1a34001848d0356 0x40c717428786ce 0x25f419b811f115a 0x25f206bc0d7050e)) (q (w 0x22b408f83371d7a 0x236c0d481350206 0x3e4206bc0d7125a 0x1be47ba847d0832) (w 0x9045ca8944826b 0x3b943188d04850f 0x4d24a2c2070cf2 0x164c682c1ab0aba))))) (q (q (w 0x3af606b89a50d52 0x12342578bed13b1 0x12141528c9297db 0x17c1dc84009e8b) (w 0x3ec1068bed1c6a 0x22b4174900501c2 0xabc4454fe7935e 0x7a47c789ae9fdb)) (q (w 0x3e3e46d8089201a 0x204c3da8ca11535 0x1d443aa8361139e 0x7ec0a189c92007) (w 0x99c74d822100c6 0x10058536 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,139102651064525),(3,761199607497760904),(4,6287759922768338561930628631150596),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,8117414159882596286597),(42,4503172833692137689321152686850183),(55,13288743047),(61,959381083127947397),(70,45199187730642313031073838268944547844),(78,1216014784571498502),(85,113260906021007),(88,564564738657337358001124933777),(101,155035032051733),(102,155037179535383),(103,130869245464505973024653331),(105,7342691439533838475398),(106,1040433780048076967),(107,2765542882517062526590829687797468937390301236),(109,140754200043673),(110,17181958393),(111,968371786755506323),(120,19949194593124084025966596),(124,125908376821907),(146,792721505079328903),(154,77078319276463826516295840),(163,1121527164602957921),(171,1396185707835727910),(177,1126021967399051411),(180,1139548161390158005),(193,1004423675800354956),(196,17114800353),(197,923334691372802184),(217,1153027619828285585),(218,1153061707440586897),(220,936832844864536709),(227,32040223829836485148057604),(228,2941237),(229,633883637721715633571864248473),(230,7674633757517434462344),(231,12618455734966553337938),(239,1315079681447600132),(240,1315106069726666756),(243,1139536614974136489),(247,101167217877125),(250,810742502202318980),(251,633901773785923822537653264552),(252,1026919682631049348),(257,1324114368627269638),(261,9076838540037124849798),(262,126455515504774),(268,4612122914324849532953),(279,1427699359885410348),(282,9445804942310728138925),(285,12950091770787864870978),(287,14130777969297078075414),(288,102266259734690),(295,11363685274753373192237),(296,32947139582506186584784942),(299,77380587498732848208527522),(303,8191345248616261517459),(304,1067474069577007252),(312,170427658133519),(314,1711436585126035507),(316,128452426897000134244352014),(323,9408686253839297642658),(325,9445881505701805949078),(334,869296994543485073),(340,1787965337627713540),(355,13209409045030117236743),(357,2576175537922770207514964557209624),(359,881445952805698018997334089749),(365,102266997989525),(366,8707894651363075236021),(379,12544348973408069525524),(396,15053110685878018875453),(397,126035017979635242799349786),(399,5111711971772919535662975979520140),(400,76774980764684476340158606),(401,16711868600),(411,314474552821496187610827489302),(413,37480611392548597437677612),(415,1148557009912316094),(416,633901772974109457857230741666),(427,1153060607593193645),(430,1148553160883421371),(433,14905541226988472623148),(439,38085074315869460290191404),(440,106115691282594),(441,1148524020670759074),(443,314466089898014508338383159316),(447,567658952857828562033776332665772524978201),(467,80273342496835),(468,1535741218305245192),(471,216060880781411),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459212463857246212),(480,37480390189264943884836868),(483,112713230590085),(489,1026937276964839556),(492,13208337187768711634951),(494,1468220762757849094),(495,1468229558850871302),(505,1035945575865442438),(510,101710664564759),(516,184724061036560),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,1148556458747240655),(525,986377388634980484),(526,119860593524899),(529,1585320401457225760),(540,68916594024833607231815812),(542,41209881417951803077068273592359354500),(545,8701468188776658409987367395074069),(556,569517103277352646072343863432),(559,131401304367238),(574,1153045214564819104),(587,15052948535398095282194),(594,257522057164172478927826354196),(600,309521885785468468857410125844),(603,125359158239381),(615,1153058410314866869),(616,311992929939422362203222278210),(617,127008023093384),(618,1396185707835703318),(619,9445746390018014355616),(621,122060220711062),(624,761196308224721044),(628,7121289988698641997972),(629,1531276106215890964),(631,126035128804232467466305562),(636,828755250907390100),(637,1121489226686472340),(648,119688268305299409180672066),(669,119688342092277903713206338),(676,311992929976338370547801489474),(677,136900540309652),(710,222108194734179),(712,139103590686901),(726,7221260808527771840269031099957252),(740,13208337187768711651407),(742,257522661627167870579594543126),(743,11474370266987869290534),(745,1400667318371532822),(746,26297162157932335048474646),(749,130857387475110),(751,1031423831812808851),(755,139104932405401),(760,1396207702229131317),(761,4686035996358532931609),(762,1387212592636117012),(763,12618144956902162350105),(767,4021840609817492029444),(768,1639378441399271468),(777,1135037413527748780),(782,1648386740300070990),(783,1648378493358686254),(784,1648386740299874350),(794,1144045712428351662),(802,1013428127954239648),(804,77380661434337276867190946),(813,1927607717301207090),(843,8377615646859404097766704512614444),(844,14905536733288342437946),(850,9076816018191502762162),(851,1144052860663341242),(853,1022576255403432186992226877477),(858,114852565098902885036040252),(876,1144031964371361887),(882,1153061708313116862),(883,108313439240333),(888,9408978994412817653929),(905,1751936540138848260),(906,1121523314164293758),(907,1769950938648330244),(908,1787965337157812228),(909,1387212594783625241),(910,124824616366432827151122451),(911,1823994134176776196),(912,1842008532686258180),(913,7748447747163028619411),(914,15385147558008749203476),(915,136905707921561),(916,1153045214430617760),(917,3547445),(918,9408965512754617868478),(921,3252489),(922,126035202631746106753171506),(923,3350793),(924,3318029),(925,3318031),(926,3350799),(927,3481873),(928,3547409),(929,126033542186047456325828627),(930,1751958533056086060),(931,1769972931565568044),(933,3350805),(934,119989023840511190087385094),(937,3449113),(938,3514649),(939,3547417),(940,3186971),(941,3219739),(944,3318043),(945,3350811),(947,3252517),(948,1819482839713095684),(949,3350821),(952,124825649438156246720233486),(953,124826092160020613624643610),(954,1783483730447679532),(955,32039854998555396720312336),(956,1819512527466643500),(957,1842030525603495980),(958,14499618272979467206722),(959,14794766178158820032578),(962,143615855595693014157250052100),(964,11252991316006586122306),(966,1873533183275270176),(967,11400650838089163833364),(969,38091780385586974664184160368549709326000882597894),(970,7748766872050519959116362566647870),(972,3137847),(975,3547447),(976,14942340130748496445506),(977,1121518367436087446),(978,208915598762076),(979,37480611406061045989883948),(980,120960709206197),(981,80273342496875),(987,3547457),(988,3252549),(989,30225949706249592599789572),(990,3252551),(991,139103590449316),(992,1607835650211070020),(994,3252585),(995,3285319),(997,1878068121400131634),(998,1896082519909613618),(999,14610298737421724516418),(1000,1945622115810689074),(1001,14757962780698666025018),(1002,138004548853956),(1003,127008492937429),(1007,92368775725188),(1009,1878051627853299732),(1010,4612100396326377136148),(1012,1400652473018236948),(1014,1108007568553975958),(1016,2398355979149968146454),(1018,257522661221316976362240917526),(1020,954843394345042004),(1022,7859209291242790887558),(1023,864771401797632064),(1026,2892057),(1027,29319845686888028522807328),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1033,15385147564608570695757),(1034,37783433336941040001228877),(1035,3481957),(1038,3383655),(1040,1616862093402554430),(1041,3481959),(1045,1035908187637710950),(1050,1531345382561980498),(1052,684627416702812184),(1055,1008886589873487968),(1056,1860053722890649650),(1057,810728206269186100),(1058,9335065928322052685958),(1059,125908377272456),(1060,68915560935102387431063700),(1061,136354073264332),(1062,125909181988997),(1063,238048428572694),(1064,1531292598890307652),(1065,8523422683936004055175),(1066,828761848245551251),(1067,8449437547607555735699),(1069,15790975927630359339028),(1070,7859141737249454235781),(1075,3137877),(1076,66498779207020608142491780),(1083,4685896380921659506710),(1087,1108003719927685270),(1088,170436315299862),(1092,11806353092076257017881),(1096,4612122914324513988628),(1101,140204712960181),(1102,123709958095056),(1109,1010197459362780703868869771330),(1113,127008022667411),(1115,7748752081750438496603893685411872),(1117,9445877009802451091630),(1119,846776247694729369),(1120,846777897163571333),(1121,1108007568822427783),(1122,126035128867289459990429732),(1123,1130524467044843668),(1125,1153060607928934576),(1127,16980222145),(1131,262468981064678267941168398340),(1132,1148557008569901229),(1134,140204712976574),(1136,140204444229813),(1141,27808430103891370167156756),(1148,14020088513050138288205),(1154,314474552710761668426827472944),(1161,1711436585126060123),(1166,8458220421365709078737456965787716),(1173,15089828501747556081668),(1178,15384967400829514850324),(1180,9445881522749001416894),(1182,7121289990348714803263),(1183,1720444883154198590),(1184,139102516822212),(1185,1112492474403037348),(1186,1148544913472086185),(1188,136349240836228),(1190,51509735027119074808493877274062405636),(1192,16980336855),(1198,262460819450183652363227676676),(1206,17614238568165740802326436309092384812),(1213,1035945575865442471),(1218,1108003719927357575),(1223,96718677692073663508422681),(1228,8296352310013454361379438493581316),(1230,3468402264857574285337),(1232,307041169819187842248950251586),(1236,12618036870511105556559),(1237,1139548160517644476),(1238,309514329740841444447195701270),(1239,846777897163497605),(1240,1720444885033271358),(1241,1540282755446382614),(1242,779213455983067284),(1243,1878069770868924493),(1244,125909249728676),(1245,3416421),(1246,28412966809682178847457288),(1247,1144045712428294318),(1248,1387155418501259289),(1249,140202162667727),(1250,3383639),(1251,3383607),(1252,2287567419519688425480),(1253,2287634973514098982932),(1254,3136225744846726570006),(1255,3416445),(1256,37782916796576829731733536),(1257,37783433323428041827393568),(1258,6247229765882061438279230744051718),(1259,17181909207),(1260,1261055726567235604),(1261,3210116313278843133972),(1262,1265563178176757782),(1263,170432557203478),(1264,1589840493758890006),(1265,1544804497485185046),(1266,1013432525396541492),(1267,1540282755446104086),(1268,1445708812874547232),(1269,138003474981012),(1270,1153061709319676109),(1271,1108012515215138985),(1272,1121518367436087431),(1273,3383679),(1274,3137917),(1275,954847243776589908),(1276,123709488226454),(1277,117112082432133),(1278,117112082702469),(1279,12416393280),(1280,1148557009912430812),(1281,136905707921577),(1282,1157564209166024768),(1283,1139547610292125880),(1284,1013411082570768534),(1285,869295893421146248),(1286,13208364209916567396422),(1287,1148557007965921468),(1288,990909030104211609),(1289,9445602263833815302304),(1290,3468402264857574031380),(1291,136350247157824),(1292,1445724207111176252),(1293,1148557009912299708),(1294,1157562001888608320),(1295,140754200043689),(1296,1013430876867526816),(1297,29319919505397767626555414),(1298,38388006954232195318456352),(1299,38387453493361538668937248),(1300,140204713124024),(1301,12416622745),(1302,123709957996749),(1303,140204713124086),(1304,3121461),(1305,140754199945385),(1306,136904298635433),(1307,7932847631706153353351),(1308,141295700901952),(1309,12654934865557425012774),(1310,2548021),(1311,3416405),(1312,29319919527918515347783700),(1313,1878030185027371028),(1314,29319919527919614859722784),(1315,1589840494832894014),(1316,1108012517094514854),(1317,3514721),(1318,114362363879557),(1319,792359005102975345869925654588),(1320,127008023134358),(1321,12415664152),(1322,1720444885033402462),(1323,1927609368179343420),(1324,3449173),(1325,1535756613347213332),(1326,15053034108739421585474),(1327,115465033918161135642271766),(1328,136904701288617),(1329,123709354033357),(1330,869294245496037512),(1331,1720444885033402430),(1332,12416393268),(1333,14899929223),(1334,1153061709319864508),(1335,1720444884831944769),(1336,1720444885033271361),(1337,84122707067025),(1338,1148557008301686972),(1339,4685909891719199326233),(1340,38387453479834795660148768),(1341,38387896273750158727315488),(1342,101165338640520),(1343,2629943),(1344,855768601864618126),(1345,1112492474403037332),(1346,15089819494548301324294),(1347,120960574922900),(1348,9445602263833614033056),(1349,999883789940473998),(1350,140752589652128),(1351,1387155418031357977),(1352,136905774579798),(1353,1153060608197492924),(1354,4685765756189017423904),(1355,9076798001593970114583),(1356,9371635122109512581172),(1357,262470492037476332793191841836),(1358,631423777164660392066855305378),(1359,11363757346092111798297),(1360,103366442524819),(1361,959370087072440467),(1362,567034875600269069930292519048),(1363,968383332164452484),(1364,1108012517094187174),(1365,9445872513898734166197),(1366,9445881489759491457177),(1367,1153060609606778941),(1368,7674638264415596716168),(1369,140204712886453),(1370,14429888659),(1371,84122707067016),(1372,84122639433780),(1373,101165338525719),(1374,139102516822164),(1375,127008694296791),(1376,13758939272),(1377,3416373),(1378,140754468577468),(1379,18135842874288826065534996),(1380,1535760461839237140),(1381,25692699239112873404039188),(1382,3136315825087020564500),(1383,12581165904211053658180),(1384,257522057164249056065618214932),(1385,135254360342663),(1386,14295867539),(1387,945853788350218387),(1388,3137857),(1389,1391648023012311072),(1390,3514709),(1391,9187325324955051303060),(1392,1153058410314768553),(1393,101166412488840),(1394,1031448024155627655),(1395,92369245610068),(1396,1396185707835727894),(1397,1153045214095081632),(1398,38388006895683750760792096),(1399,4685909893919564873760),(1400,11437553330685716373529),(1401,136904701649080),(1402,1040432680804884615),(1403,139104999973045),(1404,314470321470415540720478142508),(1405,1153052360450875589),(1406,1108003719121903763),(1407,170430141284371),(1408,1720506457818644542),(1409,16980582646),(1410,1153060606787821737),(1411,115465033918152339079282710),(1412,84122774044758),(1413,869295894495019144),(1414,26296534932603932594405401),(1415,227052506890262),(1416,106115557081250),(1417,1391681012522254396),(1418,9076816019291618558130),(1419,9445881521099733999809),(1420,14295867540),(1421,1387154318989631508),(1422,227806659927586938473215590408),(1423,720660063086346385),(1424,139102516822037),(1425,38388006873149807557754918),(1426,37783433282889047305846804),(1427,9187433413538822389784),(1428,1396185707835703334),(1429,140754602811568),(1430,1445673074249859080),(1431,4685765761686709780512),(1432,38388006873149807692054560),(1433,828750302635163781),(1434,828759099802157209),(1435,125908847075461),(1436,274854729019115366590001463342),(1437,3449175),(1438,139102516822169),(1439,1724930340168548422),(1440,9445881522749001547998),(1441,4686022485557972975654),(1442,31240779577655527425639675988981227375052806209540),(1443,1711498158918287452),(1444,1139514621721690274),(1445,940903647649279007271142006906),(1446,1878069772278267964),(1447,37783433305411993916112928),(1448,169328817643556),(1449,262473514794756239832709087236),(1450,12618144956902162448454),(1451,170428463259667),(1452,1139536614974398660),(1453,1441221704109391904),(1454,1139536614974398628),(1455,170428463489062),(1456,139100905914530),(1457,1139548161390158012),(1458,38387896215219308503482400),(1459,77682671420237203461447816),(1460,1932097572764876880),(1461,1724931989905834064),(1462,3121495),(1463,3514711),(1464,2810167),(1465,3210102802481169088534),(1466,1720513054888411198),(1467,38388006895679902000398401),(1468,33249297426088229769232391),(1469,17181909223),(1470,1711437685778513980),(1471,1387199398496583700),(1472,140751381332143),(1473,29319919527907518889558048),(1474,1540282755446382662),(1475,4686035995257544867872),(1476,19647332235247982129446932),(1477,1531277205727518788),(1478,140753461969069),(1479,1544788004811014176),(1480,9445868003702574022860),(1481,12987079838376621940768),(1482,1148555905367113890),(1483,37783433354935644885319712),(1484,3468379744108309430294),(1485,3468379737511440990233),(1486,1950155953953841184),(1487,1153027619828400290),(1488,36875853429412795251048468),(1489,1585381974309830688),(1490,3121493),(1491,567044848352607465658708041748),(1492,9445868003702573760684),(1493,999903583431557270),(1494,940889140318006132845229064284),(1495,136905707823257),(1496,4612100396326712680473),(1497,828754151395762311),(1498,130855843790957),(1499,15385147574503101579341),(1500,106394253839212728713723936),(1501,1531305793096949828),(1502,1860055372158091323),(1503,2810165),(1504,140204712845505),(1505,58035080926042198874169369),(1506,6789217068524942598277),(1507,37783433354950489835978772),(1508,940942028867007175288410374204),(1509,19647332181193240051105812),(1510,103915996954786),(1511,1153045214430601376),(1512,1711436584052219964),(1513,15385147558010427047996),(1514,141303955308668),(1515,1126021967399051474),(1516,140202498285778),(1517,38386973855493775927328800),(1518,2531609),(1519,828761849185280148),(1520,11363577184513824161817),(1521,9187347846801680384148),(1522,1860056471401144358),(1523,1126004373065261234),(1524,1139536614974136484),(1525,1720444882952634419),(1526,3210116312179331506196),(1527,15385021453372368724036),(1528,1157562005512503348),(1529,27808503967428858670661652),(1530,27808430166941764950343700),(1531,1153060607928934560),(1532,9445881522749001547966),(1533,12618144956902162473030),(1534,170437120409622),(1535,9445854497299322282048),(1536,1153045213625295008),(1537,2515281263158860604197090915557442),(1538,117112081981461),(1539,1157564209166614592),(1540,16980582615),(1541,1855536379099578400),(1542,1540278906014556182),(1543,41209901700364126811832778222477713430),(1544,19647258394216945212899336),(1545,101165808427141),(1546,10330415389651463372805),(1547,990895282853150867),(1548,140753327743152),(1549,990912327162527892),(1550,140754199847065),(1551,101165338640532),(1552,1531305793096949842),(1553,19647332235247982129479712),(1554,4807478276998608022239750069190676),(1555,16711999672),(1556,16711950520),(1557,846777897163456665),(1558,126035018155287723565793317),(1559,13208765030283403345958),(1560,1400686560898859058),(1561,846777897163235461),(1562,1153060609606852796),(1563,1108012517093875847),(1564,1873567272162672702),(1565,9445881518900173889726),(1566,1022420481855627428),(1567,126034354081518715711144013),(1568,140753462108336),(1569,1148548762367180966),(1570,127008761372838),(1571,936845490254913671),(1572,140753327890608),(1573,1031425481885761669),(1574,13208364209916567396390),(1575,127007552766087),(1576,8301827554674377588872),(1577,959367887847751827),(1578,15101116552),(1579,564563528698373956861389054088),(1580,1139534415078768788),(1581,15369781453),(1582,1153045214430232671),(1583,1139516821281816738),(1584,1108016365720871110),(1585,959382179284066437),(1586,77380661402821425928437922),(1587,93701196901652660139024406),(1588,9445602261634590810272),(1589,77380661402821424854696098),(1590,9408956492909435797708),(1591,1153060607593251003),(1592,1116992223390515332),(1593,10805051408),(1594,120960574963893),(1595,1148557009912176828),(1596,139102516822221),(1597,136354408882380),(1598,981897982156210240),(1599,1720545490481061935),(1600,1144034165945630846),(1601,936845490254913669),(1602,1148524020469465248),(1603,7637744768020833730696),(1604,6494033124651959386247),(1605,12987070831176964505632),(1606,118211393142934),(1607,1711436584052072507),(1608,9408965508355497582782),(1609,1117007068609527953),(1610,136353871487108),(1611,1720444884831576111),(1612,1121523315976626344),(1613,125908377272518),(1614,1148557009711120606),(1615,170427591024662),(1616,114859759342597481028755488),(1617,1148539963723554978),(1618,13208337187768711176199),(1619,886461786031288140784654999584),(1620,10330559504839539302405),(1621,6896281739058667973788143892611076),(1622,886471457437845056170932953120),(1623,170430946590742),(1624,1153061707843240112),(1625,120960709206164),(1626,210015244607582),(1627,881516070503235683983752314957),(1628,1108016365720871127),(1629,140203236540631),(1630,108864805675144),(1631,7221171720673890716718013046562884),(1632,1026937276561793160),(1633,11806488233050628382752),(1634,108312969494662),(1635,53174799354273754854976322392851423254),(1636,127008023158934),(1637,1391629878721429524),(1638,68916594074378699415814276),(1639,1720444884026376251),(1640,119860593524904),(1641,140204712886460),(1642,8043748802220791185540),(1643,77380661402821426129911970),(1644,269902968788186869195566759980),(1645,1837529677708247086),(1646,140204712566957),(1647,981902380337037398),(1648,1148554258851471495),(1649,12618969110132251762695),(1650,19647332235236435579551764),(1651,139104865722574),(1652,9335115471767049961634),(1653,1117010918779699332),(1654,1720506457818873950),(1655,7674638251220450508936),(1656,633901773749043862782241898658),(1657,127008023117960),(1658,16644784337),(1659,9445872512799088427196),(1660,1153060608197230779),(1661,1585320401323024416),(1662,58337607600936672474448025),(1663,77380587633839737786450082),(1664,38388006895683750760775712),(1665,981897982156251301),(1666,1148556460089442529),(1667,1148554809681100897),(1668,32040297616812779986280454),(1669,77380661402821424921804962),(1670,122408425186410819356295234),(1671,135255434059942),(1672,17114800343),(1673,1400689310483333182),(1674,9076838537839242788999),(1675,139104932700341),(1676,1004420928095387712),(1677,1148557009912430780),(1678,38387896242242555199627289),(1679,12987070831177568526368),(1680,12987070831176427241489),(1681,12986944723789791100945),(1682,106115355779234),(1683,103366442524835),(1684,74357461301979076122427542),(1685,106115221594275),(1686,2398355985747843350550),(1687,66498779337645340180627590),(1688,118211795656837),(1689,114362967720069),(1690,9127469125),(1691,127008492937366),(1692,135254360342735),(1693,114362498031751),(1694,1026937276561686660),(1695,1860056471401144342),(1696,45641635600347819841929248),(1697,1589821251701473300),(1698,15436906723),(1699,13960265861),(1700,1026937277233332422),(1701,227053312196630),(1702,959382182505652371),(1703,63145226386079993468115362949943173202),(1704,13208945174268498190374),(1705,1153060609606459485),(1706,8523395679379461947524),(1707,37782769240641937435402317),(1708,1153061709118619823),(1709,7859141737249454276770),(1710,17114800374),(1711,2089209),(1712,6491024725156535597150564115333124),(1713,77077728904088974469177506),(1714,8523188488507969568903),(1715,16644120592),(1716,1396172513696170031),(1717,1396172512689307655),(1718,421967749342159459622477478531062644752388),(1719,7261909808262209505806627541467175),(1720,1148547662855405744),(1721,11806208974138261053457),(1722,140202431144134),(1723,1148553160413692102),(1724,12544240884268098854917),(1725,140204444541154),(1726,14020088513050138124341),(1727,16711688376),(1728,12617996332616565071891),(1729,1153045214564835488),(1730,140752589545632),(1731,1724945734069534770),(1732,1035950524204638342),(1733,828761847977156741),(1734,92369245626500),(1735,1139548160517742812),(1736,1153060609606852828),(1737,1153047412648550576),(1738,29319919527919614859411478),(1739,1540298698834763798),(1740,9408979019154983493822),(1741,6789217058628868120709),(1742,7010550965915685666961),(1743,1139547611432755384),(1744,28412966877236173258014740),(1745,17114800312),(1746,7785255666367503343748),(1747,136905774923902),(1748,756688860172394633),(1749,828750302635163783),(1750,6789217063027384459412),(1751,828750302635262087),(1752,309514329740872988338164072470),(1753,1148524020201029785),(1754,8449491592453157101716),(1755,7674638263316085088392),(1756,125909249466541),(1757,140754200355000),(1758,92369245610118),(1759,140204444663992),(1760,129757876101316),(1761,1108003720128938134),(1762,99517077823622),(1763,959366237707739270),(1764,16711950551),(1765,1153052358302605393),(1766,140204712829121),(1767,1121527164602982497),(1768,125908847075538),(1769,267426484283635822124312592404),(1770,1540353673946374166),(1771,4612122917624860639254),(1772,140752589668512),(1773,1540278906820018201),(1774,139103590695076),(1775,169328817643540),(1776,15385156583352496177205),(1777,139102651064473),(1778,120960574963845),(1779,1261055726567235592),(1780,15385147574503235821645),(1781,9224385468831423414426),(1782,140752589652063),(1783,1108007568553951385),(1784,10330613566177009647636),(1785,140204713099439),(1786,1153051260871901359),(1787,1153045214430625999),(1788,12655038445049581412374),(1789,117112082899092),(1790,1153045214564941977),(1791,135254628819094),(1792,1878139039900123186),(1793,9335178538107838931125),(1794,25692699239116721896177684),(1795,140754602934447),(1796,15237582615368918777926),(1797,17181909203),(1798,140752589668572),(1799,14765695109),(1800,2398355985747843219478),(1801,9445746397716004733073),(1802,1108016365720846543),(1803,140203236540623),(1804,1153061709118496990),(1805,130857387704535),(1806,14093884498192760496193),(1807,1108007568822427798),(1808,1878091758349754418),(1809,69218124444911820720062600),(1810,140202833739929),(1811,125908377288852),(1812,1040449725517054102),(1813,8449626707038980866180),(1814,8153884266779054882836),(1815,828755250437603476),(1816,127008023019656),(1817,140754602811582),(1818,136349240860804),(1819,1116976830227726468),(1820,15101296855),(1821,188570405322774),(1822,127008962683044),(1823,140204712624221),(1824,37781330218939061262090262),(1825,13893140616),(1826,8412670174545702879364),(1827,14430101639),(1828,8191286718314249896071),(1829,1878068121400131637),(1830,15101255815),(1831,6789163015433339699335),(1832,1031438677636071560),(1833,828750302635278471),(1834,125908847075476),(1835,120960574455955),(1836,9445804952206936891567),(1837,127008962543780),(1838,1013430876397756576),(1839,9335178524913699397813),(1840,123314344747336099095494722),(1841,1121523316177952936),(1842,8449559153044570308740),(1843,936857587298803845),(1844,130857387614374),(1845,1013431976714698905),(1846,15101100168),(1847,1139536614907412668),(1848,140204712960220),(1849,123708212846745),(1850,140754468642997),(1851,11363649242107861958661),(1852,828755250907390102),(1853,11806479192865823432736),(1854,1067478470241157318),(1855,10330568541177731350553),(1856,1860038328989302806),(1857,981901280825409620),(1858,1148517422661386385),(1859,4686035998006323879974),(1860,8449455565305607004329),(1861,77380587570814084632092834),(1862,1040432680737775752),(1863,1148548762367180998),(1864,9408979015306290380975),(1865,140203236311206),(1866,8707894651362471149736),(1867,8707894651363075195048),(1868,9335174023513095176360),(1869,828758550046343304),(1870,15089819494550180372486),(1871,15385147560759206117436),(1872,981897982155882520),(1873,1860038328989499417),(1874,127008694263955),(1875,77380587633858430155210914),(1876,4685968444013389815833),(1877,84122572824711),(1878,15385147558008279416877),(1879,1468229559052197894),(1880,115465033918153988346748950),(1881,16711688361),(1882,20941183859800062961673525163811383460534279850194700551110660),(1883,1153060609606721597),(1884,1540340480276619286),(1885,1765467132109578246),(1886,2765598689323941551820388253589045853523976244),(1887,17114800321),(1888,3468402264857574055956),(1889,125908511531156),(1890,140754468692149),(1891,572024229797994543),(1892,1400689311288770625),(1893,1139547607808778304),(1894,9261373532570748764310),(1895,567044848352715553701045698645),(1896,1873545279245434905),(1897,14093884498193632993367),(1898,16980582584),(1899,140754199945369),(1900,139103322210457),(1901,16980385945),(1902,6789163015433339715732),(1903,5436399685),(1904,1153045214564941984),(1905,3791296842547965798877896812522907600360095748),(1906,1148555359436914863),(1907,1008890439305035872),(1908,1148557009912447198),(1909,3210030734989714432004),(1910,14020088513049064382509),(1911,4685765761686911189014),(1912,30830486412040401280090116),(1913,2576128491667288936085707345477676),(1914,1022438075987951764),(1915,1157562007659970644),(1916,136349710721158),(1917,117111277027461),(1918,30830043577577798159613956),(1919,274854425459296709797646221316),(1920,262463237744553761983627837444),(1921,17614096561584327188230061121174118446),(1922,210469454010749894714980565017),(1923,76775497444674020832575662),(1924,2435051291319650533380),(1925,29319808824936074953621524),(1926,136905774579814),(1927,3468379745756368805908),(1928,1008926177124515936),(1929,140754468847821),(1930,262470492037476332790507159556),(1931,63639366426696328461942222926344003650),(1932,1139532215585275928),(1933,119687567288493311217205314),(1934,63478060952964682481413056266532012092),(1935,120960574496901),(1936,1396163717401845785),(1937,990909025943101573),(1938,262474119257666047147430658054),(1939,7748648080280028711807097214771206),(1940,828750302635278483),(1941,828750302635253896),(1942,63473212966837899439544735333379162156),(1943,1950072384023330824),(1944,1860038328989302809),(1945,13208422760010325221414),(1946,6789163015433339715717),(1947,129757741858853),(1948,14647106643978392584196),(1949,15385134050510213890067),(1950,79791723824976111685672964),(1951,1540282755446358035),(1952,815249400095998013),(1953,6896247072506069346554818867683349),(1954,9150598465595194359953),(1955,4685909891719535009814),(1956,846849518089057877544720277510),(1957,99517144965270),(1958,141300398956680),(1959,1315079681447600149),(1960,13134550210374361653293),(1961,846777897163456659),(1962,17114833145),(1963,1148548761964495038),(1964,15089914069593136472110),(1965,14020088513049668362285),(1966,12544240884268099321933),(1967,3763487110841554223108),(1968,231997674965759239698600960165566782870690562478080018),(1969,1013431426019229760),(1970,1720513054888542302),(1971,1720444884832075841),(1972,6896266878942124250284575321800708),(1973,465562775817001839479646700767038520082452),(1974,17114603740),(1975,115457101710114251841454119),(1976,8458775002182810373307018299220034),(1977,11363649248705133256724),(1978,1148541614937571488),(1979,227056332455986),(1980,8276168942867201469388755357417534),(1981,1720444882952626235),(1982,1022632168886658640546066219027),(1983,9297848146914723266684),(1984,32040223973969267557703684),(1985,981897982156111924),(1986,14905446628856175214636),(1987,58035117751989548841205824),(1988,1135026966690889852),(1989,1144038015041675390),(1990,8301904129064598519968),(1991,9150413822408518738071),(1992,1117016417478754508),(1993,77078355922229801415622809),(1994,125909249401001),(1995,567642165837511892590060612415715140583430),(1996,125907236135081),(1997,477901681466855204862901354651),(1998,76773910835517651571163157),(1999,9335065917328211648672),(2000,77380661420849020724936866),(2001,9408979010358152175778),(2002,1148522920823586978),(2003,42540468506031001307075497059574628500),(2004,8195034411023809472904516616962080),(2005,14020088505352482988085),(2006,114859316620739711664037924),(2007,940910598825037211316523638808),(2008,435612606965043340591911241923478046261254),(2009,6288274915799536943713570078998534),(2010,14905446628856040955950),(2011,8264952076524132671509),(2012,123708347064473),(2013,101167217795220),(2014,1153061708313116847),(2015,1153045214564942032),(2016,8412526029114077519893),(2017,9335061429123425075296),(2018,140202833854684),(2019,1013411083376205977),(2020,828755251309977736),(2021,311998672742916423160309596226),(2022,10330320810210796642311),(2023,1008890439170834528),(2024,102266461036706),(2025,6862949995027451101320),(2026,95669055668379),(2027,101166412406934),(2028,9445881497456207012002),(2029,9445872513897727434914),(2030,9408965480865357775002),(2031,5131994385304842168997379719700616),(2032,38219929798108381484187811714356617352),(2033,815235105438089240),(2034,936857587298934919),(2035,2765605495635954845436299021243772968343609376),(2036,11363649248705133297709),(2037,4505169775593531819315434637428174333562470406),(2038,1116998822339616784),(2039,869299743322611874),(2040,9482702907117525041288),(2041,9335065933273747808416),(2042,945882908765622169971961856047),(2043,1153027619828342946),(2044,1153060608197492932),(2045,285877396580008239671250844096035306747626001069654022),(2046,8302039249149590962200),(2047,77378373754336014845100192),(2048,428359293447726618612752400430),(2049,210280582729694382096980798765504970966260611604135968),(2050,75701998615294735706185844726758111578343869995991361584938295318),(2052,101166412513425),(2054,136349710737540),(2055,31240590312500690178255667498307960900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721028,get4 s2721028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec1ea8a3b1bb5 0x303a803c2271a7a 0x18c10881432006 0xa6c80281e9200e) (w 0x99c2c9848d094e 0x26442c588db179a 0x375c46d8bcd128a 0x6846ca853d0a6e)) (q (w 0x38d2607c50b091a 0xa9c174822901a2 0x61421e500383c6 0x38d410880d1051a) (w 0x40144c8858b200e 0xdf44a2862b0536 0x12342539003050e 0x26bc08a859311b6))) (q (q (w 0x375c29b853d181e 0x3e3c45681a11b2a 0x4544be850b091a 0xa8c14b8286830b) (w 0xd2c1bc81a90736 0xc0c2843d925a 0x2bd4638418591b6 0x78c15382e91fce)) (q (w 0x2bd64d788db050e 0x31c614d8205044d 0x2a844a48e3515ea 0x47c0d08c0f135e) (w 0x25f40018f4b115a 0x236c75e843d030a 0x403206bc0d7134a 0x61645681b11b16)))) (q (q (q (w 0x2a6c1b282910715 0x202c40087b7177a 0x118c243857b1116 0x1a742ad8cf68717) (w 0x22b40c28a08887b 0x2bd62ad884a830b 0x2bdc381843d1dc1 0x10f60d589a306b2)) (q (w 0x3fca607c3bb1341 0x3845fa4cf78ab6 0x10f6295843c9d7b 0x40327c7c9a312fa) (w 0x3f9e1ac8f4b135e 0x26ca7f9c5631095 0x381a801c53f1bf2 0x36541ac82870a6e))) (q (q (w 0x12343768cdd1aa6 0x1a6c45681a111b6 0x47c80189a5200b 0x268c7c78fe7115a) (w 0x25f450b8f9ea00f 0x21c45ba4f9f925a 0x26cc6ca8b6f1aa6 0x2a2429f835f0336)) (q (w 0xac438289a5073a 0x24b41a6848d0de2 0x22b2544c9a31f3e 0x401c544811f1fce) (w 0x359a06bc0d71346 0x2dd603189c9033a 0xd9c4d2855d1ead 0x7ec142828116ea))))) (q (q (q (q (w 0x2f3414d82290442 0x1444a44b7591b6 0x3f4407d82290442 0x2dd474482e9135e) (w 0x7ac46d8fc7115a 0xa1413f821e96eb 0xdf44a486e900fa 0x2dbc7b5421f9c9e)) (q (w 0x1e5c3ce8a3f0eaa 0x25f45ba89869c9f 0x3aee1d78eba96eb 0x25f45ba811f0309) (w 0x212c1e28db4830b 0x69410f856b0ac6 0x236c1748bcd0bbe 0x40c17286690cc6))) (q (q (w 0xdf454e421f83d6 0xb945e683550cc6 0x3654070853705d2 0x87c45681a117ea) (w 0x236c2468337134a 0x22b210fc50b03d6 0x87c08a811f1e96 0x61606b8987030a)) (q (w 0x26bc46d8e351c45 0x7ac1a582e901f6 0x1b60368c88843f 0x24b406b821f130d) (w 0x393c1784185830a 0x22b472f892d06ce 0x40c15a8669134a 0xba41708a7501c2)))) (q (q (q (w 0x36421aac52b06b2 0xad41704a758e06 0x7ac0018354953b 0x30aa1aac9a3130e) (w 0x26925bac1eb06b2 0x268c4c390031136 0x30ac10f892c9857 0x87e4c3835512fa)) (q (w 0x22b21aacbe90481 0x268c10f811f16ea 0x35e06b8987030a 0x2d247448c3d06a9) (w 0x616112822904f6 0xfea10fc1eb0112 0xee41ea880b1746 0x27d453843558eae))) (q (q (w 0x2dd65e6828693eb 0x26a420682c70e41 0x1f403888089747 0x40c5e682e89857) (w 0x397e38c8f1a9913 0xfcc722c40f1c89 0x34f4113805f1d13 0xb945e681e90536)) (q (w 0x2245718103117e 0x198c33a868916ce 0x129c5d780890cbe 0x16a245fc0d70986) (w 0x2b8c0c247c18f82 0x1f3442f418583d6 0x3d2e0fd82248f9b 0x195e3f58657109d)))))) (q (q (q (q (q (w 0x376c427c04d1de1 0x20443cf89c505ea 0xbc27abc11f1036 0x3cf46ed4f9f8f2e) (w 0x1d545b7813f0282 0xeec3e04f3d823e 0x1c6420685111f8f 0x401e07280eb150a)) (q (w 0x502797cf2f0fed 0x8043fa500b80c6 0x361c66747f587b6 0x35a667c695057a) (w 0xef448e4d879852 0x29c4225886b1de2 0x112e29f850b16ee 0x36ec225870b1131))) (q (q (w 0xb2c0918121114e 0x323c3c9444b8a16 0x1a34538886b139e 0x22643858a328f27) (w 0x48c22586190f26 0xcdc29f82cb0242 0x229406b8003091a 0x22fc45188af0a16)) (q (w 0x368c45842cb9b0e 0x22fc06b82cb0897 0xd6454186868597 0x11b47f2479381c2) (w 0x3a847f1891d87ca 0x345c7628a8307a6 0xd644d786fd0d0e 0x2b82808c4a71fcb)))) (q (q (q (w 0xb2a809c6730dd6 0xb2e06b88bf2022 0xba416081e30481 0x40565e6901185c6) (w 0x3dc417287971101 0x1fd48038a8503b2 0x150c2a2848d0b16 0x2206070811f10ee)) (q (w 0x220480bcc2712ed 0x121c558488192fe 0x66c0ce8885010e 0x143c77950198536) (w 0x33945fa832b0666 0x406624682672032 0x1c8479e879d16ad 0x1f8415a86aaa037))) (q (q (w 0x12bc5688dd3201e 0x1034399901b077a 0x403e246850f0a22 0x67444282b30249) (w 0x1d48078bf50336 0x40544d780fb107e 0x162c3fa9019179a 0x15144688c2712ee)) (q (w 0x12341b388770a86 0x25d4440811f2006 0x47c1b3900312fe 0x23443858ff6824b) (w 0x264a440c1251246 0x36ec5d481fb1aa2 0x262438582b11616 0x3fde0ec82249aa3))))) (q (q (q (q (w 0x202403a8a651aa1 0x24bc1a589af1542 0x26cc3f98823066e 0x47c09288810a7e) (w 0xb2c6c380d70006 0x1b6152806c824b 0x36fa152cda31301 0x1fd2440c9951e1a)) (q (w 0x3c6c54d871906c2 0x354629e85fd0bf6 0x36fe4e2881d1745 0x1adc4e888591aae) (w 0x355e2c5850b091a 0xba454d81d91f8d 0x355c193832b0666 0x365429e8dd71aa2))) (q (q (w 0x35462c5848d0a16 0x1fd438f8769200d 0x162c6a8822b06ca 0x375c07580e501c2) (w 0x12342858d950a7a 0x50a3b4c11f0342 0x309c4404d5199c6 0x49415280030ed2)) (q (w 0x1da606b8d870596 0x4943b48da31315 0x80451d476981ae 0x288a440c99907b6) (w 0x368c4d34a3b87ae 0x35c09287691aaf 0x3f1e2858bf48ed3 0x405408680fb1011)))) (q (q (q (w 0x264c7928945007e 0xd8434c500791be 0x401c1ed837f2036 0xef43e787a10e6e) (w 0x2fd45f685091cc2 0x1d447e38989134e 0x276c29b853d0a72 0x6843b48f0f1be2)) (q (w 0x4941528003091a 0xb2c08f80d71b0e 0x24c41a58f9c86ff 0x299402a47699b46) (w 0x26bc550880d00ea 0x24c4471834b0352 0x142c08f8a150a6e 0x361c152837f0ed2))) (q (q (w 0x368c16580d7024a 0x23844d342a581ae 0x4941bf82a5125e 0x47c801412581ae) (w 0xeec2168dd2854b 0x123480b858b1342 0x3f221bfc9750d52 0x221417a808703f6)) (q (w 0x2fd43f5819d0f3e 0x15142a1837f095a 0x123408f836710ee 0x684787437f8006) (w 0x1e4c1bf853f085b 0x2a0c5ea8ae086ff 0x1da635480e106b2 0xafc38e836102b5))))))) (q (q (q (q (q (q (w 0x203401f87192036 0x1cdc1ac89af1542 0xef47308f1b0ec6 0x3c2c29e874f0a12) (w 0x3c3c6f88bf517da 0x260408f81a10ed2 0xc246837f1316 0x384612437fa026)) (q (w 0x162c3608e0303b2 0x25dc32e89431506 0x248c6dd8683069a 0x1a0a38ec975140a) (w 0x1da63808e030cba 0x47c50a85011d96 0xe724d0c53f0f26 0x250c15881e306e2))) (q (q (w 0x24c451c834d0d06 0xdfc38e89a111c6 0xb2c09286a92026 0x49606b848d1b0e) (w 0x273c25680e11695 0x14fc4d8886b147e 0x142c24683670d1a 0x7ac45788a30896)) (q (w 0x198c34342cb9852 0x2a721bfc1eb05ca 0x7ec10282f3179a 0x43441f8075044a) (w 0x234408f8e4f01f6 0x2232225c0e10006 0x3f1c6ab471d810e 0x112c0d0811f2006)))) (q (q (q (w 0x7ac2c9848d0596 0xb2e1bf80e11852 0x1d404080fb1071 0xdfc44988991c46) (w 0x20407d883e8897 0x23444918e2300ea 0x2a8403a88089343 0x24bc1a58e23135e)) (q (w 0x1c72532c50b11be 0x24bc6ca8e23033e 0x123419b853f11be 0x67c447471d823e) (w 0x388c0318087163a 0x1c746d188e31262 0x112c4d08a65023e 0x30a41bf80e10596))) (q (q (w 0x49406b88bf091a 0xdfe37f86888597 0x112e41c8fe310ad 0x1c7641f80fb10ad) (w 0x3eec6da88570761 0x400c07d880c9343 0x2a843ff4a65823e 0x1da6280876906b2)) (q (w 0x6a54ec34d1ea5 0x2c760cf83591542 0x14fc4988a9d1019 0x1da408f8b1d1b2a) (w 0x112c38e89a114ca 0x1d4040808706fe 0x7ac16581852026 0x22fc06b848d024a))))) (q (q (q (q (w 0x496093884281af 0x210a165c1d91e95 0x13ec795812b0202 0x1c7604481b11412) (w 0x12aa3b4cabb066d 0x2fc434448bf959e 0x242c3b489151343 0x245c48a80890e3a)) (q (w 0x30a448a471d81ae 0xcdc4d0476981ae 0x242c48b811f122a 0x35c38e88970ed2) (w 0x1c762c58880866f 0x35c19b8ed51229 0xcde65f84aa81af 0x1da608f90031201))) (q (q (w 0x2b4425780210751 0x1ccc542901b077a 0x162c2878511081a 0xea6246811f0fea) (w 0x17ec4f98bbd1e59 0x12ac45f87e10bfa 0x406a440c68d0b16 0xef42068737150a)) (q (w 0x15141d488810776 0x47c3fa88770a86 0xea624688ad06ce 0x904425862d1881) (w 0x1a7c34e86091fa2 0x2c1446d86c30d8e 0x14ac39bc7030906 0xc1d489a306b2)))) (q (q (q (w 0xc0453482f9125a 0x1ab42d643a981ae 0x7f46a545ad8666 0x1b4478e861f0f5a) (w 0x1346ed46ad86ce 0x21b43cf8b3b05ea 0x16b4356888190e6 0x3940758a851eae)) (q (w 0xd9c43b8545091a 0xf7a2d6c68d023e 0x27140a08ddb19c6 0x1fac3f0879f0eae) (w 0x151424685ad095e 0x16b608f836710ee 0xbd436882730c3d 0x12a479e879d10e2))) (q (q (w 0x1ef441d85ad077a 0x10343d087330ece 0x1234346850f0a22 0xd9c43b85430a8a) (w 0xd6439b45ad823e 0x22b428085ad1346 0xc0417c892d0752 0x16b600180d714d2)) (q (w 0x3bb413985fb1de5 0xbd436886af191e 0x2b743cf89f310c6 0x1a341b387eb0fc2) (w 0xf5410985da8e67 0x2dbc2fc8ddb0c8e 0xbd43cb879d118a 0x187c19981fd03be)))))) (q (q (q (q (q (w 0x47c36886ad0c2a 0x20ec440868d06ce 0x10343d0876b150a 0x12ac2568d790776) (w 0x1514001848d0e66 0x24b41b388770a86 0x29a4456811f05f2 0x84e06b83011322)) (q (w 0x16b4109843d1345 0x35c18083a90906 0xea667181408427 0xc044be8213130d) (w 0x1aa4682421381ae 0x16b618089a512fa 0x16b44d1869b15ed 0x84c18089a512fa))) (q (q (w 0x195c2d4421381ae 0x7f43b845ad8956 0x200454d809b0522 0x121c2bd832b1116) (w 0x16646b184630716 0x32ba04dc8db0bf2 0x26c46285a70f2e 0xa1c12181df0b5a)) (q (w 0x26447ab8945179a 0x1c6441d871d0c3a 0x3c6c20687a10ece 0x26944c388db0006) (w 0x3ac0728dd72006 0x365429e85371f8e 0x68408f848d0a16 0x29a445682f9125a)))) (q (q (q (w 0x26e10980d70602 0xeec3cb8caf117d 0x123404d88130bf6 0x261c53488ad023e) (w 0x84c28580d70602 0x21943db8d728137 0x17f44e886b70eee 0x14f46eb8a9b0666)) (q (w 0x47c246850b1b2a 0x218c35741df8342 0x22fc56e864f0717 0x16662fd83bb0956) (w 0x26c1b0836503bd 0x166417c892d0006 0x22b44c382130a16 0x123406b8a690602))) (q (q (w 0x26c80289a28137 0x24b41099003134a 0x29a4456811f05f2 0x227204dc0d70602) (w 0x77e24185370a02 0x25f2109cbd91095 0x1a0efc30103be 0x26422d3c88b1ace)) (q (w 0x67466345ad8bb6 0xbc40fd82b50b4e 0x1d5c3cf87b705ea 0xa3c6b382228c3b) (w 0x187e1c48387033a 0x77c2f98f6d1349 0x22b417c892d0a02 0x2eb20efc30112fa))))) (q (q (q (q (w 0x187a32bc2b50ca6 0xbc40fd82b51e82 0x187e3db879f05ea 0x187c3f588651a9d) (w 0x18743f546ad83d6 0x123435680e1095a 0xbe449681eb023e 0x212a30ec301115a)) (q (w 0x11f437285190c52 0x3d1223ec6f91eea 0x2f3414382e70586 0x222c6b38485039a) (w 0x11f20e6c1ab11b6 0x6ac4d2835f0a6e 0x10c38f473392fa 0x6741798fa90286))) (q (q (w 0x1d5c4e781cd0cae 0x39407587b70f3e 0x28543fb87ef01c2 0xd944d287331366) (w 0x25f40ef861d06ce 0x24b40f5811f0006 0x73618088ad05f2 0x6847e380e10d59)) (q (w 0x77e285811f091a 0x32846718d6d1de1 0x218c0a18ddb0cae 0x1edc3cf8757138a) (w 0x47c3f587e115ba 0x19b47a089d08c3b 0x2d4c2da84210852 0xd9430e84ab0772)))) (q (q (q (w 0x3ac29e81df06c2 0x3f1c6ca80e101ca 0x7340d0850b1bae 0xbe44968003091a) (w 0x164c18088ad023e 0x16444d141cd83d6 0x38d420141df92fa 0x15ec1e683d508c6)) (q (w 0x1fdc40585b51bb6 0xb9c30f866d0586 0x3af40d081eb023e 0x268c24683591c7e) (w 0x77c80189a50342 0x1ba22c8c8ad023e 0x2f64425856b0c66 0x2aca30ec6630cde))) (q (q (w 0x1ae430e461f8a02 0x2d745f485b3050e 0xb9c331866d1272 0x1a6c46d80e106b2) (w 0x276c1aa88ea850f 0x365429b82871be2 0x26942c8835f0c3e 0x268c0ef90030342)) (q (w 0x47c04d81eb039a 0xbe4180892d115a 0x26e06b8a69091a 0x6ac0e6c7091bb1) (w 0x26c4858537122a 0xa1e6af891883bf 0x29a444b81df0be6 0x35c48a83071202)))))))) (q (q (q (q (q (q (q (w 0x37b443b41df8136 0x14ac34086731232 0x245437f8897023e 0x35c53481df122e) (w 0x24620efc09b1216 0x24040ef83670312 0x242c06b8915060e 0x1c242c141df8136)) (q (w 0x14ac70643558356 0x245a30ec6ff0b23 0x187e339850b145e 0x24040ef90031232) (w 0x29a444b811f060e 0x195e04d891501ae 0x1c6438e8d07121d 0x24542cc8f1b081a))) (q (q (w 0x14f429b90031232 0x3ac0728d950a72 0x12340d0811f1f8e 0x319c776894c8d5b) (w 0x1fac56e879f10c6 0x1c766858c6a8d73 0x1ae425583b91f32 0x1bcc683890f0fea)) (q (w 0x3f1c07586ad121a 0x246433988b90006 0x195c6ca85372006 0x24040d0811f091a) (w 0x29a444b8915060e 0x1ab60ef809b01ae 0x22e45b0860b1a35 0xcfc1be8c6b06fa)))) (q (q (q (w 0x14dc35689170dd6 0x22e424686571b2a 0x400c48c86730342 0x47c183890103be) (w 0x245406b8a69112e 0x37cc5b046578136 0x1de45bc871e8d5b 0x1b9448782430c2a)) (q (w 0x3ac3798d0718ca 0xcfc48b8fc701ca 0xd9430f8d950a6e 0x19cc32b835f06c2) (w 0x77c80181a11232 0x225c183811f1202 0x29a404d89151172 0x26e246800301ae))) (q (q (w 0x2dbc41188710f29 0x151430b84c70fe6 0x14a47c840d787ae 0x77c1bd8fd883bf) (w 0x15740d58f7508fa 0xf142db447d91b6 0x1564425461f8c0a 0x15ac7f946578a9e)) (q (w 0x89c14086e48d73 0xd145a48fd10c56 0x3f42140c2ff1f4e 0x38d4202434586f6) (w 0x3b144d78aa119ea 0x1cde0708a148e67 0x1b04693860b06e1 0xac432e834d073a))))) (q (q (q (q (w 0x1dc618086871d96 0x2c441a7862b1751 0x90406a8aa88f2b 0x1ab633986ac9077) (w 0x220628b85271f05 0x1b041cf861106e1 0xd060db8341113b 0x1f2c25782cd0b51)) (q (w 0x2b32166ca3f1376 0x266452e494d83ba 0x1aac4d982bb0a8a 0x374c3f787e103ba) (w 0x123416684af15a2 0x1aae076858b0d1a 0x31c20080811c69 0x251c265899907aa))) (q (q (w 0x168c6be4a65915a 0x1cac4e78a9d85b2 0x2ace19887f70fde 0x2acc4d98a651155) (w 0x141c35583b9077a 0x22b40768bb10962 0x26c1988947091a 0xe480646ab8d1a)) (q (w 0x6c47398a0902a6 0x2aee3558a658112 0x24ac567c8ab1689 0x12c4568850703ba) (w 0x282445680ed1762 0xb343f7881f194a 0x26c1988947091a 0x4542c589a50d1a)))) (q (q (q (w 0x2acc2838ace859b 0x3b45d8811d1256 0xef41dd8e73115a 0x123455d82cd0772) (w 0x269434689470136 0x3cac01c83b2859b 0x6c47dc8e7302a6 0x1147924ab38112)) (q (w 0x5044d984cb0a8a 0x2aee24687510fde 0x2b0c4e78a9d1269 0x2ec425885071576) (w 0x2acc45684b181da 0xcc446d8947091a 0x47c4564a9d8d1a 0x214c54e81151412))) (q (q (w 0x26c16482cd1322 0xb3637c89a5130e 0xbc2504c3691fe9 0xadc1b383d50ba6) (w 0x1aac2584a9d9f72 0x251c2468a9d115a 0x12c6346809b0662 0xadc1dc80e11c09)) (q (w 0x1aae73981bd09c2 0x123425881150622 0x269419883810592 0x261c166809b0df2) (w 0x2b744318faa859b 0xb3616689a28963 0x2aec4d989991155 0x28f479048ab891a)))))) (q (q (q (q (q (w 0x3dfa4ccc3671382 0x113c1f94a3d8256 0x176a54ec401080a 0x1c241664ab38c2a) (w 0x47c7278f20859b 0x2b3e02e88089577 0x2b460f683cd0b6d 0x1640538e510029)) (q (w 0xb4a57bc9491c6a 0x2b0c7cb4b0593ce 0x323c1b281c6963b 0x273c75682f105a2) (w 0x1fdc3f7879f0e56 0x3ec20e3c2b70662 0x3e5a5a2c7b70e56 0x2d2e3fb87ef0e56))) (q (q (w 0xb4c2c682c71d39 0x37a44118b6f0f42 0x150c5618f710f96 0x1e5c3cd879d0a8a) (w 0x1a341b382f110ee 0x163615b8331091a 0x16345aec6f91349 0x26c4a38593022a)) (q (w 0x22b25bcc2cd1346 0x12342c6811f0d56 0x26c19889470b26 0xb365bc82cd1346) (w 0x27143aa8add1ed5 0x2704355c78b0f22 0xb361668b5c96f3 0x2d76795812b1019)))) (q (q (q (w 0x2de6076811f16f1 0x16d2166c7090599 0x2eb60f683cd0cbe 0x2ef609581271019) (w 0x3a7c16885a31f55 0x142c1988ac3139e 0x13472f45a3856e 0x1fbc17984cb1366)) (q (w 0x39c07785a30f2e 0x123408a82b70fca 0x2fa62858331128e 0x1f74612c1a308d1) (w 0x14e474e85770aea 0x12345d182c71352 0x213a652c0ef01ce 0x132c4d982f30892))) (q (q (w 0x3abc2ba484f891a 0x1f24657cf1b170a 0x213c0918e9d0e32 0x207c07380ef194a) (w 0x1f943cb87ef1006 0x261c2cc82b70b46 0x142c1988947091a 0xb344be809b1346)) (q (w 0x73e1e681ce997f 0x3bc80681c700fa 0xcc424681150fca 0x164c10c88ad0a16) (w 0x109425884aa998f 0x22455b44b18842 0x32fc66387e501c2 0x864198850b115a))))) (q (q (q (q (w 0xb3404d89a312fa 0x2df45b689b2997f 0x1e5c710822896db 0x1f477782f1051e) (w 0x260441f82b706ce 0x2db629f8b6c998f 0x39c4274d058a16 0x200c40f87e5194a)) (q (w 0x7415b87970fde 0x262c40685990b46 0x142c198848d1a0a 0x1bcc0958127198e) (w 0xc185809b0662 0xadc4274cc7822a 0x32fc1668cc6909f 0x342e1858fd6998f))) (q (q (w 0x1f2c168859b0d61 0x1f922cdcac3139e 0xcc4044814f01c2 0x27d45be4d4f8616) (w 0x353c04d49f58a7e 0x342c65f4d4f8a16 0x20846264cc7998e 0x31362248fca9043)) (q (w 0x3c844d98ddb06ce 0x27043c589c7138a 0x24ec4518bb1023e 0x26c19882cd091a) (w 0x1bcc4584d63998e 0x168c4358e1d1b0f 0x864452809b0432 0x32fc04d8cc71ac6)))) (q (q (q (w 0x33040808ace998f 0x129c044854b01a2 0x32fc1858cc71fae 0x2b0c7b98a9a959f) (w 0x11246b1c36106ca 0x27345fa8751084e 0x39fc5f689db1e1e 0x3c2c4c4894b023e)) (q (w 0x68404d848d01da 0x331c4bf8acf115e 0x19cc5d74427859a 0x4542c68981159f) (w 0xb4a663c09b0b26 0x331c7db88a30d56 0x164c65f82c9022a 0xadc0018331084e))) (q (q (w 0x1aaa663c09b059a 0x3edc45182d3023e 0xb2415b8cc71a16 0x109c2c98cbf059a) (w 0x331e001809b0662 0x3a6c31d8dcf0419 0x1f40f68229044a 0xc2c0958127101a)) (q (w 0x37b613d820c9ba7 0x374a701c229044a 0x341465f8427159e 0x26c08a8cc70662) (w 0xcc465f8d051b0e 0x45404d8cc70432 0x374e5a288729a0b 0x400c1b38e1d0092))))))) (q (q (q (q (q (q (w 0x1f9407382b71d0e 0x361c710c50b0662 0x331c10c8d051a9e 0x164c65f809b0006) (w 0x2b3c4d34cc7884e 0xc2c7eb81152006 0x331c166897f197e 0x14240148b52959f)) (q (w 0x1aac5fa853d151e 0x47c6d08bed1e16 0x2b3c45780ed0342 0x164c663897f1296) (w 0xb3404d848d084e 0xa8c1cb8054859b 0xbcc1658a8e80ab 0x3b44a38e4f0d56))) (q (q (w 0x3e6c0bd42cb856e 0x24b21cbc2a3072e 0x2a6a213c2cd0e1e 0x109a355c50f0a0e) (w 0x1c2c49144278e12 0x109e166842712fa 0x2b3e547859d095d 0x1acc4d883271279)) (q (w 0x273c4388a53127b 0x66c3f78b6f01da 0x36544d98a150562 0x24b4246868d0a7e) (w 0x26925a9c9a30a16 0x24b408a8b530df6 0x32fe04d8427059a 0x24f21b7c26f06dd)))) (q (q (q (w 0x1f8456e89f310c6 0x123476e80e1095a 0x14fc15881bb0d1a 0x1bec4d1850b134a) (w 0x109c65f8a53115a 0x2d4a49ec2cd125a 0x24f437d89a5023e 0xb34496809b084e)) (q (w 0x3840cd84fa927b 0x142c2468a151b2a 0x3f5c44c4b538a7e 0x22645a98a53022a) (w 0x24c429f899d1262 0x24bc285893d0136 0x24f43798427059a 0x1e5a166c93d0e16))) (q (q (w 0x12342c682f10b36 0xd9c15b868d0662 0x3ee426b8e72884f 0x25f40de82cd0906) (w 0xdec5d541bd915a 0x12342cc8be88b1b 0x73a2cdc50b0136 0x2242cd8987038e)) (q (w 0x123408a900d003a 0x73e4d1809b0a16 0x1c5c38c87c3195d 0x207c652884f0246) (w 0x16643cb87ef1006 0x3bc073848d0b46 0x1666198850b0fca 0xcc43f280e1156d))))) (q (q (q (q (w 0x2244d1850b0136 0x3d242ba41cf839e 0x22b40e781bc8b37 0x14dc2f941bd925a) (w 0x2ec428081ab1dc2 0x25f20e7c09b134a 0xb344be81cf08fa 0x86449681bd1346)) (q (w 0x268c04d892d037a 0x294c46d8b9e837b 0x6f416682b10702 0x15d430a8dca839f) (w 0x1a3429f8ed30d5e 0xac438d8c84927b 0x1f2c5678986933b 0x1fbc302872b147e))) (q (q (w 0x156c4d9884b0fee 0x3b424685370aa2 0x2f1a55bc11f056e 0x3b455b8ee10a02) (w 0x17e44d2868d0386 0xac4624847d091a 0x2ade23c864c88fb 0x1fac39581a91339)) (q (w 0x2b74431893d134a 0x1f844f98a3f1006 0x142c24680ed095a 0xac44d1847d12fa) (w 0x26c0e781bd059a 0x73e5968388837b 0x3a8223ec30b1851 0x161c2c485510a52)))) (q (q (q (w 0x26762418d85127b 0x38b2213c11f084d 0x47c2c385890a6e 0x26c4ce80ed0906) (w 0x26760de847d059a 0x376c4d98c4d0959 0x1e2c3c889c515ba 0x26760d5899c959f)) (q (w 0x1f8a596cbdd1381 0x37625a9c7970a02 0x12345674bab8356 0x16644514acf823e) (w 0xc0de82cd183a 0x307445145998136 0x319c3e68fae978f 0x2c743b687971f66))) (q (q (w 0x26cc1ed85370e2e 0xb2424681c70996 0x1f9407780e7056e 0x181c32641c78662) (w 0x21d463584870566 0x66c0d185370516 0x3294258857b0aea 0x2d2c58e8803103e)) (q (w 0x19cc0e381150246 0x224c45288a71162 0x38843f280e7183a 0x12345e3850b056e) (w 0xcc400181bd059a 0x35ea0e3c5990136 0x307445288b10b1e 0x16640e38bc71c42)))))) (q (q (q (q (q (w 0x26c00181bd059a 0x109c56789c0838f 0x26c19881c701da 0x1a220e3c003133a) (w 0x6f4166842794a6 0xcd41b744b1838e 0x1e7c42d8f2105e6 0x28543f58add0a7e)) (q (w 0x12c4076811f095a 0x71c49182b70a16 0x71e4ce809b091a 0x6f41668c1d115d) (w 0x14e46b144b1838e 0x27343a883bb0892 0x39fc5f689db1e1e 0x26c076894b023e))) (q (q (w 0x25fc49784b10342 0x25b22ccc99d038e 0x14e4197832906ca 0x2de44e68bf50892) (w 0x166408f89db1e1e 0x24bc25880ed0342 0x26740e3897f1296 0x8820e3c09b091a)) (q (w 0xe92258c1d103a6 0x1d3c1938e7f0336 0x3b424688411742 0xb3450f4599856e) (w 0x22920dec1bd038e 0x307445841c7983a 0xf6c1eb8f14859b 0x25b61ea8ab28f9b)))) (q (q (q (w 0x17c1ff815f0871 0x8945b086411fa2 0x17c221cce9b0452 0xa9c3c58227138e) (w 0x10e40ec81f905aa 0x3cd407080f51292 0x400c08a81a51dba 0x26c16484a7056e)) (q (w 0x164c04488db037a 0x24b221cca6512fa 0x6f421c85f18e0a 0x25f4801892c8873) (w 0x26765328705022a 0xb547b48029095d 0x16b2567cac3147e 0x7ec1ea86150b8e))) (q (q (w 0xbbc2d6cbfb0daa 0x2b3c3cb87ef10d6 0x4840d28edd01c2 0xadc1b390030246) (w 0x14fc4a3848d125a 0x38da58eca6512fa 0x2d2e0dd8edd1e6a 0x104c28f8099072d)) (q (w 0x3e6c540845d0ada 0xa8c157839100aa 0x6ec79a8353154a 0x1b2446d84c31696) (w 0x261c532899d163a 0x2240de809b0872 0x1fd474e82d280ab 0x1dfc3e983610652))))) (q (q (q (q (w 0x2b0c61f87cb081a 0xadc0de86a9091a 0xadc7cf858b0136 0x1bb44d242a38136) (w 0x1560de80550723 0x4841b281ff0ba9 0x3ad4390877b07ae 0x39dc25683290632)) (q (w 0x1f2c61f8fe905a6 0x1aa42468ac3147e 0x162c04d82b7037a 0x56c3ac8764872f) (w 0xcbc19481e10a06 0x12b400081210e86 0x28fc56782d305aa 0x624682b71586))) (q (q (w 0x264202ac0551159 0x303c25644399566 0xf022eaca3f095e 0xb5425784ad0052) (w 0xbc43cb8ac3147e 0x25f21e0c2b7091a 0x25323a1c1bd0e06 0x3a743908759877a)) (q (w 0x6f429f83908fa7 0x171c70447f58e86 0x12ac36a8f270fc2 0xe1a4a6c48d1e2e) (w 0x1edc4dd8601059e 0x21cc435822b04d2 0x398406b8f271dfa 0x12340ab894d0a12)))) (q (q (q (w 0x20cc1b381bd0d52 0x48c38b876d1d3a 0x26c07380ef2006 0x2fec2848f788457) (w 0x28fc5b788730956 0x12343cb879d0f3e 0x24fc4338b8a859f 0x3a741b382cf0456)) (q (w 0x8ae04d90030246 0x3de47938b7116a9 0x12342068f1701ae 0xacc62b494d8136) (w 0x68c0fd888b0b4e 0x1a4c5778cf51686 0xeec254894d09ca 0x3a7438b876d0456))) (q (q (w 0x269480183670246 0x251c0de82c90dda 0x1d0c15b81a50112 0x1fd402a8a53115a) (w 0x164c04d80ef01ce 0x267671d89b28d27 0x166c2c581ff0d2d 0x271440182ef1fd2)) (q (w 0x1f8451f879f0e56 0x3c9a2cdc2b70fd6 0x27cc5fd86d50b8e 0x33d457b4697938a) (w 0x1a740ae856d0642 0x1b140bc844104ce 0xcbc2808e611fd6 0x1f847d884ab064e))))))))) (q (q (q (q (q (q (q (q (w 0x55c34b87ad0f16 0x12342b78947059e 0xadc4ce8123022a 0x26944c386030986) (w 0x1e7c34b8156859f 0x10842ba880b1002 0x2b4416784a90f76 0x3843768603134a)) (q (w 0x1db438f8e9d130e 0xadc4ce81230e2e 0x694073894701de 0xb3c1b38390859f) (w 0xc140de809b0d26 0x1d0c456805514a6 0x1db434b42cf8fea 0x7743cf871702ae))) (q (q (w 0x12bc56687eb0fc2 0x4840918367091a 0x68c2d34321a006 0x9a416a8a7903b2) (w 0x1a5c77e878b0c36 0xd9c15b815703f6 0xe464a387170eda 0x2dbc4398ffb17f5)) (q (w 0x1e743cf8ac3147e 0x253406b83910f2e 0xeec1b3848d081a 0xef438b876d0e42) (w 0x251c091809b0642 0x12b21c8d0030242 0xe44281856d8b36 0xef439087190f92)))) (q (q (q (w 0x251c04d848d0642 0x400c090812306ce 0x21ac2d681568723 0xe4400087970fde) (w 0x269480183670246 0x1d0c4a381bd0dda 0x1fd402a8a530136 0x7747804055859e)) (q (w 0x3814566832f059f 0x14fc4be459b856e 0x1aa44968a390e0e 0x26c076842c8b4f) (w 0x17c402a87430fea 0x6846d04055837a 0xdb411745ad81da 0x2a3c7bd824b0672))) (q (q (w 0x1cac4388b7913c6 0x28e44d987f716de 0x8be4a386a90b5a 0x1540de852b1bf9) (w 0xce64be8537115a 0x150c1b385d51f3d 0x16b615b848d0a8a 0x1a4e10083db16e5)) (q (w 0x1a4c34bce191321 0x12347308e9d0e87 0x1eee15b869b128e 0xb1c1b083651e01) (w 0x20741788fe9109e 0x1f843cf872b138a 0x251c3dd84ab0fd6 0x123402a81bd056e))))) (q (q (q (q (w 0xb1e04d80ef01ce 0xeec78d87430e31 0x251c07380ef058e 0x269415b869b0a7a) (w 0x14dc02a81bd0a7e 0xc92163c48d0136 0x198c0678fd302aa 0x7ec02689390b36)) (q (w 0xbcc265835f06ca 0xca43cf89c505e2 0x1fac3f081d9064e 0x12342578acd1c0a) (w 0x14dc15b88db128e 0x14fc4d281bd0d36 0x1f420aac09b00aa 0x1c6434c815b019e))) (q (q (w 0x162c151869306c2 0xadc0de86a9091a 0x1dfc3af86970136 0xeec1de8f1b0f42) (w 0x251c163808902aa 0x269434d85390a7a 0x14dc02a81bd0a7e 0x24b45298f92819f)) (q (w 0x18820aac8ad11b6 0x38644c88a0d1ad2 0x1f843cf881d134a 0x10341dd84ab0fd6) (w 0xadc4a3883d1cc2 0x131409181210fa6 0x269434d8155019e 0xce429f853d0a72)))) (q (q (q (w 0x6f404d848d0a6e 0x33e4568055128e 0x212a0aacbf712f9 0x5542c88d850aa2) (w 0x5564be88ad0362 0x2ba20adc055037a 0x26944d987f70f3e 0x23744c842a38136)) (q (w 0x39c077871f0d26 0xb1e15b8947091a 0xb5425783191859 0x1dec1638a1505a6) (w 0x1cac51f8fe90ef2 0x1fbc1af836106ca 0xadc4d9899d0fee 0x26c24682a30d92))) (q (q (w 0x72a151c1bd0d52 0x236c0e5c1bb06a6 0x6f4151892d14a6 0xa8e06788ad00aa) (w 0x68c438840916d1 0x12a44a68aef127e 0x1f741b3822b0776 0x3bc38f876f1d3a)) (q (w 0x3f7a115c09b01ce 0x48c11542c78a66 0x269218cc9a5128e 0x169218cc3190722) (w 0x1e2c4088fe90c02 0xce615b858b1b7e 0x188c1c8cf130d71 0xce2262c69b1c32)))))) (q (q (q (q (q (w 0x123428485030952 0x3bc07381bd0d52 0x10942ba43398136 0x28fc0ed88030c02) (w 0x12a625588bf0f82 0x1fcc2ba88230b91 0x10346df89a91002 0x200420485748b37)) (q (w 0x2e1452289c50346 0x139467a83ff07aa 0x12a41dc83bb0b36 0x13144c8858b0672) (w 0x251c0de86a9091a 0x26c07780e700aa 0x3e1219cc8330fba 0xdf45fc440986c2))) (q (q (w 0xce22cdc6790c62 0x48c74e83190112 0x11a219cc09b128e 0x12a42ba81a30776) (w 0x200c4d48e610aee 0x26442c583970fde 0x251c0de86a9098a 0x123404d86c900aa)) (q (w 0x1c6439088310fb6 0x48c09087590e3e 0xc644a3809b091a 0x294c0e543198672) (w 0xa8c18c8339925a 0x236c0de80cf02b6 0xf02067c8ad00aa 0x3772151c54306ce)))) (q (q (q (w 0x95a18cca750cca 0x18cc1094397852e 0xdf437186e50cc2 0x1afc361860f16c2) (w 0x390a109c69b11b6 0x22b4806807d079a 0x84c299851f1096 0x14fc4d280cf130e)) (q (w 0x56c29b8055037a 0x12a63088a6c8783 0xa2c2c68b610482 0x26940d283c10517) (w 0x236c0de85370a7e 0x33c4c388ad00aa 0x374c53743c182b6 0x3644549868b064e))) (q (q (w 0x6f42c6c367056e 0x33c4c38055128e 0x400c09081230782 0x37d20adc15b0136) (w 0xd1e1a38b611fa2 0xd1c67c8fd11831 0x147c42585a58c06 0x6f40ad85c98a66)) (q (w 0x33c4c3805511b6 0x1afc30786b882b7 0x1b8a109c69b0426 0x40344ce835f175a) (w 0x14cc35c828b022a 0x56c4d2869b0426 0x26c1e082b7034a 0x22b402a88db037a))))) (q (q (q (q (w 0x22b419c80cf130e 0x33e02a88db037a 0x183c1e287d50d7d 0x2fd42728c0282b7) (w 0x6744258bed13b6 0x1614445847708d6 0x1aa424685371c26 0x25f40d5811f128e)) (q (w 0x1fdc39589c08427 0x3c3c4d9899d070a 0xa2e08f82b701da 0x3b44be852b0425) (w 0xcbc4e042138516 0xd841b28ac30ef6 0x27345fa87511cc2 0x6846f883398a7a))) (q (q (w 0x47c1458213070b 0x1544a381bd091a 0xf0604d80cf01da 0x212c34e83530d85) (w 0x14dc2c2847708d6 0x25f4295897d036e 0xc5412587a68c03 0xbcc4e08a8f04de)) (q (w 0x26743fb879f0e56 0xadc08f86011366 0x33c02a81bd0d52 0x9be1e0892d0136) (w 0x14dc29f8ca31349 0x3fb41d0463391b6 0x26740cd819f06be 0x47c1a986331e1e)))) (q (q (q (w 0xf04496826f056e 0x26c02a80cf01da 0x16b41514055837a 0x39e2137c11f019f) (w 0xc2c0448c1316ba 0x1ffa151c8b1034a 0x1522d6c1270256 0x1e5a34bc1bd0dfa)) (q (w 0x35a43bc46998fc6 0x2c0235fc32f0652 0x22945678dcf10d6 0x2d8467847438006) (w 0x16447db475f93de 0xb2429b853f183a 0x26c34b8055037a 0x3841858c1e8eff))) (q (q (w 0x14ac0d58a8c8f4f 0x267408a87a71f6e 0x6f416482b706ce 0x1dfc04d869700aa) (w 0x1a5c60e80548f4f 0x169478c858c8f77 0x48c11581c70b1b 0x6f43dd88932006)) (q (w 0xc073869700aa 0x1e9c3bf809b01da 0x8ae29b8baa838f 0x8746ee88cb07a5) (w 0x31546a383fb0436 0x1cd42ea477f8906 0xf545c287ef159e 0x267409181210efe))))))) (q (q (q (q (q (q (w 0x19d445380d70456 0x1a0415b83670cbe 0x123425388a31daa 0x71c34b86a90136) (w 0x1eec0de80550006 0x175629b85908457 0x26c115826f0515 0x6f400181c70d52)) (q (w 0x9be60e88a68457 0x1d7c20585011e2d 0x14fc1ea8ef11ef2 0x21c4793440b8e42) (w 0x2d543fb8b6f0f3e 0x1c7c1dd876f0816 0x224c3a187590642 0x9bc33a8dbb0616))) (q (q (w 0x14fc14582b7091a 0x400c090812306ce 0x39842b6840c8817 0x1c8438c83bb0f86) (w 0x12343ac83210e2e 0x48409183670a7e 0x3dbc5c2456da006 0x1e5c3f7886b02ae)) (q (w 0x123406b856d0002 0xd9c29f8003038e 0x26c11590030246 0x26c001822b0816) (w 0x71c34b81bd00aa 0x8ae5b086c281af 0x15434b80d70599 0x102e2b58c6a859b)))) (q (q (q (w 0x1b0c3608f190c16 0x224c34d8d5916c2 0x102a3b7c6730e6b 0x1b0c3608f190c22) (w 0x102e449869b16c2 0x15ac7508f1902b5 0x102c1be833f0ac6 0x30743b7415b8ce6)) (q (w 0x1a5c02a81bd059a 0x102e2ea828a859b 0x3b4001848d0709 0x26021c2c11f0516) (w 0x376a205c3850816 0x12bc25684eb1806 0x1e5c3ce8a3f16de 0x19cc49c835f1e42))) (q (q (w 0xa2c29b83850816 0x35c00182cd01da 0x6f4354809b091a 0x377206bc69700aa) (w 0x1a5c21341bd83a2 0x7ec0318ff6859b 0x1cac1798141151e 0x13243fb879f0eae)) (q (w 0x47c15b80ed091a 0x2e7c7f7839e89d7 0xd4c51488e30352 0x184451489308c23) (w 0x3d92275c4eb0a7e 0xc9c12586c315f2 0x1cac43889c1151e 0x140c28487f716de))))) (q (q (q (q (w 0x2854264836b0a02 0x3b4246853f133a 0x1cac38d424b856e 0x132428087f70d86) (w 0x1846076848d142a 0x273479085730d31 0x184429b86e306be 0x3b4246869b0ce6)) (q (w 0x21c467681468ae7 0x1a665b786650d16 0x92c2648611124e 0xff42b989310a7e) (w 0x123400184eb060e 0x27147be88aa8e37 0x1a223b7c3bd138e 0xeec3b747a78d2e))) (q (q (w 0x2704702878b1586 0x150c15b80ed091a 0x31f40cd8d848edf 0x1404293851717ea) (w 0xc9c59689d88f77 0x1eec2c186c30336 0x1a0432e86110a6e 0x248c3ddc0ed091a)) (q (w 0xff434b82cd0e36 0xb3604d87a7060e 0xa247908b531d4d 0x14dc36f86e306be) (w 0x1a4e09186928d2f 0x12b236fc35316c5 0xdc40c9471b94b6 0x1b8422d89388f4f)))) (q (q (q (w 0x1cc7c347c18d36 0x362c2d68151029a 0xb3460384268b5b 0x184434c89b28f93) (w 0x23ca34cc53f023e 0x28fc54784af0b3a 0x1fbc5b7865b0e56 0x18444d9868b0fee)) (q (w 0x3b4246811f056e 0xd4c14e83a08b3b 0x1a7c1af888711a6 0x21dc0cd819f0496) (w 0x47c78780030c22 0x239214ec0ed0a7e 0x3cbc4d947d3899e 0xdb475d865a8fab))) (q (q (w 0x164c3458b6f0086 0x26cc3ea8b99133a 0x3b4246859d0c22 0x1a022cec2b7023e) (w 0x145c668465b8e02 0x1c0414e87c88fbb 0x22723f9c65b0cea 0x7dc0708da10336)) (q (w 0xbf41a68be3023e 0x14fc3f988e5116a 0x197438087c9059a 0x1b0a0fbc65b0cc6) (w 0xc9c5fb8d850fba 0x18442c5876f0fbb 0x3614668476f823e 0x2de23f9c5270a2e)))))) (q (q (q (q (q (w 0x23d40db876f0fba 0x1c043e482cd11e2 0x196c00186750cba 0xbf434441f783ee) (w 0x1c0416681f711ca 0x196e08f857283ef 0x1f24166876f91fe 0xb343e981f70e02)) (q (w 0x7dc1668da70e02 0x1a6c3398b168f93 0x1f2447f870111e2 0x26d20fbc2cd03ee) (w 0x18540a347c982ba 0x2d242548c6a8fa7 0x239a254c93906fa 0x23da0fbc2cd03ee))) (q (q (w 0x24a46cf82cd860e 0xbb436b47dd83ee 0x207c43584c90b96 0x308454142ed8fde) (w 0xd34555850105fa 0xbb451f8e4b1222 0x17ac2f7848d0a7e 0x267c32e87010bda)) (q (w 0xbb633a898d0ce6 0x197417686df12f1 0x7de0fb89290fba 0x2252176c6250bb5) (w 0x1c043418309060e 0x14fc183859c8daf 0x167638086830dae 0x1b5c2ce85b90539)))) (q (q (q (w 0xc1c26788e50e02 0x22522cec7010d06 0xc1c184859d0ede 0xc1c47287010d06) (w 0x167638084cf0d06 0x167444c8baf11cd 0x167449386990daf 0x1b7e2d084ae8d33)) (q (w 0x1fbc3958a3f151e 0x123408f89b30fee 0x1bf434c476f81da 0x1a0c1fe824a8d33) (w 0x1a6436b859d1236 0x3b2c48046838dfa 0x2402341c59d0d06 0x2874498865b17fe))) (q (q (w 0x1aa42ce86d70d06 0x167450286808b3b 0xb3e0ed82ce8b3b 0x23d2213c701084d) (w 0x6dc6ec465b860e 0x1dbc14e853711e2 0xbf418388ff11ca 0x1a0e38086750ce6)) (q (w 0x1a6615888b9173d 0x1a0c36bc7010d11 0x1a0e213859d03ee 0xd3417081eb11e9) (w 0x198c14e890f05fa 0xa7633a8f0d0e02 0x25dc32d834111e9 0x19744698983053a))))) (q (q (q (q (w 0x3b4214ec7010cea 0x1b2c2e085bb1c96 0x18447278f2105e6 0x239408f80ed056e) (w 0x123417e830711fe 0x1c0400186730cba 0x109c34186d7053a 0x3b520fbc59d03ee)) (q (w 0x92c491429d94a6 0x239c51989010f76 0x249c33989310006 0x7dc14e811f0cea) (w 0x2402125c59d0cfe 0x3b2c37e892309d6 0x239c125829d06fe 0x1c0406d41f783ee))) (q (q (w 0xac42cc891081b7 0x17b42f788f70ee2 0x24a438080db1152 0x36e0fb8929059a) (w 0x9020fbc6250c95 0x13c442540a5814a 0x317c5368a0f0876 0x24e46cc87c10c62)) (q (w 0x19e446d88d906e6 0x22b40e588fa8497 0x1c1452980db11b6 0xf340f985b48397) (w 0x396c41a825683e7 0x95e1d08217052e 0x2b8a14ec6311b31 0x18c42ec42cd8112)))) (q (q (q (w 0xf340f68e5a8683 0xb3616688b4884f 0x95a275c53f0c01 0x66c3f7835f147e) (w 0x3c3c4d9899d130e 0x47c15b84eb0ede 0x15407688db091a 0x18c1654257932e)) (q (w 0x47c275876f0faa 0x95c4cb805501da 0x180212bc1cb01b6 0x261c3b782cb8c66) (w 0x15412b89a50496 0x26444cb81cb11f6 0x47c544424b81b6 0x36c0e586a904af))) (q (q (w 0x92c48a88fb05f2 0xdcc14e424b81b6 0x2de214ecc5f06a2 0x1544a384eb0ede) (w 0xa744d288fb132e 0x92c193834d122a 0x36c4c888db0396 0x8be3b7822e8497)) (q (w 0x25f417c8915023e 0xa764cb80550e0e 0x154383822f12f9 0x8be47d811f132e) (w 0x47c1178a891229 0x169c0e588fb053a 0x8be12586a901b6 0x1fbc2dd8e010d85)))))))) (q (q (q (q (q (w 0x28544d98b990a02 0x3b4246811f056e 0x72c06d899700aa 0x95a125c0db09d6) (w 0x1aa4125891505f2 0x92e06d88fb0396 0x95e165811f0c21 0x95c48a82f90de1)) (q (w 0x23ec12589a50d36 0x8bc38280db0396 0xdc47ff41cb86a6 0x92e1cb83a0845f) (w 0xb6212bc3e305d9 0x1fbc39589350b42 0x36c496429d8fee 0x3541a040db8396))) (q (q (w 0x2d6206ac6790482 0x11b40fb41cb878a 0xb2e7bc8b5483ef 0xbb631186251901) (w 0x9021a0c60b0481 0xa84558434d86f6 0x27144f982ca8543 0x1d6416a87210f16)) (q (w 0x21dc09082b7091a 0x3852165c53f06ce 0x18b432143518c4a 0xe5e56c8bea86e7) (w 0x197432f8e971869 0x2d82275c6fd0c06 0x180c34d8a6d1ab2 0x1a7428f86c48b33)))) (q (q (q (w 0x169e0fd896c8b3b 0x16ee1698bbf1351 0x29cc52281a310f1 0x15b473e80e107aa) (w 0x147c668844108da 0x1b0456286c30a02 0x225447988e9094e 0x45424688f7070a)) (q (w 0x15b2300c0db2006 0x16ee15b848d0b76 0x1fc0398ad70fbd 0xc9c2dd80e10296) (w 0x1b6480181150c02 0x1974330866311fe 0x22540d286811abe 0x130c5bd838511ea))) (q (q (w 0x23a447b88e501b6 0x2a322ddc8f30dfa 0x30a418681b10fe6 0x180637e80db0702) (w 0x23c42dd84eb0d01 0x13ae47d86fd0c02 0x37da2ddc37b1f49 0x158c668460188d6)) (q (w 0x160c5fb89e48c23 0x2d82318cd851102 0x2a6a319c6c30b36 0x84c0aa465b8572) (w 0x25f4377899701b6 0x84e1cb8b8882ab 0x232a1cbc67d1971 0xc2c59a467f8e06))))) (q (q (q (q (w 0x19160d586448d07 0x6f2365c30b1cf1 0xeb446b41bd83ae 0x1b5e33e8d28875b) (w 0x388a078c00301e1 0x1bb432446f185f2 0x87e17f821e8c93 0x40423b7cfbb2029)) (q (w 0xeac79247719a4e 0x1f361d587cc8f77 0x335a2ccc6ed0b31 0xdac66747d586f2) (w 0xb1e04382c68fbb 0x3de239ac6ed0e69 0x1bec3ca43ab8756 0x1dfe381877e8f2b))) (q (q (w 0x2a823f9c3ad1dc5 0x19bc25d47f586b2 0xd64088853105c6 0x1b60d3806c9063) (w 0x1f5212fc0f504bd 0x32d41d547d58df6 0x56e375815a8757 0x2fd23cac3530f29)) (q (w 0x1bfc5bd48338a02 0x20f61818c26906b 0x3a9a427c56b1681 0x3a9a440c9391d22) (w 0x14dc49c859b1066 0x22540d0842d023e 0x20f434d86eb11e2 0x123447f88b5106a)))) (w 0x20ce275867501b6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69288037761435769936337495100936585222),(1,67),(2,139102651064525),(3,761199607497760904),(4,6287759922768338561930628631150596),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,8117414159882596286597),(42,9150346227178059522133),(54,95119098388615),(55,13288743047),(61,959381083127947397),(70,45199187730642313031073838268944547844),(77,6235476935654773530676),(78,1216014784571498502),(82,837764099563708551),(85,113260906021007),(88,564564738657337358001124933777),(101,155035032051733),(102,155037179535383),(103,1416266117774905645672386557497235856599203860),(105,7342691439533838475398),(106,77077544414110445611589794),(107,6235476935654773530689),(109,139094060081216),(110,17181958393),(111,968371786755506323),(120,1918569482702643314692),(124,125908376821907),(146,6641517000300547833908),(154,77078319276463826516295840),(163,1121527164602957921),(170,77078356169879396905820213),(171,1396185707835727910),(173,9408979025202162892824),(177,1126021967399051411),(180,1139548161390158005),(193,1004423675800354956),(194,9335083926778918805640),(196,17114800353),(197,923334691372802184),(217,1153027619828285585),(218,1153061707440586897),(220,936832844864536709),(222,16980418723),(227,418462120584409463214332977173),(228,2941237),(229,139103590695117),(230,136904298971296),(231,19647332235236435579535368),(239,136354543149262),(240,1315106069726666756),(243,1139536614974136489),(247,101167217877125),(249,125909249466501),(250,810742502202318980),(251,140752992198832),(252,1026919682631049348),(257,1324114368627269638),(261,9076838540037124849798),(262,126455515504774),(265,6510967947954319809606425690505236),(268,4612122914324849532953),(271,9335083925128846000281),(277,9445872513898734010530),(279,77378373745327715139207328),(282,9445804942310728138925),(285,12950091770787864870978),(287,14130777969297078075414),(288,102266259734690),(293,5192923322692747408753946417971360),(295,11363685274753373192237),(296,32947139582506186584784942),(299,15503843494),(303,999920074293977235),(304,1067474069577007252),(311,9445854488501685108760),(312,170427658133519),(314,1711436585126035507),(316,128452426897000134244352014),(320,42540468506031001048753515586796028040),(323,136901278285876),(325,3468379745758583627801),(334,103669263303120226372460564),(336,936844940499099784),(337,1144051205892194328),(338,4685909891720541642777),(340,1787965337627713540),(355,76472122016892924422422673),(357,11601851323299758926556389393315924083661984661510),(358,12349366425),(359,2150185501824428796423941451300870),(365,102266997989525),(366,8707894651363075236021),(374,1076487319165960318),(379,12544348973408069525524),(396,1139536614907412644),(397,126035017979635242799349786),(399,5111711971772919535662975979520140),(400,172880225866910014581160223145816781922324),(401,16711868600),(411,484618587878160562652850987331594278813764),(412,210278847096134445764877484664558861509594870439919636),(413,37480611392548597437677612),(415,1148557009912316094),(416,1139541010336301218),(418,1148522920219582626),(419,77380587570800888412184738),(422,1148522920018280610),(424,135255434215631),(426,136904298971356),(427,1153060607593193645),(430,1148553160883421371),(433,14905541226988472623148),(439,38085074315869460290175015),(440,106115691282594),(441,1153051260939264175),(443,314466089898014508338383159316),(447,139104932864184),(450,32040113279997873970651161),(453,1927609368179474524),(456,9445881522749135765727),(459,130857387729111),(467,80273342496835),(468,846844688952788749982342742023),(469,123324527485173324740878398),(470,32039670540121858879045636),(471,216060880781411),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459212463857246212),(480,74959636293042663605313601),(483,112713230590085),(489,1026937276964839556),(492,13208337187768711634951),(494,1468220762757849094),(495,1468229558850871302),(505,1035945575865442438),(510,101710664564759),(516,1819512527936544812),(517,42540448223592380410031391976370642969),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,1148556458747240655),(525,986377388634980484),(526,119860593524899),(529,1585320401457225760),(531,127008962322565),(534,29319919505400516070023188),(540,1117001570380013670),(542,1139547060267556988),(545,8701468188776658409987367395074069),(549,567032155258888985437596057624),(556,569517103277352646072343863432),(559,131401304367238),(574,136904298537113),(587,15052948535398095282194),(594,257522057164172478927826354196),(596,633902378470275646072586412194),(600,101166882300067),(603,125359158239381),(610,1153061709319962855),(615,1153058410314866869),(616,311992929939422362203222278210),(617,127008023093384),(618,1396185707835703318),(619,9445746390018014355616),(621,122060220711062),(624,761196308224721044),(628,7121289988698641997972),(629,1139509673046237269),(631,126035128804232467466305562),(636,828755250907390100),(637,1121489226686472340),(648,119688268305299409180672066),(669,119688342092277903713206338),(676,311992929976338370547801489474),(677,136900540309652),(694,172881056715544446208423227038664130732052),(697,42540468506039158198613572443166679062),(710,1569464771842390304595415315567780086571824288208265560070),(712,140754468741342),(716,1148557009711046818),(717,1153061709319823535),(718,139104060399804),(721,126035128835760413234176053),(722,9445872502352989462690),(723,127001042673703),(726,7084378486152444977216),(733,140200551743650),(740,77380587624856180716019874),(742,257522661627167870579594543126),(743,11474370266987869290534),(745,1400667318371532822),(746,140754468741215),(749,130857387475110),(751,1031423831812808851),(755,139104932405401),(760,141304224743488),(761,4686035996358532931609),(762,1387212592636117012),(763,12618144956902162350105),(767,4021840609817492029444),(768,140752589652175),(776,1148540514352070824),(777,1135037413527748780),(782,139104932864222),(783,15369609380),(784,1648386740299874350),(792,9445872500152154193972),(793,77380661434362019234676898),(794,1144045712428351662),(802,123709488275664),(804,9408979001009685995682),(811,1148554259522642124),(813,2150158270771006118239079124811820),(831,139103322087600),(833,1121493075581239449),(841,463918595878305799),(843,23386869886714558034441390559741357339581478019092),(844,9445602261634523668532),(850,9076816018191502762162),(851,1144052860663341242),(853,2535563671855448907461402672087084),(854,1148557009912045730),(858,114852565098902885036040252),(860,140204377366732),(863,1000349247404781046005798182962),(869,1121489226686472342),(875,8523395679381877997718),(876,1144031964371361887),(879,102762568938409255967694868),(882,1153061708313116862),(883,108313439240333),(888,8449478080004202184840),(905,1751936540138848260),(906,1121523314164293758),(907,1769950938648330244),(908,1787965337157812228),(909,27808430166953311500271636),(910,9445881518899099697314),(911,1823994134176776196),(912,1842008532686258180),(913,7748447747163028619411),(914,15385147558008749203476),(915,136905707921561),(916,1153045214430617760),(917,3547445),(918,9408965512754617868478),(921,633901773822673195496996511913),(922,1148557009710415896),(923,5497553122913793253398),(924,3318029),(925,3318031),(926,3350799),(927,3481873),(928,3547409),(929,12505402796521533370921823496929208086821601150819969332822022),(930,1751958533056086060),(931,1769972931565568044),(933,3350805),(934,119989023840511190087385094),(937,3449113),(938,3514649),(939,3547417),(940,3726625153941189591045),(941,3219739),(943,633901773749043862782241743010),(944,3318043),(945,3350811),(947,3252517),(948,475423381433378575594667016217),(949,3350821),(951,828761848916811924),(952,6936804533563708219540),(953,124826092160020613624643610),(954,1783483730447679532),(955,32039854998555396720312336),(956,1819512527466643500),(957,1842030525603495980),(958,14499618272979467206722),(959,76472897032373089697472681),(962,143615855595693014157250052100),(964,11252991316006586122306),(966,1873533183275270176),(967,11400650838089163833364),(969,1139547607271907349),(970,9408866404422468894882),(972,3137847),(975,3547447),(976,14942340130748496445506),(977,1121518367436087446),(978,208915598762076),(979,67102504206532578171371670),(980,120960709206197),(981,80273342496875),(987,3547457),(988,3252549),(989,32040297760945562395926534),(990,3252551),(991,139103590449316),(992,9445881522749001294014),(994,3252585),(995,3285319),(996,779213455983018131),(997,1878068121400131634),(998,262474421489161483201370275844),(999,14610298737421724516418),(1000,1945622115810689074),(1001,1121523315975774305),(1002,1148553159809441954),(1003,127008492937429),(1006,572017632392921147),(1007,92368775725188),(1009,1878051627853299732),(1010,4612100396326377136148),(1012,1400652473018236948),(1014,1108007568553975958),(1016,2398355979149968146454),(1017,462804790350093481308189430282135533568004),(1018,139100570427539),(1020,954843394345042004),(1022,7859209291242790887558),(1023,864771401797632064),(1026,2892057),(1027,29319845686888028522807328),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1033,15385147564608570695757),(1034,37783433336941040001228877),(1035,3481957),(1038,3383655),(1040,314473646274736963223181312038),(1041,3481959),(1045,1035908187637710950),(1048,139102516609205),(1049,626472924033825865831365124116),(1050,139104932913377),(1052,684627416702812184),(1053,74357461319977529968500898),(1054,136904701288601),(1055,1008886589873487968),(1056,1860053722890649650),(1057,810728206269186100),(1058,9335065928322052685958),(1059,125908377272456),(1060,68915560935102387431063700),(1061,136354073264332),(1062,125909181988997),(1063,9445881522749001547983),(1064,1531292598890307652),(1065,8523422683936004055175),(1066,828761848245551251),(1067,8449437547607555735699),(1069,15790975927630359339028),(1070,7859141737249454235781),(1075,3137877),(1076,66498779207020608142491780),(1083,4685896380921659506710),(1087,1108003719927685270),(1088,42540468506039465927846805389405028514),(1092,11806353092076257017881),(1096,4612122914324513988628),(1101,140204712960181),(1113,127008022667411),(1115,7748752081750438496603893685411872),(1117,9445877009802451091630),(1120,846777897163571333),(1121,1108007568822427783),(1122,126035128867289459990429732),(1123,1130524467044843668),(1127,16980222145),(1134,140204712976574),(1136,140204444229813),(1141,27808430103891370167156756),(1148,14020088513050138288205),(1154,314474552710761668426827472944),(1161,1711436585126060123),(1166,113812608196743),(1173,15089828501747556081668),(1178,15384967400829514850324),(1180,9445881522749001416894),(1182,77379554427031419408810008),(1184,139102516822212),(1185,1112492474403037348),(1186,1148544913472086185),(1188,136349240836228),(1192,16980336855),(1198,262460819450183652363227676676),(1213,1035945575865442471),(1218,1108003719927357575),(1223,96718677692073663508422681),(1228,38386604889075008240263193),(1230,3468379745758382276630),(1232,1121497474365636660),(1236,12618036870511105556559),(1237,1139548160517644476),(1238,309514329740841444447195701270),(1239,846777897163497605),(1240,1720444885033271358),(1241,1540282755446382614),(1243,1878069770868924493),(1244,125909249728676),(1245,3416421),(1246,28412966809682178847457288),(1247,1144045712428294318),(1248,1387155418501259289),(1249,140202162667727),(1250,3383639),(1251,3383607),(1252,2287567419519688425480),(1253,2287634973514098982932),(1254,3136225744846726570006),(1255,3416445),(1256,37782916796576829731733536),(1257,37783433323428041827393568),(1258,6247229765882061438279230744051718),(1259,17181909207),(1260,1261055726567235604),(1261,3210116313278843133972),(1262,1265563178176757782),(1263,170432557203478),(1264,1589840493758890006),(1265,1544804497485185046),(1266,1013432525396541492),(1267,1540282755446104086),(1268,1445708812874547232),(1269,138003474981012),(1270,1153061709319676109),(1272,1121518367436087431),(1273,3383679),(1274,38388006895682650913644604),(1275,954847243776589908),(1276,123709488226454),(1277,117112082432133),(1278,117112082702469),(1279,12416393280),(1280,1148557009912430812),(1281,136905707921577),(1283,1139547610292125880),(1284,115464222261428487545389103),(1285,869295893421146248),(1288,990909030104211609),(1289,9445602263833815302304),(1290,3468402264857574031380),(1291,136350247157824),(1292,1445724207111176252),(1293,1148557009912299708),(1295,140754200043689),(1296,1013430876867526816),(1297,29319919505397767626555414),(1298,38388006954232195318456352),(1299,38387453493361538668937248),(1300,140204713124024),(1301,12416622745),(1302,123709957996749),(1303,140204713124086),(1304,3121461),(1305,140754199945385),(1306,136904298635433),(1307,7932847631706153353351),(1308,141295700901952),(1309,255044968012293734397450125334),(1310,1134991228871409788),(1311,3416405),(1312,29319919527918515347783700),(1313,1878030185027371028),(1315,1589840494832894014),(1316,1108012517094514854),(1317,3514721),(1318,114362363879557),(1319,792359005102975345869925654588),(1320,127008023134358),(1321,12415664152),(1322,1720444885033402462),(1323,1927609368179343420),(1324,3449173),(1326,15053034108739421585474),(1327,115465033918161135642271766),(1328,136904701288617),(1329,123709354033357),(1331,1720444885033402430),(1332,12416393268),(1333,14899929223),(1334,1153061709319864508),(1335,1720444884831944769),(1336,1720444885033271361),(1337,84122707067025),(1339,4685909891719199326233),(1340,38387453479834795660148768),(1341,38387896273750158727315488),(1342,101165338640520),(1343,2629943),(1345,1112492474403037332),(1346,15089819494548301324294),(1347,120960574922900),(1349,999883789940473998),(1350,140752589652128),(1351,1387155418031357977),(1352,136905774579798),(1353,1153060608197492924),(1354,4685765756189017423904),(1355,9076798001593970114583),(1356,9371635122109512581172),(1357,262470492037476332793191841836),(1358,1035945575193837702),(1359,11363757346092111798297),(1360,103366442524819),(1361,959370087072440467),(1363,968383332164452484),(1364,1108012517094187174),(1366,9445881489759491457177),(1367,1153060609606778941),(1370,14429888659),(1371,140753327726768),(1372,84122639433780),(1373,2150183032292206961375767458684948),(1374,139102516822164),(1375,127008694296791),(1376,13758939272),(1377,3416373),(1378,140754468577468),(1379,18135842874288826065534996),(1380,1535760461839237140),(1381,25692699239112873404039188),(1383,69288037731723697135179020372218626054),(1385,135254360342663),(1386,14295867539),(1388,3137857),(1389,1391648023012311072),(1390,3514709),(1391,9187325324955051303060),(1392,1153058410314768553),(1394,1031448024155627655),(1395,92369245610068),(1396,1396185707835727894),(1397,1153045214095081632),(1398,38388006895683750760792096),(1399,4685909893919564873760),(1400,11437553330685716373529),(1401,136904701649080),(1402,1117016417613070540),(1404,314470321470415540720478142508),(1405,1153052360450875589),(1406,1108003719121903763),(1407,170430141284371),(1409,16980582646),(1410,846844077627690166491336065044),(1411,115465033918152339079282710),(1412,84122774044758),(1413,869295894495019144),(1414,26296534932603932594405401),(1415,227052506890262),(1416,106115557081250),(1417,1391681012522254396),(1418,9076816019291618558130),(1420,14295867540),(1421,1387154318989631508),(1423,720660063086346385),(1424,139102516822037),(1425,38388006873149807557754918),(1426,37783433282889047305846804),(1427,9187433413538822389784),(1428,1396185707835703334),(1429,140754602811568),(1431,4685765761686709780512),(1432,38388006873149807692054560),(1433,828750302635163781),(1435,125908847075461),(1436,274854729019115366590001463342),(1437,3449175),(1438,139102516822169),(1439,1724930340168548422),(1440,9445881522749001547998),(1441,4686022485557972975654),(1442,71946493676246669305866396131615981574),(1443,1711498158918287452),(1444,1139514621721690274),(1446,1878069772278267964),(1447,37783433305411993916112928),(1448,169328817643556),(1450,12618144956902162448454),(1451,170428463259667),(1453,1441221704109391904),(1455,170428463489062),(1456,139100905914530),(1458,38387896215219308503482400),(1459,77682671420237203461447816),(1461,1724931989905834064),(1462,314474552489432276285918773270),(1463,3514711),(1466,1148517422460141730),(1467,38388006895679902000398401),(1469,17181909223),(1470,1711437685778513980),(1471,1387199398496583700),(1472,140751381332143),(1473,29319919527907518889558048),(1474,1540282755446382662),(1475,4686035995257544867872),(1476,19647332235247982129446932),(1478,140753461969069),(1479,1544788004811014176),(1480,9445868003702574022860),(1481,12987079838376621940768),(1482,1148555905367113890),(1483,37783433354935644885319712),(1484,3468379744108309430294),(1485,3468379737511440990233),(1486,1950155953953841184),(1487,1153027619828400290),(1488,36875853429412795251048468),(1489,32704912707004907159116139902454500052306900434948),(1490,3121493),(1491,567044848352607465658708041748),(1492,9445868003702573760684),(1494,135805055344773),(1495,136905707823257),(1496,4612100396326712680473),(1497,828754151395762311),(1498,130855843790957),(1499,15385147574503101579341),(1500,106394253839212728713723936),(1501,1531305793096949828),(1502,1143998428126150782),(1503,2810165),(1504,140204712845505),(1505,58035080926042198874169369),(1506,6789217068524942598277),(1508,940942028867007175288410374204),(1509,19647332181193240051105812),(1510,103915996954786),(1511,1153045214430601376),(1512,1711436584052219964),(1513,15385147558010427047996),(1514,141303955308668),(1515,1126021967399051474),(1516,140202498285778),(1517,38386973855493775927328800),(1518,2531609),(1519,828761849185280148),(1520,11363577184513824161817),(1521,9187347846801680384148),(1522,1860056471401144358),(1523,1126004373065261234),(1526,3210116312179331506196),(1527,15385021453372368724036),(1528,1157562005512503348),(1529,27808503967428858670661652),(1530,27808430166941764950343700),(1531,1153060607928934560),(1534,170437120409622),(1536,1153045213625295008),(1538,117112081981461),(1540,16980582615),(1541,1855536379099578400),(1542,1540278906014556182),(1544,19647258394216945212899336),(1545,101165808427141),(1546,10330415389651463372805),(1547,990895282853150867),(1549,990912327162527892),(1550,140754199847065),(1553,19647332235247982129479712),(1554,101553347880813606199631905),(1555,16711999672),(1556,16711950520),(1557,9297920205609078169724),(1559,13208765030283403345958),(1560,1400686560898859058),(1561,846777897163235461),(1562,1153060609606852796),(1563,1108012517093875847),(1564,1873567272162672702),(1565,9445881518900173889726),(1566,1022420481855627428),(1568,140753462108336),(1569,1148548762367180966),(1570,127008761372838),(1571,936845490254913671),(1572,140753327890608),(1573,1031425481885761669),(1575,127007552766087),(1576,8301827554674377588872),(1577,959367887847751827),(1578,15101116552),(1580,1139534415078768788),(1581,15369781453),(1582,1153045214430232671),(1583,1139516821281816738),(1584,1108016365720871110),(1585,959382179284066437),(1586,77380661402821425928437922),(1588,9445602261634590810272),(1589,77380661402821424854696098),(1590,9408956492909435797708),(1591,1153060607593251003),(1592,828758550046113927),(1593,10805051408),(1594,120960574963893),(1595,1148557009912176828),(1596,139102516822221),(1597,136354408882380),(1598,981897982156210240),(1599,1720545490481061935),(1600,1144034165945630846),(1601,936845490254913669),(1602,1148524020469465248),(1603,7637744768020833730696),(1604,6789217066326187851929),(1605,12987070831176964505632),(1606,118211393142934),(1607,1711436584052072507),(1608,9408965508355497582782),(1609,1117007068609527953),(1610,136353871487108),(1611,1720444884831576111),(1612,1121523315976626344),(1613,125908377272518),(1614,1148557009711120606),(1615,170427591024662),(1616,114859759342597481028755488),(1619,886461786031288140784654999584),(1620,10330559504839539302405),(1621,6896281739058667973788143892611076),(1622,886471457437845056170932953120),(1624,1153061707843240112),(1625,120960709206164),(1627,881516070503235683983752314957),(1629,140203236540631),(1630,108864805675144),(1632,1026937276561793160),(1633,11806488233050628382752),(1634,108312969494662),(1636,127008023158934),(1637,1391629878721429524),(1638,68916594074378699415814276),(1640,119860593524904),(1641,140204712886460),(1642,8043748802220791185540),(1644,269902968788186869195566759980),(1645,1837529677708247086),(1646,140204712566957),(1647,981902380337037398),(1648,1148554258851471495),(1649,12618969110132251762695),(1650,19647332235236435579551764),(1651,139104865722574),(1652,9335115471767049961634),(1653,1117010918779699332),(1655,7674638251220450508936),(1657,127008023117960),(1658,16644784337),(1659,1139534415548506272),(1661,1585320401323024416),(1662,58337607600936672474448025),(1663,77380587633839737786450082),(1664,38388006895683750760775712),(1665,981897982156251301),(1667,1148554809681100897),(1668,32040297616812779986280454),(1669,136900540309654),(1670,122408425186410819356295234),(1671,135255434059942),(1672,17114800343),(1673,1400689310483333182),(1674,9076838537839242788999),(1675,139104932700341),(1676,1004420928095387712),(1677,1148557009912430780),(1678,38387896242242555199627289),(1679,12987070831177568526368),(1680,12987070831176427241489),(1681,12986944723789791100945),(1682,106115355779234),(1685,106115221594275),(1686,2398355985747843350550),(1687,66498779337645340180627590),(1688,118211795656837),(1689,114362967720069),(1690,9127469125),(1691,127008492937366),(1692,135254360342735),(1693,114362498031751),(1694,1026937276561686660),(1695,1860056471401144342),(1696,45641635600347819841929248),(1697,1589821251701473300),(1698,15436906723),(1699,13960265861),(1700,1026937277233332422),(1701,227053312196630),(1702,959382182505652371),(1704,846844688952788753830834782215),(1705,1153060609606459485),(1706,8523395679379461947524),(1707,1135044007644086396),(1708,1153061709118619823),(1709,7859141737249454276770),(1710,17114800374),(1711,2089209),(1712,6491024725156535597150564115333124),(1714,8523188488507969568903),(1715,16644120592),(1716,1396172513696170031),(1717,1396172512689307655),(1718,421967749342159459622477478531062644752388),(1719,7261909808262209505806627541467175),(1720,1148547662855405744),(1721,11806208974138261053457),(1722,140202431144134),(1723,1148553160413692102),(1724,12544240884268098854917),(1725,140204444541154),(1726,14020088513050138124341),(1727,16711688376),(1728,12617996332616565071891),(1729,1153045214564835488),(1730,140752589545632),(1732,1035950524204638342),(1734,92369245626500),(1735,1139548160517742812),(1736,1153060609606852828),(1737,1153047412648550576),(1738,29319919527919614859411478),(1739,1540298698834763798),(1741,6789217058628868120709),(1742,7010550965915685666961),(1745,17114800312),(1746,7785255666367503343748),(1748,756688860172394633),(1749,828750302635163783),(1750,6789217063027384459412),(1751,828750302635262087),(1752,309514329740872988338164072470),(1753,1148524020201029785),(1754,8449491592453157101716),(1755,7674638263316085088392),(1756,125909249466541),(1757,140754200355000),(1758,92369245610118),(1760,129757876101316),(1761,1108003720128938134),(1762,99517077823622),(1763,959366237707739270),(1764,16711950551),(1766,140204712829121),(1767,1121527164602982497),(1768,125908847075538),(1770,1540353673946374166),(1771,4612122917624860639254),(1773,1540278906820018201),(1774,139103590695076),(1775,169328817643540),(1776,15385156583352496177205),(1777,139102651064473),(1778,120960574963845),(1779,1261055726567235592),(1780,15385147574503235821645),(1781,9224385468831423414426),(1782,126455716831366),(1783,1108007568553951385),(1784,10330613566177009647636),(1785,140204713099439),(1786,1153051260871901359),(1788,12655038445049581412374),(1789,117112082899092),(1791,135254628819094),(1793,8486331029157569429638),(1794,25692699239116721896177684),(1795,140754602934447),(1797,17181909203),(1798,140752589668572),(1799,14765695109),(1800,2398355985747843219478),(1803,140203236540623),(1804,1153061709118496990),(1805,130857387704535),(1806,14093884498192760496193),(1807,1108007568822427798),(1810,140202833739929),(1811,125908377288852),(1812,1040449725517054102),(1813,8449626707038980866180),(1815,828755250437603476),(1816,127008023019656),(1817,140754602811582),(1818,136349240860804),(1820,15101296855),(1822,127008962683044),(1824,37781330218939061262090262),(1825,13893140616),(1826,1026937277165666436),(1827,14430101639),(1828,8191286718314249896071),(1829,1878068121400131637),(1830,15101255815),(1831,6308091860250353609142682482032660),(1833,828750302635278471),(1834,125908847075476),(1835,120960574455955),(1836,9445804952206936891567),(1837,127008962543780),(1838,1013430876397756576),(1840,123314344747336099095494722),(1841,1121523316177952936),(1842,8449559153044570308740),(1843,936857587298803845),(1844,130857387614374),(1845,1013431976714698905),(1846,15101100168),(1847,1139536614907412668),(1848,140204712960220),(1850,140754468642997),(1851,11363649242107861958661),(1853,11806479192865823432736),(1854,1067478470241157318),(1856,1860038328989302806),(1857,981901280825409620),(1858,1148517422661386385),(1859,4686035998006323879974),(1860,569521334739154296395780898948),(1861,77380587570814084632092834),(1862,1040432680737775752),(1863,1148548762367180998),(1865,140203236311206),(1866,8707894651362471149736),(1868,9335174023513095176360),(1869,828758550046343304),(1870,15089819494550180372486),(1871,15385147560759206117436),(1872,981897982155882520),(1873,1860038328989499417),(1874,127008694263955),(1875,77380587633858430155210914),(1876,4685968444013389815833),(1877,84122572824711),(1878,15385147558008279416877),(1879,1468229559052197894),(1880,115465033918153988346748950),(1881,16711688361),(1883,1153060609606721597),(1884,1540340480276619286),(1887,17114800321),(1888,3468402264857574055956),(1889,125908511531156),(1890,140754468692149),(1891,572024229797994543),(1892,1400689311288770625),(1894,9261373532570748764310),(1895,567044848352715553701045698645),(1897,14093884498193632993367),(1898,16980582584),(1899,140754199945369),(1900,139103322210457),(1901,16980385945),(1903,5436399685),(1904,1153045214564941984),(1906,1148555359436914863),(1907,1008890439305035872),(1908,1148557009912447198),(1909,3210030734989714432004),(1910,14020088513049064382509),(1911,4685765761686911189014),(1913,2576128491667288936085707345477676),(1914,1022438075987951764),(1915,1157562007659970644),(1916,136349710721158),(1917,117111277027461),(1918,30830043577577798159613956),(1919,274854425459296709797646221316),(1920,262463237744553761983627837444),(1921,17614096561584327188230061121174118446),(1922,210469454010749894714980565017),(1923,76775497444674020832575662),(1924,2435051291319650533380),(1926,136905774579814),(1927,3468379745756368805908),(1928,1008926177124515936),(1930,262470492037476332790507159556),(1932,1139532215585275928),(1933,119687567288493311217205314),(1935,120960574496901),(1936,1396163717401845785),(1937,990909025943101573),(1940,828750302635278483),(1941,828750302635253896),(1944,1860038328989302809),(1945,13208422760010325221414),(1947,129757741858853),(1948,14647106643978392584196),(1949,15385134050510213890067),(1951,1540282755446358035),(1953,6896247072506069346554818867683349),(1955,4685909891719535009814),(1958,141300398956680),(1959,1315079681447600149),(1960,13134550210374361653293),(1962,17114833145),(1964,15089914069593136472110),(1965,14020088513049668362285),(1966,12544240884268099321933),(1967,3763487110841554223108),(1968,231997674965759239698600960165566782870690562478080018),(1969,1013431426019229760),(1971,1720444884832075841),(1977,11363649248705133256724),(1979,227056332455986),(1984,32040223973969267557703684),(1985,981897982156111924),(1988,1135026966690889852),(1989,1144038015041675390),(1990,8301904129064598519968),(1991,136351589564512),(1994,125909249401001),(1999,228702579736598),(2000,77380661420849020724936866),(2001,9408979010358152175778),(2005,14020088505352482988085),(2006,114859316620739711664037924),(2010,14905446628856040955950),(2011,8264952076524132671509),(2014,1153061708313116847),(2015,1153045214564942032),(2016,8412526029114077519893),(2017,9335061429123425075296),(2018,140202833854684),(2019,309514329408786528776199782420),(2020,828755251309977736),(2022,10330320810210796642311),(2023,1008890439170834528),(2024,102266461036706),(2025,6862949995027451101320),(2026,95669055668379),(2029,9445872513897727434914),(2030,9408965480865357775002),(2032,38219929798108381484187811714356617352),(2034,5132066192780030702918518728491032),(2035,9335169495171838845081),(2036,11363649248705133297709),(2040,9482702907117525041288),(2044,1153060608197492932),(2046,8302039249149590962200),(2048,428359293447726618612752400430),(2049,4685909891720541642774),(2052,101166412513425),(2053,1261083213888143380),(2054,136349710737540),(2057,1148557009911980201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721028 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c49c89c717f9 0x36c2168df10a6e 0xef45d14887823e 0x23cc19b8cb715fe) (w 0x271c4e2881d06be 0x24e42548a3f1376 0x17142e087510e9e 0x37c429b853913b6)) (q (w 0x123421681a1110e 0x22d447b869b01b6 0x6244784337823e 0xc47a8895066e) (w 0x20cc47f86eb0ce6 0xdec67f433789d6 0xcdc1818a288953 0x317219bc4eb11fe))) (q (q (w 0x145c2bf45c58336 0x14dc30e48338aa2 0x47c801887711e2 0x3b5a44ec0db06ce) (w 0x227444a88ab8dfa 0x2e1219bc33709d6 0x27144f987210756 0x21dc3d681230242)) (q (w 0x1df21d5c367070e 0x16844148a8f1222 0x21de1dd80030bc6 0x21dc06b88d50ebd) (w 0x12345f68bf50a02 0x10b429c853d0b72 0x2b0c0d089db07aa 0x47c06d8df10ea2)))) (q (q (q (w 0x262c2b9890c885b 0x3ddc1c24573823e 0x10b42b9475f856e 0x3f0a216c675066e) (w 0x18bc5b08ea718ee 0x14dc7748939128a 0x2604468828b0d36 0x15ce33a80db1216)) (q (w 0x102e4cf840b1231 0xf542ee81fb110e 0x68421689db0b1e 0xcdc33a80db0ae6) (w 0x24641c28980885b 0x21de3758573933e 0x213a216c0db085a 0x2d843618f190c5e))) (q (q (w 0x224c34d86eb0b36 0xc2c33a842d1162 0x12343af442d866e 0x221c2e0809a8c5f) (w 0x2464488890f0ce6 0x37c44ed874f0c5e 0x18be08f80db0342 0xa2c339869b0d2d)) (q (w 0x18bc485898111a2 0x36c43b80db091a 0x22c433987348c5f 0xcdc185842d0c5e) (w 0x36c5148572885b 0x102e20580da8ae7 0x22c2317c6ff0312 0x10b437f862f01ba))))) (q (q (q (q (w 0xa8a216c3370616 0x10b4514837f0ae6 0x1a7c1a042a3866e 0x2d841a0c6c30d8e) (w 0x17bc2f687d0885b 0xa2c79080cf0f3e 0xc1b3848d056e 0x352a067c11f2006)) (q (w 0x27644ed874f0b82 0x26c48786310336 0x242c48886ff106a 0x1aa408f9003019e) (w 0xb2a04dc0db06ce 0x15b419085a1080e 0x400c091853f0006 0xc37e858c8517))) (q (q (w 0x229a165c8a51126 0x1d0c5af8b550b82 0xa2c00087970fde 0xd9c24688a901ae) (w 0x48c29f82b70006 0x45468590030242 0xb52190c0db2006 0x1cac51f8acf0dbe)) (q (w 0x1dfa203c7f70fde 0x4842038b8507aa 0x35c00184a7133a 0x36c15b86931152) (w 0x1a0432f85d5091a 0x228c37f883504de 0xc8406d83670616 0xcdc151809b1daa)))) (q (q (q (w 0x9bc2f3889684df 0x26e19b82a30136 0x2b8432e8d5317e9 0x47c0d086a917aa) (w 0xc041bf8981091a 0xcdc06d809b2026 0x9bc45588b084df 0x9be19b809b2026)) (q (w 0xf4c41f891d1e21 0xd643fa89af1d8a 0x1a1c32e8fdb094e 0x400c180837f11a2) (w 0xa8e37e811f01b6 0x197c15181eb1bb9 0x3f92151c3010d0e 0xc8618084a71156))) (q (q (w 0x87c03a80810895 0xc041908185037a 0xcdc04d826f0546 0x87e0c488fe8137) (w 0x16443948bf71ff9 0xe12137c52b0356 0x25f404d80db132e 0x2692151c09b115a)) (q (w 0x22b406d86a9019e 0x15bc0aa809b122a 0x33e04d89150546 0x13120aac55115e9) (w 0xa2c4d282a38dda 0x265c27583c1122a 0xc8606d809b12fa 0x16843cf86bf1c09)))))) (q (q (q (q (q (w 0x3984256871b0fd6 0x1c8438f84071352 0x123415b86930eb2 0x1404557829c866f) (w 0xa762468a150992 0x18a459583450dc9 0xe16703842c868b 0xa7429b834519ce)) (q (w 0x265c06d83c111b6 0x484376869b0136 0x264414589a5066e 0x13ac1e089470642) (w 0x245406d897d132e 0x170421c428b8136 0x55c36a83d503f6 0x101c3cb886b16aa))) (q (q (w 0xadc4a3848d0002 0x484091853f06ce 0x19943624001a006 0x265c00083c0853b) (w 0x1722000c09b01b6 0x269446d8e710dda 0xa2c4c384eb0002 0x604d891512fa)) (q (w 0x42958ed9019d 0x33e354843c8003 0x100a145c09b11f5 0x1aa47c7432180e6) (w 0x22b408f90030002 0xcde04d89a501b6 0x2a843b88c711291 0x3f9a1e0c359135e)))) (q (q (q (w 0x26c000828b05fe 0x354c50a428b866e 0x2d247ee8cfe866f 0x166c25488dc880f) (w 0x101a21cc6ed0d36 0x198c4a484f718e2 0x3e8407b81071096 0x22414083451f46)) (q (w 0x47c45686b91456 0x192466e86ed0d36 0xcda140c8db11f6 0xa2c14086ed0d36) (w 0x3e8a140c09b0002 0x1bb446d834519ce 0x26c000828b11f6 0x1d3a000c2810a6e))) (q (q (w 0x15646c1409b961e 0x84e10983888503 0x36c08f900311fd 0x13aa145c8f1112a) (w 0xa2e47d828b1156 0x18a4315841d18d5 0xcde37586731682 0xcdc5ba856b0839)) (q (w 0x3b1466e86731be6 0xa2c2758d170dd6 0x2dd435c8fbc8517 0x1dc0a5433791b6) (w 0xa2e14588fa880f 0x1a0221ec79905e9 0xa2c37f81690cba 0x5542c2416989d6))))) (q (q (q (q (w 0x5a447d428b8356 0x112e20588b082d3 0x182c7d0856b1f05 0x10b468d8c770a3e) (w 0x1cd407688b90d5a 0x19cc34d80011ab2 0x27143a98d508953 0x13163d687b1138e)) (q (w 0x2462225c4a90895 0x112c37588b101da 0xeec5f7444b8002 0x12341c383ab0f5e) (w 0x35a21d5c3670a7e 0x12a61b386191a26 0x5643d786950635 0xa4c57783890eea))) (q (q (w 0x3f82275c75d0346 0x121c0d38087058e 0xa3c2758875058f 0x16e42548fb50756) (w 0x38425384c30bc6 0x224c1b3853f1f82 0xadc0b488a9038e 0x1c7c38c8e9d105e)) (q (w 0x48c08f889701de 0x406d90030192 0x3b43b441c78006 0x3edc0e3844a89ef) (w 0x1bf45bd41c78002 0x102c33985988897 0x22e406d838109ee 0x2462205c00101da)))) (q (q (q (w 0x3b420586eb09ee 0x102e06d83810002 0x5a480181230595 0x14fc44b800101ce) (w 0x36c205815b1162 0x47db81c70b26 0x3b40d5863082b7 0x71e0ad86ff0002)) (q (w 0x56c0e386ff04dd 0x3842a5816882b7 0x1e4a0adc15b0002 0x5a40ad80010602) (w 0xf3403a83b082b7 0x6166da8857030a 0x269438b81232005 0x26442f182a31052))) (q (q (w 0x39c4cb8055128e 0x40b480db01de 0x1ae41a241c782b6 0x2d842168ac519ce) (w 0x1b92137c6ed11b6 0x1bb4315837d0722 0xb1c445426f84de 0x261c1d5828f09d6)) (q (w 0x39c46d8947094e 0x26941b384c301de 0x3844cb82b704de 0x56c000816901b6) (w 0xa8c2c985e48547 0x269429f84a91f6a 0x1c6438f882f04de 0x71c2dc86931d3a))))))) (q (q (q (q (q (q (w 0x265c02a8947091a 0x36c15b80ef01ce 0x25f40ad800102d2 0xcda02ac15b122a) (w 0x1bb43248ce70c52 0xd644d28cd319ba 0x236c51588ad054a 0x56c4be816901b6)) (q (w 0x26bc1e941c780aa 0x1bb425383590e66 0x71c0c288db0c92 0x5a402a815b11b6) (w 0x22b20c2c00101c2 0xf02137c15b054a 0x6144d2826f0112 0x36c00080e1038e))) (q (q (w 0x1540ad897d02d2 0x3b44568edb00ab 0x56c48a815b0002 0x406780548003) (w 0x11ac72e400182b6 0x3f4411a80d480ab 0x356081876e819f 0x36e5a48c6f0481)) (q (w 0x75c47186231885 0x441db415b83a6 0x27620b4c0150032 0x1b0a0c2c7570342) (w 0x4ac09241c78cca 0x8d65ea8680824b 0x277409f426f934a 0xb1e66582d48547)))) (q (q (q (w 0x46624a81190545 0x1a02151c3630711 0x1bac31942cb8dfe 0x127455e43378d36) (w 0x201409f434581fa 0xeae3808dba8723 0x160a1e0c0370981 0x1c1c50b8bf702aa)) (q (w 0x102e291892d12fa 0x5fa275c8b70af1 0x65a27bc08f021e 0x149c741456d8146) (w 0x1147af45738a2e 0x146c296884a808b 0x9f613e82408b1b 0x199c34e8c791095))) (q (q (w 0xeae18383aa8b33 0x182463c86671b1d 0x1bbc2ae88808b43 0x22222e4c69b0cf2) (w 0x121420245e58522 0x125477e462f8792 0x3a042d38a5e8c63 0x3f442146338bee)) (q (w 0x1a5e07e8c168c93 0x24b2356c0fd1291 0x82400346bf906a 0x13dc34b883f000f) (w 0xb4c16a832703b2 0x1e5c4428ac30a62 0x18c15b8ae91be2 0x47c09f819b0282))))) (q (q (q (q (w 0x1a5c00387fe8dbf 0xb5419381d909ee 0x18c2003c53105a6 0x3a8c74084c906da) (w 0x18c608f8003138a 0x20d446d85c91349 0x14c419b45c98a56 0x25f44aa88d11302)) (q (w 0xcde000811f1be2 0x158c78885f518ed 0x2604375833f0f82 0xb64122838e8beb) (w 0xf0c0aa46e5865e 0x222c2428581080a 0x1bbe41a852b12be 0x437786df12a9))) (q (q (w 0x66c0a080631be2 0x1b7e08f813f033a 0xcde36f85c9066d 0x3c841af88dd1349) (w 0xcdc3a789c715d2 0x1aa413746df823e 0x1fea137c11f15d2 0x1342898eaf0f8e)) (q (w 0x15dc21185790926 0xcfc29b84c9099a 0x19d42fa81a104de 0x2ba41af85c90dbe) (w 0x27144058f2105e6 0x1d3c3ab8ac3138e 0x435483370ea2 0x9be15b811f0b72)))) (q (q (q (w 0x47c4e289f30c65 0x1c43e43378a7e 0x4fc031819b033e 0xcdc3a7878b0282) (w 0x1afc4918b7b1472 0x1aa4137892d123e 0x1e15b8001023e 0x257a137c3071b75)) (q (w 0x15bc383826f0816 0x92a137c3810002 0x252403683710e0a 0xd4c29884f70d2e) (w 0x4fc0cd819f1116 0x44af88db023e 0x1d3a125c26f12fa 0x9bc4be824b066e))) (q (q (w 0x92c6e689a48497 0x400383ab12be 0xcdc7aa8918800f 0x24044858df10e9e) (w 0x245433a83ab0596 0x23fa003c11f000e 0x271c5748675145e 0x47c4788df10e9e)) (q (w 0x1c18688fb06fe 0x23ea125c00711ce 0x1c045bd426f800e 0x1c472824b04de) (w 0x92e02684cc800f 0x2dec003c0071159 0x8aa003c0070dfa 0x641d8422b8a62)))))) (q (q (q (q (q (w 0xf441e7841d002a 0x3954429884484df 0x257c29888db12fa 0x2dbc4398eb10002) (w 0x24b4574879d0f3e 0xb2e07088fb023e 0x245219fc11f1d61 0x1e00383110596)) (q (w 0x197434e83511095 0x14c446781c70d86 0x4382895f06a6 0x92c3184007800e) (w 0x71e4e2811f1d02 0xeca125c53f1815 0xf0c24e849b083a 0x12ec1f183eb0796))) (q (q (w 0xed2165c403080a 0x12742ee8c3703a6 0x130401783f70cd6 0xb2e33a82cb0976) (w 0x37e4188c799160d 0xdfe29f836715d2 0x8aa003c44b000d 0x1121d5c69b0b36)) (q (w 0x11626484cb0a7a 0x236c4d286ed0755 0x112c000895f000e 0xeae2b58ee8800f) (w 0x1d5c4e280450285 0x146c2968f82879f 0xd401780bc87a3 0x150c24984c8805f)))) (q (q (q (w 0x1c4c3a480f28817 0x9416844938006 0x125479f45138926 0x112c00388ac8b37) (w 0x27e04f80bc800f 0x2f621784530029 0x377a229c77b19b5 0x182c11745138a26)) (q (w 0x8be36186c70d3e 0x12e22e4c30b184d 0x2f746ef45f58936 0x27145824631827e) (w 0x4fc3a8874f1586 0x14c40d4822e8c67 0x78c170422f86a6 0x126c33846bf85f2))) (q (q (w 0x1b7e0ea81d7083a 0x30d21d5c6290755 0x1a7413746ef8cca 0x1a12380cd911ff2) (w 0x35ec469471394d2 0x15ac703471b83ae 0xd0662f83408e67 0x18c239ac46d0805)) (q (w 0x37d41204743823e 0x199434f81e71fa2 0x1fa479041e78c06 0x3a6433282dc8e93) (w 0x180c6c88a071526 0x1d6629b863285bb 0x36a3aec41d0769 0x1ccc1a640db86ae))))) (q (q (q (q (w 0x15ac308434d9c66 0x52c24e8da48c23 0xec2399cf1f0976 0x1ccc260812b024e) (w 0x1d7e08285311e3e 0x1cce0d281050e65 0x124a3b4c7a10811 0x214202459b8b36)) (q (w 0x320c62387de8ee3 0x27142754793834e 0x11bc66844eb93e6 0x2ae427c47c188f6) (w 0x1f1e0908f3889f3 0x1d7a3f4c0430e31 0x38c390475f834a 0x1bb41c247fb81d2))) (q (q (w 0x8be382822e870b 0xa32402c3c907fd 0x2752146c62d0152 0x17042664835848a) (w 0x26e2427c9c51d02 0x1682429c1d103ae 0x22d43af45a18a46 0x21de24d8bd890af)) (q (w 0x35aa440c1b71519 0x10243ba871f0f8e 0x11e4008488786c2 0xf6c266489d88da) (w 0x12546c0411d823a 0x8f411c80da892b 0x32606484929157 0x1e02249c6fd0be1)))) (q (q (q (w 0x3d1a2f8c2950e8a 0x37e46cb4781823e 0x22de29f811f1a3a 0x3fa245fc36711fd) (w 0x232e15b829315b6 0x234e34a836b0da5 0x7743a3832905a1 0x3fa41018efd0eda)) (q (w 0x2d7c57f82f10246 0x80e15b879f0e56 0x12b23b6c62518c1 0x3b409f48d59636) (w 0x23662fc8d7c91af 0x208246ec70912fd 0x2f9a410c36d03fe 0x349249cc65d0cc6))) (q (q (w 0x75c338433d867a 0x4484493f83aa 0x96c74a4945920e 0x4477494d8b66) (w 0x5e4018809892db 0x25b4476403182f6 0x337c0008e828133 0x1c1c2ab859082f7)) (q (w 0x51401184b28b23 0x28fc405875701d6 0x147443b47079006 0x50c00f813e90ef) (w 0xccc1958ef2803f 0x2d5c00f872092db 0x1eb43d889c70ea6 0x50c05785789307)))))))) (q (q (q (q (q (q (q (w 0x47c751874f1002 0x7c3f48142931b 0x1e7c3ab8b5705ea 0x14f42068d211016) (w 0xa443ba877b131a 0xe241c683330656 0x3c523f4c11f1bae 0x7c0a18d210086)) (q (w 0x292c5ab82f50a7a 0x1ed44e38ea30ea6 0x375c3f487ad0f62 0xab406247e9823e) (w 0x34b24c6c487055b 0x104655499d8812 0x26d66bc813f028a 0x10324eac67518c1))) (q (q (w 0x8c1d649db8a0a 0x51425984ad0082 0xa443bb4041827e 0x27760218f008eef) (w 0x27be331866f09b1 0x28161d983b509b1 0x3c1a503c30b0fbd 0x1d22506c40f085e)) (q (w 0x75c2ee4749856e 0x19f41f381d383a6 0x1c245bd4a0f919a 0x12c615884b0943b) (w 0x4c46d8a070599 0xb364498017001e 0x1b7a11dc23b0a8d 0x3bc00445478d42)))) (q (q (q (w 0xc3a004c2b701ce 0x1d32187c14d09c2 0x124425644e181ce 0x1d362908bce8dbf) (w 0x15d2184c3091afd 0x104c2a34a079a86 0x35bc2e54547882e 0x28ae1a58be28b97)) (q (w 0x376a386c70d143d 0x6dc5754a1f977e 0x28e628a8582945f 0x3902522c65d17ad) (w 0x3ac38f4a5b856e 0xec42004a6581ca 0x2440ba4a758766 0x2a2629284b89503))) (q (q (w 0x1434282853d1535 0x2aae33a820a954b 0x2abe33a8baf000d 0x1a8435180cf1d1d) (w 0x1be470c86230cca 0x1a8e32884ca819f 0x2ac6038807d101d 0x258c74186f50501)) (q (w 0xa0629485250a32 0x287e2468a1f1381 0xb5c32986591649 0x273c7d642d78f1e) (w 0x11fc640478f9586 0xd84552447388e6 0xe242bd857904d6 0x2ef4717447f871e))))) (q (q (q (q (w 0x2a6447f81e90606 0x329c54d43039232 0x260449881a11352 0x1a3c3488c290e16) (w 0x1acc2fe85fb0ca2 0x271440e88610d6e 0x206c40888170f6e 0x162c4a7899f0b52)) (q (w 0xd942fd8f028b53 0x11fc29e86b7191e 0x21846508389071e 0x205c3db884f1496) (w 0x206640d88111032 0xe2417a82011305 0x14f43d0840d0812 0x68408f89c7109e))) (q (q (w 0xd942228f029037 0xe3c23f8c8f0aee 0x1eb442c88010712 0x16ac2fe85fb1036) (w 0x24c40d08dd71032 0x16a4614870b1302 0x140435d83b9134e 0x12ec25e8327023e)) (q (w 0x1a243308a911506 0x162c4a7899f0d0e 0x262c1808c27132a 0x258c0f581d90222) (w 0x269418188b11232 0x11fe1f6876c8607 0x8c4129825d1175 0xc0e18188fe8b53)))) (q (q (q (w 0x321a1e0c03b0781 0x2f740a141bf837e 0x308a3b6c11f16a2 0xec5de48198662) (w 0x1984082814f097a 0x2694044830b0d0e 0x384163481b91fe 0x219435186ae858f)) (q (w 0x1a8e3c5872b138a 0x4fc00f80e3110d 0x1e5c3a888651942 0x1e3c1b2872b0f5e) (w 0x269c198881916a2 0x7644a7899f157a 0x12ec280811f056e 0xc1c49882c70cc2))) (q (q (w 0x3c3415b811f0d12 0x1a0445881d91522 0x223c18381b2903b 0x238c0d0819f1262) (w 0x24c418386848367 0x223c25c819d0cc2 0x15446408473085e 0x66c2c185890e52)) (q (w 0x260429281b31302 0x6ce458881d0366 0x1b440680fd0f91 0x6cc385893080db) (w 0x10be4d288ff1036 0x11ce34386611ba1 0x11cc10d862f1301 0x14941e0806d03f2)))))) (q (q (q (q (q (w 0x6840ce8981111e 0x2602036c2c90336 0x12f21e0c1b30e12 0x232c78444738932) (w 0x7c67180e3110e 0xadc08f876d027e 0x27144e3894f133e 0x38c77e462f8662)) (q (w 0x4fc179801f19c6 0x18bc15b811f0eda 0x27144e3894f12e6 0x4cc406462f8662) (w 0x126452886858262 0xec01b84bc8e53 0x26fc5dc476d8932 0x9743d184df0a6e))) (q (q (w 0x7e434287290462 0x18bc24c86770eda 0xa3c4c582c903b2 0xcc44c7838f04d6) (w 0x1d5452587af17aa 0x1b43c587911586 0x10bc1e088b10366 0x269418188ff1036)) (q (w 0x2af44d341b392c6 0x2d4416a833101c2 0x269a1e0c1d9056e 0x199c5a883311356) (w 0x7e412e82590782 0x13021e0c2c903b2 0x2d4419889a70a62 0x6cc1e0803b006e)))) (q (q (q (w 0x258c181842f03b2 0x221c3988d608367 0x38c6718efd0e2e 0xbcc09f8143003e) (w 0x27143aa87af003f 0x1e2c3c88ac3138e 0x25cc586836516a2 0x253c4cf81150d0a)) (q (w 0x7a1e0c2b71162 0x27144e382b7023e 0x9ac3c887550f16 0x2b0c3d78389071e) (w 0x22c44a7899f16a2 0x12e42188404803f 0x159c2b08c8104de 0x126419187a30436))) (q (q (w 0x7641e0801f12e6 0x206c21788b100da 0xc0c47f81b303da 0x9ba00fc9a512c6) (w 0x1e8c4a884b90ace 0xf0629884990d0a 0x1302317c2c70975 0x199c4d585af058e)) (q (w 0x14c415b81d90c5e 0x7b41e08973023e 0x7c1938331134e 0x2694217806d0366) (w 0xc0c40d88b111fe 0x1474008401f92c6 0xbfc717406d8a5e 0xb1e24e8d4c8367))))) (q (q (q (q (w 0x97a181c4490f75 0x1c242bf425f834a 0x18f420243c188e2 0x112628e84ba885f) (w 0x12ea2d7c5250b01 0x23f2317c49d01fe 0x1be465847179856 0x1cc63068ab68e53)) (q (w 0x423b6c53f1a01 0x3e0a3ddccd507c2 0x1f2627884510862 0x129c2808ab90975) (w 0x207653486889037 0x2072430c1010295 0x3d5448b48cb8e12 0x260e5348896929f))) (q (q (w 0x245c2538c091289 0x15843dd84de928b 0x1fb624c80050fda 0x4c41e88de51085) (w 0x22e43f68ad31a72 0x241c48b84990cee 0x279470643d1928a 0x148c340866118f2)) (q (w 0x251448389170dfe 0x225c45b89008fdb 0x246476a85e7060e 0x2424557890f129e) (w 0x242c472891707a2 0x4c450243d18fda 0x28523f6cd550266 0x123452049458a7e)))) (q (q (q (w 0x30ec0a3494f8a16 0x2c441d041478ce6 0x1f562b487d49357 0x245438583070d31) (w 0xd3c3138ba88d33 0x8fc4d849e59622 0x2a660b08194847f 0x6a4509829f1621)) (q (w 0x1a64472429f973e 0x14fc08f823e8d33 0x11fe33e847e9427 0x15ea302c6051b81) (w 0x14747c14aa58722 0x291652284e2955f 0x6421fcc3f90981 0x1ac421812502ba))) (q (q (w 0x1f2405b80770172 0x9c02580f0816f 0x12b425584c71366 0x200c4008a3f138a) (w 0x2e6246853f0aea 0x387a078c46b1f05 0x14644854191825a 0x3c6485843101e2)) (q (w 0x1fa2263c0dd1229 0x9b44ee47e98342 0x2d5c17a81430da2 0x1e7c3ab89f3071a) (w 0x322c40588010f6e 0xccc195851d120e 0x106c1b38b87003a 0x230c70f81150262))))))) (q (q (q (q (q (q (w 0x22e448889030cee 0x1a343e4850108c6 0x24541e884c71232 0x1a6448080f10342) (w 0x277629f85f29187 0x240407888c31212 0xf4426389190d32 0x38741e848c3922a)) (q (w 0x642559c80113e6 0x2e448441918cee 0x225c28e89070322 0x118c26389191186) (w 0x245407887c90a02 0x2dc53481528173 0x2e40d28535020a 0x1aa421880f10ade))) (q (q (w 0x1c4a05bc91507a2 0x240455989190ce6 0x225c48a80f10d32 0x140423181a30af6) (w 0x131e07886991202 0x225c26380b710f5 0x19dc24c84d8816f 0x1f2405b8909098f)) (q (w 0x1aa4078856f0a6a 0x3e0c227891507a2 0x245205bc4310172 0x387448c47138d02) (w 0x1c4c461c3d10ce6 0x24242bd880113e6 0x113c05b81a1098e 0x118c05c8f830a6a)))) (q (q (q (w 0x1aa421887c90a02 0x24541e880f10ade 0x2a6a05bc6991202 0x2dac70e40b99352) (w 0x24045f885010a7e 0x245423183d10d32 0x14d2389c0f1016e 0x10c420b844f098e)) (q (w 0x6840c888969567 0x2ae632c8bb6956f 0xd9c7b382f115f2 0x323c5f88acd8d1a) (w 0x38423989071942 0x1d5c4e789f31be2 0x200c40087b70f3e 0x118c481857b1016))) (q (q (w 0xfd427280b70a02 0x13641f3890f022a 0x387c0c8889709e6 0x19dc34c8901156e) (w 0x1c4c4848ab31f06 0xf4435480f10ade 0x2de21887c9122a 0x3c636286370d85)) (q (w 0x13ce3358e1b0cce 0x3e0a333c43507fd 0x210a389c5610ace 0x277c7b347c98262) (w 0x6d624281b493bf 0x3272242c07f1b49 0x29ac3e44ab38cf6 0xd02567c53709b6))))) (q (q (q (q (w 0x159455943418e0a 0x1ac04f47058c52 0x161c05b8582813f 0x193437d86349567) (w 0xfc47144ad18c8e 0x1d41f2880487e3 0xf0c29784b8900b 0xfa426d871315af)) (q (w 0x318a56dc1330932 0x4247914ae38212 0x2bd624c8ad695d7 0x1c4a324c10f0c91) (w 0x22e43dd4af595ea 0x210a57bc4991bf6 0x13d433883cb01b2 0x126425e84bb15ee))) (q (q (w 0x27c42638d450cee 0x27c43248af50f46 0x2b6c324467195ea 0x3441d94adb9d86) (w 0x34626389f10f46 0xfc2338cadb0ce1 0x192424c83f18266 0xfb455746498ce2)) (q (w 0x37ec25d8713098e 0x192624c86710c92 0x2452338c1330f91 0x1c3c3a646498c92) (w 0x2abe28e8bd68f93 0x34e25c80d309fd 0x2d0227fc6ed13d9 0x1a6c3718ea70512)))) (q (q (q (w 0x37940688cb28513 0x1bb414440d18932 0x26ec4e78bc893db 0x23f418588ae95b7) (w 0x17741fb8e5a95eb 0x19d42c782150436 0x2c060968a0a95ef 0x9f2275c53f09d5)) (q (w 0x3f2213ec31d04aa 0xefa582c0830616 0x195425243bf8046 0x2c3e2518b148cab) (w 0xf2352c4a30d49 0x44504b15821a 0x9bc2d84b17913e 0x257c000896e84df))) (q (q (w 0x123c28384ee9637 0x14542908cd089df 0x2c9623c8404963b 0x109454d4b2b8786) (w 0xe3c1c486b704d6 0x942596cca1191e 0x9243584251862a 0x12ba59ac333070e)) (q (w 0x174c17a4ac99592 0x15ca2e9c48d023e 0x19dc39345738a46 0x2d2e3798b7a9683) (w 0x1afa0c8c5610321 0x19d42eb43498692 0x2abe24d8aae8d7f 0x79a2d2c1bd0b49)))))) (q (q (q (q (q (w 0x19f43f641bd837a 0x9462f4825083cf 0x2832229c5eb08a5 0x8b43bb47ed886e) (w 0xc004422d9e06 0x1dde3d28b2c8013 0x1e9645780ed122d 0x3efa302c3c50c09)) (q (w 0x35ca506c5190aa2 0x15740674b2d8666 0x2bee57d8b90819f 0x19945ca827b0bb1) (w 0x19dc501427b8cf2 0x133e38584ce96a7 0x139e34784e70d65 0x5140a1811b1509))) (q (q (w 0x68408f8d9496ab 0x3ab42048b8296af 0x3bac38f8331056e 0x48451f84ab004e) (w 0x29046ca88030246 0x2d66285848d1a3e 0xbc25aec3cd0b69 0x292218ac317062a)) (q (w 0x395a18bc67d0b1e 0xc0c2644a4981fa 0x28e2181c11f1bb6 0x155c4b84a398aa2) (w 0x8542014b6395e2 0x2dbc29b831096d3 0x2d8c08f83670f3a 0x1a22188c8af122e)))) (q (q (q (w 0x269a46ec56f11ba 0xc460c481cd0622 0x208c3cf886f13bd 0x542413c367104e) (w 0x1494706486f825a 0x6ac1858310922f 0x24bc1808dc912e2 0xc4647e88dd060e)) (q (w 0x39b2430c07f10c1 0x1bd40da48dd89ae 0x1bd60b08dea836b 0x13aa4efc5c714bd) (w 0x13ae3a787571016 0x221a5b1c3111345 0x48c2e648879ad2 0x188c0a345cd87b6))) (q (q (w 0x158c37141478de6 0x45436546e38d42 0x268c5b1897f06fe 0x1c2c5ea892f11fa) (w 0x2bd434489a3115e 0x2dae45781a51346 0x47c4ec83391e1d 0x266c0d080ed091a)) (q (w 0x2dac5b1897f1296 0x25fc29f8d568673 0xce4497830716c6 0x22325b8c9a311fa) (w 0x2e640cf81fb2012 0xadc08f8b711e1e 0x3b419c892f060e 0x2d8c4bf848d16d6))))) (q (q (q (q (w 0xe9219cc8fd1346 0xffa1d2c19b0696 0x18d44df83b908da 0x1bc45d48285095e) (w 0x237c09e80631616 0x384515413d8562 0x1d5c51f83a5027a 0x47c4d987f70fde)) (q (w 0x23844d3853f091a 0x19d41588b6312fe 0x198c1a483010e16 0xce41e888fd099e) (w 0x3b5c457413d9346 0x268c1e8870b027a 0x224457413d8672 0x269c09e892f054a))) (q (q (w 0x23f41e883011b46 0x2d8c4bf89a30672 0xa9408188ae850b 0xf441808da3134e) (w 0x25fc4d1833911fa 0x4f609e892f16c6 0x7ac0f48e891a79 0xc046388e9b1d1a)) (q (w 0xc04142813d0ede 0x268c47e833907a2 0x27f209ec4c3094e 0x38bc51e885d0cde) (w 0x23f417f813d12c2 0x2b8c3378bc4850b 0xbfe17f88fc8673 0xd2624e815d0e45)))) (q (q (q (w 0x53c7178c530e2d 0xa144b843a58216 0xbfc1d2810b025a 0x25c409681b2850b) (w 0x40c1428961027a 0x4be0978e528367 0x29c20d9c1b311f9 0xd841c442858a6e)) (q (w 0x323c43287b705ff 0xe9634c89010656 0x184a267c4831c49 0x34ea131c263087e) (w 0x684645443f87d6 0xcac15e8e108de3 0x131608f84c48e2f 0x271c4e28c0d05e1))) (q (q (w 0x14dc0d58ab28e47 0xf446af89190be6 0x232c44b86991202 0x20b42f1476f8e12) (w 0x874624488d8f42 0x23860d58c009197 0x2422515c4571721 0x39b23b7c76f1b92)) (q (w 0x232e21a843b1196 0x137251eca650ef1 0x2042024ab38ce2 0x2046994ae3879a) (w 0x225c0d08d1e9617 0x21c45258d0b16c7 0x241c26e85370da6 0x1a3432483670ce2))))))))) (q (q (q (q (q (q (q (q (w 0xf443b7890b1232 0x128433b86991202 0x2aca338c3e91086 0x210c25086710ad2) (w 0x2d8a338c67707d2 0x241c4388a4b175e 0x1a343248acf14de 0x242c3388d5f1232)) (q (w 0x1a6448083d10ede 0x1c4c26c46718cee 0x351c560889d093e 0x14dc5b246d38cee) (w 0x1a6448083670d1a 0xf4432489070a16 0x37bc389c76f1216 0x27cc56648438cee))) (q (q (w 0x202c40188010f3e 0x209c0ff85d09567 0x21ec2338af91536 0x162c0b08175034e) (w 0x24343dd80350072 0x118c5718b0b080a 0xccc2a08ab30de2 0xe945b28aef064e)) (q (w 0x45442188971662 0x240c48888b909ba 0x24041b3868d0cee 0x1924483850b0d32) (w 0xf543b7890b07a2 0x1b4c38983e7121e 0x2c2a1d2c6710102 0x2ada324c011113a)))) (q (q (q (w 0x192424f83a50ac2 0x1a6448086d307c2 0x19c4040876f1216 0x32c52043a5850e) (w 0x2be43b0848f09de 0x200c195833306c6 0x15dc5a78b65144a 0x105c29a40cb8d1a)) (q (w 0xe94472448f881e 0x399401689b8874b 0x2774143402d8cd6 0x242c1d2890907a2) (w 0xa1e34c89010ede 0x2ddc1ea8cc10a95 0xa1c44b86991202 0xe94484890707a2))) (q (q (w 0x164c4d0876f1216 0x13be14388970616 0x2ebc5d681251a15 0xa1c44b84ef121a) (w 0x13be1438982824b 0x1abc22b8fd11769 0x1a342018f83064a 0x14740b9816b139e)) (q (w 0x21ac48c8187016e 0x13e4717881b0976 0x198433188c30ce6 0x129c0828b190cba) (w 0x23940448125175e 0xf443b7890b1172 0xe9448486991202 0x2de2778287112e))))) (q (q (q (q (w 0x2202092c2510d65 0x404203416b8e1e 0x61e0d585ae8203 0x1d12143c5251f89) (w 0x2dc48a432586ca 0x61e2ae8186816f 0x1c2c1cf833d0745 0xce619c8868867b)) (q (w 0xe7e28b852719bd 0xc6a1d1c58f1b71 0xe9634a82bd06d6 0x37e429f89e71c21) (w 0x147460d43d18342 0x115e08f837e880f 0x69c0b68d9d1621 0x13be1ba8b1082db))) (q (q (w 0x36aa27cc56518d9 0x4f44b0451780e6 0xdc419e452792e2 0x34ac17e870b18d2) (w 0x171c2fb433d85fa 0xcf619e80b68ce3 0x12b234ccd791955 0x43c4fd46d38a16)) (q (w 0x1d8607688908e27 0x25141798f7706dd 0x377c08f8f21066a 0x1e7c246850b056e) (w 0xbdc3f087eb0e56 0x23bc1c0836f81da 0x264293476f9d66 0x3acc4768eb30ede)))) (q (q (q (w 0x26e401b8e2a8edf 0x133240dc3c91c4e 0x209e3fb887313be 0xc9c1d089391a49) (w 0x1a2421c8b516a2 0x38c08c8141033e 0x7743a28d6d0e5e 0x1d5c395884303b6)) (q (w 0xd7c1b6836b104e 0x23dc29f8f2105e6 0x210a034c11f056e 0x234c1af836d059e) (w 0x2dbc4398495160e 0x1e5c3ce879f1586 0x47c47b853f00d2 0xf6c1008b9a80d3))) (q (q (w 0x14fc47988f500d2 0x2dec75f88ff0006 0x1a0432f86611036 0xb24759876f0e16) (w 0x275c75988ef067a 0xe4c4f240698e16 0x76e154853a8233 0xc240348eb31129)) (q (w 0x228c386889480d3 0x36240298e6c859f 0x23c21c9c48309ae 0x116c668421f843e) (w 0xe4c1fd8c9b15f6 0x16242788b7b0a46 0x285224ac1cd0906 0x361474144d781da)))))) (q (q (q (q (q (w 0x13c4280853709ae 0x73438584830b12 0x3acc3858495023e 0x1c2c24185890a52) (w 0x1c2c2418c00892b 0x135c6c28cde89af 0x120c2c484f1092a 0x1c2c4eb81cd0e16)) (q (w 0x1a41678eb311e2 0x23b2034c309067a 0xb3e47888ef06de 0x290a034c1a900d1) (w 0x235c7e387510cb2 0x2be4229433d81da 0x135e29f894e892b 0x28a4548800112c5))) (q (q (w 0x12c780472f8d0e 0x2d9419a832d04ee 0x28946ca80e701de 0x135c5ed868d0eda) (w 0x12e285848d0a7e 0x14fc6ca865116c9 0x135e2a886f484ef 0x18640ff8c7f04f1)) (q (w 0x2a9a138c36d04e2 0x58e350855f02c6 0x166a13cc5250b05 0x10a42ff459b804a) (w 0x19ec2af8e1e8853 0x1bd62908a868bff 0x132a3a2c3e507f5 0x33ec4da476f8f8e)))) (q (q (q (w 0x64c22e818e8f8f 0x209e15d8f3a9037 0x28ba21dc43b0c25 0x1cc2421c4830e1e) (w 0x153470642ab8556 0x6ce0d988ae8a9b 0x62434c7bb09c5 0xc444bf46a58d4a)) (q (w 0x22465188d7c90f7 0x1dea44bcb8f0999 0x19ac52848b98666 0x23965a687ee9187) (w 0x293a46ec48311b9 0x2df46be85010bf2 0x2b0c39587af10ca 0x2406198868d0906))) (q (q (w 0x248417b88671da5 0x219e10c80ed1262 0x240e28f85331d05 0x176a483c06d1bc9) (w 0x26c21f6c62507da 0xdba484c98f15b2 0x409e836f8432 0xc0a486c8b11217)) (q (w 0x271c4e287550752 0x1e2c3c8850f0a0e 0x47c07689c11762 0x409e8331091a) (w 0x1c2460e88b10607 0x267c2dc870d1262 0x26042e4890c8753 0x280c4b980b70752))))) (q (q (q (q (w 0x18e420143a98cea 0x417b813c921b 0xea61d488fe921f 0x1a45ea82191261) (w 0x118c73e86c49223 0x244405b49158a02 0x22c2488cb7b14c2 0x2032488c9110b92)) (q (w 0x351c20180751d4a 0x24444c08abf1f16 0xea647f83a907ce 0x1a12486caf71219) (w 0x258c6648e310796 0x13c464046858752 0x2bf422d84bb1bf6 0x20410a880d0bb6))) (q (q (w 0x12641f3868500ea 0x258c33a86870fae 0x147452446858752 0xf0c21883fa9223) (w 0x176c4888a4905da 0x20403a880d042a 0x19d41d489630d0e 0x4ec3aa885a85db)) (q (w 0x12f425c80e10a02 0x12740ce82ed07ee 0x204043880d111e 0x22c408f806300ea) (w 0x25cc00389a70662 0xc1c4988baf0d0a 0x298405b86750d0e 0x23209dc3a912c6)))) (q (q (q (w 0x17ec39c8043008e 0x3eac0ee899d1dfa 0x1e3c756873f05e6 0x1ebc3d989c7139e) (w 0x2c341c783650f5a 0x47c15b8003033a 0xacc44740438662 0x1c54111828f0086)) (q (w 0x38f44c5899f0b72 0x24c445880b7003e 0x1c4d38687060e 0x2ebc530868512e6) (w 0x31c280813b0cea 0x3202021c3a912c6 0x2b04201846d1222 0x4ec1d489630086))) (q (q (w 0x29d43208d648087 0x11e20184010796 0x29d411183cb1e99 0x10c02383eb0e2a) (w 0x258c5bd801f11c6 0x1922021c13b0752 0xf8c53a83cb0bea 0xea44b188e307d6)) (q (w 0x238c02380430276 0xea44b18b7b003e 0x258c0218a490276 0x44c18640438752) (w 0x23fa023cf1f0982 0x1ac1da40438086 0x2dea035c14b0202 0xc1c613408d8e16))))))) (q (q (q (q (q (q (w 0x4ee24c84b8818f 0x377a176cb4b0085 0xd8438b43a98662 0x3a847e8873087ef) (w 0x158c2b5837b0b76 0x16e438d8d07028e 0x100a1bdc6f3183a 0x10042ed85f5817a)) (q (w 0xe1c13482028c93 0xb4c091859a8d0b 0x1cac59d8ae905a2 0x3874439886d0f3e) (w 0xadc1bd80430a7e 0x294c18080b70662 0x29242978ea08e2b 0x241c0f388390ac2))) (q (q (w 0x3a1c0fd83f107da 0x228424c8b4b0086 0x294c44f88930e2a 0x2bd20f3c301016e) (w 0x79e18581e70896 0x27cc2ec86151ecd 0x2df4591885903f6 0x287445143f18d1a)) (q (w 0x79e613830b03ce 0x22822ecc30115e5 0x2824101471588fa 0x392c3e887af10d6) (w 0xcc424682b70006 0x2d42101c3670d1a 0x80c2cb85951122 0x29c2101c3310d1a)))) (q (q (q (w 0x1444725854510d6 0x20a43e283f1075e 0x80c45285e10b1e 0xcc406780430d1a) (w 0x11f4454889901ae 0xb3400186750b72 0x12342ec80b7056e 0x33e034871503ce)) (q (w 0x19d40678baf1145 0x80e28083f0819f 0x33c43d85c9162d 0x3c6a067c1e7094e) (w 0x12400443af89c2 0x400c7a182f68013 0x27d44358331147e 0x142c24680031c3a))) (q (q (w 0x1241bd80428093 0x22bc45080691132 0x79c25385c9162e 0xbde5a980cf819e) (w 0x81c1f689511d41 0x1bf4745842d0c12 0x142c45780cf059a 0x33a1bdc50103ce)) (q (w 0xdee1bd88a31b92 0x21943cf800915d1 0xcc41b38e8716fa 0xbc400482ee8a23) (w 0x14441764009856e 0xcc43f28a1d1146 0x130c17b80b706f6 0x22ba0f3c1e7019e))))) (q (q (q (q (w 0x172406781e71812 0x79e5298c26819f 0xbbe47880cf819e 0x1dca17bc0cf1129) (w 0x11342298b3909da 0xbbe50e82ee86f7 0x23ba229c12d1919 0x126c22444ed819e)) (q (w 0x16565c685ba8893 0x31204fc1ad013d 0x373c5bd80850c76 0x33c479459785de) (w 0xbdc0d685970b93 0x1c9c31b894c8b2f 0x373c2c7867516f6 0x165c47982ef019e))) (q (q (w 0x313a2cbc2f7019e 0x18dc2d945d9986e 0x2dec1778dcf0b1e 0x158c36e81988bc3) (w 0x3874681804302ce 0x1e2c6e089f3078a 0x7d409382d104ba 0x17841f183b303b2)) (q (w 0xcc42ec820b08be 0x2dec39380b7056e 0x79c16680cf0cea 0xbbc6e7858f05ee) (w 0x6641e68a4c8333 0x2b7c05b419985ee 0x165c0cc88f283eb 0x18e45bd4199819e)))) (q (q (q (w 0x6642e482ef1b9e 0x10a0ccc0cf11de 0xbbc1af8367028e 0x1edc342414783ce) (w 0x3874743887311ee 0x16e417683310006 0x6640f382ef019e 0x2da0ccc14709da)) (q (w 0x66617b8199107a 0x2252105c8c31931 0x9760cc80cf1682 0x37c0bb866d0405) (w 0x304208818d01ea 0x12040498d55013e 0x6440968cd10202 0x7ec44a887907da))) (q (q (w 0x66416686751d0e 0xe240d1819b056e 0xcc41778387051e 0x79c0a3825d016e) (w 0x9cc1bd40c1819e 0x26c43688fe9083e 0x6444f98ac319a2 0x22543d687af07da)) (q (w 0x3a1c06081fb11ee 0xcc45a580430d1a 0x16e412e80b7056e 0x79c17780cf0006) (w 0x23b2060c1470332 0xfc431b850b04de 0x163c6e78b7b0322 0x3a1c0fd88f307da)))))) (q (q (q (q (q (w 0x2d0405b82b70662 0x79c17780cf0cea 0x33c44a80c10332 0x1bac14440c185da) (w 0x33c22588fc81bf 0x24542bc40c18182 0x22fc0d089e10aee 0x3041ac88f111ce)) (q (w 0x2dec37f868705fa 0x19947318f550086 0x136429b820b022a 0xf9c5308c990cd6) (w 0x33e53080990cea 0x406050837d0329 0x4045ba8bcd1501 0x239a0a3c0fb02ba))) (q (q (w 0x19d434382fd14c2 0x2dd20ccc0b7031b 0x79e08081750122 0x12ac6ed8edf0de1) (w 0x1d5c51f89c51016 0x123428587510e9e 0x12ac69a86f08407 0x1fbc4e28a3f1002)) (q (w 0x80c0a18063008a 0x6845fa80eb01ca 0x16e4285848d0332 0x298447680c1023e) (w 0x149c53088ef016e 0x23c2022c0b7019e 0x1145bd8a610e12 0x134c6684045816e)))) (q (q (q (w 0x10c03189c31aea 0x20043ab8d3f0286 0x23b40d08d1f1016 0xbf406088e711fa) (w 0x82c08a80cf0d0e 0x326433584d90a6e 0x33e33a83e714c2 0x1140678a1d11e1)) (q (w 0x1002022c0b714c2 0x1d72067c3eb186e 0xf8c29781998022 0x127425a80cf1556) (w 0x19d4530866b0936 0x203c3c0815a8407 0x1ff412ec7ff107e 0x9be1ea84bd058e))) (q (q (w 0x9761ea825d0765 0xf0c12e851d0031 0xf8c1f383eb04de 0x19d434382fd0182) (w 0x23c2137c20313fa 0x4c4105428994c2 0x9da177ca6111de 0x14040d082ed06ce)) (q (w 0x6360c680c1023e 0xbba125c3370495 0xbb20c6c289031a 0x92e28080c10496) (w 0x13c42ed85f51c61 0x82c3eb8985009e 0x27f453088ef0fbe 0x11bc21f420b8cea))))) (q (q (q (q (w 0x1124297887d18fa 0x6840cf87ff0222 0xbf4060820b0496 0x80c4fe86750d0e) (w 0x11450e818d04de 0x2dc53088f1016e 0x16c324418d943a 0xf2c0234203809e)) (q (w 0x126c05e85d6808f 0x44425d84c10cd6 0x44416540bd8cea 0xedc55540bd817a) (w 0xbf4023862f017a 0x2f653086750d0e 0x2f41f383eb04b9 0x28740c6862f008e))) (q (q (w 0x19d434382fd008a 0x11605b8a610182 0x254a023c0150331 0x3ac3f940bd93ba) (w 0x291c2bb418d81ca 0x77432a8aca8333 0x92e1948b888417 0xe5a137c5370f45)) (q (w 0x309c1f38e63121a 0x10bc6e0427796f6 0x2341868af716f6 0x30409b80450592) (w 0x18e44ea4289984e 0xb1435242cb87ea 0x97400b883b058b 0xa2416585d90806)))) (q (q (q (w 0xc3457b84271f2a 0x9dc046860506a2 0x19d42c78c2716f6 0x30402282c9026e) (w 0x9dc48883d284ef 0x2c3a006c019001a 0x1a1c25c84bd05b6 0x248a144c4a30cea)) (q (w 0x25544b289790606 0x254c754891e8597 0x149c060804310ce 0x254a16dc0450896) (w 0x2d2c16d42ef8432 0x311410a8e3085b7 0xb2c3e982da85ef 0x16e418682f705b7))) (q (q (w 0x11416480c1026e 0xb140068289011a 0x3633a86870032 0xa2635f86391a91) (w 0x16e414483e705b5 0x1140468b7b04ee 0x126c38942898182 0xf9c1f5825d0022)) (q (w 0xa24060808d001a 0x85477d8a7485ef 0xbdc0e985dd0412 0x34046830d0512) (w 0x11416480c1026e 0x19d41a886750d0e 0x3042dc82da801b 0x1a4490408d808a)))))))) (q (q (q (q (q (q (w 0xa2606382ce83a7 0x25944a982191242 0x112c29380c1008a 0x3041c08288859f) (w 0xa262258527008a 0xdbc17689dd123d 0x1142dc82890596 0xb3c22585270182)) (q (w 0xb2e2b08f108513 0x1002167c5611d05 0x202c1dc87572016 0x3e2216dc575140e) (w 0x3b416d850b0ac2 0x118c22882cb059e 0x13646a481150a6e 0x19d414483e714a2))) (q (q (w 0x9dc22580c1008a 0x34e213bc00d0cd6 0x15840b442cb8cea 0x19d41f384d90596) (w 0x18e42ed42cb8cd6 0x2dec027805b0806 0x1d47f8405b87d6 0xb540ec870b061a)) (q (w 0x185452a88730e56 0xadc16481370bb6 0xb3e1f580450182 0xc341af8399031d) (w 0x7ec10480571686 0xb2409b868d059e 0x14dc0608045056e 0xc3410485da831f)))) (q (q (q (w 0x63c02186f70db6 0x13c425d80e100b6 0xb24060813709fa 0x1a1c5bd866b008a) (w 0x340b482770cea 0x9dc3328aaf07d6 0xec2021c00d02d2 0x147425c8de51222)) (q (w 0x19ac0eb81690086 0x2da2021c00d04ee 0xc341f1825708da 0xb24060813700d2) (w 0x10c33a8687008a 0x112c06388fc8087 0x24bc1bf82ec80b7 0x21ec4b8811f00b6))) (q (q (w 0x30400682cb0086 0x2b5c006c44b008a 0x311410a84d28087 0x177456a825c80b7) (w 0x33c06082150102 0x309c02d808d0786 0x2c9433a800d00d2 0x3402d808d0786)) (q (w 0xeda02dcc2700d2 0x294404080750262 0x19ac021828909a6 0x2ba2006c05b001a) (w 0x1a1a021c68d1d92 0x1141648069061a 0x19d40608137001a 0x17b45d0400d943a))))) (q (q (q (q (w 0x3b4181848d0bde 0x143435a4045856e 0x2361c88c8a80b7 0x2e5c40c85f91e6d) (w 0x93c35840c18662 0x170406b40c7866a 0x271c7bb804505e6 0xcc44e08a1f0f16)) (q (w 0x409e811f056e 0xc0405b4045891a 0x1b0c0b88a8c819f 0xf4a06bc5230976) (w 0x363c6c88e6d0c12 0xfcc2be800b00ea 0x35c3bf84550726 0x1a0432e865f0cc2))) (q (q (w 0x1c24614800d1812 0x5a62a8801481af 0x2bec326827f137d 0x31540b483c5086e) (w 0x1c2400680751cda 0x35e0c480d70906 0x8dc1d885510031 0x31046248635086e)) (q (w 0x31541fd8d47043a 0x62400680d71b12 0x1c246e48c290906 0x315410e8c4081af) (w 0x30a406b845508b6 0x184c62440d78e12 0x2e444df827f0462 0x2c5a0b4c4831a92)))) (q (q (q (w 0x1bfc60e86810cee 0x63e23e889882e3 0x4bc70180371409 0x3cac27d800d0cee) (w 0x2cc2097c30b0112 0x14940b883110662 0x15fc05b83670a02 0x7342418a330336)) (q (w 0x1c3406b818f0e12 0x63e01c8a9c82e3 0x75e0d88bbd0d95 0x4bc0eb800b031d) (w 0x22c404481b109f6 0x62400682cd02e2 0x232c0b4412f81ae 0x28d405b41719c1a))) (q (q (w 0x37244b98045031f 0x24c40978963008b 0x32020ebc1890e1a 0x383428a85231456) (w 0xf24384848318aa 0x35c73681d70786 0x11409741d78312 0x1160c4870d1262)) (q (w 0x87618080ff10a9 0x1144b185251491 0x75c0408075101a 0x5c461440458312) (w 0x13720b8c00d0e12 0x2ec20ebc4a10262 0x7645d3424f8a02 0x15fc16c865f0a02)))))) (q (q (q (q (q (w 0x120c48081710d02 0xc4434683310e12 0x3b402280d70312 0x5c606b861d025e) (w 0x1404490811f17e5 0x120c0cd857f1b92 0x3b40b88709039a 0x63c097870d01ae)) (q (w 0x63e1b38a5a82e3 0x47c0c7852b10f5 0x734241819b0afe 0x15bc51a80b70e12) (w 0x254a12ec70d123e 0x35c0b8825d1b92 0x2e22022c045025e 0x245a097c2b706ce))) (q (q (w 0x11606b80450e12 0x35e09881330ffd 0x7a4722897b1a79 0xc040068683044e) (w 0x142c25541718112 0xd84192425d891a 0x9fe2988e0e84ef 0x1a7428d80d30975)) (q (w 0xa261a580b681a7 0x2d7a165c47711c1 0x77425242cf8f3e 0x41458c41dd877a) (w 0xbb60ae881a85b7 0x2da17bc06911f5 0x15ac2b642fd9182 0xc960ff82f48603)))) (q (q (q (w 0x161c2c485591639 0x33442a785828697 0x1d341a58471163a 0x7fc1008a3c8697) (w 0xdbe1f0845286a3 0x1f7a1bdca6b0fbd 0x1dda1bec4f70d2e 0x41444a439189ce)) (q (w 0x44608880b68727 0xf021cbc8e70662 0x6c41a543998aa6 0x18ac72c86e08697) (w 0xf862b4871c8783 0x357c47f8331025d 0x38403488e711fa 0xe4a1f6c4991bf6))) (q (q (w 0x12646fd83ed0342 0x2c7a1c9c06911ce 0x1204049809f1b7a 0x239c0cd81a310f2) (w 0x2cc2049c12d00d2 0x86444a8093117e 0xcc41c988ed0a16 0x357c47f806911ce)) (q (w 0xb1c3ef409391fa 0x12641e18d3115a6 0x1e7c64f87f0813f 0x3d9c00e88730552) (w 0x2a6c57c87df03fe 0x2ad4199832b14d6 0x2bbc29b853b0a82 0x23b428580cb1662))))) (q (q (q (q (w 0x23dc47488bf013e 0x3447a8677083e 0x6846af88ff0d1a 0x239c05b8b41112a) (w 0x24e47e809300d2 0x2e204fc1111631 0xe3c32c82b904d6 0xb4c3728505131e)) (q (w 0x2b0c39289c50f6a 0xcc43a8874f0eaa 0x3844ec80b98342 0x23dc47481a11632) (w 0x239c20f800d11ea 0xb6c44a439380d2 0x23f404f88ef0726 0x3634539409f8126))) (q (q (w 0x3475583f3078e 0x239c0d18879081e 0x36b21c9c09300d2 0xf1e05b8a69034a) (w 0xadc5ac8693075d 0xf1c19887e5091a 0x1a447388f711d2 0x142c00688f5083e)) (q (w 0x23bc04f88ed11fa 0x11a21c9c3930126 0x20040a186f100ca 0x1fdc4e287d90eae) (w 0x3c6c38c84cb0efa 0x3ac07287cd0a7a 0x47c5fa8dd71b2a 0x23a41c988950342)))) (q (q (w 0x107c03488e711ee 0x142c246800d11ea 0x23bc04f88ed11fa 0x6143f543938126) (w 0x23bc03488e7121e 0xebe08180b6830b 0x2dc1e3c3310fc9 0x61444a81038206)) (w 0x23b4285839301c2 0x239c47e8093013e 0x9380d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,67),(2,139102651064525),(3,1139537711398584407),(4,93694924242954495826526229),(6,2040039),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,139649050722388),(22,69218862436280206116585609),(23,7674732831760427630725),(24,66498447197157976790220944),(25,8117414159882596286597),(32,56497869158019043824780075127055523860),(33,4686036005153149460502),(34,16711950505),(35,981900731069595794),(36,4686035998007800537153),(37,2576175536713696768907899732140064),(42,123709823770784),(45,114852565098902885371584572),(52,2040001),(53,522459663977772105292355616913),(54,121510330744965),(55,13288743047),(61,959381083127947397),(70,309514329408777521576945041428),(73,1135044009053716577),(76,139102583947432),(77,154484739457046),(78,1216014784571498502),(82,837764099563708551),(85,113260906021007),(88,564564738657337358001124933777),(91,1474612),(92,3133424859191373293143476104782684823216136212),(94,529902414568618331010683641881),(96,4645231385917422680247385985531936),(99,114859316620756203868667949),(100,3099161103420054618116),(101,1416267478904515311247342008354471388123766816),(102,155037179535383),(103,136901614182452),(104,9187478468785342161058),(105,626464763342024317485643481222),(106,828761848916811929),(107,968379483135443008),(109,9445872497403442348194),(110,17181958393),(111,77078356174465468966076578),(120,1139548160719028412),(124,125908376821907),(128,9408839372927153684625),(129,46246910292994068039868436),(136,14295408692),(140,633901470964173111270768582818),(142,12618036868861837647879),(146,7707625171273715408989293098991662),(151,4685765761686911057940),(154,77078319276463826516295840),(157,120960709206212),(158,138546787311701),(163,77077212170041940662968465),(170,136354543165644),(171,1396185707835727910),(173,15503483006),(177,77077138554231571340345476),(180,633902076201855196124281471180),(181,15101296833),(182,58337681410423267391578253),(184,616563056231998736949027610777),(189,9335034403677772824780),(193,1004423675800354956),(194,75263528234132283230199828),(195,140202833780944),(196,17114800353),(197,923334691372802184),(198,462804790350093481308189430282136003452934),(199,4686035980413332357142),(200,136903896260761),(204,38387453493361539474243616),(217,138550612819992),(218,140204444491921),(220,936832844864536709),(222,9445872514449094074537),(223,7637821338010592051336),(227,124826276807624029391495172),(228,2941237),(229,139103590695117),(230,136904298971296),(231,19647332235236435579535368),(233,136903559659584),(235,135254830145683),(237,2576128492272046993798199070875652),(238,257522057164249040121491521541),(239,136354543149262),(240,1315106069726666756),(243,5172564151134810639861969258184849),(247,101167217877125),(249,125909249466501),(250,9187325323304106098740),(251,140752992198832),(252,1026919682631049348),(257,1040451373978804359),(261,257522056684557133011377881093),(262,126455515504774),(265,314465182133603519358027694100),(268,4612122914324849532953),(270,9187437914945131675795),(271,136900472979552),(277,9445872513898264248482),(278,2150158271677774314969489882955825),(279,139102516682914),(282,136905707470972),(285,262472306053458114634320543810),(287,4686035996358532907030),(288,102266259734690),(293,19647332230744382502076436),(295,8154023877266649817113),(296,4021678473083544305710),(299,15503843494),(302,12544348973408069525572),(303,122060555886739),(304,1067474069577007252),(305,138554371768461),(311,1121514519010656351),(312,128462463042712374295805999),(314,1711436585126035507),(315,1751958533525987372),(316,1153045214564884640),(317,77078282337941328869294242),(318,105016045478050),(319,16980287621),(320,9187491980130288386132),(322,1720497661725876289),(323,140202833854677),(324,12953559092),(325,9445849982156702089420),(326,932349588282925222),(334,1139540463332327612),(335,140750441873570),(336,936844940499099784),(337,1000352270494106844473351045152),(338,4685909891720541642777),(340,1787965337627713540),(341,140751247253677),(342,7674624745369370722440),(354,9076816011044274528403),(355,117111143178387),(357,17181712589),(358,1335320),(359,238048428597286),(363,37782326446705681499455508),(365,14295867545),(366,9445872513349582553256),(374,932349587208978579),(375,529902414494705247877689942041),(379,1581224),(382,846777896961876020),(383,1441187618913476640),(384,9408771827179080302737),(385,32040297747438611066167321),(388,16711688345),(391,74960485176567217425399956),(392,138555177050236),(394,170428396429334),(395,127008962699430),(396,1139536614907412644),(397,126035017979635242799349786),(399,5111711971772919535662975979520140),(400,114362498097287),(401,16711868600),(402,1396172513494818838),(411,15238051006223510855705),(412,4462657530877369218564238037033094),(413,37480611392548597437677612),(414,309514329408655926586499080214),(415,115465033918153988346748953),(416,1139531664957227170),(418,16980287635),(419,77380587570800888412184738),(420,959366236499771539),(421,9445881507353623593113),(422,1153061706232332450),(424,2150190459327278751536607739977749),(426,136904298971356),(427,1153060607593193645),(430,1148553160883421371),(433,14905541226988472623148),(439,14430101657),(440,106115691282594),(441,1153051260939264175),(443,314466089898014508338383159316),(445,999917326051721348),(446,66498779238549104538820742),(447,4685909891719199367190),(450,1148557008100360354),(453,1927609368179474524),(456,517282369375194297971451155817807286337568),(459,7859177758897701101629),(460,1121520017039089871),(463,9335065932723589333078),(465,127008962420909),(466,1878070867628875802),(467,80273342496835),(468,1387177409069359124),(469,140204713124047),(470,32039670540121858879045636),(471,10268876852),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459212463857246217),(480,77380661420849021664755887),(483,4612100396326712680468),(487,589437682971393781237757212902465940373508),(488,314466089639638481471992438806),(489,1026937276964839556),(492,13208337187768711634951),(494,1468220762757849094),(495,1468229558850871302),(496,9445881518898629935266),(505,1035945575865442438),(507,562985691508899862),(508,990909030036832393),(510,101710664564759),(515,986405429000274068),(516,1819512527936544812),(517,1540300897656692758),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,1148556458747240655),(525,986377388634980484),(526,119860593524899),(529,1585320401457225760),(532,490947339595644932),(534,1153060607593136290),(540,1148557008704020642),(541,1135037413527888044),(542,210560637779990),(545,8701468188776658409987367395074069),(548,14698586260),(555,4685909891719199367193),(556,569517103277352646072343863432),(559,131401304367238),(569,118211795779732),(574,136904298537113),(575,127008962699471),(578,950348592085876873),(583,1135030266232471759),(585,17249050688),(586,2576140869556192473976843096408108),(587,15052948535398095282194),(596,4685936917165254262831),(600,106115221495971),(603,125359158239381),(610,1445703311289425927),(611,1121518367436087494),(615,17114603673),(616,311992929939422362203222278210),(618,1396185707835703318),(619,137454054760658),(621,122060220711062),(624,14647097636781151133702),(628,7121289988698641997972),(629,10367642179909597126688),(631,106115691421858),(633,9335092953771664892092),(636,1148554259388358860),(639,140204712829133),(648,21104029974474172029588662673863802901),(649,762596453855854163665327636486),(651,101165808427143),(659,138552828133500),(669,119688342092277903713206338),(675,1148553159608279203),(676,311992929976338370547801489474),(677,136900540309652),(678,1153045214430716119),(694,8191286718314249896081),(697,1139534415615606868),(710,1139547059999383758),(712,139103322169537),(714,9445881514500113817762),(716,1139548711078764750),(717,846779399838072843353343565830),(718,139104060399804),(720,139103322153165),(721,126035128835760413234176053),(722,1153060608197386409),(723,127001042673703),(724,1153061158020030629),(726,7084378486152444977216),(727,1013431976244936864),(733,140200551743650),(738,1153045214429700129),(741,886463599641382996314285588558),(742,31435871780660140451348487),(743,11474370266987869290534),(745,3210116313280856506393),(746,140754468741215),(749,130857387475110),(751,1031423831812808851),(754,96717644530288697423372305),(755,139104932405401),(760,3910970979345934680080),(761,4686035996358532931609),(763,12618144956902162350105),(767,140202431144086),(768,140752589652175),(770,15504023757),(776,140202699489448),(783,15369609380),(784,1648386740299874350),(792,2213847997219260776468),(793,232759023736076107084845989908),(794,1144045712428351662),(802,123709488275664),(811,1148554259522642124),(813,2150158270771006118239079124811820),(819,995409880617107592),(824,846789374361613980964590247961),(831,139103322087600),(841,463918595878305799),(843,990909028627644563),(844,6896281739058667973788144228270086),(849,93394131737687874263891990),(851,1144052860663341242),(853,2535563671855448907461402672087084),(854,1117009815576559748),(860,140204377366732),(873,12544348973407935283220),(875,8523395679381877997718),(876,1144031964371361887),(879,1531274456545263635),(881,1153061708849963198),(882,96725429056282854917668884),(883,108313439240333),(887,1153060608197550268),(888,106390084249001693230407705),(890,123709353992340),(896,9445872502353862238414),(898,140204712845519),(899,13023815693936053395461),(905,14295908485),(908,1787965337157812228),(911,1823994134176776196),(912,1842008532686258180),(913,1860034479557951510),(914,15385147558008749203476),(916,1148544913673683120),(917,3547445),(918,9408965512754617868478),(919,1139547609150980222),(920,140751247114413),(921,990909026882756758),(922,13893157000),(923,5497553122913793253398),(925,3318031),(926,3350799),(927,3481873),(928,3547409),(929,3210003713942310035476),(930,114363102429319),(931,1769972931565568044),(932,3210012724991264759828),(933,3350805),(934,1153045213960839328),(937,3449113),(938,3514649),(939,3547417),(940,552147553871704218008820039700),(941,3219739),(943,139102516428953),(944,4612122914324513988633),(945,3350811),(947,3252517),(948,262470492037476332793661743148),(949,3350821),(950,38388006895682650913603616),(951,119998505561556615179026436),(952,114362363879569),(954,1783483730447679532),(956,1819512527466643500),(957,1842030525603495980),(958,14499618272979467206722),(962,143615855595693014157250052100),(964,11252991316006586122306),(966,1873533183275270176),(969,936845490791792785),(970,9408866404422468894882),(972,3137847),(975,3547447),(976,14942340130748496445506),(977,1121518367436087446),(978,9297969744653746610197),(979,67102504206532578171371670),(980,120960709206197),(981,80273342496875),(987,3547457),(988,3252549),(989,981902929958592674),(990,3252551),(991,139103590449316),(992,119860794556561),(994,3252585),(995,479174070493839378320782106385083955093524),(996,1013427027905618080),(997,1878068121400131634),(998,262474421489161483201370275844),(999,14610298737421724516418),(1002,1148553159339679906),(1003,127008492937429),(1006,572017632392921147),(1007,92368775725188),(1009,1878051627853299732),(1012,2535563673064448460008581669003281),(1014,9371981930071911170222),(1016,2398355979149968146454),(1018,139100570427539),(1020,954843394345042004),(1021,15089733919008555704326),(1023,864771401797632064),(1026,8449568166842706763911),(1027,29319845686888028522807328),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1033,15385147564608570695757),(1034,37783433336941040001228877),(1035,3481957),(1038,140754199715892),(1040,38387896273771601955954735),(1041,3481959),(1043,15385134050510213914643),(1045,1035908187637710950),(1048,139102516609205),(1049,1153060607929049296),(1050,51177306242105847302383461005325910022),(1052,684627416702812184),(1055,1008886589873487968),(1056,1860053722890649650),(1057,15101255873),(1058,9335065928322052685958),(1059,125908377272456),(1060,68915560935102387431063700),(1061,136354073264332),(1062,125909181988997),(1063,15237483539476121313302),(1064,1531292598890307652),(1065,15369674915),(1067,139102516478105),(1070,7859141737249454235781),(1072,87971199107205),(1076,609133602755144512689226924182),(1079,968375085693083784),(1083,17114554581),(1085,138555176222816),(1087,1108003719927685270),(1088,140752589652161),(1091,421967749342211455522532582618571519180804),(1092,11806353092076257017881),(1094,32040408495459797385707586),(1099,29319919527919614054105110),(1101,140204712960181),(1102,14631444613),(1109,1153060607593242805),(1113,127008022667411),(1115,4685936918815998222361),(1116,123617277219031559224901678),(1117,9445877009802451091630),(1119,139649251549247),(1122,126035128867289459990429732),(1123,1130524467044843668),(1127,16980222145),(1129,210015244501051),(1130,102770058275970783923052564),(1131,10330559516384881221654),(1132,14020592917858610585653),(1134,1153045213020946568),(1136,140752589553869),(1138,1544803399852851260),(1141,27808430103891370167156756),(1148,14020088513050138288205),(1152,93398965311575586572345397),(1153,1139532215988371540),(1154,314474552710761668426827472944),(1156,314474552489441271389002047513),(1157,436896998315434009),(1161,1711436585126060123),(1166,113812608196743),(1173,15089828501747556081668),(1178,15384967400829514850324),(1182,77379554427031419408810008),(1183,137455463973027),(1184,139102516822212),(1185,1112492474403037348),(1186,38386973855493776128262164),(1188,136349240836228),(1191,37782510954693660795731988),(1192,16980336855),(1198,262460819450183652363227676676),(1206,21104029996757999467943174895263260718),(1218,1108003719927357575),(1222,779210706197250184),(1223,96718677692073663508422681),(1228,38386604889075008240263193),(1236,12618036870511105556559),(1237,77378373754329416970027168),(1238,309514329740841444447195701270),(1239,846777897163497605),(1240,1720444885033271358),(1241,1540282755446382614),(1242,56497869158021764166160151371535556628),(1243,1878069770868924493),(1244,125909249728676),(1245,3416421),(1246,28412966809682178847457288),(1248,1387155418501259289),(1249,140202162667727),(1250,3383639),(1251,3383607),(1252,2287567419519688425480),(1253,2287634973514098982932),(1254,3136225744846726570006),(1255,3416445),(1256,37782916796576829731733536),(1257,37783433323428041827393568),(1259,17181909207),(1260,1261055726567235604),(1261,1010196854899879905402200621122),(1262,4686035998007800373273),(1263,7748727257969004527485739950465046),(1264,1589840493758890006),(1265,1544804497485185046),(1268,1445708812874547232),(1269,138003474981012),(1270,9408979023552426246306),(1271,122060220711091),(1272,1121518367436087431),(1273,3383679),(1274,38388006895682650913644604),(1275,954847243776589908),(1276,123709488226454),(1279,12416393280),(1280,1148557009912430812),(1285,869295893421146248),(1286,140752589643984),(1287,15503482966),(1288,990909030104211609),(1289,4686035998007800348697),(1290,3468402264857574031380),(1291,136350247157824),(1292,1445724207111176252),(1293,1148557009912299708),(1295,3210116313280722411545),(1296,1013430876867526816),(1297,29319919505397767626555414),(1299,38387453493361538668937248),(1302,123709957996749),(1307,7932847631706153353351),(1308,1153045214363558048),(1309,255044968012293734397450125334),(1311,3416405),(1314,67103500542410881387511958),(1316,14765695123),(1317,3514721),(1321,12415664152),(1322,1720444885033402462),(1323,1927609368179343420),(1324,3449173),(1325,4611978786491584479254),(1326,15053034108739421585474),(1327,115465033918161135642271766),(1329,123709354033357),(1330,14942245541958624911366),(1331,1720444885033402430),(1332,12416393268),(1333,14899929223),(1334,1153061709319864508),(1335,1720444884831944769),(1336,1720444885033271361),(1337,84122707067025),(1338,729663413110751364),(1339,4685909891719199326233),(1340,38387453479834795660148768),(1341,38387896273750158727315488),(1342,101165338640520),(1343,2629943),(1345,1112492474403037332),(1346,15089819494548301324294),(1348,123709354033348),(1349,999883789940473998),(1350,140752589652128),(1351,1387155418031357977),(1352,136905774579798),(1353,1153060608197492924),(1354,4685765756189017423904),(1355,9076798001593970114583),(1356,999919526551486606),(1357,262470492037476332793191841836),(1358,1035945575193837702),(1359,11363757346092111798297),(1360,103366442524819),(1361,959370087072440467),(1362,29319845686869884097708052),(1363,968383332164452484),(1364,1108012517094187174),(1366,9445881489759491457177),(1368,7895967656007152246870),(1370,14429888659),(1372,15385147574503101538355),(1373,2150183032292206961375767458684948),(1374,139102516822164),(1376,13758939272),(1377,3416373),(1378,140754468577468),(1379,18135842874288826065534996),(1380,25692699239116721896062996),(1384,71335109796399012845584558),(1385,135254360342663),(1386,14295867539),(1389,126035128867289459990233148),(1390,3514709),(1392,1153058410314768553),(1394,1031448024155627655),(1395,92369245610068),(1396,1396185707835727894),(1397,990909026278645893),(1398,38388006895683750760792096),(1399,4685909893919564873760),(1400,11437553330685716373529),(1402,1135044007711178776),(1404,314470321470415540720478142508),(1405,9445868003702574022853),(1407,170430141284371),(1408,968380035106021512),(1409,16980582646),(1410,1121489227089125521),(1411,115465033918152339079282710),(1412,84122774044758),(1415,9076816019291618295955),(1416,106115557081250),(1417,1391681012522254396),(1418,7231938918596048126085),(1420,14295867540),(1421,139104865665236),(1424,139102516822037),(1425,38388006873149807557754918),(1426,13758922888),(1427,9187433413538822389784),(1428,1396185707835703334),(1429,14295867528),(1430,11806479192864682352657),(1431,4685765761686709780512),(1433,828750302635163781),(1434,114859759342613973703311405),(1435,125908847075461),(1436,274854729019115366590001463342),(1437,3449175),(1438,139102516822169),(1439,1724930340168548422),(1441,4686022485557972975654),(1442,71946493676246669305866396131615981574),(1443,1711498158918287452),(1444,1139514621721690274),(1447,37783433305411993916112928),(1448,169328817643556),(1449,136903627546793),(1450,123622995615119364820508680),(1451,29319919527919614859681817),(1453,1441221704109391904),(1454,125909249327237),(1456,139100905914530),(1458,38387896215219308503482400),(1459,77682671420237203461447816),(1462,314474552489432276285918773270),(1463,3514711),(1466,1148517422460141730),(1467,38388006895679902000398401),(1470,1711437685778513980),(1471,1387199398496583700),(1472,140751381332143),(1473,29319919527907518889558048),(1475,4686035995257544867872),(1476,19647332235247982129446932),(1478,140753461969069),(1480,9445868003702574022860),(1481,12987079838376621940768),(1484,3468379744108309430294),(1485,3468379737511440990233),(1486,1950155953953841184),(1490,3121493),(1491,567044848352607465658708041748),(1492,9445868003702573760684),(1495,136905707823257),(1496,4612100396326712680473),(1497,828754151395762311),(1501,1531305793096949828),(1504,140204712845505),(1505,58035080926042198874169369),(1509,19647332181193240051105812),(1510,103915996954786),(1512,1711436584052219964),(1513,15385147558010427047996),(1514,141303955308668),(1519,828761849185280148),(1520,11363577184513824161817),(1522,1860056471401144358),(1530,27808430166941764950343700),(1538,117112081981461),(1540,16980582615),(1544,19647258394216945212899336),(1545,101165808427141),(1546,10330415389651463372805),(1550,140754199847065),(1554,101553347880813606199631905),(1556,16711950520),(1559,13208765030283403345958),(1560,1400686560898859058),(1561,846777897163235461),(1562,1153060609606852796),(1564,1873567272162672702),(1566,1022420481855627428),(1573,1031425481885761669),(1576,8301827554674377588872),(1580,1139534415078768788),(1581,15369781453),(1586,77380661402821425928437922),(1593,10805051408),(1594,120960574963893),(1596,139102516822221),(1597,136354408882380),(1598,981897982156210240),(1599,1720545490481061935),(1601,936845490254913669),(1602,1148524020469465248),(1604,6789217066326187851929),(1605,12987070831176964505632),(1606,118211393142934),(1607,1711436584052072507),(1608,9408965508355497582782),(1609,1117007068609527953),(1610,136353871487108),(1611,1720444884831576111),(1615,170427591024662),(1616,114859759342597481028755488),(1619,886461786031288140784654999584),(1620,10330559504839539302405),(1621,6896281739058667973788143892611076),(1622,886471457437845056170932953120),(1625,120960709206164),(1627,881516070503235683983752314957),(1629,140203236540631),(1630,108864805675144),(1632,1026937276561793160),(1633,11806488233050628382752),(1634,108312969494662),(1636,127008023158934),(1638,68916594074378699415814276),(1640,119860593524904),(1641,140204712886460),(1644,269902968788186869195566759980),(1646,140204712566957),(1647,981902380337037398),(1648,1148554258851471495),(1650,19647332235236435579551764),(1652,9335115471767049961634),(1653,1117010918779699332),(1655,7674638251220450508936),(1657,127008023117960),(1658,16644784337),(1659,1139534415548506272),(1662,58337607600936672474448025),(1665,981897982156251301),(1668,32040297616812779986280454),(1670,122408425186410819356295234),(1671,135255434059942),(1672,17114800343),(1674,9076838537839242788999),(1676,1004420928095387712),(1679,12987070831177568526368),(1680,12987070831176427241489),(1681,12986944723789791100945),(1687,66498779337645340180627590),(1688,118211795656837),(1689,114362967720069),(1691,127008492937366),(1692,135254360342735),(1694,1026937276561686660),(1695,1860056471401144342),(1696,45641635600347819841929248),(1698,15436906723),(1699,13960265861),(1709,7859141737249454276770),(1710,17114800374),(1711,2089209),(1715,16644120592),(1716,1396172513696170031),(1718,421967749342159459622477478531062644752388),(1720,1148547662855405744),(1721,11806208974138261053457),(1722,140202431144134),(1723,1148553160413692102),(1724,12544240884268098854917),(1730,140752589545632),(1734,92369245626500),(1736,1153060609606852828),(1737,1153047412648550576),(1738,29319919527919614859411478),(1741,6789217058628868120709),(1745,17114800312),(1748,756688860172394633),(1751,828750302635262087),(1752,309514329740872988338164072470),(1753,1148524020201029785),(1755,7674638263316085088392),(1761,1108003720128938134),(1762,99517077823622),(1763,959366237707739270),(1764,16711950551),(1770,1540353673946374166),(1771,4612122917624860639254),(1773,1540278906820018201),(1774,139103590695076),(1775,169328817643540),(1776,15385156583352496177205),(1777,139102651064473),(1778,120960574963845),(1779,1261055726567235592),(1780,15385147574503235821645),(1782,126455716831366),(1784,10330613566177009647636),(1785,140204713099439),(1791,135254628819094),(1795,140754602934447),(1797,17181909203),(1798,140752589668572),(1799,14765695109),(1800,2398355985747843219478),(1803,140203236540623),(1805,130857387704535),(1806,14093884498192760496193),(1811,125908377288852),(1817,140754602811582),(1818,136349240860804),(1820,15101296855),(1825,13893140616),(1826,1026937277165666436),(1827,14430101639),(1828,8191286718314249896071),(1830,15101255815),(1831,6308091860250353609142682482032660),(1840,123314344747336099095494722),(1842,8449559153044570308740),(1843,936857587298803845),(1844,130857387614374),(1845,1013431976714698905),(1847,1139536614907412668),(1850,140754468642997),(1851,11363649242107861958661),(1853,11806479192865823432736),(1854,1067478470241157318),(1856,1860038328989302806),(1858,1148517422661386385),(1859,4686035998006323879974),(1865,140203236311206),(1871,15385147560759206117436),(1876,4685968444013389815833),(1877,84122572824711),(1878,15385147558008279416877),(1883,1153060609606721597),(1884,1540340480276619286),(1888,3468402264857574055956),(1889,125908511531156),(1891,572024229797994543),(1894,9261373532570748764310),(1895,567044848352715553701045698645),(1897,14093884498193632993367),(1898,16980582584),(1904,1153045214564941984),(1906,1148555359436914863),(1907,1008890439305035872),(1910,14020088513049064382509),(1911,4685765761686911189014),(1913,2576128491667288936085707345477676),(1914,1022438075987951764),(1915,1157562007659970644),(1916,136349710721158),(1918,30830043577577798159613956),(1919,274854425459296709797646221316),(1922,210469454010749894714980565017),(1924,2435051291319650533380),(1928,1008926177124515936),(1930,262470492037476332790507159556),(1933,119687567288493311217205314),(1936,1396163717401845785),(1940,828750302635278483),(1941,828750302635253896),(1944,1860038328989302809),(1945,13208422760010325221414),(1959,1315079681447600149),(1960,13134550210374361653293),(1962,17114833145),(1964,15089914069593136472110),(1965,14020088513049668362285),(1966,12544240884268099321933),(1968,231997674965759239698600960165566782870690562478080018),(1969,1013431426019229760),(1971,1720444884832075841),(1977,11363649248705133256724),(1979,227056332455986),(1984,32040223973969267557703684),(1990,8301904129064598519968),(1999,228702579736598),(2005,14020088505352482988085),(2010,14905446628856040955950),(2011,8264952076524132671509),(2018,140202833854684),(2019,309514329408786528776199782420),(2022,10330320810210796642311),(2023,1008890439170834528),(2024,102266461036706),(2025,6862949995027451101320),(2026,95669055668379),(2036,11363649248705133297709),(2048,428359293447726618612752400430),(2054,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721028 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c47e850b0205 0x27e57380e100d2 0x40e43f856119a1 0x6460c8836f19a1) (w 0x37121b7c1331b89 0x33442b384db07de 0x86405b836f1bfe 0x27c44a809311fa)) (q (w 0xdbe33b806911ce 0x126433b81030f45 0x371c0c780b68207 0x68408181150266) (w 0xc8a081c06911ce 0x15a44f88dc7061a 0x225408188ff00d2 0x27c1b788ed0126))) (q (q (w 0x1434392410391fa 0x44405cc7510172 0x3447a88f711d2 0x23b41cb88ef11ce) (w 0x276403480e1030a 0x239c0d080e111de 0x27c44a810300d2 0x2ae4594409f91fa)) (q (w 0x1bcc47f41038d1a 0x323c34083510206 0x1edc3cf89cf1942 0x23dc474880b1006) (w 0x19dc473800d11ea 0x1e4a081c0690a16 0x1abc4328ab5173a 0x21e46af88ff0d1a)))) (q (q (q (w 0x1bc46908463084a 0x142c5e188e70206 0x1eec646410380d2 0x61645a8dff19a2) (w 0x45447584210119 0x142c33b8103030a 0x40e0c88894811b 0x23647e8093011a)) (q (w 0x1a447381a10205 0x7fc21e8f668207 0x1034199877b15f2 0x2bbc0658541170e) (w 0x357c47f88bf0d1a 0x23a40c2811507ee 0x239c00688f511ee 0x142c081867700d2))) (q (q (w 0x40c47e88ed011a 0x159c668408d8126 0x364587410389e2 0x27c426387df0f76) (w 0x40c33b88b50f46 0x32cc76183cb1a8a 0x24c006808d08e6 0x17cc44a408d813e)) (q (w 0x14dc47788ff1b1a 0x1a4473856b01b3 0x21e40d18d948207 0x40c389807b0916) (w 0x23bc03488e7022a 0x114422a85010a6e 0x202c3ab8de680f7 0x1cc44a81a10aee))))) (q (q (q (q (w 0x14dc03488e700c6 0x40e2b588fe80e7 0x114422a80730805 0x61616180b680e7) (w 0xd2405b833113e9 0x1cc3ef8d5f11fe 0x239c47e807b1a8e 0x234477809f00d2)) (q (w 0x334422884550a02 0x54a039c09309e2 0x22545348daf0672 0x239c45a819b0342) (w 0x1a1a03dc0b700d2 0x2dc5348a110cc2 0x334445b81028323 0x1a447384bb0936))) (q (q (w 0x64444a800d11ea 0xfc70787de8207 0x3a4286840d0e42 0x375c3198d9501c6) (w 0x23dc47481a1023e 0x1a447383310a6e 0x162c41341918882 0x91454d81e10d22)) (q (w 0x1dac07982bb05a2 0x2d42079c40d0e96 0x23dc47480f3004a 0x239c198800d11ea) (w 0x196c16940f380d2 0x9ac07982458dca 0x1edc3958389071e 0x132428687f70fde)))) (q (q (q (w 0x23dc4748dd71b2a 0x3ce03488e70662 0xe241c7826b0489 0x9ae45a8732848b) (w 0xaee3478505169d 0x14dc079811504d5 0x64444a8441094e 0x23bc25d848b093a)) (q (w 0xbc06c806a81e7 0x66c0d188790ad6 0x11440c8889501e6 0x126c24e8cd108ba) (w 0x40c26084bb0916 0x239c47e88b500e6 0x23bc04f809300d2 0x12447f402f811a))) (q (q (w 0x23b403488e70c22 0x23bc04988fd005e 0x3aa444a402f811a 0x23fc23083210c2a) (w 0x29c1f28d5f08da 0x112452487df19a2 0x24c03488e71c1e 0x27c04688ef005e)) (q (w 0x23f428588ed0a02 0x1ce6af88fe80d7 0x2bac01a831f0175 0x13041be82c90fbe) (w 0x3aac0cd807b04be 0x21e40d08895005e 0x27c03488e70346 0x2a2c6d480ba80f7)))))) (q (q (q (q (q (w 0x366048816f04aa 0x1f7c079c7c10371 0x24406c817502ba 0x28c03d8eab082e) (w 0x68444a809f005e 0x239c0d188790336 0x3cc6c6407b80d2 0x23fc03d85bb0602)) (q (w 0x1ac45a833113ea 0x23447780a3082e 0x66c0d0889511fa 0x1a447381a310f2) (w 0x5346cd8d8c80f7 0x27c03d80b714d2 0x22540d188790336 0x1ee03488e70342))) (q (q (w 0x68444a8eab0fbd 0x1a447381a310f2 0x1ec247825f01e6 0xbc2b784170146) (w 0x22540d18879013e 0x1ee03488e70342 0x2ee0ca827d0175 0x23fc33986f30dc5)) (q (w 0x22d4120831d0092 0x1b8a06cc06911ce 0x1e12079c6e90c72 0xd7c1c386931ad2) (w 0x1b64329867301e6 0x218c2ba8c8f0d66 0x2b743d787971006 0xee4231825d17a6)))) (q (q (q (w 0x96412a803d018a 0xf1c07380d90486 0x2ec0508bcd016e 0x5dc0ba84f5064e) (w 0x22d400e8077011e 0x1a4473800d11ea 0x23bc246816110f2 0x2140a58894807b)) (q (w 0x66c476803d1b1a 0x68444a81a310f2 0x112403488e719a2 0x24c47e807b19a2) (w 0x1ac017808d013e 0x239c0248072805f 0x23bc22488ed00d2 0x17ec23389d0807b))) (q (q (w 0xf601e8cd080e7 0x1bcc23685951c65 0x1ee45a80778c52 0x27cc538807711fd) (w 0x239c45a85771002 0x1bcc719407780d2 0x1dc03d86d88177 0x23404f8093007a)) (q (w 0xbe01788fd00d6 0x2da01ec2fb016d 0xb8405b406b83c6 0x1ee17280b680ef) (w 0x2da049c1ef016d 0x42c05b409f85c6 0x3ce17380b681b3 0x2da081c2e9016d))))) (q (q (q (q (w 0x43405b410b935e 0x3ee07d80b6821b 0x2da07bc0f7016d 0x41c05b40ff81fe) (w 0x44e08980b6820f 0x2da0b7c2df016d 0x7a405b417585f2 0x65616080b68323)) (q (w 0x2da0dcc343016d 0x7c405b41e383d6 0x7ae164830c83d3 0x2da0f7c2c903f1) (w 0x2b8405b41f186b2 0x90e1648bc283f3 0x2da12acb67016d 0x30cc05b4259979a))) (q (q (w 0x9ae5ef80b684bf 0x2da13ecb49016d 0x2ad405b42c1987a 0xb7e66e80b68587) (w 0x2da170cd5b016d 0x312c05b42e38f52 0xb9e44d80b685cb 0x2da174c85d016d)) (q (w 0xb2473242f99092 0xc0669880b685f7 0x2da186c5df016d 0xd5c05b431d9d0a) (w 0xce669780b6863f 0x2da1a1ce75016d 0xb247db43499286 0xd665ba80b686af)))) (q (q (q (w 0x2da1b7ca83016d 0x2a8405b437d9912 0xe5e2d680b68727 0x2da1f6c831016d) (w 0x10e405b43ef8fea 0x7ce0f980b687e3 0x2da1fac8ab016d 0x3e3405b40db81b6)) (q (w 0x1e1648006884b 0xc3a213c4e9016d 0xb1c05b430f8592 0x10be55180b6858f) (w 0x2da21cc2c90f49 0x2d4c05b443f962a 0xb6164802c8897 0x2da0d9c1b3016d))) (q (q (w 0xe8c05b40d581aa 0x51e0a380b68593 0x2da0f3c1e7016d 0x87405b43a398ea) (w 0x2de0b880b6843b 0x84257865917c1 0x120406241718046 0x257c0068958818b)) (q (w 0x114e2c78b5c88a3 0x8ea22ac9b71535 0x1a3436889b1089a 0x11360cd812e8477) (w 0x116e0ca81b901e5 0x96222ec32b1171 0x1f72080c1e70202 0x10346b684970c2e))))))) (q (q (q (q (q (q (w 0x1acc02d85fd0a0a 0x16e2c5868d0d62 0x270a0f3ce0f0d59 0x3f4208446f8932) (w 0x120c32244739c1e 0xc9c2808b8688ef 0x4f6000813c8903 0x31f224bc66300f5)) (q (w 0x128e45e87bb0e6a 0x12965618a3f11a9 0xc5432c86d30675 0x28fc4e382f1193e) (w 0x2f2c12387510e9e 0x4444a98ce51be2 0xbc60d0896b01c2 0x8e46c881ef1fa5))) (q (q (w 0x2c0c216865d0462 0x68459781fb0dfa 0x25cc03a875f1142 0x3d54298827f101e) (w 0x1144b288cd068a 0x254c0348921056e 0x1c8402d89708473 0x3a411c89c7139e)) (q (w 0x1ebc10081ff022e 0x38445c488ef0f5a 0x25ac0d08389165e 0xadc0068969126e) (w 0x152c477405b86ce 0xd9c15b8b8901c2 0xf2c58442399142 0x4142438a730ee2)))) (q (q (q (w 0x228411c81a31106 0x357c4b9896700b6 0x14c44b8405b92a6 0x227420242398662) (w 0x25bc23e88ee862b 0x12ae4118f328677 0x9561868ab104a9 0x7ec0d18b051105)) (q (w 0x259415b8e870182 0x25bc34683670676 0xf1a12ac96f04aa 0x197c343430d8a22) (w 0x9564b7830b04aa 0x25ba186c50b0619 0xa6c06a44af975e 0x35425380b681ab))) (q (q (w 0x25bc185892104aa 0xba458482f8816f 0xc2c05b895301b2 0x248412a84af0cc6) (w 0xc3402d40b792de 0x4dc12a80b70662 0x24844b7833b12ca 0x25ca05bc96f183a)) (q (w 0x25bc18580b71b46 0x25c42f3896e816f 0x30744b7870b016e 0x1e6a05bc8ef12de) (w 0x6dc21240d58956 0x9560828e26836f 0x211a11cc2391241 0xcee07c8853090a))))) (q (q (q (q (w 0x1004219844f008d 0x126c33583c90b62 0xcec07c8853090a 0xb471340f984aa) (w 0xae1e480810056 0x316c03a8e430029 0x19ac24d82fb076a 0x214c25c8b371492)) (q (w 0x11b4402402d8792 0x127402382fb076a 0x1d1212ac3c910a6 0x252217dc01508da) (w 0x18f4045821b0d12 0xfec4dc85b1090e 0x3f41d983b70802 0x3e442982551c4e))) (q (q (w 0xb4297851d05f6 0xac18a408b8792 0xf24016851d0116 0xbec0f984148057) (w 0x389c224866b008e 0xb1c42981111632 0x11a015c3c90056 0x1cb2016c49d0936)) (q (w 0x16da023c6e30c6e 0x71a045c60703d2 0x47c79885f713be 0x71e4f989c50a7e) (w 0x7a635d837304f9 0x297a0f9c62d0c8d 0x86e4f989c50a7e 0x392212ac4830b5d)))) (q (q (q (w 0x302447d41338266 0x23423b88f084fb 0x23ea13ec8fb04fa 0x7aa163c52506aa) (w 0x2c0c3448661167a 0xba0f5c6fd0686 0x23ec16388f110ae 0x37e33980de85f7)) (q (w 0x23d417d88b71129 0x23bc03488e7001a 0x14c406f88ff04fa 0x23ec16388f1005e) (w 0x1a40f542c7916a 0x166c16841eb91f6 0x8043958b3b1bbe 0x26c45a1887310da))) (q (q (w 0x129c47f88bf0d1a 0xb1c29b827d11de 0x239c198800d11ea 0x7ac47e88fb00d2) (w 0x4dc40e834b056e 0x23ec0f5802f11e2 0x239c2f988fe85f7 0x23ec163853700d2)) (q (w 0xbec44a827d11de 0xb1c2ae81eb11fa 0x23ec0f5802f11e2 0x1e7c57f8b4484fb) (w 0x29c45a188730402 0xb1e45f8331056e 0xbc478870904f9 0x17420f5c8fb03d6)))))) (q (q (q (q (q (w 0x1bf416e41c98392 0x23bc1638a6884fb 0x1a344788dc91852 0x23a413e88fd005e) (w 0x225447d86c90b26 0x372404688f0858f 0x2342f988ee811b 0xb1c47d827d11fa)) (q (w 0x1c0c2ab8e0c858f 0xb1c17b88e685bb 0x157c3078cd0858f 0x37c04c8a010aca) (w 0x7ac45a88fb005e 0x23ea06fc2c711fe 0x23fc06f88f10312 0x3447d40df858e))) (q (q (w 0x2206fc0df11ea 0x9f4046400981da 0x14dc0e6408d91f6 0xbc478827d8356) (w 0x2340f5809911f6 0xa0c230408d81be 0x186053806081bf 0x10625984210081)) (q (w 0xbc0f58c090131 0x12409e40a791f6 0x111419883908093 0xbee5dd80f2858f) (w 0x219407382011689 0x24045be8ddf1646 0x17ca18ac331056e 0xc54534889504fa)))) (q (q (q (w 0x87c6148709117e 0x1a447a88e70312 0x23a409e88fb001a 0x14042c981eb11da) (w 0x87e05388f1011a 0x23c46e482f70625 0x9f610f88ef014e 0x234294851919a1)) (q (w 0xdea189c0a711e2 0xb9410f88ef0262 0x1eec4fc855313de 0x9f429485190626) (w 0x87c477808d116a 0x90a13ec0a711e2 0x23b429588fd05ee 0x23c4046850103d6))) (q (q (w 0x90e13e8895014e 0x4a43ef83cd1ccd 0xc4c3dd846b13f2 0x90c57285290a32) (w 0x29c478821f11de 0x2d82046c8b5011a 0x11e43048ac50782 0x4a6604802e814f)) (q (w 0x1f0c41b86210b95 0x4a609488fa843f 0x23ea121c52b05b9 0x23c42ab81ab039a) (w 0x2bc1c741298252 0x10640b440ad815a 0x15fa0e6c00d0e12 0x104c28c81690a9e))))) (q (q (q (q (w 0x734668427d8906 0x9f4470808d03d6 0x3404c808d0906 0x4a40f588fb0e12) (w 0x23c401788fa811b 0x7ac0948099011a 0x16440348b1a805f 0x234291816a811b)) (q (w 0x26614b802e811b 0xba094c305005d 0x19ec1f0416b860e 0x7ae60286b2839b) (w 0x9f64b1800112e5 0x1182041c083005d 0x11401740a98152 0x1bf40678688852f))) (q (q (w 0xec46342dd805e 0x286c2d481ef006e 0xc9c11c8a930d86 0xb741c086fd001a) (w 0xa5c02d8964806f 0xde16e8037094e 0xdc6c881bd0e01 0xde298802f0dfa)) (q (w 0xba41108205101d 0xfd406d86631fa2 0x233406781f9043a 0xc9c02d40db8dfa) (w 0x1bf432e86c31b22 0x36c253829712ca 0x1a0401780370a62 0x2e0412040378dfa)))) (q (q (q (w 0x18243058fd119be 0x1b0c363869d0d3e 0x16e01786fd119a 0x1cac4f982711ec1) (w 0x1fac3f087e70f3e 0x46c08b8699056e 0xeac4b98367139a 0x14cc28f8cdf0882)) (q (w 0x25ac0768329065e 0x344b481a1126e 0x2dc450803712a6 0x16c280829712ca) (w 0xeec2d540db864e 0xaa43f3853b102e 0x87608d85411956 0xef43f388170b55))) (q (q (w 0x87417842399af2 0x1b040ec85f90472 0xd24070836706ee 0x7e41b7872f0cba) (w 0x25ac2c580db019e 0xbc0d086fd126e 0xdc4a9800d12d2 0xa5c4b280b71142)) (q (w 0x36e193805b0a02 0x6f410ecc5b19bd 0x259c61a86650d3a 0xbc37e832701b6) (w 0x16c41e28d0281b7 0x199434e81bd1bba 0x1a1a11cc6030dfa 0x16c46c9865f042e)))))))) (q (q (q (q (q (q (q (w 0x1bf421a84310f7e 0x147c66f42178c06 0x8e46c882170b4a 0x3c1210bc02f0dfa) (w 0x25cc0fc8367056e 0xd1c3608a6d0cba 0x22840d086fd119a 0xbc14b8965016e)) (q (w 0x8e606d803712a6 0x1e443a88add1369 0x9c607689c1094a 0xfbc25b891d101d) (w 0x33c0fc836f0216 0x110411c86bd04e2 0x25ac299851f19be 0x254c01781a10dfa))) (q (q (w 0x259405b88a1006e 0x85c4b380db052e 0x2a446f9410b8a02 0x1bf4466842d12e6) (w 0x7c4076812f0216 0x254c06d810b00b6 0x2dc45081a1006e 0xde0e9829712ca)) (q (w 0x87202dc1f9005d 0x3644332869d19ee 0x36e0b987030a56 0x6f47e8867f19bd) (w 0x364434e869f11de 0x36e38188cd01b6 0x30d41cf81bd005d 0x36e38180db1cde)))) (q (q (q (w 0xba085c1ad0ad9 0x8a401741738322 0x6f614481028323 0xba0fcc06b005d) (w 0x824017407180e2 0x78e0f1802e8413 0x85e07b818500f5 0xba10eca0f14e9)) (q (w 0x97409e4207840e 0xc746db83588453 0xac467e42398542 0x109c0e8803d00d6) (w 0xba01ec289005e 0xebc01e406b88fa 0x74660e802e807b 0x2b0c4e781eb1bbd))) (q (q (w 0x896112802e83d7 0x87626188b30439 0x1eea12ec6271cd1 0xfa424c800501a6) (w 0x16342cc86c281a7 0x9601280c884e3 0x8ea064c00d12d1 0x684442423b93e6)) (q (w 0x68c45142dd90ea 0x3ec0bc42e5833a 0x14c4481417982ba 0x88e111802e85d3) (w 0x236a178c8530761 0x16a17bc3b1052e 0x19cc50088090432 0x20fc11b86430c6a))))) (q (q (q (q (w 0x22f400682cd05ee 0xba02dc3b100d2 0x14fc40782378896 0x203428582190196) (w 0x16c37e86f31012 0xb3441588bd0342 0xe9c3d5800d00d2 0x1fe417b883f0762)) (q (w 0x10d420f840f08f2 0x16e4a483d3086e 0x12ec0d080e1025d 0x203435388bd0662) (w 0xc8c6af870b019e 0xbdc41f823d13ae 0xec433b8499127e 0x236c02d802f0d52))) (q (q (w 0x237a02dc3b1101e 0xec446d805b1812 0x16e1d882cd101e 0x238a065c2cd0761) (w 0xec411ec8db1abe 0x1a445b88bc860b 0x32c02d82f7107e 0xec446d800d1056)) (q (w 0x32e178805b860a 0xba178c3070961 0x3b403d80cf819e 0x7541668ba701c2) (w 0x1fe4285868d0762 0x377440482f7107e 0x25241db8cc500b6 0x16e1d8823d0196)))) (q (q (q (w 0x2024065cc091291 0x151c1d5841c83ab 0x20fa11ec67309fe 0x8f440688b7008a) (w 0x236c464800d1056 0xbc0ea880f0002 0x11640482cd117a 0xbc02282f11291)) (q (w 0xed402d8940808b 0x5ea0eac809008a 0x1054208841b0196 0x32e0ea8809008a) (w 0xb72022c0170089 0x2ddc09e417b85ca 0x8f668f813c83ab 0x4f216ecde90279))) (q (q (w 0x1a8402342e5929e 0xbc601e8396808f 0x173217bc6191041 0x17ac59c43058402) (w 0xc4e2f48cd8860f 0x5b218ac36707a1 0x5c0a3416d89de 0x77607781dc828f)) (q (w 0x4f218ec53f0885 0x69c080404b8096 0x7a635e81e88203 0x46219dc0ed1575) (w 0x3ac0b84119872a 0xc2e185802e82e3 0xba153c2a7005d 0xabc01741e583ca)))))) (q (q (q (q (q (w 0xac6158802e855f 0xba0bac175005d 0xa6c01742b38566 0xa6614c802e8537) (w 0xba043c087005d 0x1f401740898112 0x1e603c802e80fb 0xba03ac075005d)) (q (w 0x7b40174205840a 0x206040802e83db 0xba10ac215005d 0x844017420f841e) (w 0x886110802e8423 0x2e2017c227005d 0x78c2da40b98662 0xd0e43286ae844f))) (q (q (w 0x32f21a3c0890801 0x19e46bb4349810e 0x16c1d983468697 0x175a166c137059a) (w 0xedc311815b0766 0x1a43ff415b901a 0xb3441c80cb0432 0xd546e4883e86ab)) (q (w 0xcc45c343559292 0x1c2c3ff81a106e7 0x32c68889d7101a 0x2a2441f813b0a02) (w 0xd543fc849900b6 0x252409dc2cd1072 0x1c247058a8886ab 0xa8a02dc94900b6)))) (q (q (q (w 0x2522151c19d165a 0x20321bdc7ff00d2 0xb3441c89dd1abe 0x32c02d883f06f6) (w 0x56a02dc355101e 0x16c4a4415b8cf2 0x6c0da880c80b7 0x1d0c3a4819d06ce)) (q (w 0xcc41aa880f01da 0x16c3fc8219107e 0x1ffc06582cd1072 0x30a200dc94900d2) (w 0x368a02dc01b019e 0x1ffc45b880d019e 0x20e402d883f00d2 0x34415801b059a))) (q (q (w 0x33c343405b9292 0x16c40786770036 0x325c2f8405b9292 0x56e0ad880c8197) (w 0x6d615981c118a1 0x3a40a0802105a9 0x31615980c48383 0xb3653286df0e3d)) (q (w 0xf1432f8c7b09b9 0xf3464a85b70b66 0x1a449443558b6e 0x3024490437b932e) (w 0xe721c8c069125e 0xa6c120439582ea 0x142c7d54397854e 0x52e044814a873b))))) (q (q (q (q (w 0x6f21cfc0890805 0x16a0dec1750222 0x383a087c10f01fa 0x14740b1406d80da) (w 0x58e237806d1aea 0xe9e095812700b5 0x136a1d8c6f303a1 0x23443dd8f110aca)) (q (w 0x1d402d43b38bfe 0x2b0425083b58102 0xa3c11143b789be 0xfac10485da8783) (w 0xf161e28b248793 0x3cac5d981ed00b5 0xa3c0cd802f0322 0x1a3415b89050182))) (q (q (w 0x18fc2d940c186ce 0x76411143d18322 0xacc0c543e183f6 0x2fc12d81ee87d3) (w 0xacc02c805f0446 0x166005848700de 0x13e02780531b85 0x54c6d78aeb00b5)) (q (w 0x69408283450a62 0x248c097833112fe 0x1c47e740538612 0x892037c14d02a2) (w 0x64205fc1911bda 0x29402d425b854e 0x64c0cb815d02be 0x2a7401d80be814b)))) (q (q (q (w 0xc2c00684c30016 0x1904201403b8112 0x8940c880bf00be 0x744044830b001a) (w 0x197c060813c87d7 0x3e4343898112aa 0x25dc49d83b103c6 0xc2c1848923001a)) (q (w 0xeba060c3eb0112 0xbc0a7825303de 0x39141f9805f00ba 0x224185800d1a7a) (w 0x3b9c0a7405d87d6 0x38402940d981b2 0x4ac28b814f0336 0x8c4129802f041a))) (q (q (w 0x19cc4c080d903de 0x34060805d0d0e 0xec1f580890616 0x167c35b403b8986) (w 0xee01d897c80a7 0x1761b4861914cd 0xe52060c67b0fa9 0x11206cc2b106f2)) (q (w 0x88a022c00f0026 0x227469940f983ca 0x94e31183c883cb 0x14412081f90321) (w 0x81c5544369840a 0xf26046891e872b 0x78c0f486ef1bb9 0x1932022c6a9008a))))))) (q (q (q (q (q (q (w 0x16da0f4c607054e 0x2e3413d43eb83c6 0x26aa13dc6230e52 0xda411041c38386) (w 0x54008805a86d3 0x28e42ad80118032 0x161a00cc74d002b 0x6a1f7c7c9002a)) (q (w 0x259200dc07100fa 0x7e41be40718076 0x2b141ad81cc87e7 0x16ec31b8c9086b7) (w 0xfac0458665039a 0x16a045c569044e 0xa6c1b4819100fa 0x85c1d7837d08b6))) (q (q (w 0x4210bc1e314d2 0xaf418d42278146 0x1d6c3a381590d22 0xd620acc2950f06) (w 0x2ab218dca6907e6 0x6ec599437d8252 0x2544053801087d7 0x19ec34d86ed0e0a)) (q (w 0xfce0d2814a814f 0x161a1fac4831441 0x155424186f90356 0x96e0fc825a8823) (w 0x16cc1dc866d05f5 0x2f4436942fb8b6e 0x106e2858a3f139e 0x17e112805f017d)))) (q (q (q (w 0x36614486fb01b1 0x872038c0711145 0xf9c0448347079a 0x114a10ec3170412) (w 0x16ec370422583da 0x19e4241827b171a 0x6a13dc6f90c46 0x1da18bc153024e)) (q (w 0x2040ad4077832a 0x244156441d80ea 0x199477242ad834e 0xba212c679072a) (w 0x56a213c29b040e 0xe5470b8241058a 0xb240f1860508a6 0x94c33c86c90b1e))) (q (q (w 0x72e2c781ca82b7 0xce086803301e5 0xafe15f84911081 0x4062b181610201) (w 0xb1675684290739 0x3a7c35b80270851 0x9e28589cf0836 0x1c7c53281171be1)) (q (w 0x146c00843958006 0x10a60f182228837 0x16a219c13100b5 0x3e00b800f0026) (w 0x4e04081ed0321 0x5e43e8c7307d1 0x80c218847307f1 0xf9c664840107f6))))) (q (q (q (q (w 0x30a0f6c00f0786 0x30e0d3818b044e 0x11d400842038566 0xacc0c580c3044f) (w 0xa7614e8ddc87d3 0x4a60dd81290735 0x21ba0ddc2b90495 0xa47c0424b834a)) (q (w 0x29e423285f08573 0xd9c2a08a270952 0x2b0c3da824487f3 0x22122c7510eaa) (w 0x261b3838914fe 0x261c684858b03b9 0x19943458c5b1686 0x182415b89970d8a))) (q (q (w 0x82e1de820a83bb 0x1c7c22081dd1095 0x265c7da8a9b1a1a 0xcbc1938367128e) (w 0x35a40ff85ce83bb 0x72c63d43bd95f2 0x82c33e84e3130e 0xef44c883e709e6)) (q (w 0x1df439087c307ba 0x140c28084c31cc2 0xadc4a389970a12 0x21cc13482ce8397) (w 0x150430d86d514f2 0x7740e5820b86ce 0x46c193832f12a2 0x3c140dd8115022e)))) (q (q (q (w 0x302407681a1139a 0xadc28085030a12 0x35476341cb86ce 0xadc57c8d6903fe) (w 0x20c4a883e881ab 0x7760cd81a31116 0x31ea134caf907f1 0xf9c33e8d37076e)) (q (w 0xb3c2318d40859f 0x3434134899119e6 0x251c4cb8fb51536 0xcbc0448367056e) (w 0x5f427e84d8859f 0x330467a8035093e 0x87467983471a7a 0xd6044867d07ce))) (q (q (w 0x1cac0ab83e105a9 0x29e4439828f0f3e 0x3547da8d0d0daa 0xcbc01a899115f2) (w 0x265c09781bb064e 0x2241b382b7128e 0xb3c06a899082af 0xc9c1978329006a)) (q (w 0x22b40ee81570012 0x251c25384c30396 0x140428185091812 0x25441ad884a806b) (w 0xd44d286ed0e0a 0x1b1201ac00f1812 0x77445640d58cd2 0x3dcc15c41578342)))))) (q (q (q (q (q (w 0x72e561893505b2 0x30e6b380c31115 0x2a6c7ac81cb0f19 0x6ec28485031cc2) (w 0xa3c14880c283bb 0x8764a880c399ea 0x178a004c009025d 0x3d6454d882f04d2)) (q (w 0x251c4cb85090a06 0x24194832f056e 0x8741c640098986 0x178c6b489c70f5a) (w 0x2410587a1105a 0x29c15b89a506ce 0x251c4cb85090a06 0x26007803502ae))) (q (q (w 0x29e4232832f0be1 0x150430b8a270426 0x222a01ac1bb03ba 0x55e67a8d670406) (w 0x1cac46b8e770551 0x77607682b70eae 0x28fc3aa81711829 0x1e5c3ce87211586)) (q (w 0x46c1058d691cc2 0xd9c4e68035022e 0x30240044035856e 0x27b427f84f88013) (w 0x9c208bc00f0cf6 0x33d4236859d0c7a 0x2a9c0978403064e 0x9fc52480e11c6a)))) (q (q (q (w 0x3c08b89a51966 0x378c45681a10a02 0x26604800912be 0x379463d80d319d5) (w 0x212a08bc499000a 0x270c0b181e71632 0x5c6007849919c2 0x142c4af8501134a)) (q (w 0x76a0f3c0091346 0x4bc0c7890901d2 0x76e0d0833106ce 0x22b2101c10507e5) (w 0x383c64a820303b6 0x251c4cb850103ce 0x268c285895f0a1a 0x22412541e78012))) (q (q (w 0x82e57a88af0407 0x13c4c283c1071d 0x684561813b0f5e 0x7c45883a901fa) (w 0xc8c68880e10616 0x19dc24c8cb31bca 0x7ac43542138662 0x258a125ca6f043b)) (q (w 0x142c28082131abe 0x2b4c09d421383ce 0x379424c867701fa 0x76a134c4991966) (w 0x80a138c93312b6 0x9c444f82038616 0x142c286821304d2 0x88a109c1e70a02))))) (q (q (q (q (w 0x34fc320878b16fe 0x13c4c281150806 0x3f4553813b1b86 0x14dc0708bd5056e) (w 0x3446598de513ae 0x13e00786770932 0x3b401a86770469 0x14040d0804f12c2)) (q (w 0x344c9899b1296 0x240f382130416 0xd608288b08013 0x2552053c00f014d) (w 0x1c242a641e79b92 0x2604346824a8417 0x34468885371b92 0x34600783310932))) (q (q (w 0x1c2410582cb0021 0x3444aa820b8732 0x242808c0910f6 0xd9c11d878a81a3) (w 0x24ec4bc84c30752 0x143c283887b06ae 0x21c4c6421390f6 0xeca048c1a70122)) (q (w 0x5ec31881150e62 0xcc40e682a70122 0x3c37988a306ae 0x302443d82131302) (w 0x1ba048c00901a2 0x24418581a5025a 0x1be280820b0012 0x14040048e3912f9)))) (q (q (q (w 0x1404134400980de 0x1c2c0b5829e80df 0x3c004806f123e 0x248c285892e80df) (w 0x302403780690123 0x24448f406f8012 0x34619a8a9a8123 0x5ae0d483750741)) (q (w 0x45a0e6c00f045d 0x26c46b4117801e 0x7ec1418197022a 0x19ac54b409b856e) (w 0x18543668e1b139a 0x84e1f3867d0a6e 0x3c1a9816b0681 0x24b428084930562))) (q (q (w 0x64a117c00900de 0x4c40ae869709de 0x136a11ac00f0352 0x3c7078235154e) (w 0x2b5471a8b2a846b 0x383c64a823518f6 0x1a5c0b68176846b 0x3c0d480fd02ba)) (q (w 0x140411a895e81fb 0x268c2858009125a 0x19f468a416d92fa 0x1bc117816c8477) (w 0x1c3c280888080df 0x82c0378009125a 0x6fa004c50100de 0x65c64a808f00f2))))))))) (q (q (q (q (q (q (q (q (w 0x1be15781a90146 0x7b203cc13109c5 0x23e3eb8c7b0ac2 0x28e67a8d4719d5) (w 0x45c63d851b01a6 0x22ea002c00f000a 0x212c1b8860b03ee 0x6a44a8816b0742)) (q (w 0x124c1a982b11782 0x34e00788cf0702 0x4208bcb131bbd 0x28a0b5c52f0a3a) (w 0x8d4297851d0f76 0x26c14640a3801e 0x3c7ea80308137 0x20604080f88063))) (q (q (w 0x20464a82ed00b5 0x26c0188133041a 0x20663d895f091e 0x740f083bb1a19) (w 0x325419e88eb135a 0x251c4cb8009022a 0x212c0378080803b 0xac463d819302c2)) (q (w 0xaa2037c0a30352 0x2064d685770e0e 0x118c4458d670559 0xaa43838c8b1a42) (w 0x1bc1af83711396 0x740408d0d083e 0x1d9c3bc8327128e 0x264476383350eea)))) (q (q (q (w 0x26943468117065a 0x268c004897d0182 0x3c051895f132e 0xab409887a680df) (w 0x121c649856102c2 0x67c44581571ace 0xac44be88ad00de 0x1be00781a901a6)) (q (w 0xffc130803907a5 0x189401882150c8e 0x11b4687809b08fe 0xc61f3867d091e) (w 0x3454055845f1cd1 0xc4008849f1532 0x19f40d482b10736 0x21ac24587e28063))) (q (q (w 0x84c08a86d109c6 0x19f43468aed1396 0x74052403987ce 0x21c3b38c83055a) (w 0xc43ba8779090e 0x31ec01c835f06da 0xc9c0d482b1132e 0x1a3408b8335065a)) (q (w 0x244be80c1134a 0x76007895f1346 0x1dd43bc8d0d0101 0x2bb429b80388063) (w 0x7420f803106da 0xcd41968947132e 0x3044d2868d022e 0x257c4d1800912fa))))) (q (q (q (q (w 0x158403c401d801e 0x55c2438c93093e 0xf9c00e819f1116 0x22b4037867d011e) (w 0x7606982b112fa 0xe619683350ee9 0x7407680a312bd 0x14bc008401d915a)) (q (w 0x3c0b8846f02c6 0x15dc163857a80df 0x1d5c4e787b51016 0x268a03cc7510eaa) (w 0x6840048373000a 0x1603789a5125a 0x15ec01484210759 0x202c54784ad0966))) (q (q (w 0x1d443ab8ac3147e 0x27a4444402981da 0x1dd43e780c308ce 0xa40a280670552) (w 0x254408d854102ae 0x27340dd8377065e 0x241b3812f15de 0x3b40d08947132e)) (q (w 0x29c4d282191346 0x144af82191346 0x744be88ad125a 0x10842a08312800b) (w 0x1abc68f857b1726 0x28fc4e7880b0966 0x7634687510eae 0xdc2033c00f0481)))) (q (q (q (w 0x3c5b0406f801e 0x23e00782588103 0x319204dc00f1621 0x3c42240a3801e) (w 0x2ae0078414814b 0x1eea060c00f05c1 0x3c67440c3801e 0x3e6007833881a7)) (q (w 0x1e52097c00f06b1 0x3c2164131801e 0x586007822a8267 0xa7a0b1c00f0b75) (w 0x3c434416d801e 0x466007811882e3 0x6da0ddc00f07e1 0x3c55341b7801e))) (q (q (w 0x7860078384837f 0xd320f6c00f0471 0x3c10b420b801e 0x85e007831a8427) (w 0xe5a0e1c00f0385 0x3c1b4422b801e 0x22e007808a845f 0x9ea0adc00f02b5)) (q (w 0x3c0804235801e 0x14421892c801f 0x8e626b80108203 0x45a120c2430009) (w 0x9044d183310d1a 0x4040048411134a 0x1423b895f01da 0x2245804005915a)))))) (q (q (q (q (q (w 0x406002892d13fe 0x5440a680f50035 0x54637d837c829b 0x3d40df8ac119d5) (w 0x694096830f10c2 0xe040028089000a 0xcd401840058202 0x1a3408b8ec7065a)) (q (w 0x3d61938ac68063 0x200c08a826f0aed 0x2aa080c725027e 0x4e47cf40ab9c8e) (w 0xdcc1b3811703d6 0x4e619882b70d1a 0x1f82120c5210021 0xc1668719057e))) (q (q (w 0x260409c887a8487 0x92e24c8c091b92 0x9664ac82191325 0x18c08a8dff0945) (w 0xc40a288d7083e 0xcd4076891b003a 0x35c6ff401d8ec2 0x121c1e284a31906)) (q (w 0x67c43e80870566 0xac48f801d0336 0xdec33b80090b26 0x1a4498800d124e) (w 0x7600284c30722 0x16c3d18ad51a31 0x2b4c69c806d01ae 0x1403486770932)))) (q (q (q (w 0x7742fd834280db 0x3b408b80390062 0x1012018c68d1d8e 0xacc24380170162) (w 0x66c0cf887d010e 0x247c492891b0062 0xdec004801d00da 0x1a4498800d124e)) (q (w 0x5e00284c30722 0x1a400b8dc91245 0x5ac0274017800a 0x1c943a88100803b) (w 0x34e400e83310342 0x32ca00ec6770932 0x34e400e80e102d6 0x79200ec4990cee))) (q (q (w 0x51409d80c300c6 0xa453581d709b6 0x46c29b85411bfe 0xd9c4e58377022a) (w 0x25844d3899b0872 0xa660481a10cee 0x68410c837312c5 0x79a00ec01d0052)) (q (w 0x7443d824b1762 0x1400480171812 0x2d441008024802f 0xadc1d48b2315d2) (w 0x1e7c00688a7094e 0xcc435988650e56 0x226460488af0d1a 0xc3444f401d80d2))))) (q (q (q (q (w 0x22bc45884c3003a 0x7603488991812 0x5c00e8dc91145 0x146af80050012) (w 0x952002c0050406 0x14dc29f897d0356 0x5e05c813e8013 0xf5c4e285491365)) (q (w 0xcc454f8a1f0f16 0x209c6b6401d827a 0x234c06381c10b86 0x273c34682b705e6) (w 0x31c6b6402994aa 0x1e2c3cf88270382 0x21cc43588590e9e 0x284c1b58ed30436))) (q (q (w 0x2ea44d286150d1a 0x26c1a7813104ce 0xadc4cb89470742 0x144b788ad023e) (w 0xc64d189870b16 0x1d0c6eb89d301a1 0x105c2208157033e 0x22b408f8997128e)) (q (w 0x2a6a01cc00512de 0x375c4e9833509d6 0x1a3408f8743027e 0x284c1b5836d0a7e) (w 0x121c07e8c92809f 0x5ac027819f1116 0xac44cb89470072 0x14fc346802b130e)))) (q (q (q (w 0x2694509836b06da 0x25bc0e689a30df6 0x472036c8ad000a 0x35b438f879d16de) (w 0x21643c580c70ef2 0xadc07480e3038e 0xdac1b6853f0d1a 0x98c56840b99426)) (q (w 0x359c2438cef0542 0x13c036819f1116 0xdb41b580b90072 0x26943468a130a7e) (w 0x25bc4cb89470df6 0xac44c888ad000a 0x268c0d4802b130e 0x284c4d2406d839a))) (q (q (w 0x1b4018835f06f2 0xac0e681a91346 0x2644456800512de 0x242c4af892d0562) (w 0xc6002896f115a 0x1b6387848307dd 0x1e2c77089c51ba9 0xc9c5c089c103be)) (q (w 0x1c3c08f83a10386 0x25bc036895f0562 0x1e5a068c8ad000a 0x3c844d2858b1bc2) (w 0x3441af83790676 0x251c036895f091a 0x14456896f132e 0x25f450b808d1346))))))) (q (q (q (q (q (q (w 0xc649689910062 0xe844d2835f1425 0x268c0b68119190a 0x121c649406d8352) (w 0x67c0b5888b0d2e 0x377c0278039064e 0xac4c38997128e 0x14fc346890b12be)) (q (w 0x25bc509836b06da 0x3f3201cc8ad000a 0xa8404d408d833e 0x55c6b38487080e) (w 0x38c38f808d1116 0x31c3bc803901c2 0x21643a7878b0382 0x284c1b6836b066e))) (q (q (w 0x1b437d89a50d1a 0xadc4cb89470562 0x242c4af802b023e 0x22b400389a30352) (w 0x1ba01cc00512de 0x189c42581c30556 0x2834158864b03ee 0xe44be84830e1e)) (q (w 0x782018c92d0062 0x5a01cc4ff0d72 0x9243bd40178342 0x174661838f14ba) (w 0x27cc3da8b7d0d62 0x1d443a78755139e 0x31c0ac406d8d1a 0x9b456189cf01c6)))) (q (q (q (w 0x3bbc02187970e92 0xadc08f8af106ce 0x383204dc68d0662 0x34658d85230e06) (w 0x14c400481e11349 0x14dc4b789a31636 0x1d440e583628013 0x35e0768145039e)) (q (w 0x2b2207ec3310489 0x4fc49580210046 0x3b419880d701fa 0x143c20687a1091a) (w 0x67404d40219762 0x15142a180210047 0x14dc0d585af12be 0x25bc29f897d0906))) (q (q (w 0x22b401880050012 0x1d0a010c947132e 0xc404dc1a10662 0x144b788ad0012) (w 0x263c6b9876881af 0x1d5403c87b50a1a 0x1ca07ec1a10662 0x45e20681018a1a)) (q (w 0x55c07e81431256 0x6841988997128e 0x269443b853d0a72 0xac4c3896f0042) (w 0x24018821912be 0x22b406b80e9000a 0x1943fd811681fb 0x35c07e8157022f))))) (q (q (q (q (w 0x257c0158877130e 0x68429c853d0432 0x22b44b78997128e 0xc400280090662) (w 0x25ba06bc021134a 0x2419888ad0e86 0x22b40768031000a 0x35c4be828712be)) (q (w 0x3f629b8021134a 0x240cd824f0b09 0x1be42418031000a 0x35c4be828712be) (w 0x22b429b8021134a 0x16840aa400981fa 0x324a010cb1b01a2 0x2642068c4870566))) (q (q (w 0x268c003c007116e 0x22b4018800512de 0xc9c08f863281af 0x68406b89a519a6) (w 0x25bc00488ad0062 0x144d18b1b0a62 0x1c0c2d0828a81af 0x14c406b897d0906)) (q (w 0x35e00289a31636 0x144b780310136 0x17cc4b7409b915a 0x35c4d28009000a) (w 0x3b0206bc031115a 0x15744af85850a02 0x120c4b781ab030e 0x2445680050df2)))) (q (q (q (w 0x26e06b809b12fa 0x182056c7b70159 0x1c4b7406187ca 0x22b401889a5000a) (w 0x288c2328116800f 0x1c4ee89a281af 0x144b78031134a 0x5542d74007915a)) (q (w 0x25f424186f50356 0x3b44af80e1000e 0xe2003c8ad0136 0x26c076895f0a62) (w 0x264201cc007115a 0xf541eb8ef50696 0x11944258a230786 0x13479840fd8882))) (q (q (w 0x50c4de87fb0e9e 0x143407e8117081a 0x265c4a38db10a02 0x68400482bb01c2) (w 0xac4c3800512de 0xc401c89a30662 0x3b44af887702ae 0x47c00388ad0136)) (q (w 0x26456800512de 0xc615d80d71379 0x25f437a8657050d 0x3b44af80070012) (w 0x1e456809b01c2 0x282c0a981092019 0x2244ff8009835e 0x268c58d8007125a)))))) (q (q (q (q (q (w 0xd3c3734039800a 0x127434b84bf02ee 0xac40a8404d82ba 0x26004895e8137) (w 0x2428588e51365 0x36cc4d2853f0d1a 0x25bc4ff82b10112 0xe44968007000a)) (q (w 0x142c5b689a481af 0x6c041804c81db 0x142c4af81050292 0x6e00381af0a02) (w 0x144b7813d0011 0xb5a026c0070112 0x2400d814901c2 0x6440ec8007035e))) (q (q (w 0x27fc044804d0562 0x35c08a892d000e 0x6e59f86ce8013 0xbc1af81fb1685) (w 0x27fc15880890252 0x1c4968009064e 0x1a34002896f0a7e 0x26c4d282b70072)) (q (w 0xc82004c007125a 0x33d416d802d07ca 0x2cf41a284491292 0x268c58d810504fe) (w 0x9201cc005000e 0xdfc1d482d10246 0x387443980490e56 0x4dc15b80390662)))) (q (q (q (w 0x25bc4d28009000e 0x2540624025800a 0x5940b380671096 0x42c0cb81930142) (w 0x101201cc083035a 0x33d4806807f0796 0x4140d288770296 0x8a2026c007004a)) (q (w 0x8b442f842114b2 0xe3c2bd8361058e 0x142c3d788031cf6 0x14f429c813d0662) (w 0x2f4c2d182c480ff 0xf1c0778331139e 0x1fc11e40838a16 0x265c4a380831006))) (q (q (w 0x257c09e8009056e 0x136002896f009a 0xab409381630071 0x158c243808501a2) (w 0x1340d1888b02ae 0x260048025000e 0x534806807d07d5 0x1c49681c513fe)) (q (w 0x39aa012c00912fa 0x1e2c0ef89f3050a 0x38477c83a907ca 0xe6004897d000e) (w 0x18544e788d90c8d 0x3bbc0218797051e 0xe40a5811509aa 0x1c0c4d183310d1a))))) (q (q (q (q (w 0x6c426788dd134a 0x120c1cf8025056e 0x244be80070112 0x262918b1a800f) (w 0x9645483091251 0xe649883091161 0x1a021c0b71141 0xdc4b8404d80d2)) (q (w 0x69418b814c806f 0x50a041c10500ff 0x143403980791e12 0x375c19883db0f9a) (w 0x18840e440798342 0x1c6441b8fe90402 0xadc78d877d1536 0x1e7c44340858b16))) (q (q (w 0x1a8c7d58fe910ca 0x25615b850d0bf6 0x19cc458803500fd 0x8a01ac30b0d0e) (w 0x47c2f9818f0a86 0x26e17789648047 0x27da050c25912ed 0x694185814d1826)) (q (w 0xf1c070807e818b 0x1e2c7bb801c80ff 0xadc54f811f0006 0x2ec4283850f091a) (w 0x1c00281d2803b 0x76c286837281af 0xdc4b589370342 0x3f600280d7000e)))) (q (q (q (w 0x21ac1c485c514e1 0x4e40f585010f5e 0x1c24340866106ce 0xcc434680fd12ca) (w 0x254c06b8007006e 0x2a446ae40fd800a 0x1407e810592e6 0x240408240fd800e)) (q (w 0x35c04d8709153e 0x129c0028007006e 0x1c2c497409b81fa 0x19c474040d78dfa) (w 0x3f629f89c50436 0xadc082ceb705a5 0x24c407e878b1642 0x3d5432e866107fa))) (q (q (w 0x247c49386810d12 0x340348923125e 0x42600380d70136 0x120c30088330021) (w 0x1a04291866118f2 0x35c08483110792 0x21c401440d7800e 0x2dbc3a7878b0f3e)) (q (w 0x17dc07e87f70fde 0x832014cec7023e 0xacc02c82230542 0x21f403181d9090e) (w 0x66c0cf814105aa 0x3f4027874f0f16 0x24941fe82b70172 0x247c493802b0d12)))))))) (q (q (q (q (q (q (w 0x1a41bd89231236 0x35c003809b001a 0x1a406e893080b3 0xa202cc00700b2) (w 0x2572014c68d0a7e 0x67c06381411cee 0xf6c42c874f0f16 0x3b1c07e836b009e)) (q (w 0x47c50980b90052 0x1a340158925056e 0x247c49389291262 0x1bcc38589231236) (w 0x26c003800d00b2 0x642c1402981ae 0x13448f81ab0a4a 0x6600380290e12))) (q (q (w 0x26c014c90b1245 0x1622027c019009a 0x6ac2418d851ec6 0xa2026c04f009a) (w 0x6402687090e16 0x41200cc09b000e 0x8c43d40299642 0x1a0432e86610052)) (q (w 0x21cc19f897912aa 0x1e743cf8ac316de 0x640038af10f2e 0x3d2014c09b056e) (w 0x14c455e86c301c2 0x684340865d0cc2 0x47c15b89a71302 0x6406e80070136)))) (q (q (q (w 0xba4099404d800e 0x258c33983ab1be6 0x1c014804d12c2 0x225c2208084809b) (w 0x1e4280816b012a 0x262c33083650976 0x375c07080e901c6 0xac3408a5b07ee)) (q (w 0x267c4c081a1002e 0x340018019132a 0x13e003809b023e 0x14dc29e90010145) (w 0x1fdc0568f0880b3 0x13a051ca230402 0x26f2027c00701ba 0x1645cd84cd0146))) (q (q (w 0x1b8c008841f0f9a 0x38c1af83650176 0x296c1fb8dd701d2 0x258c0d080170ce6) (w 0x13c4ac895b12aa 0xc00c804d0662 0x3404d8029023e 0x7bc1114029800e)) (q (w 0x16c118829b040a 0x9fc1a28161076a 0x1d62026c65d0056 0x3845468e0d0336) (w 0x19843618c59064e 0x26c34085230cba 0x2c1a027c0070622 0x1e7c5b788730baa))))) (q (q (q (q (w 0x258c57883670f3a 0x64188804f1eaa 0x26c08f8029000e 0x38429284ba809f) (w 0x66c00a827880b3 0x198453180590e86 0xcc4003809b0d02 0x6244b140158032)) (q (w 0x6404d811f031e 0xa40278015000e 0x1624011828080b3 0x256c24180590336) (w 0x26c00c804f002a 0x7200ac029000e 0x129c05089790046 0x6409e82190002))) (q (q (w 0xa6003800d0136 0x26c09e83311331 0xc0a027c0150032 0x2a7c3c58f77003a) (w 0x4f410c848d056e 0x13c04d8019002a 0x7622b887a802b 0x1bf400e811f031d)) (q (w 0x64003809b002a 0x6844bc8022809f 0x1bf400c801d009e 0x1c04d80150e12) (w 0x288c0188468803b 0x2543be80850fb2 0x262c00880790882 0xac1b28b190892)))) (q (q (q (w 0x384407080e901c6 0x68400b8dd707ee 0x267c19882b7023e 0x2f544b18981132a) (w 0x340018029003a 0x5438486f30032 0x21ea00ac09b000e 0xf5c00d40179daa)) (q (w 0x226200cc5450c2e 0x294c003870b0106 0xadc289401b802a 0xcc4346821c803b) (w 0x6c0e8402394e2 0x1c03480151132 0x14fc01a88b08037 0x1400a8043000e))) (q (q (w 0x1bf402686808053 0x2bd40414031800e 0x1c00a8031115e 0x21cc395801c8063) (w 0xdfc53881210246 0x1400a80431162 0x19041cf401d8662 0x7c044819100be)) (q (w 0x74434386610046 0x1c006801d0616 0x6e01480310036 0x1c00d80c5113d) (w 0x6e0038d5f002a 0x316454680e10899 0x1c38485231d6e 0x18540f58c38803b)))))) (q (q (q (q (w 0x21ec5c883310d1a 0x19743308a63003a 0x1a04015848306ce 0x1c2403588991162) (w 0x1c034801500e2 0x1c6af801b000a 0x74035889e803b 0x54003801b00e2)) (q (w 0xee4114401b800a 0x5ec42f834914b2 0x7540258b7d07aa 0x22a400180710a16) (w 0x1c03488990662 0x54021801b027a 0x1a4c41a401d800a 0x2d4415b890501ce))) (q (q (w 0x7438489010752 0x34453848d0006 0x1c03488990662 0x54021801b027a) (w 0x357c4584023800a 0x8e00380150046 0x5a420781ab1279 0x22c400e87090906)) (q (w 0x6c00084a7001a 0x1c00a80050086 0x15d200ec0230b26 0x1f6c78d8577184a) (w 0x8a45d2839c8053 0xc609e83bb0bf6 0xa427083db0edd 0x1fbc40180ef1352)))) (q (q (w 0x123400185a3078e 0x142c00688a71152 0x22640118031027a 0x10c00d800700d2) (w 0x540388005002a 0x1c00e8189000a 0x54c08a8736803b 0x14fc025819b029a)) (q (w 0xc2c04483b10072 0x10c09e850b0006 0x54012801b000a 0x10c01d801d000e) (w 0x8e00e8005002a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,67),(2,1761333),(3,2031669),(4,1139547060267884758),(6,2040039),(7,1148538311436017716),(8,14631420108),(9,125906430853253),(10,434201),(11,136901546704992),(12,4686022490507453284431),(13,688181),(14,1245237),(15,139649050722388),(16,139104865755350),(17,15032909877),(19,126035128831256813606764588),(21,1876181),(22,117112150016204),(23,101166882275464),(25,8117414167029421744180),(27,136903559970902),(29,123155570753623),(30,12953264180),(32,56497869158019043824793587025449263124),(33,14362001432),(34,77380587539283388877365300),(35,1148553160816287934),(36,572010484829167681),(41,114852565022341691370676284),(42,123709823770784),(45,9798992004),(46,14093884498193162969135),(48,932336392398241927),(51,12483674284),(52,2040001),(53,16711950489),(54,382498484449131593350447798069839689908256),(55,12953575596),(56,123159664394264),(57,309515538777373061912037949457),(58,1122439),(59,846779546632224820),(61,828760198978109492),(62,10268778629),(63,55616232968960033820254261),(64,16980091054),(67,1187977),(68,1253513),(69,1148543813490868276),(70,10330613544186575724551),(71,12685000756),(72,9298167936027263213632),(73,101166680678452),(76,12953460911),(78,1216014784571498502),(79,846777896961998900),(82,1139534415078260870),(83,17114833111),(84,8781650092566125265071),(85,118211392716932),(88,564564738657337358001124933777),(91,14362550358),(94,529902414568618331010683641881),(95,1035929080371937414),(96,959367887646474292),(97,119861197504711),(100,136903559790678),(101,945824577910286261933985595408),(102,155037179535383),(103,16711622708),(104,16644194449),(105,1139540462862188716),(106,1139540462862303411),(108,17114341428),(109,1139536614907363414),(111,71939277558301698171461799),(118,628948497969912202083290284054),(120,1139548160719028412),(121,846774597487591476),(123,84122639949876),(124,8117526774614909304884),(125,10000425012),(126,124826276812129278286307350),(127,117107988783156),(128,37782658542151550118395921),(129,846777896022474804),(131,84122639835188),(134,10000310324),(135,14295408774),(136,14295408692),(137,117107988668468),(146,7707625171273715408989293098991662),(151,140199410892852),(153,140754468700334),(154,77078319276463826516295840),(158,8322211925),(163,9408839364679943987252),(171,16644784144),(173,140203236565044),(181,14832804046),(183,101715899752500),(184,74357129242571351646634134),(185,11074052148),(186,12953526324),(188,990895282853142580),(189,1008889889078911009),(193,1004423675800354956),(194,12013690932),(197,923334691372802184),(198,462804790350093481308189430282136003452934),(200,101166882259080),(202,12550823988),(204,38387453493361539474243616),(217,138546787024920),(218,123704790057096),(219,123708011642932),(220,12685107252),(221,140204712976436),(222,117110941712436),(223,118210855846020),(239,136354543149262),(240,140204712902876),(241,15369281588),(244,140752857989293),(246,9408776314285026508852),(248,16980090932),(249,1062963875161702575),(250,9187325323304106098740),(252,11611185204),(258,11745419399),(259,15503581351),(260,15503515783),(261,140754602811564),(262,126455515504774),(263,12416508069),(264,11208532105),(265,15369183284),(266,12416508041),(267,140199410737204),(271,7951590967784583843016944327966766),(272,101166882275492),(273,96768164659336),(274,15504023685),(275,119860794851473),(277,1523889),(278,2150158271677774314969489882955825),(279,6863017554519419576372),(282,17114652897),(283,16711868468),(284,1126023615995297996),(285,1040453574143393927),(287,4686035996358532907030),(288,1013431426824708302),(289,8215358850745972588099440216162308),(296,4021678473083544305710),(297,17114652807),(299,15503843494),(301,101166680703028),(302,127008022847654),(303,846777894210412596),(305,138554371768461),(309,828760199582089268),(314,1711436585126035507),(315,1751958533525987372),(318,1144053407936053374),(324,12953559092),(331,2040033),(332,11879702673),(333,1450159),(334,9335115476717939425444),(336,936844940499099784),(337,8194885799888424430850827299790865),(338,4685909891720541642777),(340,1787965337627713540),(342,114360820310152),(344,1581233),(345,1450129),(352,1022420481855488052),(353,14429610036),(356,127008962355252),(358,1002834193910409017964586123268),(366,1878068120661958733),(367,140204712501300),(369,120960709206068),(370,3579091736499086163988),(371,140204712960052),(376,828750302634573876),(379,4686022491058282995759),(380,68915560921577844452261940),(381,841870561786871402707760619572),(382,846777896961876020),(383,1441187618913476640),(384,118211795263540),(386,3837386691975114801159),(387,33551455035463848864268334),(389,16711622809),(394,38386973832963681685807126),(396,1139536614907412644),(398,1062190941012775680964485652501),(399,1153060607593127988),(401,16711868600),(402,1396172513494818838),(424,2150190459327278751536607739977749),(426,9150648035980508545188),(430,1148553160883421371),(439,1112492474402766900),(443,314466089898014508338383159316),(453,1927609368179474524),(457,103366442246196),(458,1002816060207582238714305232900),(465,120960574963764),(466,1878070867628875802),(467,10268893316),(471,10268876852),(474,1196169),(479,1459212463857246217),(487,589437682971393781237757212902465940373508),(488,9482657902458540687496),(489,1026937276964839556),(492,13208337187768711634951),(495,1468229558850871302),(502,139102516609076),(506,123709823836320),(507,562985691508899862),(516,1819512527936544812),(517,1540300897656692758),(518,15053020595190753755202),(520,17114603735),(524,1148556458747240655),(525,1139532216055480524),(526,127003392024702),(529,1585320401457225760),(530,140203236507823),(531,127005942472840),(532,1031421082832273460),(535,959370087072161844),(537,118207634522244),(541,1135037413527888044),(542,210560637779990),(543,7231862344207974834228),(552,14227914836),(554,567611759361745005446402918074190282473516),(556,569517103277352646072343863432),(557,102815344263220),(558,15089999660526313381934),(567,140202162692303),(576,8154312130736572342304),(586,2576140869556192473976843096408108),(587,1112490274037334068),(610,1445703311289425927),(616,311992929939422362203222278210),(618,1396185707835703318),(621,122060220711062),(639,140204712829133),(651,101165808427143),(659,138552828133500),(669,119688342092277903713206338),(697,1139534415615606868),(723,127001042673703),(745,3210116313280856506393),(749,130857387475110),(754,96717644530288697423372305),(761,4686035996358532931609),(783,15369609380),(811,1148554259522642124),(819,995409880617107592),(853,2535563671855448907461402672087084),(873,12544348973407935283220),(875,8523395679381877997718),(888,106390084249001693230407705),(890,123709353992340),(899,13023815693936053395461),(913,1860034479557951510),(925,3318031),(926,3350799),(927,3481873),(928,3547409),(931,1769972931565568044),(937,3449113),(938,3514649),(939,3547417),(945,3350811),(950,38388006895682650913603616),(954,1783483730447679532),(956,1819512527466643500),(964,11252991316006586122306),(972,3137847),(975,3547447),(976,14942340130748496445506),(987,3547457),(988,3252549),(990,3252551),(994,3252585),(995,479174070493839378320782106385083955093524),(997,1878068121400131634),(999,14610298737421724516418),(1006,572017632392921147),(1012,2535563673064448460008581669003281),(1014,9371981930071911170222),(1016,2398355979149968146454),(1027,29319845686888028522807328),(1033,15385147564608570695757),(1034,37783433336941040001228877),(1038,140754199715892),(1062,125909181988997),(1063,15237483539476121313302),(1064,1531292598890307652),(1083,17114554581),(1085,138555176222816),(1094,32040408495459797385707586),(1102,14631444613),(1115,4685936918815998222361),(1122,126035128867289459990429732),(1148,14020088513050138288205),(1161,1711436585126060123),(1186,38386973855493776128262164),(1192,16980336855),(1206,21104029996757999467943174895263260718),(1241,1540282755446382614),(1243,1878069770868924493),(1245,3416421),(1251,3383607),(1252,2287567419519688425480),(1255,3416445),(1259,17181909207),(1261,1010196854899879905402200621122),(1262,4686035998007800373273),(1264,1589840493758890006),(1265,1544804497485185046),(1269,138003474981012),(1273,3383679),(1289,4686035998007800348697),(1290,3468402264857574031380),(1292,1445724207111176252),(1302,123709957996749),(1307,7932847631706153353351),(1309,255044968012293734397450125334),(1311,3416405),(1314,67103500542410881387511958),(1316,14765695123),(1317,3514721),(1323,1927609368179343420),(1331,1720444885033402430),(1332,12416393268),(1336,1720444885033271361),(1339,4685909891719199326233),(1341,38387896273750158727315488),(1342,101165338640520),(1346,15089819494548301324294),(1354,4685765756189017423904),(1357,262470492037476332793191841836),(1362,29319845686869884097708052),(1389,126035128867289459990233148),(1398,38388006895683750760792096),(1399,4685909893919564873760),(1404,314470321470415540720478142508),(1405,9445868003702574022853),(1421,139104865665236),(1427,9187433413538822389784),(1428,1396185707835703334),(1430,11806479192864682352657),(1434,114859759342613973703311405),(1437,3449175),(1443,1711498158918287452),(1450,123622995615119364820508680),(1451,29319919527919614859681817),(1453,1441221704109391904),(1458,38387896215219308503482400),(1473,29319919527907518889558048),(1475,4686035995257544867872),(1484,3468379744108309430294),(1522,1860056471401144358),(1530,27808430166941764950343700),(1544,19647258394216945212899336),(1545,101165808427141),(1556,16711950520),(1559,13208765030283403345958),(1560,1400686560898859058),(1597,136354408882380),(1599,1720545490481061935),(1605,12987070831176964505632),(1607,1711436584052072507),(1609,1117007068609527953),(1610,136353871487108),(1611,1720444884831576111),(1615,170427591024662),(1616,114859759342597481028755488),(1619,886461786031288140784654999584),(1620,10330559504839539302405),(1622,886471457437845056170932953120),(1627,881516070503235683983752314957),(1629,140203236540631),(1632,1026937276561793160),(1638,68916594074378699415814276),(1658,16644784337),(1680,12987070831176427241489),(1681,12986944723789791100945),(1694,1026937276561686660),(1695,1860056471401144342),(1699,13960265861),(1711,2089209),(1715,16644120592),(1716,1396172513696170031),(1718,421967749342159459622477478531062644752388),(1720,1148547662855405744),(1724,12544240884268098854917),(1745,17114800312),(1751,828750302635262087),(1771,4612122917624860639254),(1773,1540278906820018201),(1774,139103590695076),(1795,140754602934447),(1830,15101255815),(1831,6308091860250353609142682482032660),(1844,130857387614374),(1854,1067478470241157318),(1865,140203236311206),(1871,15385147560759206117436),(1876,4685968444013389815833),(1884,1540340480276619286),(1894,9261373532570748764310),(1895,567044848352715553701045698645),(1898,16980582584),(1910,14020088513049064382509),(1913,2576128491667288936085707345477676),(1915,1157562007659970644),(1918,30830043577577798159613956),(1919,274854425459296709797646221316),(1930,262470492037476332790507159556),(1940,828750302635278483),(1959,1315079681447600149),(1960,13134550210374361653293),(1965,14020088513049668362285),(1966,12544240884268099321933),(1971,1720444884832075841),(2018,140202833854684),(2019,309514329408786528776199782420),(2054,136349710737540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721028 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc2c09e850b00fd 0x6c00e803b000e 0x8c00280150086 0x16003801d00d6) (w 0x89a003c52d0835 0x2bec1ff401588f6 0x7628689da8037 0x1544f5802d0471)) (q (w 0x8e0d585250dea 0x3f1420c85150481 0x351c21940258056 0xfd428c80c309b6) (w 0x155c72681ab145a 0x171c7b340298906 0x140f18318805b 0xd600281b68063))) (q (q (w 0xe60c280ff00f5 0xe201dc0050379 0x2ac0b54039800a 0x1424c83a30586) (w 0x1453488ac8097 0x16c03e80be809b 0x1560028212809f 0x82402d4059915a)) (q (w 0x97c02d405f844a 0x14400282890726 0x5d415882210322 0xa72028c00503c6) (w 0x142c4d1860303e2 0x78c015895f0a02 0x2d1c17d406b800a 0x1e60028a3f139e)))) (q (q (q (w 0x31fc06584670929 0x21ac5ad86f11ece 0x1e43d787971006 0xccc5768aef0a82) (w 0x2e1c1b383270656 0x1434681e30342 0x40c1608ece80fb 0x24b4144817500ff)) (q (w 0xac4af868d00fa 0x1403581e3132e 0x15c31484608107 0x16c0df801100c2) (w 0xf341da84e5192a 0x130c04582c309a2 0x187c29b89a5132e 0x2cb202bc00503c6))) (q (q (w 0x10345428409098a 0x14e43f48bf50f42 0x15c4b7811f091a 0x111423189971a42) (w 0x6842bb895f0de2 0x15e041806b0056 0x359c00281a703d9 0x20c4d280571116)) (q (w 0xac4af86f108c6 0x35b407286d280af 0x1e432986511ad2 0x9c0ad83271322) (w 0x28fc0f189970b26 0xac4af89cf191e 0x1e7c4e78ca1000a 0x202c40187070f6e))))) (q (q (q (q (w 0x257c03581a100ae 0x9e04189a50056 0x180c6ee866b06a9 0x9c09e89a312de) (w 0x257c0f18051125a 0x1fa013c0050056 0xc741c54051800a 0x3b44a2836d04a2)) (q (w 0x1b244cb811f1426 0x9a02bc0050d1a 0xf42013c0590006 0x197c00281e30112) (w 0x2c9c02cc81d0d0e 0x186002802b113e 0x16600280cf00b1 0x16444c80491161))) (q (q (w 0x33c1918da30086 0x7d2021c005004e 0xb943b680e1064e 0x14fc02482f10336) (w 0x1660028a690a16 0x9c03080690085 0xdc45b827c8087 0x3bdc4b089d705ce)) (q (w 0x1a40158451123e 0x8dc01b4061800a 0x9c0028061027a 0x6e403b40618086) (w 0x2f44b1406b800a 0xac0678da30646 0x1de015891f000a 0x142c152896b00f9)))) (q (q (q (w 0x8bc0c2805a80f3 0x384115807b0026 0x47c2468bf500d6 0x368c191807912e6) (w 0x1dc28581e3019e 0x4e00281a100d2 0x2854193831d14ad 0x1a3429f811f00a2)) (q (w 0x368c19189311242 0x24a428581e3019e 0x49413a4051800a 0x3f45cc836d10b2) (w 0x47c346853f1426 0x4c0284079800a 0x10c001806900ee 0x8da009c061004e))) (q (q (w 0x4f401b4027800a 0x14600280928087 0x3ca030c005013d 0x140814077800a) (w 0x1f6002811080f7 0x41a03fc00501ed 0x140894083800a 0x22e002816e810b)) (q (w 0x652049c0050309 0x140f84095800a 0x23e002808e8137 0xb0a04fc00504d5) (w 0x1416f40a1800a 0x2ae00282888147 0xbf2056c0050181 0x1417140b9800a)))))) (q (q (q (q (q (w 0x2f600282f88177 0xc7a060c0050601 0x1407c40c5800a 0x32e002812e818f) (w 0xe4a06bc00506dd 0x1421740dd800a 0x39e002843e81c7 0xb22074c0050365)) (q (w 0x141d140ed800a 0x3ce00283ec81df 0xeba07ac00501f5 0x140a340f7800a) (w 0x3ee00281ba81f3 0x116a07ec0050219 0x1424b40ff800a 0x33e00280ce8207))) (q (q (w 0xf2082c00503c5 0x14534403d800a 0x4260028174820f 0x5e2085c00502e5) (w 0x140fc410d800a 0x36600280d88223 0x96a089c005042d 0x141174117800a)) (q (w 0x4760028f4e8233 0xca022c0050089 0x140074033800a 0x160028428801f) (w 0x15445182971159 0x3ca402d40558026 0x48628b8c13074e 0x496009802712f9)))) (q (q (q (w 0x7ec4e4808702f5 0xd9c0c8822100c6 0x368c03589810456 0x47c09b8105019e) (w 0x1a4491406b8026 0x25f4092896500d6 0x112009c0550026 0x1c0c018857308e2)) (q (w 0x16a018c02b12c2 0x28472683b5109a 0x3f402d40458026 0x36c000803080d7) (w 0x25b2000c02b0a4e 0x1a343a8806d05ba 0x8ac00240318a8a 0x50c070806301fe))) (q (q (w 0x7ec0ff8031027e 0xc62f9811f020a 0x393c51f82dd0319 0x174c17a83db0f2e) (w 0xacc0024063823e 0xc40ce888b1ace 0xd9c2c9806303f6 0x17cc2a289970d1a)) (q (w 0x3fa002c02b12be 0x81c02f806701ea 0x77c2c0402b820a 0x2644076802b04ae) (w 0x17cc29b81ab000a 0xc241829712de 0x15400980450002 0x7a470380ca8003))))) (q (q (q (q (w 0x187c4d286570df2 0x40828483052e 0x42401a40018026 0x1414b892c800b) (w 0x1352000c0130002 0xcac1d28763019a 0x4e54d840d057a 0x268a015c09500cd)) (q (w 0x10c58d403190f6 0x3244b740358a4e 0x2004020857a808b 0x12a020c74f0fc2) (w 0x694090404b8182 0x25bc025895e80ab 0x20c0df8cc08097 0x4044814f00fe))) (q (q (w 0x17e09684a7020e 0x2d405980650139 0x12c02f88ac80c7 0x40df8ccc80bf) (w 0x1b663d817080cb 0xcc04b86630cde 0xce050817f00ca 0x8ac51b82050fd9)) (q (w 0x5f41e9815f0302 0x6fc02d806507fe 0x1fe00080a1076a 0x19bc06a860900d9) (w 0x60c36b406d8cc6 0x42c0df806500fe 0xed40198077041e 0x34a019ccf50142)))) (q (q (q (w 0x8ac1118265040a 0xf4c30486c50d3e 0x6fc02d806507fe 0xed404d808b01fa) (w 0x1b401940658002 0x254467a80650136 0x2bc0a140658142 0x1eb43a78579071a)) (q (w 0x6841b38d3f13c2 0xa6c102802e80ff 0xf4c304808381a6 0x45c0df805b07fe) (w 0x45403680650172 0xed40ab8cf500fe 0x129c36480a112a2 0x142c4d1809b0a02))) (q (q (w 0x1974766408b8002 0xffc1e986090d8a 0x1b403280b9037e 0x33d405083b50136) (w 0x19a04ec00112a2 0x182c06180110152 0x19a406a80f10c12 0x42c07e80ff00ee)) (q (w 0x254467a809d192a 0x268c04d808b0a6e 0x129c36485010a16 0x3d441a88efc8117) (w 0x27cc5f2838d18fe 0x46c3db879f1376 0x200c400870701ca 0x1fc32786951016))))))) (q (q (q (q (q (q (w 0x2e0c5b2857706ee 0x2912054c1a106ce 0x19bc26e40b3893e 0x2cc01980b58cc6) (w 0x1de438382428067 0x162c17b86f10eea 0x8ec1ff899108c6 0x129c209849f07a6)) (q (w 0xcac199868d132e 0xfc4c381a1170e 0x199c29a403f8002 0x16c019803f19ea) (w 0xed425386c9037e 0x268c5c383270142 0x1da019c97d0342 0xc9c019810b016a))) (q (q (w 0x25f40d089a3170e 0x33d430a801a8067 0x16c4f9803f1ece 0x38407e8041037e) (w 0x1a3405081a1132e 0x29ea00dc0011346 0x107c30a8a9b0522 0x33d41ff83d315f6)) (q (w 0x129c0df805b007e 0xd9c57789970006 0x2e1c19583330d1a 0xfe00089a30342) (w 0x201c401829108a9 0x1fc2020c1a10de2 0x8b454d8a7b04e6 0xcc08a804108ce)))) (q (q (q (w 0x6c01f810b00f6 0x2e1c19383330656 0x2bbc38889a30d1a 0x14dc1da83670342) (w 0x34444580a90a82 0x261c364808b0142 0x44be8003132e 0xffc29983d28037)) (q (w 0xed464a81bf013a 0x44a88cf50142 0x10340578b548067 0x1d545258d230af6) (w 0x7ec5948a950f3a 0x1dc11582b50446 0xcc08580fd01fe 0x150400d803f8136))) (q (q (w 0x34444580a90a6e 0x129c04580a1076a 0x2bbc4c389970006 0xd9c364897d0342) (w 0x20c02d401b8002 0x31ec08b80b90c12 0x45404e806500da 0x25441da815700fe)) (q (w 0x19604d86c90142 0x83406180df0021 0x35411180f10c12 0x3fc03b822b0cd2) (w 0x2c08580fd0b72 0xcc2f183b519ea 0x14ec3e280a112a2 0x268c04d80650a6e))))) (q (q (q (q (w 0x1b24280850b0a12 0x2e4cb8003094e 0x2f941c68c7f1dfd 0x46c3db879f13e6) (w 0x202c400870701ca 0x15dc0cc837700fe 0x178a019c1a106ce 0x8b43e28a7b15f2)) (q (w 0xcac02084670a76 0x2bbc3468b870666 0xcc2a083670342 0x10401f89a28083) (w 0x222c01985370a82 0x2c05083b501a2 0x265c00184a70036 0x25f40d08aef130e))) (q (q (w 0x17c00083670d92 0x2bb2005c92d0096 0x2c4b7401b8a16 0x6a4037839a8017) (w 0x19c04c80338156 0x2ac0888061012a 0xee084807d0076 0x16c042810b00f5)) (q (w 0x14408c805a807f 0x28401982330222 0xfa025c2b10212 0x81c12e403f81c6) (w 0x19607a806a80a3 0x2e005804b12dd 0x26240d083670035 0x6e000892512ae)))) (q (q (q (w 0x204c40a88030de1 0x162c34682f71536 0x1ae013800a8097 0x198406b848101dd) (w 0x684067807d0d0e 0x1b605b88a1006e 0x121c22c818b0161 0x220c037c1a70566)) (q (w 0x37402583b50082 0x1504193832b0666 0x142c5778aed170e 0x341b3806d12a6) (w 0x6844b58937019e 0x259c01b80b71142 0x2484000800b008a 0x9c4b2403780d6))) (q (q (w 0x2c03480370016 0xde00089868017 0x106456804d00a9 0x109c08b802b0159) (w 0x102c22387888057 0x278c2bc82950846 0x1fc123826d13c2 0x3aa41b381a1062a)) (q (w 0x14fc4cb892d14ee 0x2c020811f0006 0x1d431f802e8083 0x204099803f0d8a) (w 0xed201fc0670d3e 0xfc14d802f1492 0xfe0678ed4805f 0x10406780f301d1)))))) (q (q (q (q (q (w 0x24bc45b8992808b 0x3400580451daa 0x149a022c041019e 0x130c0208045007e) (w 0x11b40f9403f8016 0x27c14d816b0876 0x403e80ad01de 0x33c34386610cc6)) (q (w 0xfc3548041008b 0x45475c8d3c8097 0x3dc08180bd0216 0x15600086630112) (w 0x1a1a024c049113d 0x2cec02480cf00aa 0x12629f8a7110da 0x247c343866300b1))) (q (q (w 0x33c00580491132 0x8fc17580788093 0x12344d987ef0f96 0x249c48f80910b16) (w 0x14fc08f89dd0036 0x12434686a90016 0xfc020800d0096 0xfe35480448037)) (q (w 0x257a01dc03b0035 0x10601d800b027a 0x194019811100f5 0x22b2022c1090156) (w 0x142c02b403d807a 0xec020803d12be 0x1a400d83810016 0x33c00b401b8036)))) (q (q (q (w 0xbd200bc01b12fa 0x271c4f98723005a 0x130c00d8071023e 0x5a016c3670016) (w 0x5e00d897d007e 0x24ec3558f5d1de5 0x2c246813d12f2 0x6c4ba801712aa)) (q (w 0x30c426a403b8002 0x255409e868d091a 0x130c038811f002e 0x10f201ec00b0036) (w 0xaf401d805d03fe 0x21643f08b35007a 0x17cc1b380190f5a 0x162c0348923005a))) (q (q (w 0x47c4be800d12ee 0x25d424684c300e2 0x5c4aa813d0d1a 0x2e000800b0036) (w 0x2a00bc07d0045 0x44c38019852e 0x8e014800a8037 0x23e2014c10f0149)) (q (w 0x644b7402d8bf6 0x48445640198046 0x22b4083800b0362 0x5e00b800a8047) (w 0x1c8c17a85a714cd 0x299a01dc9c713e6 0x27cc39182f50b8e 0xa8c14a403d938e))))) (q (q (q (q (w 0x25b43d083870f0e 0x1f844088f5b196e 0xbdc01e87ad10b2 0xd9c08f801b0b16) (w 0x150c2a2848d0d1a 0x6d201fc0190be6 0xacc10a864704c6 0xf5444585db0912)) (q (w 0x9cc5ad85d3033a 0x299c30a8307192e 0x1eb42f985430a8a 0x264401d8859005a) (w 0xd9c4cb8947007e 0x24b400b895f023e 0x844d1868d0212 0x2c00c84c30046))) (q (q (w 0xf7a020c0010036 0xbd40098ddb03fa 0x21ac436879f1676 0x1f3c3de804110e6) (w 0xec42c8f5b005a 0x15142a1803f1322 0x5c4af848d0be6 0xd9c08f8947132e)) (q (w 0x844d1801b0d1a 0x24b400580190986 0x174a009c0230212 0xc92020c5bf0b7a) (w 0x1f744398ef30f3e 0x3d6c01680411ece 0x47c2c5803d10b2 0x123400d868d06ce)))) (q (q (q (w 0x223201ec0190be6 0x264401d8859005a 0x17cc2a28543007a 0x1a34009801712be) (w 0x47c1b380211346 0x6c0058109125a 0x265c01180190986 0x8140174013928e)) (q (w 0x1c0c06281330052 0x15bc01880091636 0xfa004c4c30016 0x1e6464f4021807a) (w 0x14640864029992e 0x6ac24181571926 0x2d6c0ce888b0566 0x2c193896d0052))) (q (q (w 0x216401687ad0be6 0x251c01089910076 0x257c08f8367132e 0x4c004868d002e) (w 0xbe00d80190046 0xe1c15180290529 0xd9c00c811f0d1a 0x3d6c3d0802f0f0e)) (q (w 0xec3d68859005a 0x15142a180211322 0x6c08f83670be6 0x243468947132e) (w 0x6400b895f0026 0x1449640098046 0x2c14b800b0012 0x26067804c800b)))))))) (q (q (q (q (q (q (w 0x782005c55d0049 0x82c00380110ac6 0x1e27f86ed0146 0x32a009c005043d) (w 0x269200bc2ad0532 0x144b789a3014e 0x2c6c00389a48033 0x268c00c80050986)) (q (w 0x6602f896e800f 0x25bc237816b0175 0x4a00dc005134a 0x1de43a382cd07b2) (w 0x35e451f89cf191e 0xbfa010c58b147e 0x32b400940238656 0x329c01087471006))) (q (q (w 0x684011850b0b16 0x42c04b80e68027 0xee41ff81bf0186 0x119426884e510a2) (w 0x292c2bb86f108c6 0x207c4128a3f136e 0x141da850b0342 0x4e59680128043)) (q (w 0xee41a88c2f07fd 0x134434788511dda 0x15dc3788cad08c6 0x1d4c52587c7191e) (w 0x1ed451f89cf136e 0x162c00987af0f62 0x4e002850b0342 0x1344428859f1225)))) (q (q (q (w 0x144db89cf147e 0xa61b285e4804b 0x15dc37884650049 0x2343ab880b004b) (w 0x28fc6bc82cd0552 0xa43ba87790a16 0xb659681a10046 0x32a41ca82a90119)) (q (w 0x1de43ba802d0ea2 0x68459680230052 0x1ed452580248047 0x8400980230f5e) (w 0x28406883b51116 0x6844b789970006 0x6400d895f0a16 0x324a009c037000e))) (q (q (w 0x10444be4017802e 0x144b789a50026 0x49c085804e8027 0x6946d78149201a) (w 0x22b4044800901ee 0x6e08580be8033 0x3a7a00cc5b90031 0x132c3f789cf00a6)) (q (w 0x162c09183db060a 0x2312010c50b091a 0x119c4018aa5023a 0x743b285fb1a42) (w 0xccc22e82771536 0x28ea011c3650342 0x2b6a012c53d08ca 0x1ee43d78c11077e))))) (q (q (q (q (w 0x1f3c2fe8b2d0526 0x68401181011536 0x10ac2d5402386ca 0x1d044dd811d00c6) (w 0x119c4058803154a 0x1cec3b285fb1a42 0x102413b8a9b003a 0x684199838308ba)) (q (w 0x9342d5402986ca 0x1cfc1df857100c6 0x1ecc608884f1376 0xa4c3dc87ad0f5e) (w 0x1f3c39e85fd165a 0x162c286801d1536 0x68401287e906ca 0x2864596401d823e))) (q (q (w 0x740398a9b0bfa 0xd9401280230052 0x68408f858b0fd2 0xab415080ca803b) (w 0x222c6b381a7002a 0x375c1fb8877003a 0xc005897d0342 0x265c00386a9006e)) (q (w 0x4c00c811f134a 0x3c52005c005094e 0x1fa4014802100e6 0x3ac1fb8dd70b16) (w 0x68408f8fc701ca 0x12342858b570a7a 0x3e400a8016803b 0x222c6b381a7001e)))) (q (q (q (w 0x2d5c0708537003a 0xc0d0850b1f8e 0x123408f89a5132e 0x1c009800b12be) (w 0x2e0028019006e 0x1400081351349 0x2c4be855d0356 0x144d280070d52)) (q (w 0x95c0b580c6800f 0x23c03b400b9d26 0x1274005820f040e 0x4e129807d0126) (w 0x39c11582631ae1 0x42c1e5889d01fe 0x94c00983b500b6 0x2a009c00100fa))) (q (q (w 0x107424e80390422 0x4c002802b04a6 0x1da005c87701f6 0x23c0328061041e) (w 0x1441298e690cda 0x1c4c886231976 0x4e00289a512de 0x2404484270225)) (q (w 0x26940038991115a 0x2c4c84009800a 0x2e00289a5000e 0x5640583cf1001) (w 0x11c445835f0fd1 0x39f41f18011001e 0x322c23186470c1a 0x38433c8997002a)))))) (q (q (q (q (w 0xd47e380e501d6 0x684246811f0986 0x26944c8862308a2 0x32c11580050002) (w 0x19e4311842506ba 0x142c5ab8537134a 0x11442618035091a 0xc00980090016)) (q (w 0x2600280071322 0x269400382351321 0x1e002800912fa 0x1c04480cf14f9) (w 0xe9c095801a8013 0x3406780890012 0x2600288b1000e 0x22005c0270085))) (q (q (w 0x2600380cf1b46 0x33c343807d0205 0x144b1801f000e 0x3e00380cf1b46) (w 0x1ba005c0070016 0x25cc00e888f010e 0x3c2538003004e 0x244c5899f0016)) (q (w 0x4003800d132a 0x1c0678da3000a 0x1461489808003 0x1c00080cf1b46) (w 0xcc03a81168003 0x24c41588109008a 0x24b2001c0050002 0xe001800101b2)))) (w 0x40018d5f1261 0x18069000a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h108 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z956 27),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2777 u56 56)⟩,⟨⟨(R u100 Z183 100),Z3905,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),(R u120 Z2053 120),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z496 78),Z4035,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1435,Z2329,Z3303⟩,⟨⟨(R u79 Z752 79),Z4140,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1606,(R Z2483 u108 108),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u116 116),(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨⟨(R u79 Z334 79),Z3930,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R u27 Z528 27),Z4069,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1487 85),Z2366,Z3327⟩,⟨⟨Z796,Z4161,Z796,Z796⟩,Z1656,Z2557,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u120 Z2905 120)⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,(R u121 Z1268 121),(R (R Z2169 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4091,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1530,Z2390,Z3399⟩,⟨(R u78 Z818 78),(R Z1735 u36 36),Z2604,Z3639⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,(R u85 Z1111 85),Z2009,(R u121 Z2937 121)⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,(R Z1336 u122 122),(R Z2221 u108 108),Z3259⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4122,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u27 Z1554 27),(R u79 Z2421 79),Z3447⟩,⟨(R Z906 u20 20),(R u100 Z1796 100),(R (R (R Z2669 u20 20) u56 56) u60 60),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u37 Z1875 37),(R u120 Z2793 120)⟩,⟨⟨(R u100 Z187 100),Z3913,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R u120 Z2057 120),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z500,Z4040,Z500,Z500⟩,Z1439,Z2340,(R u120 Z3307 120)⟩,⟨⟨(R u79 Z762 79),Z4146,(R u79 Z762 79),(R u79 Z762 79)⟩,(R (R Z1629 u28 28) u64 64),(R Z2487 u108 108),Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u116 116),(R u37 Z1911 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z346 79),Z3934,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1222,Z2135,Z3158⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,Z1501,(R u78 Z2370 78),Z3337⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨⟨Z612,(R Z4098 u60 60),Z612,Z612⟩,Z1537,(R Z2406 u15 15),Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1752 100),(R Z2615 u59 59),Z3651⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨⟨Z473,(R Z4020 u20 20),Z473,Z473⟩,(R Z1340 u122 122),(R u37 Z2284 37),Z3263⟩,⟨⟨(R u78 Z700 78),Z4126,(R u78 Z700 78),(R u78 Z700 78)⟩,Z1562,(R u79 Z2427 79),Z3495⟩,⟨Z923,(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u101 Z1890 101),Z2797⟩,⟨⟨(R u78 Z287 78),Z3920,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1190,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z504 78),Z4044,(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1443 u91 91),(R Z2353 u14 14),Z3313⟩,⟨⟨(R u79 Z772 79),(R Z4151 u60 60),(R u79 Z772 79),(R u79 Z772 79)⟩,Z1641,Z2537,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2850⟩,⟨⟨Z374,Z3939,Z374,Z374⟩,(R u120 Z1226 120),(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4078,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1513,(R u78 Z2374 78),Z3352⟩,⟨(R u79 Z810 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u116 116) u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),Z2207,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z616 u108 108),Z4102,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1541,(R u79 Z2412 79),Z3433⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,(R Z2620 u59 59),Z3666⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,(R u21 Z1141 21),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z480 u14 14),(R Z4025 u20 20),(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2304 101),Z3294⟩,⟨⟨(R u78 Z709 78),Z4131,(R u78 Z709 78),(R u78 Z709 78)⟩,(R u79 Z1582 79),Z2437,Z3517⟩,⟨Z927,Z1811,(R u101 (R u85 Z2736 85) 101),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u101 Z1896 101),Z2824⟩,⟨⟨(R Z296 u69 69),Z3925,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,(R u121 Z2093 121),Z3129⟩,⟨⟨Z516,Z4049,Z516,Z516⟩,(R u21 Z1456 21),(R u78 Z2359 78),Z3321⟩,⟨⟨(R u79 Z776 79),(R Z4157 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1651,Z2547,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u120 Z2893 120)⟩,⟨⟨Z397,Z3984,Z397,Z397⟩,(R u57 Z1242 57),(R (R Z2164 u108 108) u122 122),Z3198⟩,⟨⟨Z566,Z4084,Z566,Z566⟩,(R Z1524 u14 14),Z2383,Z3378⟩,⟨(R u78 Z814 78),Z1712,Z2594,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z446 65),(R Z4011 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2217 u108 108),Z3240⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4117,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u78 Z1545 78),Z2416,Z3441⟩,⟨Z883,Z1784,(R Z2642 u116 116),Z3690⟩⟩,⟨⟨⟨Z179,(R Z3900 u20 20),Z179,Z179⟩,Z1154,(R u120 (R u100 Z2049 100) 120),(R u121 Z3036 121)⟩,⟨⟨Z489,(R Z4029 u20 20),Z489,Z489⟩,Z1431,(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨⟨(R u78 Z720 78),Z4135,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u79 Z1589 79),(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨Z934,(R u100 Z1857 100),Z2753,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z959 u20 20),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2790 120)⟩,⟨⟨Z184,Z3908,Z184,Z184⟩,(R u85 Z1167 85),(R u120 (R u100 Z2054 100) 120),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u78 Z497 78),Z4036,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1436,Z2330,(R u120 Z3304 120)⟩,⟨⟨(R u79 Z754 79),Z4141,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1608,(R Z2484 u108 108),Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1038 u116 116),(R u37 Z1907 37),(R u120 Z2837 120)⟩,⟨⟨(R u79 Z335 79),Z3931,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1219,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨(R u27 Z532 27),Z4070,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1490 85),Z2367,Z3328⟩,⟨⟨Z797,(R Z4165 u60 60),Z797,Z797⟩,Z1657,Z2560,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1959 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,(R u121 Z1271 121),Z2170,(R Z3207 u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4092,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u78 Z1532 78),Z2394,Z3401⟩,⟨(R u78 Z819 78),(R u100 Z1749 100),Z2607,Z3644⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u85 Z1112 85),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z462,Z4016,Z462,Z462⟩,(R Z1337 u122 122),Z2222,Z3260⟩,⟨⟨(R u78 Z651 78),Z4123,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1557,(R u79 Z2424 79),Z3449⟩,⟨Z920,(R u100 Z1797 100),(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u91 91),(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨Z188,(R Z3915 u60 60),Z188,Z188⟩,(R u85 Z1171 85),Z2064,Z3105⟩,⟨⟨Z501,Z4041,Z501,Z501⟩,Z1440,Z2341,(R u120 Z3308 120)⟩,⟨⟨(R u79 Z763 79),Z4147,(R u79 Z763 79),(R u79 Z763 79)⟩,(R Z1630 u64 64),(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u37 Z1912 37),(R u120 Z2841 120)⟩,⟨⟨(R Z349 u69 69),Z3935,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1223 120),(R (R Z2138 u44 44) u58 58),Z3166⟩,⟨⟨(R u79 Z543 79),Z4074,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1504,(R u78 Z2371 78),Z3339⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1294,(R (R Z2194 u44 44) u59 59),Z3227⟩,⟨⟨(R Z613 u108 108),Z4099,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u78 Z1538 78),(R Z2408 u15 15),Z3420⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1753 100),(R Z2616 u59 59),Z3661⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,(R u21 Z1131 21),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨⟨Z474,(R Z4021 u20 20),Z474,Z474⟩,(R u27 Z1352 27),(R u37 Z2287 37),Z3291⟩,⟨⟨(R u78 Z701 78),Z4127,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u27 Z1566 27),(R u79 Z2428 79),Z3496⟩,⟨Z924,(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R u101 Z1891 101),Z2804⟩,⟨⟨(R u78 Z288 78),Z3921,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1196,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z505,Z4045,Z505,Z505⟩,(R Z1445 u91 91),(R Z2354 u14 14),Z3317⟩,⟨⟨(R u79 Z773 79),Z4152,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1643,Z2541,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2852⟩,⟨⟨Z377,(R Z3981 u20 20),Z377,Z377⟩,(R u120 Z1227 120),(R (R Z2143 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4081,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1515,(R u78 Z2375 78),Z3353⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u116 116) u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3870,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),Z2209,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4114,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u78 Z1542 78),Z2413,Z3434⟩,⟨(R u85 (R u65 Z868 65) 85),Z1763,Z2636,Z3668⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3886,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1142 21),Z2046,(R u121 Z3026 121)⟩,⟨⟨(R Z481 u14 14),(R Z4026 u20 20),(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2307 101),(R u120 Z3295 120)⟩,⟨⟨(R u78 Z713 78),Z4132,(R u78 Z713 78),(R u78 Z713 78)⟩,Z1583,Z2439,Z3519⟩,⟨Z929,Z1817,(R u101 (R u85 Z2742 85) 101),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1029,(R u101 Z1898 101),Z2826⟩,⟨⟨Z306,Z3926,Z306,Z306⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨⟨(R u27 Z520 27),Z4065,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1470,Z2361,Z3322⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1653,Z2548,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u120 Z2894 120)⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R u57 Z1245 57),(R (R Z2166 u108 108) u122 122),Z3200⟩,⟨⟨(R Z586 u28 28),Z4085,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1525 u14 14),Z2385,Z3388⟩,⟨(R u78 Z815 78),Z1729,Z2598,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z449 65),(R Z4012 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1317,(R Z2218 u108 108),Z3245⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4118,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u78 Z1546 78),(R u79 Z2417 79),Z3443⟩,⟨Z901,Z1785,(R Z2643 u116 116),Z3691⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3901,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u100 Z2050 100),(R u121 Z3037 121)⟩,⟨⟨(R u78 Z491 78),(R (R Z4031 u20 20) u60 60),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1432,(R u101 Z2316 101),(R u120 Z3299 120)⟩,⟨⟨(R u78 Z721 78),Z4136,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u79 Z1595 79),(R (R Z2461 u44 44) u64 64),Z3525⟩,⟨Z936,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2770,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2791 120)⟩,⟨⟨(R u100 Z185 100),Z3909,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),(R u100 Z2055 100),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u78 Z498 78),Z4037,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1437,Z2332,(R u120 Z3305 120)⟩,⟨⟨(R u79 Z755 79),Z4143,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1609,Z2485,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u116 116),(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z343 79),Z3932,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,Z2112,(R u121 Z3150 121)⟩,⟨⟨(R Z534 u15 15),Z4071,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1496,(R u78 Z2368 78),Z3331⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z4166 u60 60),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,Z1658,(R Z2562 u58 58),Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,(R u121 Z1280 121),Z2188,(R Z3209 u122 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4093,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1533,Z2399,Z3403⟩,⟨Z822,(R u100 Z1750 100),Z2610,Z3645⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,Z1128,Z2020,(R u121 Z2939 121)⟩,⟨⟨Z463,(R Z4017 u20 20),Z463,Z463⟩,(R Z1338 u122 122),Z2276,Z3261⟩,⟨⟨(R u79 Z656 79),Z4124,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u27 Z1558 27),Z2425,Z3488⟩,⟨Z921,(R u100 Z1798 100),(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3916,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1180,(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨⟨(R u78 Z502 78),Z4042,(R u78 Z502 78),(R u78 Z502 78)⟩,(R Z1441 u91 91),Z2343,Z3309⟩,⟨⟨(R u79 Z765 79),Z4148,(R u79 Z765 79),(R u79 Z765 79)⟩,(R (R Z1631 u28 28) u64 64),Z2511,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u37 Z1913 37),(R u120 Z2842 120)⟩,⟨⟨Z371,(R Z3937 u60 60),Z371,Z371⟩,(R u120 Z1224 120),(R (R Z2140 u44 44) u58 58),Z3178⟩,⟨⟨(R u79 Z545 79),(R Z4076 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1507,Z2372,Z3341⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u1 Z417 1),Z3998,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1296,(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨(R Z614 u108 108),Z4100,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1539,Z2409,Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),(R Z2618 u59 59),Z3663⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,(R u21 Z1133 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121)⟩,⟨⟨Z475,(R Z4023 u20 20),Z475,Z475⟩,(R u27 Z1358 27),(R u37 Z2291 37),(R u120 Z3292 120)⟩,⟨⟨(R u78 Z705 78),Z4128,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u27 Z1571 27),Z2429,Z3500⟩,⟨Z925,Z1808,(R u37 (R u21 Z2719 21) 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R u101 Z1894 101),Z2806⟩,⟨⟨Z289,(R Z3922 u20 20),Z289,Z289⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,(R u21 Z1449 21),Z2356,Z3318⟩,⟨⟨(R u79 Z774 79),Z4153,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1645,Z2542,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 Z1936 101),Z2858⟩,⟨⟨Z379,(R Z3982 u20 20),Z379,Z379⟩,Z1235,Z2148,(R Z3183 u58 58)⟩,⟨⟨(R Z562 u91 91),Z4082,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1518,Z2376,Z3357⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2591 u116 116) u122 122),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3871,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),Z2211,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u78 Z1543 78),Z2414,Z3437⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2639,Z3670⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3895,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1143 21),(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z486 78),(R Z4027 u20 20),(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2310 101),Z3296⟩,⟨⟨(R u78 Z718 78),Z4133,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u79 Z1587 79),(R (R Z2456 u44 44) u64 64),Z3521⟩,⟨Z930,(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z1032,(R u101 (R Z1904 u69 69) 101),(R Z2827 u56 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3927,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1216,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R u85 Z1475 85),(R u78 Z2362 78),Z3323⟩,⟨⟨Z794,Z4159,Z794,Z794⟩,Z1654,Z2551,Z3578⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R u85 Z1069 85),(R u101 Z1940 101),(R u120 Z2899 120)⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2167 u108 108) u122 122),Z3204⟩,⟨⟨(R Z587 u44 44),Z4086,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1527,Z2387,Z3390⟩,⟨(R u78 Z816 78),Z1732,Z2600,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,(R Z2219 u108 108),Z3246⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4119,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1548,(R u79 Z2418 79),Z3445⟩,⟨Z903,(R Z1787 u36 36),(R Z2644 u116 116),Z3696⟩⟩,⟨⟨⟨Z181,Z3903,Z181,Z181⟩,(R u85 Z1157 85),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z492 78),(R Z4032 u20 20),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1433,(R u101 Z2317 101),(R u120 Z3301 120)⟩,⟨⟨(R u78 Z722 78),(R Z4138 u60 60),(R u78 Z722 78),(R u78 Z722 78)⟩,(R u79 Z1599 79),Z2465,Z3536⟩,⟨(R u27 Z953 27),(R (R u100 Z1866 100) u108 108),Z2771,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u37 Z1873 37),(R u120 Z2792 120)⟩,⟨⟨(R u100 Z186 100),Z3911,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,Z1438,Z2335,Z3306⟩,⟨⟨(R u79 Z756 79),(R Z4145 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,(R (R Z1628 u28 28) u64 64),(R Z2486 u108 108),Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u116 116),(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z344 79),Z3933,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1221 120),Z2117,Z3155⟩,⟨⟨(R u79 Z539 79),Z4072,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1500,Z2369,Z3333⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4167,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,Z1659,(R Z2563 u58 58),Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3840,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z406,Z3995,Z406,Z406⟩,(R Z1282 u91 91),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z597,(R Z4097 u60 60),Z597,Z597⟩,(R u78 Z1536 78),(R Z2404 u15 15),Z3410⟩,⟨Z830,(R u100 Z1751 100),Z2613,Z3647⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,Z1129,Z2026,(R u121 Z2940 121)⟩,⟨⟨Z469,(R Z4019 u20 20),Z469,Z469⟩,(R Z1339 u122 122),(R u37 Z2278 37),Z3262⟩,⟨⟨(R u79 Z657 79),Z4125,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u27 Z1560 27),(R u79 Z2426 79),Z3491⟩,⟨Z922,(R u100 Z1799 100),Z2700,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1017,(R u101 Z1889 101),Z2796⟩,⟨⟨(R u78 Z284 78),Z3917,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1182,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z503 78),Z4043,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1442 u91 91),Z2346,(R u120 Z3310 120)⟩,⟨⟨(R u79 Z771 79),Z4149,(R u79 Z771 79),(R u79 Z771 79)⟩,(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2849⟩,⟨⟨Z372,Z3938,Z372,Z372⟩,Z1225,(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,Z1511,(R u78 Z2373 78),Z3351⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1678 1) 37),Z2586,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z429,Z3999,Z429,Z429⟩,Z1305,(R Z2196 u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4101,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u78 Z1540 78),Z2411,Z3432⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,(R Z2619 u59 59),Z3665⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3884,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1140 21),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨⟨Z479,(R Z4024 u20 20),Z479,Z479⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2299,Z3293⟩,⟨⟨(R u78 Z707 78),(R Z4130 u60 60),(R u78 Z707 78),(R u78 Z707 78)⟩,(R Z1577 u15 15),Z2435,Z3505⟩,⟨Z926,Z1809,(R u37 (R u21 Z2720 21) 37),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1026,(R u101 Z1895 101),Z2823⟩,⟨⟨(R u78 Z291 78),Z3923,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1213,Z2086,(R u57 Z3124 57)⟩,⟨⟨(R u27 Z515 27),Z4048,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u21 Z1452 21),Z2358,Z3319⟩,⟨⟨(R u79 Z775 79),(R Z4156 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1647,Z2545,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R u120 Z2887 120)⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,(R u57 (R u27 Z1239 27) 57),Z2161,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,(R Z1521 u14 14),Z2382,Z3359⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2593 u116 116) u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4008,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1313 u58 58),Z2214,(R Z3237 u59 59)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4116,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,Z1544,(R u79 Z2415 79),Z3439⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R Z2641 u116 116),Z3689⟩⟩,⟨⟨⟨Z178,Z3899,Z178,Z178⟩,(R u21 Z1144 21),(R u100 Z2048 100),(R u121 Z3028 121)⟩,⟨⟨Z488,(R Z4028 u20 20),Z488,Z488⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2311 101),Z3297⟩,⟨⟨(R u78 Z719 78),Z4134,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1588,(R (R Z2458 u44 44) u64 64),Z3522⟩,⟨Z932,(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u79 Z331 79),Z3929,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1481 85),(R u78 Z2365 78),Z3325⟩,⟨⟨Z795,Z4160,Z795,Z795⟩,Z1655,Z2553,Z3579⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u120 Z2900 120)⟩,⟨⟨Z402,Z3989,Z402,Z402⟩,(R u57 (R u27 Z1251 27) 57),(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4090,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u78 Z1529 78),Z2388,Z3395⟩,⟨(R u78 Z817 78),(R Z1734 u36 36),Z2601,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,Z1328,(R Z2220 u108 108),Z3258⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4121 u60 60),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1553,Z2420,Z3446⟩,⟨(R Z904 u20 20),(R Z1788 u36 36),(R Z2645 u116 116),Z3706⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3904,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1159 85),Z2052,Z3085⟩,⟨⟨Z495,(R Z4033 u20 20),Z495,Z495⟩,Z1434,Z2325,Z3302⟩,⟨⟨(R u78 Z723 78),Z4139,(R u78 Z723 78),(R u78 Z723 78)⟩,(R Z1601 u91 91),(R Z2482 u108 108),Z3540⟩,⟨(R u27 Z954 27),(R (R u100 Z1867 100) u116 116),(R Z2776 u56 56),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
