import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2536143 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 122609976631447) (lf 141304359002337)) (node (lf 9731940485) (lf 8254906427) (lf 140202833862863) (lf 3326271)) (node (lf 1237139) (lf 1859779) (lf 62129722662989) (lf 138548666662936)) (node (lf 55528894275589) (lf 1695823) (lf 16712114389) (lf 1597552))) (node (node (lf 2483134469) (lf 1466419) (lf 16711885015) (lf 3293443)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 9445746397715736690848) (lf 3260747)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 62129856897103) (lf 15436415078)) (node (lf 11342766215) (lf 14966972559) (lf 2023655) (lf 123159664394326))) (node (node (lf 4764803079) (lf 29140413874196) (lf 15101288661) (lf 3326231)) (node (lf 29138736029715) (lf 1432213954964701230) (lf 1099004218327990436) (lf 3252619)) (node (lf 10403111055) (lf 14564253833) (lf 62129856913489) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 1728595) (lf 17114816699) (lf 139653010145376))) (node (node (lf 1188959098322862084) (lf 1581225) (lf 1135030266031145164) (lf 3244331)) (node (lf 12147925125) (lf 35738221944865) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 1843361) (lf 1695939) (lf 2007267) (lf 138551351017536)) (node (lf 15906218149) (lf 5704925204) (lf 69827176546398) (lf 16643981419)))) (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 8191327264458147414166) (lf 141304224751841)) (node (lf 9731956871) (lf 9224227824150620029082) (lf 17114587355) (lf 3227973)) (node (lf 14429642887) (lf 11953940565911115702338) (lf 68726792429645) (lf 12885426211)) (node (lf 125905692598437) (lf 6375989319) (lf 16443547861) (lf 16913031292))) (node (node (lf 2508919334607006007301) (lf 1482931) (lf 14564368537) (lf 3178761)) (node (lf 1543675923) (lf 12953559213) (lf 15504023779) (lf 3342673)) (node (lf 1532059) (lf 12027736546106338197510) (lf 69826438291535) (lf 16644374648)) (node (lf 15503581351) (lf 62128917192783) (lf 1153058410315284696) (lf 15772336214))) (node (node (lf 4765048839) (lf 9002857884217955877012) (lf 1794261) (lf 3244321)) (node (lf 46730922074117) (lf 12953575599) (lf 61029808365607) (lf 83572547584016)) (node (lf 999903581619568782) (lf 114362498449544) (lf 508967238281003056) (lf 139650057355316)) (node (lf 128655344124076) (lf 6107619411) (lf 68727732019261) (lf 15301738596))) (node (node (lf 11342520455) (lf 2039977) (lf 53332690001999) (lf 3178801)) (node (lf 1237015) (lf 35738289045536) (lf 66528037642341) (lf 105563317338136)) (node (lf 15101075617) (lf 1679437) (lf 2023651) (lf 14362001475)) (node (lf 1433647) (lf 9002984002601856041108) (lf 141304358985967) (lf 17046683755)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 9076798001593970114710) (lf 1157564758855778496)) (node (lf 13892706439) (lf 68723570860085) (lf 17114587343) (lf 3162439)) (node (lf 18143619768341) (lf 13758931077) (lf 110016824868412175078228012) (lf 12080971828)) (node (lf 125906229502117) (lf 14027448519) (lf 17114800375) (lf 125358553464916))) (node (node (lf 13221601413) (lf 1466515) (lf 6376087635) (lf 3260685)) (node (lf 3025491222364862709779) (lf 16980091061) (lf 55531981545509) (lf 3318163)) (node (lf 10805797013) (lf 15503909063) (lf 140203773452463) (lf 12080144436)) (node (lf 11879653543) (lf 62128917192721) (lf 8389615675) (lf 139652339056726))) (node (node (lf 13355786375) (lf 1564823) (lf 1843413) (lf 3309861)) (node (lf 10182981059645083369476) (lf 17114325179) (lf 468430992672604198) (lf 13087408144)) (node (lf 35736342700049) (lf 647245) (lf 1007699) (lf 117660629778496)) (node (lf 7315267629) (lf 14698586323) (lf 8389492796) (lf 15435915366))) (node (node (lf 10268778629) (lf 12148088985) (lf 69825364418639) (lf 3309875)) (node (lf 1252047976952643590) (lf 1597507) (lf 876643) (lf 117657945423896)) (node (lf 15100813457) (lf 14027432133) (lf 2056403) (lf 15301640259)) (node (lf 7449485359) (lf 52232641372183) (lf 140203773386943) (lf 17046683760)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 119311441764505) (lf 3195139)) (node (lf 2951695242168969052168) (lf 68723570810925) (lf 6510329888) (lf 3342663)) (node (lf 17593863946260) (lf 125907840311429) (lf 1067481769849749676) (lf 14228455508)) (node (lf 1026919682631049348) (lf 14966972615) (lf 17114783975) (lf 14227996756))) (node (node (lf 1105927) (lf 29140480991253) (lf 1794259) (lf 3211543)) (node (lf 14161207443) (lf 69823350956079) (lf 468429893160960036) (lf 3309933)) (node (lf 1269901) (lf 118211393151111) (lf 1144045712696787118) (lf 123157382692916)) (node (lf 483373) (lf 15101206733) (lf 17114833147) (lf 15772418144))) (node (node (lf 7305658333200028598407) (lf 1581237) (lf 16980287693) (lf 3309863)) (node (lf 14295408787) (lf 17114325167) (lf 1108016365720846534) (lf 125353990062096)) (node (lf 1297089473536073744) (lf 12175328519692063703106) (lf 679987) (lf 12885778496)) (node (lf 11879686309) (lf 14698569875) (lf 69827243663455) (lf 138553901154406))) (node (node (lf 11342651529) (lf 1531963) (lf 123710025195735) (lf 3326269)) (node (lf 14429659287) (lf 811075) (lf 1925347) (lf 10201423896)) (node (lf 811043) (lf 1679557) (lf 1728691) (lf 876611)) (node (lf 7449600047) (lf 51682885550102) (lf 9445881521099197104318) (lf 7449600047))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 118211661586583) (lf 141304359002305)) (node (lf 11611021453) (lf 12819341499) (lf 17114603743) (lf 3350935)) (node (lf 14429642899) (lf 1613893) (lf 62129722662957) (lf 139648178307096)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 16980549861) (lf 16643981379))) (node (node (lf 2483200005) (lf 3959857203) (lf 14564384921) (lf 3318163)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 1859683) (lf 3293515)) (node (lf 155035032051730) (lf 56630687883271) (lf 62129856897071) (lf 1376363)) (node (lf 15503532199) (lf 16040714383) (lf 2023639) (lf 125358687682646))) (node (node (lf 1543626759) (lf 32988905898004) (lf 16980386011) (lf 3244315)) (node (lf 46730922074131) (lf 12953575611) (lf 9003074083391570215076) (lf 3187075)) (node (lf 855771900466610318) (lf 14564237449) (lf 62129856716849) (lf 12080513076)) (node (lf 1433773) (lf 5839167571) (lf 16846119099) (lf 126459138850916))) (node (node (lf 92918464454791) (lf 1581209) (lf 1826911) (lf 3260715)) (node (lf 14295408773) (lf 35738289143856) (lf 62129454243941) (lf 10200834072)) (node (lf 10805780625) (lf 1794255) (lf 2007251) (lf 139650862661696)) (node (lf 15906349229) (lf 46734747664404) (lf 69827176546366) (lf 16644923512)))) (node (node (node (lf 1106053) (lf 62126769446959) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 113809185431687) (lf 1548349) (lf 140202699579599) (lf 3260741)) (node (lf 1761431) (lf 11953868503918561476612) (lf 68726792429613) (lf 548899)) (node (lf 125906229469349) (lf 7449731143) (lf 16443547829) (lf 17046683715))) (node (node (lf 11074084997) (lf 12550840499) (lf 16711950553) (lf 3227913)) (node (lf 3422724115) (lf 16980123837) (lf 1876069) (lf 3227987)) (node (lf 1794203) (lf 14430101703) (lf 69826438291503) (lf 16912810108)) (node (lf 15503515783) (lf 62127843434513) (lf 2056315) (lf 14362214486))) (node (node (lf 2582715319200744800263) (lf 1466535) (lf 2072795) (lf 3178789)) (node (lf 46732801155093) (lf 17114341567) (lf 61029808136231) (lf 11275468816)) (node (lf 999903581619536014) (lf 118760544960648) (lf 508967238012370992) (lf 12885450816)) (node (lf 1417261) (lf 5839151123) (lf 8389607532) (lf 136354743648356))) (node (node (lf 84122371432581) (lf 2039961) (lf 69825498701911) (lf 3211569)) (node (lf 47830433718291) (lf 35738154827808) (lf 1925227) (lf 10201096216)) (node (lf 10805780625) (lf 5436448837) (lf 2023635) (lf 14362894422)) (node (lf 3288719399) (lf 1761367) (lf 141304358953199) (lf 17047576702)))) (node (node (node (lf 1597575) (lf 62126769446929) (lf 123709622509781) (lf 1157563659344150720)) (node (lf 1187857) (lf 35738221977645) (lf 1843297) (lf 3211591)) (node (lf 13745439023113) (lf 15369674949) (lf 139104127590605) (lf 12886278208)) (node (lf 125906229436549) (lf 14966989007) (lf 16712130791) (lf 126458065109076))) (node (node (lf 11074183301) (lf 12550824083) (lf 8255168603) (lf 3211535)) (node (lf 10134659219) (lf 16980091053) (lf 59930162274341) (lf 3342687)) (node (lf 10805797005) (lf 14430036103) (lf 140203773255855) (lf 13087703092)) (node (lf 11342766217) (lf 12396644407632502292496) (lf 8523833435) (lf 125359358771296))) (node (node (lf 11208351879) (lf 1368215) (lf 16980385997) (lf 3326245)) (node (lf 10268876947) (lf 1564847) (lf 495453140528185382) (lf 116557896908816)) (node (lf 53328528744465) (lf 745549) (lf 1007667) (lf 123158187999296)) (node (lf 4094009381) (lf 14295916691) (lf 17249050861) (lf 15772467302))) (node (node (lf 11342520453) (lf 12953395353) (lf 12913153249393756520526) (lf 3326259)) (node (lf 10268893331) (lf 565315) (lf 1007723) (lf 123155503644696)) (node (lf 303139) (lf 1712333) (lf 2056371) (lf 15302418532)) (node (lf 4228243495) (lf 51682885648454) (lf 9445881521099734106334) (lf 138555109113976)))) (node (node (node (lf 1409359877) (lf 97318390276241) (lf 15101272279) (lf 3227907)) (node (lf 97316510998665) (lf 11658900736126696767532) (lf 53332622835744) (lf 3162443)) (node (lf 13745371906056) (lf 125908377182341) (lf 1135037413930401964) (lf 14362673238)) (node (lf 1368103) (lf 16040714439) (lf 17114783959) (lf 136353669906516))) (node (node (lf 1006706695) (lf 33538661720085) (lf 2056411) (lf 3227927)) (node (lf 14161240211) (lf 1432179870104240174) (lf 1099008066820260036) (lf 3342701)) (node (lf 1548429) (lf 127008023044231) (lf 62129856946281) (lf 125356405981236)) (node (lf 483375) (lf 14027432081) (lf 16980599003) (lf 15033303136))) (node (node (lf 1122313) (lf 1482921) (lf 1745101) (lf 3326247)) (node (lf 10268876933) (lf 1581121) (lf 1108016365720846502) (lf 126453501706256)) (node (lf 1319065) (lf 1695949) (lf 67076786634802) (lf 15772155968)) (node (lf 11879686285) (lf 8043744303020015894674) (lf 69827243663423) (lf 139653412798566))) (node (node (lf 6198790635083801870468) (lf 4228358203) (lf 123710025162959) (lf 3211583)) (node (lf 10268893319) (lf 1614019) (lf 2056427) (lf 15771828248)) (node (lf 1351717) (lf 15906480325) (lf 9224480056518695862450) (lf 1925187)) (node (lf 4058562945784431820814) (lf 122610110882003) (lf 9445881518900173848766) (lf 4058562945784431820814))))) (node (node (node (node (lf 548871) (lf 16040583343) (lf 122609976533143) (lf 141304358969569)) (node (lf 13758505101) (lf 12550824091) (lf 140202699612375) (lf 3178821)) (node (lf 14429642899) (lf 55531042086981) (lf 68727060930637) (lf 1376291)) (node (lf 10773348923200854310916) (lf 6376005711) (lf 16980549845) (lf 16644595832))) (node (node (lf 4630683653) (lf 3557187603) (lf 15101272277) (lf 3326211)) (node (lf 7674638256168252850312) (lf 16980091067) (lf 6913040483) (lf 3342667)) (node (lf 155037179789339) (lf 12027736550504854511682) (lf 69826572574799) (lf 1925288)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 2039929) (lf 126458199326806))) (node (node (lf 2617434119) (lf 12685058213) (lf 1843419) (lf 3277083)) (node (lf 46732801122323) (lf 1581247) (lf 1099008066820014244) (lf 3219847)) (node (lf 999887088542466190) (lf 118761216065732) (lf 62129722499121) (lf 136351522422836)) (node (lf 1532077) (lf 6107603027) (lf 9372081034554964132026) (lf 15301697636))) (node (node (lf 9731907719) (lf 2040001) (lf 53332690034775) (lf 3309867)) (node (lf 14295670933) (lf 35738289143840) (lf 66527500755045) (lf 11275534360)) (node (lf 12953329809) (lf 1794243) (lf 2007219) (lf 14227767363)) (node (lf 15906218125) (lf 5704810516) (lf 69827176415294) (lf 16912449643)))) (node (node (node (lf 1204357) (lf 62125695688721) (lf 9076770979996205891734) (lf 1157564759124410592)) (node (lf 11745239183) (lf 35738222026805) (lf 14967038159) (lf 3293509)) (node (lf 14429642887) (lf 11953940561512599404548) (lf 110016382146554406048989228) (lf 14227767331)) (node (lf 125905424130181) (lf 7449862223) (lf 16443416757) (lf 117661971955796))) (node (node (lf 13221568645) (lf 12148170899) (lf 16711884953) (lf 3293449)) (node (lf 1812127763) (lf 12685058221) (lf 59930162520133) (lf 3211615)) (node (lf 12550627475) (lf 15503843527) (lf 110620845065368920025317422) (lf 17047027838)) (node (lf 1035923583082487942) (lf 62128917192781) (lf 8523849851) (lf 136353804124246))) (node (node (lf 10134560903) (lf 1466519) (lf 15101239501) (lf 3195173)) (node (lf 46732801122309) (lf 1564859) (lf 495453140528414790) (lf 98965710602256)) (node (lf 999903581216882830) (lf 118761216065672) (lf 508966138500743216) (lf 13087801408)) (node (lf 3288703013) (lf 102157552558725185994768402) (lf 68727664902204) (lf 138553766936676))) (node (node (lf 92918464454789) (lf 12953493673) (lf 69825498701903) (lf 3309873)) (node (lf 47830433718279) (lf 12953575601) (lf 893035) (lf 13087473688)) (node (lf 12953329817) (lf 7315529805) (lf 2023603) (lf 15033172035)) (node (lf 4228259887) (lf 52232641470535) (lf 141304358887647) (lf 16643981424)))) (node (node (node (lf 1597587) (lf 11215908654132681342992) (lf 14564384981) (lf 3162371)) (node (lf 1771031555610981269512) (lf 68723839311925) (lf 53332689952801) (lf 3227975)) (node (lf 18143619768329) (lf 14295801989) (lf 139104127590573) (lf 1376323)) (node (lf 810742502202318980) (lf 16040730831) (lf 16712130775) (lf 14227955796))) (node (node (lf 13221798021) (lf 1482805) (lf 549490837693284378) (lf 3178773)) (node (lf 10403094675) (lf 1564735) (lf 486445941139456068) (lf 3162467)) (node (lf 1319067) (lf 15503777927) (lf 1144045712696983758) (lf 116560312827956)) (node (lf 792726454291169416) (lf 15101206735) (lf 8523833403) (lf 126458870415456))) (node (node (lf 11208417415) (lf 12013854871) (lf 1843405) (lf 3211559)) (node (lf 117108257235091) (lf 17114325167) (lf 495452590436827174) (lf 117657408552976)) (node (lf 53330676293657) (lf 876623) (lf 811091) (lf 125357211287616)) (node (lf 7315234853) (lf 14698602707) (lf 9445872513900345131196) (lf 15435956326))) (node (node (lf 10268844169) (lf 16711688361) (lf 12913288357932669026382) (lf 3277117)) (node (lf 118207768879251) (lf 581699) (lf 1941739) (lf 125354526933016)) (node (lf 319523) (lf 15906513101) (lf 1859795) (lf 15435874371)) (node (lf 7449468967) (lf 51682885648406) (lf 9445881521099734106302) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 136904298930391) (lf 3252619)) (node (lf 6493974569610265067656) (lf 11658900734477227950124) (lf 6510215200) (lf 3195211)) (node (lf 17593863946248) (lf 8412670172895966150788) (lf 1957999) (lf 15033761888)) (node (lf 1324083581831888902) (lf 13893165199) (lf 2089207) (lf 138552693194836))) (node (node (lf 1543577607) (lf 32988906012708) (lf 1794203) (lf 3277079)) (node (lf 7748434236364146507923) (lf 1432213955031851066) (lf 1099008066820260004) (lf 3285391)) (node (lf 846764701211852940) (lf 14027382981) (lf 62129856946257) (lf 126455917625396)) (node (lf 876591) (lf 15101206673) (lf 16980598971) (lf 136354475212896))) (node (node (lf 13745036271623) (lf 1482905) (lf 2072789) (lf 3162411)) (node (lf 12147957909) (lf 35738356260897) (lf 1108012517094375590) (lf 9664552976)) (node (lf 1319057) (lf 1679555) (lf 2023669) (lf 12885819456)) (node (lf 15906250925) (lf 1744981) (lf 69827243532351) (lf 917611))) (node (node (lf 1207006484530069517) (lf 4094124083) (lf 140202833862871) (lf 3277119)) (node (lf 118207768879239) (lf 1630403) (lf 1941613) (lf 10201464856)) (node (lf 29140078338053) (lf 1941709) (lf 16980582645) (lf 1597547)) (node (lf 11879702671) (lf 119311441748167) (lf 9408965512754617893054) (lf 11879702671))))) (node (node (node (node (lf 548883) (lf 16040452239) (lf 9076798002144061571270) (lf 141304358772929)) (node (lf 1216014783430647814) (lf 16845856923) (lf 14967070935) (lf 3195205)) (node (lf 1237127) (lf 55531042021381) (lf 68727060930605) (lf 12080021539)) (node (lf 95119098552453) (lf 7449747535) (lf 16980549813) (lf 16912449603))) (node (node (lf 4630814725) (lf 11289668610479358230546) (lf 16711885013) (lf 3350935)) (node (lf 7674638256168252833928) (lf 12953559221) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 1269907) (lf 12027664488512300269574) (lf 69826572574767) (lf 1376368)) (node (lf 11745419399) (lf 1712209) (lf 17249018073) (lf 14362173526))) (node (node (lf 4764917767) (lf 12148056213) (lf 16980336853) (lf 3293467)) (node (lf 29138736029701) (lf 17114341567) (lf 1892455) (lf 3277179)) (node (lf 999903581619568790) (lf 972891882010476680) (lf 508967238281003088) (lf 138550545711156)) (node (lf 1532079) (lf 5704933395) (lf 2072701) (lf 15772450916))) (node (node (lf 10268778631) (lf 1384601) (lf 69825498701915) (lf 3326251)) (node (lf 117110136283269) (lf 292768064666468384) (lf 66528037642343) (lf 98966247473176)) (node (lf 15100813457) (lf 1053962173398220994) (lf 2056439) (lf 14228676692)) (node (lf 8707709976289488437388) (lf 14564368533) (lf 69826371108926) (lf 16913358972)))) (node (node (node (lf 1597573) (lf 35737416605713) (lf 9076798002144061472918) (lf 1157564759124213952)) (node (lf 13892722831) (lf 68723839311931) (lf 17114587351) (lf 3342661)) (node (lf 1253401) (lf 15369609413) (lf 110016824881924623630434348) (lf 16912449571)) (node (lf 99517413499013) (lf 6375989263) (lf 9298276040562678857908) (lf 123159530176596))) (node (node (lf 11074117765) (lf 1532083) (lf 9150593986187843240088) (lf 3244301)) (node (lf 5570224147) (lf 139100905971885) (lf 59930162520101) (lf 3244383)) (node (lf 12550627475) (lf 13893165191) (lf 140203773452495) (lf 105565196386356)) (node (lf 11342766245) (lf 62127843418129) (lf 8389615707) (lf 138552827412566))) (node (node (lf 11208302727) (lf 1564839) (lf 16980386005) (lf 3227941)) (node (lf 10182836929063844724740) (lf 17114325179) (lf 495453140528414758) (lf 105562780467216)) (node (lf 1318945) (lf 118761216049288) (lf 1007715) (lf 116561118134336)) (node (lf 4094042157) (lf 14430150867) (lf 8389607484) (lf 139653278580836))) (node (node (lf 9731907717) (lf 12953493657) (lf 69825364451415) (lf 3277107)) (node (lf 1252013892092182534) (lf 9445602264933595480224) (lf 909419) (lf 116558433779736)) (node (lf 12953329809) (lf 7315497029) (lf 2056419) (lf 15033983072)) (node (lf 3288719375) (lf 47834326425623) (lf 140204578824383) (lf 16912449648)))) (node (node (node (lf 106662426886276) (lf 97318524493969) (lf 136903762043093) (lf 3187075)) (node (lf 2951695233922430500872) (lf 68723839311917) (lf 6510329936) (lf 3293511)) (node (lf 18143619751945) (lf 15369543813) (lf 130307497500845) (lf 1597608)) (node (lf 1026919682362613892) (lf 14027448463) (lf 2040055) (lf 15772319828))) (node (node (lf 7231862348606289805445) (lf 33538661834773) (lf 1827035) (lf 3326229)) (node (lf 14161191059) (lf 69823350956091) (lf 486445941139456036) (lf 3178861)) (node (lf 1269909) (lf 127008023109831) (lf 1076488969238724782) (lf 117659824472116)) (node (lf 385069) (lf 14027448465) (lf 114248139091603012690067514) (lf 15033262176))) (node (node (lf 13356032135) (lf 1107989973884518550) (lf 2072801) (lf 3227943)) (node (lf 12147925139) (lf 2089151) (lf 131407143297191) (lf 123154966773776)) (node (lf 53330676293649) (lf 745539) (lf 811059) (lf 126456722931776)) (node (lf 7315365933) (lf 14430134419) (lf 2089087) (lf 136354877866086))) (node (node (lf 11342585993) (lf 1116998272785121432) (lf 12913288357382577635406) (lf 3309885)) (node (lf 1253527) (lf 680003) (lf 1958123) (lf 126454038577176)) (node (lf 417827) (lf 14027432077) (lf 1859763) (lf 15436636262)) (node (lf 4228243471) (lf 47834259308566) (lf 9445881521099733975230) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 864788446912544936) (lf 123709622509721) (lf 3260675)) (node (lf 7674566190327676371080) (lf 12953559227) (lf 15101272273) (lf 3244363)) (node (lf 17593863929864) (lf 1630279) (lf 69826572574823) (lf 15302197348)) (node (lf 127005338443943) (lf 16040845519) (lf 16577781975) (lf 139652204838996))) (node (node (lf 2617319431) (lf 32988906012692) (lf 14698569883) (lf 3293463)) (node (lf 1220629) (lf 1432213955031851054) (lf 1062975421309026468) (lf 3342703)) (node (lf 10805764239) (lf 14564253893) (lf 62129856946225) (lf 12080472116)) (node (lf 876603) (lf 1008921229322190992) (lf 17114816731) (lf 138553498501216))) (node (node (lf 13745036271621) (lf 2039989) (lf 2072781) (lf 3195179)) (node (lf 14295441557) (lf 35738356162593) (lf 1108016365720617126) (lf 136349106503696)) (node (lf 1581217) (lf 1794253) (lf 2056437) (lf 136352327729216)) (node (lf 11611185293) (lf 5704925252) (lf 69826438225983) (lf 1925232))) (node (node (lf 1207006484530044932) (lf 8254890043) (lf 15101321431) (lf 3309887)) (node (lf 14429659287) (lf 1728707) (lf 68727060930661) (lf 136349643374616)) (node (lf 55528894341157) (lf 15906480269) (lf 16712114405) (lf 917571)) (node (lf 16040468655) (lf 119311441748119) (lf 141304359002361) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17922dbc4f30b6d 0xf0c1fa47f98b5a 0x172c2a883de8ff7 0x1ffe2a885e48ffb) (w 0x101a400c0cb047d 0x1312401c59b0916 0x61225fc4bf0ac2 0x2430a86170c96)) (q (w 0x15b42bb84da898b 0x201628f85e28ac3 0x201e2b585710be5 0x102a404c3c307c1) (w 0x203607c880b8b36 0x1026204856b081d 0xfa22b5c47b0656 0x39e073880f862a))) (q (q (w 0x9be138826f0e25 0x9c616182c90391 0x1cd2164c4a50999 0x1b1434e48118852) (w 0x98c13387129027 0x1b9413086e8902b 0x137240cc815102f 0x1d5c198859f0346)) (q (w 0x137240dc7510e26 0xcc4206481d8662 0x20862d685e0903f 0xf8a411c5510bc1) (w 0x16b42f148258786 0x123c199840e904f 0xccc204440f8b36 0x20ae31c80ee9053)))) (q (q (q (w 0x7dc043838f0935 0xe3e311863e810f 0x188e2b285730ba9 0x1c4231fc1e10391) (w 0x9be137872f04e6 0xd6433286b10d45 0x189c333482d8382 0x68402c46678382)) (q (w 0x2036247880c905f 0x18ea418c15b0241 0x37c39a463b8d82 0x147c2f3483381ba) (w 0x112422d8366906b 0x20e61338710906f 0x189c320483b84ba 0x1e163c280168c83))) (q (q (w 0x103241ec2670e45 0x13a437a483f8666 0x49c05e48418dfa 0x137a422c2311087) (w 0x21260d188478b42 0x1032167c2cf0391 0x11e4414484b8af2 0x213e23f8408909b)) (q (w 0xf8a428c5b30bc9 0x19940e048538ab2 0x215621d857a8ccb 0x1c6a42bc0750241) (w 0x97c37348598346 0x68c38c485b84d6 0x217e18984c090bb 0x20da430c559047d))))) (q (q (q (q (w 0x53241bc2fd065a 0x16e42f94863849e 0x219e360861a90cb 0x146a434c0090cc2) (w 0x21ae25d84c103c2 0x21b615182af0391 0xd6400488670d3d 0x21be18d886a90cf)) (q (w 0x1a7a438c1a30dc9 0x153c25b48738d82 0x21de23583f290eb 0x12ea43cc1570939) (w 0x16f42bd487b8a26 0xacc0e4487d8466 0x189c31242a5854a 0x189611680bc8567))) (q (q (w 0x189e1ef85550969 0x12ea43fc22f0af5 0x172a440c3df0606 0x16ec2bd48838b5a) (w 0x22162d685ce8b77 0x17d2443c1550931 0x109c2d4488985ae 0x22362e081c89117)) (q (w 0x1732447c29505d5 0xec424d48918a0e 0x187430d80089127 0x18762bf84ba8c37) (w 0x90444ac55907c1 0x22660948146912f 0x46244dc2950b9d 0xdbc2e5489d81d2)))) (q (q (q (w 0x67e0cf81c8913f 0x1c42434c8690381 0x13f42e548a184ea 0x22962a9823e9147) (w 0x229e44d82950196 0x702454c7130e22 0x15442e546618cc2 0x153c25a48ab87c2)) (q (w 0x1a7e34f8358915b 0xa8615682a10391 0x22be1ef85510b9d 0x21f2458c4630bf9) (w 0x574053487d87ae 0x22d606582409167 0x12f245bc1290511 0x185400448b98a2a))) (q (q (w 0x49c0a346158c2e 0x22ee16385f48c2f 0xfe245ec0cb1011 0x13ec44648bf81d2) (w 0x22c62d588b0911b 0x23060d1825f0e21 0x230e0b981771169 0x216642c88bd1181)) (q (w 0x2162460c4630931 0x1c4a42cc8710662 0x16e42fa48718346 0x216642c885c918b) (w 0x17f242ec31b0981 0x31c08f48c785ae 0x20de41b88589193 0x173a42cc0830145)))))) (q (q (q (q (q (w 0x1cb2465c23f0aa6 0x15ea466c71b08d6 0x210a467c3d30462 0x1c9441b484381b2) (w 0x1ac04f483784d2 0x2d605a814480d7 0x20da468c4ff0b95 0xf3c205483784d6)) (q (w 0xa1c142857a91a7 0x141c14c85cc850b 0xd6440986ac850f 0x1aa23bc4771027) (w 0x118c463406b8102 0x235e215871c91ab 0xb34080812f0299 0x23662ab84b6825f))) (q (q (w 0xfdc46dc5550999 0x237e28f85e091bb 0x23862c984a909b9 0x238e1ea8479080d) (w 0x168c08283d70819 0xb1c23e85f691cb 0xaa40e448e78b46 0x120c2fb42a9853e)) (q (w 0x23ae25284ce91d3 0x14e2343c6c50d0d 0x12a426d48ed8736 0x23c62a784cc91df) (w 0x1732479c47f0941 0x104c46948f589fe 0x234e30388e68827 0x1e4a03dc07b0699)))) (q (q (q (w 0x1372473c7990a3e 0x166426e48f780a2 0xace159800891f3 0x137247dc47d0811) (w 0x2340a548fd8b3e 0x240604480a491ff 0xd32167c2d5059d 0x147c2a442d5866a)) (q (w 0x241625284d09207 0xe92483c1d9043d 0x21cc3444909811e 0x17da344c30d06b2) (w 0x21ce44681c905a2 0x17e62fc85670bf5 0x14d22e2c4fb0b89 0x13dc29b453589ee))) (q (q (w 0xf6e17f83da8a6f 0x15aa18ec2fb0639 0x13dc29c456b8836 0x146627a85188a73) (w 0x23b228dc4f50a35 0x13b428845fb89ee 0x143e276850e8a23 0x672286c4ed0a19)) (q (w 0x5dc113417582ea 0x89e17b83cc833b 0xc32184c2f30611 0xbd4193430d85e6) (w 0xc9617a8324864f 0x60a194c2f50651 0xbcc185418382e6 0xf36277852c8617))))) (q (q (q (q (w 0x612253c4f1094d 0x424207418582e6 0x14b62c4885e881f 0x1aa42fc5831171) (w 0x162442e406b82d6 0x21be2c4886e90bb 0x22262c1730989 0x186400446218c42)) (q (w 0x2630f80088c33 0x70230fc65d0381 0x198c0e0465d8cbe 0x197e337819c8383) (w 0x672331c6710339 0x1a6c1ac419d8ce6 0x19c634e83588cdf 0xd62339c6a106b1))) (q (q (w 0x1a941ac469b8d46 0x89e355822686b3 0x16da253c6b5094d 0x1b0c34845b78d8e) (w 0x187e361861e8d23 0x129a337c6c30cdd 0x1b1432644a78d86 0x186636286188c9b)) (q (w 0x19c232ec6c50cb9 0x1b0431546718d8a 0x193e360864e8c57 0x1a5232bc6c10cad) (w 0x1b0411346958d82 0x1a2e35e868a844f 0x22318c6bd0c61 0x1af40e040098d7a)))) (q (q (q (w 0x19ce35e86728383 0x191a316c6b10c59 0x1ac434646478d62 0x1a5e35886968d1b) (w 0x1a6a310c6b10c41 0x1a0c340469b8d62 0x194e34186528d03 0x18da32dc6830cb5)) (q (w 0x1a0c33c46378d06 0x676341819c8cf3 0x5a1b0c361002d 0xbec00b42ff85fe) (w 0x1a0e3be801685f7 0x5a178c2f1002d 0xc0400b42fd85fa 0xd761ae80168603))) (q (q (w 0x5a1b2c365002d 0x1dcc00b469d8e2e 0x1a8e3b380168d43 0x5a352c74d002d) (w 0x1e0400b46ab8f12 0x1ad63b580168d63 0x5a35ec777002d 0x1dbc00b46c18dda)) (q (w 0x1b1639980168d87 0xd9a00bc6d1002d 0x3c1b34015802a 0x4e0098366801f) (w 0x21a20bcc179094d 0x1e121b3c2250446 0x1f8c0078013002a 0x1b1e2d084dc894f))))))) (q (q (q (q (q (q (w 0xdbc41646d18346 0x12dc25c84ed03a2 0x1d0c28f873c8ddb 0x1cce10982e88e2f) (w 0x1d363a184e90e75 0x1d9e3e784e90fe1 0x1dae3e684e90fdd 0x1dbe27284e90fa9)) (q (w 0x1dce07d80f30d39 0x3ce07d80f30d89 0xc2a07dc1a309b5 0x153c2e547778d0a) (w 0xf14433477d896e 0x214c11f4781878e 0x1f3e2dc85f68f13 0x21a610e82190391))) (q (q (w 0xd62428c46710a1 0x178245cc3a9075a 0x242e45c88ed8b66 0x1032486c5010a8d) (w 0x119c476490f8ae2 0x244611588b691db 0x8b41eb81030179 0x18f2116c0d7024e)) (q (w 0x1442489c0f10012 0x126248ac69b0d72 0x166c3e7491788ce 0xaf40dd82be9233) (w 0xafe04780a2857b 0xa7614e81c10ce9 0x180c24782cb1231 0x24760ae86ce9237)))) (q (q (q (w 0x133248fc32b1005 0x248e25289218a3e 0x3c00980150d49 0x249e259854c924b) (w 0x24a6040806f014d 0x2402495c6030f9d 0xedc053490180ca 0x24b6040806f001e)) (q (w 0x151a497c3ad0939 0x147c2a34931871a 0x20a608488289267 0x23d249ac4ff0969) (w 0x13fc3be49378b5a 0x24ee1be81e69273 0x172a49ec2c70bf9 0x9ec2f1493f89e6))) (q (q (w 0x20fe084883e9283 0x173a4a1c48d0811 0x24043c249458b62 0x163407349479252) (w 0x7b40f885e281cf 0xbdc17983de9293 0x7b40f885e69297 0x253e1148248929b)) (q (w 0x101a353c66f0d4d 0x143a4a8c59f0662 0x1054205450f83a2 0xb5c3e74953879e) (w 0x24fe276893e92ab 0x189a4abc1cf0ba1 0x25124acc509060a 0x11c268495b851e))))) (q (q (q (q (w 0x7c40f588ea92bb 0xf94182878092bf 0x13324b0c94b07c2 0x25961c48963871a) (w 0xc2a4aec04512b9 0xdb4287496786d6 0x23f619888fc8a1f 0x17824b4c4a50969)) (q (w 0x17924b5c4f309de 0x13624b6c2b70b6a 0x12944ae496f8662 0x126c1c385e092e3) (w 0x73c2e6497388da 0x12bc2ad49758a16 0x22b645685cc895f 0x25d24bbc03505f5))) (q (q (w 0xf824bac50b10ea 0x1a824bcc0c3015e 0x25ee00780150026 0xf7a4abc1d112ad) (w 0x184c2fb497d86d6 0xf3c20a881e92ff 0x260e08582569303 0x102a492c75b1249)) (q (w 0xdb431349858af2 0x13c425a498786d6 0x16d42f1498989da 0x263600a82fc9317) (w 0x263e1b5836d0ff9 0x5400780130d69 0x5744a346b58f52 0x19f633e82c0928f)))) (q (q (q (w 0x20fa4c8c56f0bf9 0xf141ef49938b46 0x10541e78950932b 0x29c09f80a092a3) (w 0x265e198834c827f 0x25da4ccc3850931 0x119c34d499b8026 0x119c34f499d88da)) (q (w 0x50404f499f88da 0x10442ba84dc8283 0x189e27f86269343 0x263619583331319) (w 0x1f7c00a80130d61 0x26961b584b49347 0xd3a073c3cf01cd 0x16bc2e549a78622))) (q (q (w 0xcac24684069353 0xd3401683449357 0xc7618e8344935b 0x14da4d7c28b0ba1) (w 0x246443289b1840a 0xc441dd83469233 0x16b440249b380de 0x26de1eb82fe936b)) (q (w 0x14e24dcc5ad11a1 0xe9c24e49bb872a 0x26fe4af82e8937b 0x126a4e0c48f0bf9) (w 0x124193496592ca 0xc3434686b89387 0xc143fe49c58a1a 0x266424e45098a12)))))) (q (q (q (q (q (w 0xe1c1c184cc8ffb 0xbaa4b2c9651333 0x1214203420f841e 0xc1c06483e4938f) (w 0x136441b84da9393 0x17324e5c591106f 0xed425049cd852a 0x274628f8820939f)) (q (w 0x23924e9c58107d1 0x13c47b49d58662 0x23de27f85d0809f 0x3fc20549d7852a) (w 0x1c7c274872693b3 0x80c26b81ac93b7 0x180c462405780ae 0x27761d8854c918b))) (q (q (w 0x12724efc06705fd 0x1a1418649e18762 0x139c39349e38c2a 0x18724f3c72113cb) (w 0x41c34e49e98952 0x35c34e49eb8202 0x27be0d588e093db 0x17824f8c0cb07c1)) (q (w 0x16443e749f38a4a 0x129427184b68f9f 0x27b607089ec93eb 0x255e14b895705d5) (w 0xf8a218c43107c1 0x27de17982f70196 0x15fc4fcc4a90af5 0x17e4103814a93f7)))) (q (q (q (w 0x16de0e085b693fb 0x1664297832d09b1 0xf3c20c880c93ff 0x28062cf896e8833) (w 0x652501c31307d1 0x167c40f4a0583c2 0x281e198834a903f 0x61218ec9ad0639)) (q (w 0x12a42964a098c9e 0x282e18984be8a5b 0x283620583990819 0x283e2ca84170815) (w 0x1f3a0b1c16310ad 0x164c2d447cf8bfe 0x28460b384a090af 0x14e2509c3390811))) (q (q (w 0x15fc2d44a15873e 0x17cc4d885f6942f 0x286618984ba9363 0x224a501c5891405) (w 0x69447c4a1b82a6 0x20a247cc3350952 0xd1a50ec47f0836 0x4a50fc3b9061e)) (q (w 0x284a426c56b109a 0x287c4264a1381fa 0x213603380fd0666 0x280a50fc1e50a35) (w 0x12a42604a2187a6 0xe4c1ca85f89447 0x289e0388346944b 0x137e2cf833109bd))))) (q (q (q (q (w 0x2842448c2971121 0x78c28d4a118906 0x28ae14a823c9453 0xd32516c17b097d) (w 0x121c2054a2f865a 0xf542054a3187aa 0x28d613387149467 0x15d42608a050975)) (q (w 0x3545104a058ac6 0xbdc17a83f681ab 0xbdc17a8876946f 0x28ee2d182569473) (w 0xb8a51ec59d118d 0xbd44904a3f8412 0x8c4178492185f2 0x1b440c68257066a))) (q (q (w 0x12a42608277035e 0x16da178c59d146a 0x9fc14a829303d2 0x8bc2ad823d0392) (w 0x1c2c17b877b0442 0xd5e1ab82f90ef2 0xd5c12b81af04ed 0x130425d817b03c2)) (q (w 0x167411a82db146a 0x66c26a43578f16 0x15dc2fe82570a3a 0x167417c82f50ade) (w 0xb5c178877506ae 0xb6c43b878b0626 0xfcc23180e9046a 0x1da417a82f707ee)))) (q (q (q (w 0x10943b642f18b12 0x27dc3b285a505e2 0x184a178ca350dd6 0x95c2b985f708ba) (w 0x1db443b878b05ae 0x16942d081a3084a 0x3a44fb876505b6 0xbdc1fb83f308c6)) (q (w 0x1c5451a86eb05ea 0x44414082e486af 0xa34111823f0ab6 0x5fc0ba86550cba) (w 0x241426684b903ea 0x1dc41ab877509ca 0xbdc17a83f705e2 0xbcc00287790e16))) (q (q (w 0x1da451a86eb05f2 0x1cc412d8714800b 0xb5c12b4005800a 0x105400242f18b3a) (w 0x144a58764800b 0x1d2c1308714800b 0xa541724005800a 0x1356037834686af)) (q (w 0x4c00780150d45 0xb4448845b78f2e 0x102c19d89b68e17 0xfda3b8c59f0812) (w 0x166426c47798786 0x26062cf89809223 0x65243fc5a110fd 0x7d40ba49b7806a)))))))) (q (q (q (q (q (q (q (w 0x1b42520c4cd09a2 0xedc4844a438952 0x31406682b29213 0x4c00a86c0948b) (w 0x2d2523c6fb001e 0xee400940b58166 0x3c4d14a49876a 0xd9c11f49a38fbe)) (q (w 0x166c1ea89c686cf 0x61c10d81b4938f 0x145c261406d80da 0x29360ea85d09497) (w 0x81e10383a30a6d 0x293614c8a4d0479 0x28aa527c3830651 0x39a0b9c17302ee))) (q (q (w 0x6a447740e7882a 0x23be12d870482ef 0x217a515c82307e9 0x10545014a518322) (w 0xec443c4a53879e 0x25be254896e94ab 0x1042451c8a30979 0x237a52bc5fd0ae2)) (q (w 0x11ac46f4a5988c6 0x11ac2f04a5b8b5a 0x5cc3834a5d8b5a 0x4441fc417391de) (w 0x1c24130870494bf 0x99c382417382e6 0x1c261ba834e8e0b 0x1c1e47788c30e0d)))) (q (q (q (w 0x1b8e38387050dc5 0x1c3a382c46b110d 0x1b8c386817308ba 0xe0c2a8887682e7) (w 0x16840bb46e392e6 0x118c1d3849a82ef 0x1c36211881e8e0f 0x290a387c5ab0bed)) (q (w 0x28d437548c38662 0x5e617c81788dd7 0x143a1bfc37f143d 0xf3c507450f8a8a) (w 0x23be4fb86ea8a8b 0x241206ac42901a9 0x1394475490589ca 0x25c6272897093ef))) (q (q (w 0x27ea41bc593106d 0x138c49149fb8b26 0x2136211884c9247 0x246248ac4ed1229) (w 0x13a449a49198b36 0x25d60e68974926b 0x1e12507c59912fd 0x266a50fc72900d2)) (q (w 0x604120499b802a 0x278e0b989e2946b 0x17da530c60110c9 0x16744aa4a6385ae) (w 0x25ee3e3897a92ab 0x219a532c0eb07e9 0x1fec1f980eb0642 0x1ab423a486782e6))))) (q (q (q (q (w 0x140425a4a678ce2 0x166c1ea841094d3 0x29b644f83de94d7 0x5cc30a8635019d) (w 0x18d62988846819f 0x17ae2f585e90af5 0x23d2537c4ff13e9 0x219243ac4ff10ea)) (q (w 0x7d42a548658bfe 0x15444f941f583d6 0x152c0e8891493e7 0x54410749158a8e) (w 0x1340288408841f 0x167c19888e280a3 0x135618a84d491c7 0x29c62d9846f0bc1))) (q (q (w 0x20b2539c6990651 0x29d60b9846f08e2 0x2552400c2231001 0x5cc3764a778c02) (w 0x18560b986148ddb 0x1862004c1730011 0x5cc3c0461982e6 0xace0b982b28f03)) (q (w 0x188230dc1730c35 0x5cc332462182e6 0x199e0b986668ccb 0x187a330c1730cc1) (w 0x5cc32e461f82e6 0x7060b981c08cbb 0x244a4b0c17312c1 0x5cc416491382e6)))) (q (q (q (w 0xa760b9829c905b 0x29121b3c17306cd 0xa54442417382e6 0x29e61338700948b) (w 0x29ee3d1852d0f49 0x211a53ec4a901f5 0x29fe4c0833104a6 0x185603086150c51)) (q (w 0x18a6330865702e9 0x126232bc59110c9 0x4c361486588d6 0x1b0e3dc8015001e) (w 0x291a540c2b306b1 0x102a541c45f0896 0x2a161eb85a3020a 0x8f411f80230989))) (q (q (w 0x78c0ee82ee898b 0x17841c28546950f 0x18644154a898a4a 0x69419d84dc9057) (w 0x2a406741a58b3e 0x11a4232869e819f 0x2a3616785fc9517 0x29f2270c1a309c1)) (q (w 0x162450c4a8f8b42 0x1c9250cc4f909ea 0x1a541944a918346 0x32c08d43298d3e) (w 0x1a9e35383b29527 0x1c9254ac5071059 0xaac2ea4a9784c2 0x13d430188c50aba)))))) (q (q (q (q (q (w 0x13d627d84f7058a 0x17f24e0c59b1381 0xec42a54a998b3a 0x168454884da9537) (w 0x29ca548c4f709f2 0xc7c45f4a738566 0x13e407d48bf84ae 0x2a762d080fb89ee)) (q (w 0x26de25e89b70975 0x235627b84fb11a9 0x48406d80d305f9 0x168427040d382d6) (w 0x17f2270c4f909ee 0x13e627b84fb08fa 0x12da54fc4830bf9 0xb8a550c1d303ae))) (q (q (w 0x5ec25b42e3852a 0x108c03a834c9547 0x2a9e0aa82e8954b 0x2aa60c1864f0cc1) (w 0x1022474c2d711d1 0x9a43924aab81f2 0x2abe2d685cc955b 0x20b2558c46b092d)) (q (w 0x22ea559c5030a02 0x22ee27b84fb0b3a 0x168c55ac10b12a5 0x2ae6111823c956f) (w 0x2aee23685290bc1 0x290235bc61f0d6d 0x2af6252897107e2 0x210a55fc0cb0485)))) (q (q (q (w 0x210e1e982310202 0x1e22560c47106b1 0xadc4c54ac38196 0x13ec16b8a9e958b) (w 0x2022563c59d09ee 0x1ea2564c7fb0222 0x13ec24c8ac91382 0x3b415949c189ee)) (q (w 0xa442e64acb81d6 0x12cc11e4acd8b62 0x2b4654e87d2959f 0xfcc3e9831f09c1) (w 0x1f7c2d983c911be 0x115c3dc44e18e4a 0x2b562738ad095a7 0x1d6a56bcac70fd5))) (q (q (w 0x2b4c3f34ad984c2 0x2ab456a87e295a7 0x1d6a56ac7250fbe 0x18a42674adb952e) (w 0x237c515854f01da 0x13ac15b8ad10a3e 0x2b5437d87250fbe 0x2b7e0e7882c95bb)) (q (w 0x16b415c889115b9 0x167454f4add8fbe 0x1fac15a84f709f6 0x2a7e3dc8ad315ba) (w 0x2a7c56bc7f915ad 0x22ea54fcad30f72 0x1f4c4e887eb0c0e 0x2b4c3dc8725153a))))) (q (q (q (q (w 0x22ee54f875b0fbe 0x1f7c39288df15a1 0xad427c87eb0b5a 0x22ec3d487b90b46) (w 0x2b5c3dc44f995a6 0x3ea27cc4f915a6 0x3ec39248bb8b3e 0x55445c849a81f7)) (q (w 0x9840ba875b0cb6 0x28ac26780ed03e6 0x1f4c46f851f0a9e 0x1dec27584e11522) (w 0x13e437d8ad50e4a 0x7442a344e18fbe 0x5d432d88b90a96 0x13340f980490c52))) (q (q (w 0x153c2d985b5099e 0x3ec3e988df0a3e 0x13ac27087a90b46 0x1f7c27c8ad50ef6) (w 0x1386181882481f7 0x209627c88870df5 0x1fac2ce88c50eb6 0x1f9c15a84f701f6)) (q (w 0x20d427a87ea918b 0x2a443e988250eb6 0x13d63ef88c50fce 0x1f9e3e988bb0f51) (w 0x24d40138967092d 0x1f1c27f84a513ea 0xaf433d86871432 0x1e5c3f18a9d0fa6)))) (q (q (q (w 0xad42fa861305b6 0x13dc27d87eb0b3a 0x13e424987df155a 0x270439284f50b8e) (w 0x1bec15a80fb0fd6 0x13ec44440fb89f2 0xaf63f5859d09ee 0x124c15e8a970c25)) (q (w 0x13e407d87f90b8e 0xd5a07dcaad09ea 0x167446a42bd82aa 0x1c921abc46b0fd6) (w 0x9c3c044f584b6 0xf841f28897075a 0x1dec275846d093a 0x46408f803d01f6))) (q (q (w 0x55427a87410196 0x231a27cc6fb0fbe 0x13e43d487eb0b46 0x118c27b84fb06ae) (w 0x13e65698adb01f6 0xd5e07d83570f51 0xd5c07d8463156d 0xd5e56984f90f2e)) (q (w 0x1faa27cc4f50e81 0xa543dc8ac7110a 0x13e656d84f906ae 0x1faa2fac5050b95) (w 0x13fc2a346879532 0x168c08584128f2f 0x22e428285468827 0xae415b86648f53))))))) (q (q (q (q (q (q (w 0x17d44ce8ad9056f 0x1dec27585ad050e 0x1f7c1ab80fb0e4a 0x13dc27d82b50d0e) (w 0x1d0427c80fb08c6 0x26d43f344eb89ea 0x13ac07d872508d6 0x1a1e27c87df06ae)) (q (w 0x13dc27d859d1279 0xaf43ad86870fd6 0x13e427a874109d6 0xd5c07d84630df6) (w 0xd5e478880481f7 0x1c92275c3c314d9 0x5d207dc0fb04ce 0x66c26944f58cb6))) (q (q (w 0x13e62a784ce89ef 0x133a27dc51f11be 0x152a343c1f303f2 0x1cca37dc38d070a) (w 0x11c067472582a2 0x170c1668288819f 0xa840e48015024e 0x224046808f0d3a)) (q (w 0x29da2e1c0fb0452 0x278c1ef47418906 0xacc19183f68eb7 0x14142a6477b9596) (w 0xc344ca47b9931e 0x6b23e3c68f06b2 0xb5c0a580530402 0xf7a029c16105e2)))) (q (q (q (w 0x197c2ad4201860a 0x19920dfc4f3037e 0x30c064862112b6 0x1a3c18683de8cbf) (w 0x219c19089628fa7 0x14e24180528fbf 0x1a7a3f1c38b1041 0x2430d81bf0fbe)) (q (w 0x293c1f947df8786 0x6fe27881be8fcf 0x12723f5c95b0cc1 0x6fc24c8a8b130e) (w 0xf0c076861b0012 0x198c2ad41bf82aa 0x2af4396896d0b66 0x18843ef865500a6))) (q (q (w 0x1c5407480ed0c32 0xf0c2528201098e 0x6ec3f5872a8fbf 0x1cb43318a770372) (w 0x1884219846f0ab6 0xc8419183590c36 0x1f7c3fd83f708c6 0xf0c252877b0402)) (q (w 0x3a3efc7230e2a 0x49c095869d08aa 0x1b2c0a58147011e 0x7dc39680950906) (w 0x199403f82b70356 0xad413d829704ae 0x168439182e905d6 0x1c9a03fc0fb02c2))))) (q (q (q (q (w 0x25d439187eb0416 0x115c395895900fe 0x3b430d86210c5e 0x1c5407481110226) (w 0x30c11487df0e42 0x1fe11a88090192 0x13fc2a689a90d4d 0x25639187150e4e)) (q (w 0x2f404783d90029 0x1a740938455028a 0x254104892913d6 0x53c0a886cb077a) (w 0x29cc01c8041023a 0xe2422b872b12b2 0x1fc3fd83f708c6 0x8d41e1871d0fbe))) (q (q (w 0x1c5406180c9017e 0x1fe07d82291012 0x1194159820106b1 0x1fec1fb804108d2) (w 0x1fc0aa81bf023a 0x32406187150e46 0x1fe11a83c31012 0x1d2a04ac2590ec1)) (q (w 0x96438941bf84b2 0x8a4178407f80fe 0x1a9e2d885cc8c5f 0x1f72317c62f0ec5) (w 0x4a40a1474b8a8e 0x1cb449987268fbf 0xdbc53984c700a6 0x1c54186835106d6)))) (q (q (q (w 0xf0c1f9868f0452 0x14e38e83c307be 0x220c402c4570e55 0xd441a9836f08ea) (w 0x1acc4f188258e3a 0xf0c02983df0e2a 0x25f424e405381d2 0x14c24c8a8b10cf)) (q (w 0x3b40888acb0c36 0x1fc39187150786 0x14e40480c30192 0x130413c81a90c7d) (w 0x12a40ce84dd0976 0x5e4390855b0b42 0x1a2434283230866 0xf0c18689e30f8e))) (q (q (w 0xc7c38f87230e2a 0x8d407d83030712 0x1a720bcc71f0b16 0x64c0e485c3025e) (w 0x130436581a903c2 0x12a40a884dd0976 0x104390811d0b42 0x1acc30c877b0072)) (q (w 0x162c38a88250d5a 0x1c4c1fb831f08c6 0x5e407d83690606 0xf0c1fb87fb0e3e) (w 0x202406180c900fe 0x1fe1e183df00a6 0x104159886706b1 0x1fc0aa8465023a)))))) (q (q (q (q (q (w 0x32439187150e26 0xfdc1c488090186 0x96402987fb0786 0x1ce43a0874880a7) (w 0x70433a407f8e8e 0x2b0403f412f8536 0x12720bcc73f1596 0x5fc121419d82aa)) (q (w 0x1a0415d45c38526 0x1a064f887108c7f 0x1a9a029c3c300a6 0x6ac26e4685851e) (w 0x13cc278855a8d4f 0x1f1e2d983588d5b 0x20962f385e50716 0x162433c5270bcd))) (q (q (w 0x9ec2f240598112 0x167412b48898b6a 0xb3e07d82ce9177 0x1d6a462c2911571) (w 0x94067475b86a2 0xf0c3fd83df07e6 0xb1c49540cf8dd6 0x3bc1fb48c78b3a)) (q (w 0x241ac863d0712 0x33437583c302e6 0x1a343284009818a 0x14540ca40c5861a) (w 0x72607d81c881df 0x21ba138c0fb04e1 0x3ec152463d81f6 0xa8607d82a0854b)))) (q (q (q (w 0xaa2435c0fb10d5 0x3ec43642a981f6 0x21be07d887290db 0x21a2007c0fb001d) (w 0x3ec009486981f6 0x5607d80148027 0x2632439c0fb1259 0x3ec42648d581f6)) (q (w 0x24ae07d8a48909b 0x2a32496c0fb1335 0x3ec0cf493581f6 0x1bac054882a81f7) (w 0x24f600786c4833f 0x1b924acc0150d55 0x1dec1ac405380a6 0xf7c4a580c3060a))) (q (q (w 0x258e1e189c907c2 0x1d7248ec15f1239 0x74c0c1496784c2 0x60e27f89390ba2) (w 0x259c0c182610ec1 0xf7c182869f0c9e 0x8d41e181bf1392 0x14c40c846508d2)) (q (w 0xe241c682c88307 0xf7c4a5830514ce 0x21c4317497d8786 0x2543cb87d504da) (w 0xe141c683f701d2 0xf7c1828a670712 0x2561e1897d037e 0x259c468826d0ec1))))) (q (q (q (q (w 0x1d8a04ac0950866 0x25402941bf84c2 0x32c3a140958306 0x18be13080528307) (w 0x259e39789f10dd1 0x25f63a489f10e05 0xf0c04a862f12cd 0xe144984095902a)) (q (w 0x24c627f89a914ce 0x24f24c3c2730e59 0x18ba49ec0150026 0x26bc124462f84c6) (w 0x130425f857709fa 0x1d8405f83df0606 0x259c2c587130316 0x25431787550786))) (q (q (w 0xd4c23a40959012 0x205404a418b86a2 0x1ce204ac463118e 0x9b44be447588ae) (w 0x9b602983c3012a 0x18be00780150d39 0x261a463c36f0a8d 0x1c4a04ac26d012a)) (q (w 0x2541e1896704b6 0x30c3bd4095902a 0x9b61e186e70e7a 0x184a40ac25b00a5) (w 0x259e16d84930b4a 0xda4c3c95d1481 0x259c04a498d8102 0x193c259818492cf)))) (q (q (q (w 0x154c545823d149a 0xa542e885cf06de 0x17424cdc72b0e22 0x1041fb49af852a) (w 0x30c565811d0566 0x8f24e0c3c302aa 0x97440a4a198aa6 0x1c0444d86e6902b)) (q (w 0x27041b583589493 0xf7c012894b033a 0x1c3a4e0c8090786 0x292416b89670b3a) (w 0x11944e084630e06 0x99c40a809508d2 0x252c01288151336 0x2541e1880907be))) (q (q (w 0x259e03b83488e1f 0x2566007801312b1 0x266e14682930cc9 0x293637980cb0e71) (w 0x154c4d78295159d 0x1d0a527ca490dce 0x299c1c2838d0f2e 0x1c3c1828a4f0196)) (q (w 0x25440483df1296 0x8f21c6c3c3102a 0xa5427e8797945a 0x1b9c37a8553135e) (w 0x2541ef83031492 0x293e1c688150786 0xe241fb80ed13c5 0x1c3c52780c314ce))))))))) (q (q (q (q (q (q (q (q (w 0xf0c1ef80251296 0x62a4f1c38d1012 0x290c136818b8d66 0x2b2c0c54a4f863e) (w 0x1b9c39d8a4f07ee 0xe344f1836f135e 0xf7c012894b0e1e 0x205404a88090786)) (q (w 0x24c43a1418b80a6 0x32c1a9870f1296 0x20240c584331492 0x1f4a1c6c815012a) (w 0xf0c18f8a4304da 0x2b2c3e9426d8e76 0x32c1c6826d07ee 0x62c1a984331492))) (q (q (w 0xf7c012894b00a6 0x205404a88090786 0x9b650c85ce8317 0x1c444d782950966) (w 0x154c3cb435384ce 0xa541c6c4fd0b9e 0xc0c388871f135e 0xf7c40a818b06a6)) (q (w 0x62c13380950786 0x31606281848317 0x1d1c1f080cb14f1 0xf0c0c5872b102a) (w 0x11a423289c08317 0x1c3e25284b886a7 0x17e43cbc2070295 0x21bc0e4859905a2)))) (q (q (q (w 0x1f4e16c89fc85a3 0xb420c1c1830df9 0xec436442d18fa6 0x1f4e0a7815d093a) (w 0x231a498c52f1505 0x1cc1a38009074e 0xfdc360831f0646 0x52c07481070202)) (q (w 0x1f4c49886f7040e 0xb5c2fe81830a3a 0xf74029842f0dce 0x16e423185a507d6) (w 0x202423284930b3a 0x10be1e183df0606 0x99c34e845f001d 0xda400447d38746))) (q (q (w 0x4ac3e980390026 0x52c2fe83a3024e 0x118c07b82d7028e 0x56c232859d0b72) (w 0xd4c404842f1076 0x202422b8a4c8013 0x1d04133871c86a7 0x62c04a800906a6)) (q (w 0x99c4be4009902a 0xf0c40a80090e5a 0x25607487788013 0x722046c08d0139) (w 0xb340e4418b8252 0x129452042cd85a6 0x6fe0df872c86a7 0x940238ac91055))))) (q (q (q (q (w 0xf7c4a583f30932 0xf0c3fd88090152 0x1f4e130872e885f 0x10ba029c053102a) (w 0x3340cf442f8012 0xf0c06783e0833f 0x97438840cf821e 0x231e0ab88929057)) (q (w 0x24c61f98047033d 0xb9a029c26f00a5 0x82c32f426f92be 0xe2c2a3854b0a0e) (w 0x32456583590706 0xf0c1f9804705ea 0x16bc21a42e78ff6 0x82c3dc82e68707))) (q (q (w 0xe0c56489570cc2 0x32430d86430246 0x256c1f982f5008e 0xf0c3fd80eb07c2) (w 0xe0e1de896685cf 0x1b9c03f82e70e85 0x14c2178009102a 0x1d4a03fc009019e)) (q (w 0x8f2067c71d04c2 0x67a173c29302fe 0xf0c1f980470196 0x202403f80090ff6) (w 0x1fe009862e8013 0x12620cfc5770da1 0x10be235838b8222 0x722283c6d10d79)))) (q (q (q (w 0x324159462f8512 0x2ac331465f8186 0x256c44184ad0ab6 0x1a6c2d680250d12) (w 0x141e18085068cc7 0x198a35ec5270bc5 0x198e2d684eb0786 0xae42ed817511d5)) (q (w 0xf0c1ef4175886a 0x290c2fd8a7c8f73 0x198c40448eb8b42 0x11bc23887b90e62) (w 0x198e40a800900a6 0x4740a883830d99 0xc144b183290082 0xc7c37383030e62))) (q (q (w 0xdbc38b85468653 0x1cec3448a4306d6 0x1cc418f83f10652 0x11bc238846b0e72) (w 0x2402988150e22 0x147454787168653 0xdac1b7873b0a8e 0xca41fb8179060a)) (q (w 0x1cc41e180250e86 0x24235846f0e22 0x198c41d86e70f72 0x1d0a0bcc809102a) (w 0x5d41ac43299266 0x5d630c865514e6 0x16840d1819f04ad 0xad40ba83210e7a)))))) (q (q (q (q (q (w 0xc7c0748305104a 0x186c32181230cbe 0x1cc41f08047004a 0xf0c3dc871107e6) (w 0x205441d86e701d6 0x14c0bc896d0ff6 0xdbc19440538012 0x1d6c1868a7306d6)) (q (w 0x9432f868f00a6 0x20ec37380eb07c2 0x1fec1f980470f72 0x1cc400483c302f2) (w 0x22640e44053902a 0x149c2a44175859a 0x32c52486e882f3 0x171c2d682611012))) (q (q (w 0x99c02982350012 0x67c22b8700833f 0x99c1e189f10de6 0x67e029800908d6) (w 0x3342ad84ad0d11 0x221444183e1046e 0x14c1e185ad09d6 0x1ee4179847108de)) (q (w 0x67c38e88050012 0xaea004c00908d6 0x1fea0cfc65d0cf6 0xf844f880091262) (w 0x612004c0530786 0x1cfa029c23f03a6 0x1be211bc009102a 0x8dc1e1883d13e2)))) (q (q (q (w 0x17ec26d40098012 0xc361818348846f 0xca625f837f006d 0x2a6a1c1c317031a) (w 0x10bc3fd44ad8426 0x198e1038148885f 0x217a347c46314c5 0x96c3a2475b8312)) (q (w 0x1c2a3dcc00904d2 0x23c2385c1c9111a 0xa8438547fb8a3e 0x205630d8a8a8e17) (w 0x1522412c94902f1 0xc841fc483d839a 0x141454a489988d2 0x111422a801491e3))) (q (q (w 0xaae155872e9263 0x16a2499c5330bf9 0x29822d4c5910c0a 0x24f24a5c52f0b32) (w 0x12e24afc44308a6 0x22944e642398472 0x82c0bc4963852a 0x52c10385fc92fb)) (q (w 0x63418b84be9383 0x27f602d811e93c7 0xf8a524c03f09a1 0x1adc28644b18962) (w 0x1ade0a989e08a1b 0x293e00482670dfd 0x27323f3c7e7092d 0xb4c12b4a6389fa))))) (q (q (q (q (w 0x299e0d188eb05a7 0x29b619183211501 0x612399c1570e65 0x29ce11f82410526) (w 0x1ee652788bd0f71 0x462527c5a114cd 0x147451e4a678196 0x29e61d4849a94ef)) (q (w 0x4ba53ec21313b9 0x15b405e4a8183a6 0x2a3621588569517 0x2a46076832311b9) (w 0x9a454ac2650e25 0x2a661348722952f 0x1c4a54dc8b70391 0x3bc2604a9d84d2))) (q (q (w 0x1302077c5830976 0x1a6254fc3170326 0xf0c1f087e702e6 0x1eec27487b282e7) (w 0x2ab629884da8fcf 0x2ade18b818d1445 0x211a11bc23709b9 0x6a454d4ab9865a)) (q (w 0x237a54dc5a104ae 0x9843934abd8a9e 0x9841e186809583 0x1f0a563c81904b2) (w 0x1d723e4c7c909ce 0x2a5c3af800909d2 0x72407d8aac9593 0xc3c43d4aad8b32)))) (q (q (q (w 0x15ec1ec892510f7 0x2b1c56442338466 0x8c404a82569593 0xc7c19a82050d4a) (w 0x290c54788eb0b42 0x1d5c55b85d710e2 0x243ae871309ce 0x8cc35240958ebe)) (q (w 0x166447c89ff155a 0x1d6c04a87630b72 0x1c4c3ab84a9156e 0x1d542c1875d09ce) (w 0x2b1c3af80091592 0xb3454d4095952e 0x26dc0ec84bc8467 0x2a5e1db809e91d7))) (q (q (w 0x22f454dc26b0dc9 0x2b3e22b871c9593 0x29c04f81fd043d 0x87e244807e83fb) (w 0xb4a564cac90e21 0x177c2a542d38352 0x2b4e105899a95a3 0x1ca256ac53102ed)) (q (w 0x16841694ad79592 0x2ec21f83da85a7 0xa26117887f0512 0x29aa21fc41b11c5) (w 0x167c4b748e3890a 0x29ae2bf885692df 0x1e0254fc58b153d 0x139c481478185ee))))))) (q (q (q (q (q (q (w 0x24d62ce89349207 0xe0a4d0c59f1341 0xbcc344438380e6 0x23c627688f08d13) (w 0x29b2559c4ed1565 0x97c5644a6d85ea 0x15f43048a8c9593 0x20ae41586e4951b)) (q (w 0x1cb2564c2691591 0x4d40a64ad98b52 0x2b2445e86fe826b 0x95c15a85e695b7) (w 0x2b7642385770a3a 0x2b6e5648adb0e89 0x15ce2b3857304ad 0x2b5e56d826715ad))) (q (q (w 0x2b5c12d8ac90e51 0x7242de82889593 0xb4c528886d059a 0x21b611485870952) (w 0x5d2528c1d70a91 0x3a0bac2cd11fe 0x242247fc3b9076a 0x51a56bc4910a5e)) (q (w 0x12044e74adb8256 0xa2456a81c895c3 0x24ca571c2cf0952 0x2a5a16cc49105b2) (w 0x14bc4e54933811e 0xcb456b49cb8952 0x10be235842e952f 0x40408382fd09b9)))) (q (q (q (w 0x2a7c2d0886d04a6 0x276c4f287210952 0x16941ee83eb04ee 0x2b24004809505b6) (w 0x2b5e16e88a490db 0xf0c1fa804702e5 0x5ce1e1846b10ee 0x217c25d844b1259)) (q (w 0x160c1528ae30a2a 0x27fc56a85b90952 0x12a443d83dd07d6 0x279439089db0b06) (w 0x2b3a42fcac90012 0x1bac388872d02e6 0x21b412e885f021e 0x5ce564800913ca))) (q (q (w 0x9762c185d31101 0xc7c0748add09b9 0x11ac2d0887707ea 0x217e12d874c8dd7) (w 0x1dbc3e4486d8196 0x202443688408edf 0x99c564800902e6 0x8bc55647c982e6)) (q (w 0xe6c541486d8aee 0x205243bca43151e 0x324497873f0e62 0x21dc0aa80ed0196) (w 0xc7c3bc83f30152 0x1f240b983c31486 0x1bda04ac183012a 0x139c04a873d0196))))) (q (q (q (q (w 0x244048183149a 0x99c0b940959592 0x1d0c273873c8153 0x25605480948307) (w 0x2a60dc828d0989 0x5ca04ac4570129 0x90204ac09504b6 0x6041b34173844a)) (q (w 0x18720dcc5c30486 0xd9e189888b0ba6 0xcd4083806500b1 0x117438c40598356) (w 0x126a30ec0950ba7 0x2b4c17446e38dc6 0x52a3e4c2b705ca 0xe4c0524815811e))) (q (q (w 0x1e6a43bc08f0296 0x19f2440c09504d2 0x19f610581c18382 0x220630e845d1101) (w 0x21943cf88c112a9 0x2543c7874f02aa 0x84415b492d88ba 0x293622c893c92ab)) (q (w 0x6d410d8a550da5 0x8bc1208aad02f6 0x1e6417882210aee 0x3a402d845d0346) (w 0x8860aa8119023e 0x884541c45d0f1d 0xcd43624221812a 0x2ab452a86cd00da)))) (q (q (q (w 0x15dc11782310da2 0x2b2639c87430346 0x2b4e254818d10b9 0x55444e8ac905e1) (w 0x169430882210e72 0x1874440892d0346 0x211c2b088be8443 0x1ffc2f082b50a3a)) (q (w 0x168423586eb0aa2 0x1ffe22e874e8dd7 0x1b42110c221012a 0x882440c30105fa) (w 0x2554175422188ae 0x984110489d85ca 0x7c25c42218c3a 0x22740db899a8973))) (q (q (w 0x68c37541b78f92 0x1f26111823e8dd7 0x25445fc45d0ddd 0x1b12110c221125b) (w 0x734175495581b2 0x522564c2930486 0x164c445418b8316 0x54410982ea9117)) (q (w 0x117422b878e95bb 0x2b963758ae3812a 0x9da573c15505c9 0xbdc1f94ae595ca) (w 0x15d436842f785ea 0x98438c4ae9866a 0x2b96572809508ba 0x2b92575c6eb0e21)))))) (q (q (q (q (q (w 0x9c230ec61d04d2 0xbb60b782ed10b2 0x262572c2690e21 0x84c1d88733010e) (w 0xcb41db83a4810f 0x16dc231852f011e 0x10422f844b07f2 0x47435b86d30c2a)) (q (w 0x2660aa80950eca 0xcd417e806d0da5 0x18cc3688aad010e 0x18642bb822f0462) (w 0x3a4076811305e2 0x68c3a781550132 0x1d9406080c704c2 0x2543cf8719012a))) (q (q (w 0x187404a845d0f32 0x28f2043cae30442 0x116449e852f0922 0x16e404a8735088e) (w 0x26630e80870e92 0x27a089c4471499 0xfd2016c031005a 0x8be23782218792)) (q (w 0x1b2a04cc0991259 0x22404f43f58426 0xdc41ca80128c3b 0x86010818486e3) (w 0x111e22384590d85 0x252a319c01305fd 0xdbc18544818902 0x87e248821e8617)))) (q (q (q (w 0xaaa28cca870a31 0x10a450142ab8562 0x24a4480869c8da3 0xeec439490182ba) (w 0x18d60d48634925b 0xf32371c46b0dc5 0x24221e6c5e103f2 0xedc03f41ff83fe)) (q (w 0x147c538494b8776 0xc4c214834e949b 0x13b4277874a94e3 0x31c06082b28e97) (w 0x2b8e1898348950f 0xfb62aa83ed0999 0x12e2319c00f0c65 0x127225cc8c90302))) (q (q (w 0x1bf2464c4651172 0x1d52576c6f709ce 0xbfa577c75709ca 0x139c3ab4af1801e) (w 0x13a43aa4af38eba 0x5a43894af58eba 0x2be62ab868695ef 0x2bee076832307f1)) (q (w 0x1dfa532c3cb14c9 0x88c054477f9242 0x135c1cd85368153 0x15c42b984110406) (w 0x135e2ce85f70bf2 0x101a29bc0ff0e19 0x1c8a57ec47d0836 0x1e9c3e887c51186))))) (q (q (q (q (w 0xcc420d83448f8b 0xc0c3e8874b074e 0xcc44b34aff9312 0x1d2c1d383b10dba) (w 0xc0c57f87b70fba 0x1f143d387231312 0x13a43ee46dd8fa2 0x1b743e28a990fc2)) (q (w 0x29fc2f6888a8dbb 0x1a623a5c58112a2 0x133c024832709ea 0xd543ee84e7099a) (w 0x1f8427884ef037a 0x1d620dec6dd1532 0x15aa1aac73f139a 0x42c20444f18216))) (q (q (w 0x1b762b1840689eb 0x1cf23acc86107c1 0x15a443547c58662 0x180448c47d18aba) (w 0x218612984da8fbb 0x1cda4b3c4e70f31 0x1a8a4c4c735012a 0x1c6253fc45d012a)) (q (w 0x26da54cc261089e 0x1c6a0efc4bd03be 0x98454c8aff812a 0x2c0608584109533) (w 0x2c0e13082db15ed 0x1fc20d847b139d 0x110c3058b0308a6 0x273e54c847b84c2)))) (q (q (q (w 0x16da54ccaff0e31 0x298257fc6b5012a 0x157436e4a618b36 0x2bf62cd8afc8dbb) (w 0x179a487c567121d 0x2442581c46d0a4a 0xbea488c52f066e 0x462582c10d020a)) (q (w 0x1faa00dc11d0036 0x17c429c47eb92ae 0x47c01e89608be3 0xb024abc9c90232) (w 0xb0632e867b0e0a 0xf8401e801f0f01 0x258608c811f07ca 0x47401f804109a1))) (q (q (w 0x15e420349c992e2 0xbfc203456d8ada 0x243a84b0785fa 0x199c35d85109613) (w 0x1aee1d6890c8a23 0x165e302859711d1 0x12fa474c4631041 0x8fc0bd855314c6)) (q (w 0x2a0a486c2950486 0x121449e4a63812a 0x11744c444858916 0x204e40984729313) (w 0x1742530c47d14c1 0xe8c52b4a838966 0x52c1cec59b073a 0xf1e1e383e094af)))))))) (q (q (q (q (q (q (q (w 0x852585c6790535 0x1332586c65d0cd6 0x23ca4e1c4cf1386 0x16a42fd416982d2) (w 0x164c2bf88e109b6 0x2c3e08582f091e7 0x5d2588c03f0235 0x3e44274b138216)) (q (w 0x108c523441f883e 0x103423f86c302aa 0xbf41b2810b0822 0x168c17f835d06c2) (w 0x2c562478410909f 0x1c1e2038707068d 0x2c02283c4e70a0d 0x168c17f82fd08c6))) (q (q (w 0x11fc24c86c29603 0xd94580810b0822 0xbfc1ae836105fa 0x1882427c5a3109e) (w 0x14e2061c0c30192 0x2c0626e84d90406 0x270a20bc41713a5 0x1a724e9c69f0d2a)) (q (w 0xd84427892504c2 0x249258bc35d06ca 0x21ac4bd4b1984ea 0x42c4c04b1b89d2) (w 0x47402d8706963b 0x21aa383c40d01d2 0x27f41a44b1f8afe 0x27f600b83bf02a6)))) (q (q (q (w 0x19ac10a82c10579 0x15344ba81f10cba 0x1dc1a483a70a8e 0xbec34189fd0126) (w 0x2b34361869d05fa 0x29fc35584ff09d2 0xd741b08b170d6a 0x8ec049c78506ca)) (q (w 0x13a4355893911ee 0x10a43c286c114fe 0x2c5c35a8427084a 0xb061ae836106ca) (w 0x24c4928273148d 0x1df42e889af0476 0x1aac27484ff08a2 0x16242c287850d42))) (q (q (w 0xd741b083650b02 0x1dc1df40938d3a 0xbf417d83450696 0x114434e835d06c2) (w 0x25ec53f886a8b0b 0xc0404985850582 0xd9458b86b505f6 0x1ee2049c35d06c2)) (q (w 0x25ec58f87850a0e 0x1a7417e82fb0602 0x24c57f86b50d46 0xd841ae8365162e) (w 0x1ee42c78b1a8583 0x1ad417d83010f0a 0xd9458b8aff0d46 0x2c62180c36106ba))))) (q (q (q (q (w 0xc0421686c1114e 0x1a7411a82c10956 0x24c57f86ab0d46 0xd841ae8365162e) (w 0xbf428380088583 0xd841b28b170d6a 0x24c351869d06ba 0x1a9414a8adc8603)) (q (w 0x1dc13a86c1002e 0xc04253834b00f2 0x24c57f86ab0582 0x2c5c17e82fb0d3a) (w 0x5e1ae836106ca 0x1a7400b825b0d89 0x1e60608618802f 0x24e252868704dd))) (q (q (w 0xa0437681cd1551 0x1c04982eb05ca 0x2aa2003c4a50006 0x26fa049c27f0006) (w 0x12da137c4a50d0e 0x9bc14e80930b92 0x10cc003827f1542 0x304055855b0d5a)) (q (w 0x5a003c4a50232 0x54049c9a3001e 0x1872055c3b91256 0xcb418e427580ca) (w 0xd401984168583 0xe7c2044033879e 0x112400742fb8736 0x744175430188b6)))) (q (q (q (w 0x12a436341d783ae 0xd8623c8a3286bb 0x90a1b2c57f1445 0x1b1220bc1cf039a) (w 0x3d4206443380ce 0x129e03b86cc88f3 0x141e46a832b001d 0x3ea2c2c3b70d99)) (q (w 0x1d6c40e86c510fa 0x12a455b81a50b3e 0x1d3438881830b06 0xd6c1ca82c081f7) (w 0x24f20d2c4d91602 0xb0621b839306e6 0x237a06dc0db0241 0x1a54338899f0b66))) (q (q (w 0x212c12b458f8d26 0x133c266819b063e 0x24bc4b289d28b93 0x121c283840c8c33) (w 0x42c1e7845912a6 0x4240818b068c3b 0x26b436246718ee2 0x162425184ba8d07)) (q (w 0x1c42350c6870626 0x7344fa46a384c2 0xbfa352c5031206 0x138c4b4405180a2) (w 0x248c39e46ab89fe 0x1d12356c31f0662 0x160444546c39142 0x11de1d484768b03)))))) (q (q (q (q (q (w 0x1b32376c58f1385 0x4a409e477182a6 0x1ee60a9811e8efb 0x1042425c4851015) (w 0x2aaa43ec10b0b46 0x222e0a986e70846 0xedc39c86cd093a 0x262416083a7076a)) (q (w 0x168c4ec48a18722 0x2284225893c91ab 0x57c0a348a186e6 0x26f439c492b8216) (w 0x1b9c0aa87d29273 0x1f4e38887391272 0x60a46ac42311a9 0x2ac439b80f90e1a))) (q (q (w 0x10e43e98739074e 0x1c36450837308c2 0x108c4e383310305 0x22841b984610fa6) (w 0x12fa49cc70d0e92 0x2fc181813d1452 0xf841ef80830312 0x283c2f9820510de)) (q (w 0x5ac2cc82730c26 0xefc38881830e9a 0x1d2449c87370786 0x10ec21e87d30e1a) (w 0xdcc160846106c6 0x5ae39a88a10b4a 0x9ce1da84451279 0x24f20b5c16b06e6)))) (q (q (q (w 0x24f21dfc3b5087e 0x12a443544bf876a 0x60c3a683130b12 0x5ae450837302d6) (w 0x157c2b8880f01e5 0x166416585fd0296 0x37c24b846b0e92 0x55c373872f1022)) (q (w 0x1b3424e814f02a6 0xe5c1da83b70e72 0xdcc1d3893d072a 0xb044a8873707ba) (w 0x10e443e40f38892 0x228423082c10662 0x1cd40048737077e 0x3ce1b9816b01e6))) (q (q (w 0x1d0a2f9c19d0e5d 0x13f425d873b09fe 0x1d242ae85691106 0x3e4211884b1466) (w 0xb04283833d0872 0x2aac450874706e6 0x17f219ec2c10846 0x166c16584398cc6)) (q (w 0x26d415a892a8cc7 0x10ec21e86630e92 0x53c36683b7127a 0xe9c24e85f30d6e) (w 0xcf437383730582 0x1cf445087470e86 0x9cc39c40f381e6 0x200a079c37301e6))))) (q (q (q (q (w 0x54c2c24273900e 0xb2c0a580f70dce 0x24f424e8397029e 0xe9c22884490e72) (w 0x2439a83730582 0x1cbc0b580f30e6e 0x11241db893c8583 0xdcc1d388790d9a)) (q (w 0x3cc39b80090e6a 0x1ce2160c2c102d6 0x1cd4160833d88a2 0x5ac07987370012) (w 0x1d24558833c8583 0x1cdc00487350582 0x3ce1d3816b01e6 0xdcc25f84450e71))) (q (q (w 0xe44139416b8e72 0x5544de4273872a 0x3cc361872f02d6 0x5ae079874510b6) (w 0x280c1898575163d 0x147c1ab42c1884e 0xd5e2318aaa867b 0x24f21cbc3790691)) (q (w 0x1b1221dc487091a 0x3ec4c444bf8206 0x97207dcae50e8a 0x21f212ec5550946) (w 0x9434445858782 0x14744b787168cc7 0x24bc48b89148d87 0x1cc41d8843b1116)))) (q (q (q (w 0x1b0c3a184ab01f6 0xd12386c5c71312 0x105422c83130a0e 0x19408180168fa7) (w 0x26241a689ad0812 0x2d42bb80bc9007 0x28140778103024e 0x1bc03b8065002e)) (q (w 0x9c40a440b58686 0x2d404f81390106 0x1b34401816f011e 0x24f428383810e1a) (w 0x27e3a1898908be 0x2f61ef866307c1 0xeb41d485510b66 0x27c23184970bc2))) (q (q (w 0x1d0c255873f0d86 0x27e4c487d30e6a 0x27c077c91b0e91 0x5ac39789890896) (w 0x106c3058168813f 0x26240b5809f0e72 0x118c27a409f8e5e 0x18642aa80bc8687)) (q (w 0x3e40b140bd925e 0x153c4b980bc82c7 0xf7a05ec9170c32 0x1b340ae80b5061a) (w 0xe541d1870d0b0a 0x2c0443d8381091a 0x167c198896f0952 0x1cc42eb80bd0e7a))))))) (q (q (q (q (q (q (w 0x160c25583eb0e7e 0x108c373815501f6 0x105439a8743013e 0x2d64c4841b0e72) (w 0xf5447182550af5 0x14bc43d830d927a 0xcc44b784a909ba 0x16e44c4859b0b06)) (q (w 0x166c2c1830c8b0b 0x1042186c9890b72 0xbfa12ac57904aa 0x68405084c10062) (w 0x9dc0d881af0366 0x22c0d64031840e 0x24d41d281c30eb6 0x15ec1eb80310b72))) (q (q (w 0x16e42cd858304aa 0x134c18f830d076e 0x295436682db0336 0x3ec211841b0e72) (w 0x161439e8743013e 0x26242c1887b090a 0xc605a874915ca 0xb3a045c10b1311)) (q (w 0x15e451d82770eb6 0x27c16d808b0822 0x21ec242859b0846 0x1d2457289890b06) (w 0x26c2018c031016a 0xc7c19584cd04ba 0x160c43d84850062 0x166c07d84150e6a)))) (q (q (q (w 0x161439e85b91312 0x21f2018c0b50e92 0x128c266831f091e 0x1cf407d89890aea) (w 0xc405a87490b0a 0x2a9c2a185f28063 0x117c24285fd056a 0x1b0c3a4859b0b72)) (q (w 0x1ce437380310a3a 0xb6c4c4841b0846 0x17f2018c743013e 0x150c17482b51182) (w 0x1ce42dc859b093a 0x1474361874914c2 0x2d63a1809f1312 0x3e422f85070811))) (q (q (w 0x554373848f0896 0x298439c8031016a 0x262428e86c30e92 0x247c08940b5813e) (w 0x6860188989079e 0x112c0d8c45f1279 0x6ce0188989123e 0x141c1a3806f00a1)) (q (w 0xf7c181845f090a 0x112c0d983c107ae 0x1cd4018898901e6 0x27c0d08a550d9a) (w 0x14657287450e86 0x1554203831f0999 0x14423a41a18782 0x12a410184dc80a3))))) (q (q (q (q (w 0x14d429c859f0662 0x231c55286cc8367 0x27c3a1898906ae 0x125446f42038062) (w 0x2f416f854b0a9e 0x1cf439a833d099a 0xc7c19583310226 0x26241f5873f0e62)) (q (w 0x1d0c04f84ab01f6 0x2f60288749016a 0x1ce405e816b0405 0x12641a189888227) (w 0x2f408986e702aa 0x27e018809f0e72 0x42c2e487c50811 0xad42a7847f0b46))) (q (q (w 0x260a05ec5e70bc2 0x66c2d1810b130a 0x1cf419e84d3056a 0x118c27a831f0662) (w 0x1443a4809f017a 0x26243a18031016a 0x13d44c4403181f6 0x7940ee82be80a3)) (q (w 0x3cc0ae8b13127a 0x29542ea86cd06fa 0x112c43e85710ac6 0xa2c57287451312) (w 0x554497899d113a 0x108c39c86110dce 0x1cfc39880510836 0x2b942eb82db1312)))) (q (q (q (w 0x1cec4c486ad08c6 0x1ab44c4409f8062 0x5a05ac0310e76 0x231c0d586cd1366) (w 0x10ec39e85791306 0x23942e4840d0e72 0x168c211841f00a2 0x42c2f0854f056a)) (q (w 0x27c07d80b50bce 0x15d458040bd9312 0x168c028840d091a 0x26242eb80b50216) (w 0x1a6c550889c80a3 0x126c45c83a90cce 0x14420d873902aa 0x1cc44c087350402))) (q (q (w 0xae44b6873b0e7e 0x17842d985510a9e 0xc407d85e70216 0x2f43738989013e) (w 0x126024862880a3 0x1cf44fb84cd0d4a 0x25b415c854f00a2 0x3ec39f85e70bc2)) (q (w 0x2b943a280310e76 0x15d45004051813e 0x27c4438738817b 0x2f4206409f8dce) (w 0x167c28e809f0836 0x262402887170662 0x1464c4810b1072 0x106c30083bd1421)))))) (q (q (q (q (q (w 0x5540a886cd0e72 0x280439e409f9312 0x152425184a50a3a 0x6c205ec5031542) (w 0x238c24785fd0a5e 0xba415a859b0662 0x1443a485b90116 0x9bc14e41139312)) (q (w 0x9ec05e81130e7a 0x1cec39f82e905d6 0x171c07d80311312 0x105422c884a817b) (w 0x6d2089c989079e 0xb240cd853f1546 0xcc439e84a509a2 0x3ec2428411063e))) (q (q (w 0x1d242cd80310e76 0x824045898900a2 0x84c366871100ee 0xc1c29f89688363) (w 0x156c1e287810c32 0x272414e827f04fa 0x1cfc39884a512ca 0x1cd439d898907d6)) (q (w 0x1443a4808b0226 0x2b943a280fb0062 0x2f410582110b8e 0x79619883968227) (w 0x44c39c847d0fb9 0xeec0f2873d0403 0x26240d8835b06d2 0x1c4403b80510e92)))) (q (q (q (w 0x79605e82130d9a 0x1d244c484c70401 0x8061b4835b00a2 0x2ba41a4831105fd) (w 0xeec100873d0662 0x84c366871100ee 0x26240f283d7017a 0x44c488873c8403)) (q (w 0x24f42b58739125e 0x7942ba83d50402 0x1443a4808b1312 0x20c099862e8227) (w 0x14cc05080a5054a 0xf5449e83b7073a 0x12140d885fd0af2 0x82404585b90b36))) (q (q (w 0x84c366871100ee 0x28602887491312 0xeec03b80851165 0x44c17282b50142) (w 0x82410986cd0e22 0x1c44ef40a1817a 0x278406986cc817b 0x10241eb8333017a)) (q (w 0x2624211859b0816 0x1b9c02887490116 0x123c3a440a18142 0x2864c480a100a2) (w 0x28439c856b12bd 0x5a050c08b1312 0x103c1eb80bd01b6 0x27c3738423101a))))) (q (q (q (q (w 0x1d2404580a1029e 0xf82028c98900a2 0xf0405e8121017e 0x26241e7873507ae) (w 0x9d417f408b829e 0x10ec04283bb1366 0x246c3a486ad0812 0x22c37381530d9a)) (q (w 0x14439780310e76 0x22e0a7898907ae 0x4a4138886910b1 0xedc04781450296) (w 0x1b3422f893d013f 0x22c1fe83fb1116 0x26241ea80510e5e 0x204499408b829e))) (q (q (w 0x5c49e806f0143 0xf541eb810908be 0x100444586cd029e 0x22e4c4808b0806) (w 0x26241a183ff013d 0x24f428384630e5e 0x1b3424c816f08be 0x1cbc1ea849d0762)) (q (w 0x22e4c480510116 0x106c305816b02d1 0x1cbc4c4808b0e72 0x11ec4c4408b80a2) (w 0x186204fc0510e5e 0x10ec2044113922e 0x5bc016413381f2 0x224c366806f068e)))) (q (q (q (w 0x101c00b83930742 0x168c4c988e50686 0x27c39c80510e5e 0x22c4c4893d0a0e) (w 0xbb428c85d4805b 0xedc04786dd0ace 0xaac366843b1356 0x144397803102a6)) (q (w 0x24f404f87390116 0xb40a789890a0e 0xb409986e6805b 0xb622589890a0e) (w 0xc439d86ad01dd 0x3be4c480510e5e 0x1bb41d4846d092d 0x129448d87490e2e))) (q (q (w 0xfac39f87310e7a 0x3ec1b480510e5e 0x262401680310e76 0x1c1a099c09f0e72) (w 0x5c18889b30ee2 0x20fc07c81030dce 0x27c39c802d01de 0x22c099881f0b3e)) (q (w 0x2d43a4402d9312 0x144397802d0c06 0x2d622f843a805b 0x42c01689890812) (w 0x16d4586402d9312 0x2aec0a9854b03ea 0x1aec37681130752 0x1d2438b86a5099e)))))))))) (q (q (w 0xfac39f87311236 0x108c37380510e5e 0x1ce439e84a51312 0xc439d80fb013e) (w 0xc60168ae50e8a 0x24f205ac0b51311 0x4a40a4845f011e 0x1cbc10e886904e2)) (w 0x1b34028814f016a 0x27c39c844b02a6 0x262401684230dce 0x1df)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14563614787),(3,141574580498314734954767695205386313449491),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496881),(13,17593863946245),(16,1315106069726666765),(22,1139529465061056564),(24,1139537161642450996),(25,1121514519010779269),(36,3911029531088892821543),(39,1108012517093875847),(40,1139509669355069492),(41,88255274419400942188396548),(43,131404995559591),(44,15503335559),(53,936832844864536709),(54,779215655408902277),(60,118779396986059571631013892),(61,534852968419571580972435554436),(63,119860593524904),(67,76473081297118850762317849),(69,1139526716281987124),(70,6494042131851214160008),(73,981897982155833478),(74,16979255381),(76,1139537711398584407),(79,1139534412863381556),(80,932333093527814277),(84,30225580753349873957486598),(85,123709689569486),(90,139103187664948),(94,116008745582729),(97,14942245541958624911366),(98,3689691126249694732292),(103,15033172032),(105,65289336752464527927345286),(106,125908376821907),(109,7969714099905612546181),(115,118211795656837),(119,9334863246544322592801),(121,114911045689396),(137,172882219972604732501983094768179245236256),(151,37480611406061045989883948),(154,999903581686644878),(159,7674638251220450508936),(160,62870046276205269243494536),(177,972895727280881809),(185,29139474219027),(186,999893686014886033),(187,130857387729071),(188,4685981960860726591535),(193,1035926878462746676),(194,1315106069726666756),(197,8191210148325296963726),(206,53331683188761),(207,3910998008641085620268),(208,609133602681357481412095959123),(210,628947897418302186371164045510),(217,1144045712361316558),(219,122106193763037305243082784),(220,2150185501824687082370019671310342),(222,876630),(223,17046683712),(224,4649056922773817245740),(228,12483674284),(235,59927746158624),(239,73753182891143742128193677),(250,508963937866604583),(254,515041091128496350622567727240),(255,8191286722713437462673),(259,16040902799),(263,292766964148019217),(271,140202699489448),(272,51683154124822),(275,14647120165776485146642),(278,14429888659),(279,69825095983126),(281,9224412471734738190486),(283,9372054001961546399910),(284,31435797993673398306627605),(310,68723503702052),(311,3837386693622905561120),(312,12953575596),(313,77380661294731738014687439),(314,936836693155217543),(322,9076897086833086128283),(323,563017031214342189),(324,5071206585475893846513996392792251),(336,12685058222),(338,16980091054),(340,12953559214),(341,139100905013300),(345,1842008532686258180),(347,14905541226988472623148),(350,4612122903329531928601),(352,9298280535365206507668),(356,495453140528439366),(358,1564844),(359,17114325164),(360,9445881505701604622486),(361,127005539819670),(362,1040450275138142343),(364,1148555360443424943),(369,562985691710398512),(371,454899300049502253),(376,140199679279254),(379,6308945987),(381,1076479072627450006),(382,109411205955716),(383,116008275722372),(384,14295875717),(388,1459221260487196741),(389,1459226208289464324),(398,8412688191693260423366),(402,1468229559387799623),(403,1468220762757849094),(404,76170776127303093832450181),(425,10847153946334090280966),(426,7084360440965059412075),(428,15053020595190753755202),(430,127008962560166),(432,9076811514592278274198),(434,1121523316177797284),(435,76473745677193666778382549),(440,1076480171736342663),(447,16913375373),(449,1135033011521355909),(453,436900842579353621),(454,8449491560012731351093),(455,3318039),(459,114362968227976),(479,69823768085966836678950964),(483,5704417299),(486,906210496653181138927253831743),(493,981902380739747986),(502,4058752127208572772435),(506,756683909819277361),(516,999917878962077846),(521,123709958054101),(523,29140346839060),(524,140202162692249),(535,4685909891720541315093),(536,52232909922324),(537,6641516997551970091060),(540,631424986976103888759909777562),(541,1004420928095289396),(543,127008694296791),(547,1139533865322922080),(571,20937633108370245921905885530626293826),(572,74356907868128918665109651),(573,139103322169537),(576,1148557008704381135),(595,810740850853576720),(598,4169459613798484156433),(599,4501496501875354517541),(600,3726688205987186515988),(604,31435797993665150559920133),(607,7932910682650155450420),(610,247607957346947703477347958790),(618,7969952820925654245509),(619,9445881505704490549398),(623,130857387614374),(624,108307734503444),(629,563017029469773901),(632,15101255887),(635,752161617890566214),(636,554003234286264358),(637,4685981958661636603942),(643,119861197504711),(644,68726255427661),(646,277331515939669825596911108140),(647,1639378441399312433),(648,307042076882518952194490089516),(653,138554371571884),(662,127008962683044),(667,127008023134361),(668,139654017433774),(674,1121518367436087446),(688,130857387319462),(693,123709488226454),(694,999917878962077875),(697,138001461330070),(704,140754200355029),(711,6632662411320140293001569326694466),(715,140204511797473),(724,1148554810553540824),(731,981901280825409620),(733,76473634987712128990462130),(737,454899300049461268),(738,1144052860663316666),(745,16979918932),(757,77682892848727232232439986),(760,1076482920314036398),(761,7084360425569077592089),(762,68727664943181),(764,1153061708313116862),(765,139654017376430),(778,2435051291319650533380),(779,999903581619536019),(781,1787965337157812228),(782,1139545960152228053),(783,1751958533056086060),(784,1823994134176776196),(785,1153060608666992819),(786,7748447747163028619411),(787,4612194982366664106052),(789,3252489),(790,3318025),(792,3285261),(793,981900731069595794),(794,140203236311215),(795,3350805),(797,3252503),(798,9298190461723391656069),(799,1842007436194955310),(800,3350807),(803,3318043),(806,3219749),(807,3252517),(809,3350821),(811,1148557009912447198),(813,3350823),(814,1769972931565568044),(815,15089819494548301324294),(816,1783483730447679532),(817,32040223973969267557703701),(818,1819512527466643500),(819,1842030525603495980),(823,14352044320389790793794),(824,9076838537839309938820),(825,14794766178158820032578),(828,3350845),(830,311995045965322454789477769260),(832,810740297608347673),(833,65289668996536330672455732),(834,68726725025851),(835,468430992672546863),(836,32040223973969267557703684),(837,3285317),(838,3318085),(839,1153061709118619743),(840,3187015),(842,3252551),(843,3318087),(845,14942340130748496445506),(846,92368775725188),(847,14610298737421724516418),(848,71335072925372782429593647),(849,12953485364),(851,1108012517094375559),(853,563012082741321796),(856,80273342496880),(858,981902380337037398),(859,62128916733969),(861,4169459613798752854093),(862,572024230469156911),(864,684627416702812184),(866,810728206269186100),(867,127008761233574),(872,1031441426750316692),(881,572010484829118496),(885,1040424431178752087),(886,1416251146015577968656245512340924377781076034),(893,508963938873499696),(898,572010484829003801),(900,1067471872701530248),(901,140199880671404),(903,468430992873914404),(907,1035926878865449012),(914,508942496181723153),(921,508960088569397265),(928,17114833121),(933,1148554809681043669),(934,1026919679208005684),(940,46733271146516),(947,1144039658134380649),(949,1135032458745421929),(951,126459139006569),(953,92369245626500),(955,1747442840008957956),(956,47834460635158),(957,1012666085185398941849200246788),(958,846779545021481100),(959,69825968529475),(960,32039670540121858879045636),(962,1116972980930379896),(964,382843355748802580),(971,8818579617206003564694),(980,67793163366038864226610669230240669762),(988,436862909092601864),(995,123315119627687931564097602),(996,32989308690452),(999,1148557009912316094),(1000,1135042911152996548),(1007,855786744276238478),(1009,572025878461669447),(1011,1026943868463816800),(1013,14610384314609864917024),(1020,69827377741886),(1021,4686026999605779816518),(1022,6510207008),(1023,139101106503744),(1024,382838957635182617),(1026,15100870780),(1028,5839167508),(1029,9408839395470833500310),(1033,262472306053458114634320543810),(1034,8191286718314249896081),(1035,10201071640),(1036,524312),(1037,1017919075747807296),(1038,1108012517094514854),(1039,1040450275608510614),(1040,69827377872990),(1041,69826371108947),(1042,4686022496006420889647),(1043,69827377872958),(1044,122060287959175),(1045,11274715160),(1046,262470492037476332793191841836),(1047,7305671843998910709895),(1048,972861642219094152),(1049,84122639433780),(1050,572019281996005438),(1051,136905171460322),(1053,1253428),(1054,4169459615997977010213),(1056,1026904286045216792),(1057,1745043),(1058,115458788458643),(1059,130857387475110),(1060,130857387475113),(1062,1031448024155627655),(1063,968354193227153473),(1064,69825498669118),(1065,46733808001044),(1066,9076897086833690296498),(1067,1153058410180960472),(1068,7674638263316085088398),(1070,1031448573777313925),(1071,1026913631894052916),(1072,1108016365720846487),(1073,999890936833163406),(1074,69825498636320),(1075,572019281391763503),(1076,106115355779217),(1077,9298258017367942070468),(1078,1148544910586380457),(1080,127006479278144),(1081,8043699247229109936261),(1082,4612194982366663901220),(1083,62568921720526574835605640),(1086,122060220809414),(1087,9224471042172615540923),(1088,1040424432454123652),(1089,8523849836),(1090,8523849788),(1091,53332622712857),(1092,69825297096763),(1094,140204578291884),(1095,562985691106377760),(1096,563017031214440493),(1097,508960090515308561),(1098,5704671252),(1099,46732801245204),(1100,463924093772226582),(1101,68727664549941),(1103,68727664648261),(1105,9003042556540749848698),(1106,67623992074260),(1107,562996687028002841),(1108,7084360464604760547353),(1109,68726725189652),(1110,4612172464368527114300),(1111,68725181546556),(1112,9408947493954839863391),(1114,382835108740366361),(1115,1126004373065261234),(1116,123314603042287727034376258),(1117,1148522370530853014),(1118,47834460495897),(1119,139098422149144),(1120,14966071328),(1121,127008962699433),(1122,68723436593188),(1124,1010193228122421062614792028192),(1125,68723503702036),(1126,1144031964371361887),(1127,9224480056518695886995),(1128,68727664943205),(1129,1148555359034204353),(1130,122060220809369),(1131,136903761657952),(1132,486445941139071012),(1133,495453140528291910),(1134,4058752127208035762198),(1135,572024230469492830),(1136,1121523316177813670),(1138,118761685827731),(1139,1035944471051493460),(1140,122604070346862),(1141,73753182891143742128267432),(1142,69826371133531),(1143,5704802357),(1144,309519165997544756919495245870),(1145,616563963479828844718918582438),(1146,563017031214735420),(1147,68727060865084),(1148,1148544913941799047),(1149,9408852906269715513494),(1150,127008761372838),(1151,123709689569413),(1152,936845490791792785),(1153,4686017992406793510960),(1154,544992186539229222),(1155,864788446912512165),(1156,1071978770998018193),(1157,8275537589216073184804686313168962),(1158,8449491560009778503700),(1159,1130522268155822230),(1161,3173137230899041058820),(1163,69825498669088),(1164,77380661434351023514378446),(1165,140204712845505),(1166,10805051408),(1168,572019282063188035),(1169,572019281996062790),(1170,981897982156210240),(1171,34155991781788153232621605),(1172,936845490254913669),(1173,999917327729803418),(1174,8043721765227246788741),(1175,62128917159968),(1176,15101182099),(1178,1148555359906676908),(1179,572025879736918076),(1181,7564011843719496237196),(1182,981897982156111924),(1183,1024107),(1184,572024230267822139),(1185,972895730905170070),(1186,8389099579),(1187,9150521906049252991096),(1188,69827176046639),(1189,119860794556561),(1190,69825296998447),(1191,1098981675319459988),(1192,127008492937429),(1193,1108007568553975958),(1194,7859123705255805616180),(1195,32040260844939413886803988),(1196,1135026966690889852),(1197,8389140539),(1198,468430992672219143),(1200,32039670517602758277931028),(1201,563009331411722260),(1203,954829648503300180),(1205,8523702366),(1206,69825297129531),(1207,130857387729111),(1208,544992186538844167),(1211,108312969494662),(1212,46730922090515),(1214,4685981960860726730799),(1215,5172638446277990208748650128474302),(1216,127008023158934),(1217,1108003718585270438),(1219,10847153946333888954391),(1220,139102583685172),(1221,69826370846779),(1222,7231862348606625349765),(1223,68725181653069),(1224,9408947493957323702462),(1225,118761685926023),(1226,6107603012),(1227,1040450275608494216),(1228,468430992672694351),(1229,14905446628856040955950),(1230,122408425186410819356295234),(1231,119688342092277903713206338),(1232,8523395679381877997718),(1234,3984965149814424215629),(1235,972891882479747205),(1236,8389492827),(1237,1108004270019068111),(1238,118761216065669),(1239,68726725025845),(1240,77380661420849021262217422),(1242,572025879736934462),(1243,73753182891143742128226472),(1244,69827377897573),(1245,139654017458350),(1248,631424986976103888759909777558),(1249,98531513050719486512644174),(1250,33853944789819434383802372),(1252,299612925378856203508879925255),(1253,1148554809681158351),(1254,563017030878896181),(1255,16980385985),(1256,572025879736934494),(1258,127008090284179),(1259,563012082606809141),(1261,125355600846953),(1262,4169450606599229276177),(1265,129757741392005),(1266,92367097765991),(1267,126455112474729),(1268,1121526065091354820),(1269,11275526276),(1270,99517077823622),(1271,1121523316177813639),(1272,46734747541529),(1273,572019281391935567),(1274,508966138433806372),(1275,544996034964398118),(1276,75566940623003906559590578),(1277,9224493560170953719986),(1279,140203236540623),(1282,8449559153044570308740),(1283,1040450275608395912),(1284,1787984030600568836),(1285,129757741752484),(1286,9076770979996205965462),(1287,5172638446277990141194655717916862),(1289,8191327264457945718919),(1290,139654017573038),(1291,1153058410315161816),(1292,67623992074276),(1293,508960090515251217),(1294,15101255815),(1295,1116972981131706488),(1296,1031443076219043987),(1297,1099005318040944804),(1298,1153061706366836926),(1299,7969930297429825101957),(1301,572017632124526614),(1302,129757741613093),(1303,1040450275138723976),(1304,1108005919353659542),(1305,9076798003793396162710),(1306,454892702778163205),(1307,5839020054),(1308,69825498636355),(1309,968378385436033174),(1310,140204511707358),(1311,97311141642300),(1312,10847153946333888954374),(1313,127008962560169),(1314,69827377504309),(1315,981897982155882520),(1316,3837386691973973352455),(1317,73752924623204367514050724),(1318,572019281995980887),(1319,9371986446864402948246),(1320,4169459613796068098093),(1321,125908511531156),(1322,62128917061649),(1323,77077212323189069018562710),(1324,1004372544080191591),(1325,4686036006804967399511),(1326,572025879535558743),(1327,3468379737510098706453),(1329,139103254085719),(1330,51682885181459),(1331,382835107532316694),(1332,4169432590551519699012),(1333,1153058409308528856),(1334,262474421489161483201370275844),(1335,563012082741321764),(1336,1031441426616098952),(1337,88255274473445787856699396),(1338,2576128491667288936085707345477676),(1339,140204511576175),(1340,508960090515693600),(1341,7896165820435117408342),(1342,4169450606599229415441),(1344,37480611406061045989883941),(1345,563005483389517861),(1346,122060287959187),(1347,15089733919008555704326),(1348,4686022496006420889679),(1349,9113637413006729183379),(1350,139104932913377),(1351,130857387729065),(1352,4058752127208035393543),(1353,382835107062530056),(1354,16711483456),(1355,140203236384913),(1356,139102583947432),(1357,16711483416),(1358,16711680064),(1359,125909249466501),(1360,468429893160902701),(1363,436884902143983641),(1366,9408879933363091505321),(1367,69827377856572),(1368,69825498636368),(1369,279807395833728110513388732462),(1370,135254830145749),(1371,1099005318040723589),(1372,130857387548838),(1373,572024229798355023),(1374,572019281996046430),(1375,382838957232390169),(1376,1581168),(1377,382843355748802585),(1378,69826370871355),(1379,106108711247936),(1380,292763115857379348),(1381,15089828501747556081668),(1382,68726724976693),(1383,16979918944),(1384,38387564205351728073662512),(1385,1040457422299537541),(1386,140203236565167),(1387,4538191810746502094868),(1388,9187577550725990121598),(1389,999919526551486614),(1390,508942496047505425),(1391,2150158270771006118243477641109550),(1392,9445881507353825239200),(1393,1031441426616467592),(1394,16711581748),(1395,436884902144081945),(1397,8523206479812238172212),(1398,1035911485299957784),(1399,8486529200182671515712),(1400,8043730788922128744582),(1401,1035933475532513344),(1402,1026926276277772352),(1403,123706333732928),(1404,468430990323638319),(1405,463922444504342535),(1406,1148541614467727558),(1407,9335034403677772824780),(1408,9372054001961546662086),(1409,572019281593229374),(1410,118210721669252),(1412,7896071221203576725568),(1413,15089995133836673368108),(1415,140202162405542),(1416,175654130839355399),(1417,999917326320271505),(1418,9408947481311798935702),(1422,15503909077),(1423,9298280535366078922948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536143,get4 s2536143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c077892d1251 0x1ce40a781530d9a 0xb421186e7013e 0x10440848103002e) (w 0x22c018859f016a 0x3cc0a040ef9312 0x1b32079c081027a 0xaac0af80f30d6e)) (q (w 0x47408c805b017e 0x424081801701de 0x1cbc05a841101d2 0x27c39c808b00a2) (w 0x167c01684230dce 0x2b943a289890062 0xb64c480310662 0xc62048829097d))) (q (q (w 0x1d0a028c3d710f9 0xf342f2402d805a 0x27e0aa82ea8117 0xf7a05ac15d1625) (w 0x10ea077c0c90f02 0xccc20480f388b6 0x1d1a07dc109082a 0x20cc4184133805a)) (q (w 0x3ec07189548283 0x5a608484be828b 0x141c205843d1515 0xc54362803102d2) (w 0xc607983cf01f6 0xfa42ae810b0815 0x116c07983cf0062 0x20b414b82ba8063)))) (q (q (q (w 0x179441081f91112 0x3ce34d867f0b5a 0xc620a81450061 0x14e207dc5bf1361) (w 0x2c144c04145840a 0x31c03c4169862a 0x5ae1dd827480f3 0x57443482c30fbd)) (q (w 0xc7c27b898282df 0x42c20584090af2 0xfcc2aa89868363 0x156412041e587f2) (w 0x11743b2420187c6 0xcd435342038f0e 0xf6442a42558b42 0xb3c0a284da84bb))) (q (q (w 0x9d62d08289049e 0x95a13ec2530c49 0x16840d48177040a 0xe6c141827482ef) (w 0x12a42d086c704ae 0x15c40e2858b0452 0x9d605c83d707a6 0x130425e837b0a35)) (q (w 0xa24151824504ff 0x15c40e2858b0952 0x136a122c3d707a6 0x1684122824f04ea) (w 0x223411b42458952 0x12a411482450af6 0x7140e3858b0b42 0x9f4123827e846f))))) (q (q (q (q (w 0x15ec14285bd046e 0x12a42d081c5048a 0x92211bc58b0452 0x64425e81e301ae) (w 0x8a425481a90392 0x51206bc2370b16 0x2dc12b857b0bde 0xe6c2c582290166)) (q (w 0x12a406b84db0d8e 0x78c12440b38b42 0x2de2c58191097a 0x2dc0e4810102ed) (w 0x8a425482370166 0x2de25482548167 0x2cc05b88810d39 0x1ac2059c4a9153e))) (q (q (w 0xcec3534017802e 0xf542dd40d78b42 0x3860708036828b 0x162c0c983190985) (w 0x644157824883c7 0xd8c29c42378b16 0x8440e042458b8a 0x64452542478416)) (q (w 0x2438c424f8b16 0x2439b42758e36 0x1eb213ec7350e8a 0x171213fc79b012a) (w 0x9da0e3c5fb038e 0x1fa141c2570452 0x2ab2142c441089a 0x27e2144c56f0b82)))) (q (q (q (w 0x3bc1f2429d8b12 0x1fe40fc882081df 0xaae09481488547 0x17c2157c44f088d) (w 0x11fc2094205840a 0xbb61eb8478857f 0x260a139c48b04e5 0x124452b430d8b46)) (q (w 0xcee2768510866b 0x24aa19ec59f0ce1 0xee41df4343858a 0x5d60ae817486af) (w 0x5ca1b4c4a911e5 0x15fc1b341738182 0xe4e49f87ea86cf 0x27220d2c5930349))) (q (q (w 0x25ac079439b89ca 0xe7627387d881e7 0xefe38080cb0e8d 0x279c37280b30d01) (w 0xf0c131826113b6 0x138448643cd8012 0x2cc38843d58196 0xfa600489e713b6)) (q (w 0xa54181838d135d 0x1c4c1f483df071b 0x241e189db0e56 0x99c1f4c095079a) (w 0xe761ce87ee87fb 0x2404a876b0166 0x10061788a4e87ff 0xf0c1ff83bf07c1)))))) (q (q (q (q (q (w 0x3a420043bf812a 0xc7c36083f70462 0x12a452181a304aa 0x202405f80cb0706) (w 0x2541f483fd0786 0x2bcc1ea8aec87ef 0xff41df800907ee 0x229c42043d5879a)) (q (w 0xefc00483d515ea 0x217c1dfc3cd07fa 0x290a1e6c00907d2 0xf341f48779063e) (w 0xfde12d818287ab 0xefc1f4800907aa 0xff60d1840087ab 0x15941188ab7002d))) (q (q (w 0xfdc254825507fa 0xfa400483d501d2 0x198a1dfc3cd077e 0xf361ef83e1127e) (w 0x83a1aac4ed06a9 0x49c04943d5852e 0x11bc04543e98256 0x22e3e386bf06b2)) (q (w 0x1d421fbc1cd096d 0xff63af874f077e 0x20721ffc3170981 0x5aa200c59f0952) (w 0x11743c9416b810a 0x151a209c095081f 0x10c4409441f8676 0x10f61c487e28877)))) (q (q (q (w 0x111e1c383851041 0x134a22cc5d30e55 0xbc223ac1f303f2 0x15e42048a3d00ae) (w 0x3dc46a84230ae2 0x9a43954479891e 0x1c603880da890b 0x36e1a283790639)) (q (w 0x2c7c006835f07b5 0x141a18ec575140a 0x108c0b1448b88aa 0x12141df87f282c7) (w 0x1d84130872a897f 0x16fc09584388983 0x21a4096813c8257 0xddc4ac412d8136))) (q (q (w 0x2740a580a50912 0x232424c437790ee 0x142c5508aae8873 0x138623582a28987) (w 0x1dda276c59b1569 0x26a441644f58cde 0x1cc4d344f786d6 0xccc03a80d28a17)) (q (w 0x128c45140758812 0xd8c23040d38a9e 0x2bac3a4451186b6 0x14ce2b082568a33) (w 0xefc29ac4510e69 0x2b943a285190e72 0x150e19888488a33 0xcc43a388e91341))))) (q (q (q (q (w 0x150c28e810b005a 0x1d2428c87370346 0xd5c47286828a33 0x146438843578836) (w 0x150e15c861e8a33 0x1464118810105e1 0x15dc178455d8346 0x41c28c81a304aa)) (q (w 0xe1c077873485e3 0xc0c18a805d075e 0xdc08e85490a9a 0x54439f8119017e) (w 0xad428e853281df 0x3bc07482e90a92 0x278c39d874d09fe 0x76c0ee874302a2))) (q (q (w 0x1b40da86cd0412 0xbc4362818700e6 0x1d1c0d185a10aba 0x1d14130872f005a) (w 0x1b641d86e715ca 0x118c077c3f90e6d 0x18d449a831f0662 0x3ba0c3c5190a62)) (q (w 0x21242318405063e 0x22ec0748289126a 0x1b416781a310da 0xbc09f40ef8a32) (w 0x84c1d381b50d9a 0x13fc2a485470412 0x2b9413e8ad30e76 0x84410584f6805f)))) (q (q (q (w 0x15242a384b50752 0x1cec1ab84ff0e72 0x23f446183310946 0x3bc28e8743005e) (w 0x1cfc0c381c904f2 0x1cbc01687470e62 0x22ec074828904c2 0x1b416781a310da)) (q (w 0xbe039800b0a32 0xc7c39b87790e69 0x3a452188c315a6 0xb3c0d1886d1176) (w 0x1cd209fc51900da 0x1b143bc80b9053a 0x290c47c813f063e 0x22ec07482890b42))) (q (q (w 0x1b416781a310da 0x129c0da413f8a32 0x15240cc82090426 0x1cec3a684ff005e) (w 0x68c077851d027e 0x984397802d0e8e 0x1d0c0368ae50e8a 0x213c3a6802e81df)) (q (w 0x1cdc08681051186 0xb3c43688bb01de 0x1464572874500da 0xbe130872f0346) (w 0x21fa036c5730bf9 0x184a077c1c9111a 0xbc388413f8b72 0x3fc2118074805f))))))) (q (q (q (q (q (q (w 0x133c069873a80eb 0x66c13b81af13ee 0x1c5c4da82b51476 0x1d0c41d873d05b6) (w 0xbc0c1827d0216 0x4cc57283dd0e8a 0x184a069c5790ac6 0x123c2fb89c102c2)) (q (w 0x15c4069874905ae 0x9f408585a305b6 0x60c09985c707ba 0x34e5728745005e) (w 0x202c26b841b0c25 0x3fe08582d7091e 0x102c4ce841b0e71 0x118c44885f5056e))) (q (q (w 0x1d244e885ad136a 0x4cc2e380d301fe 0x60c13e85a30216 0x1cc439f83dd0e86) (w 0x2b943a2802f0e7a 0x1c5c52e40d385b6 0x3fc29a873881ff 0xc44c487470e6e)) (q (w 0x1c421940318e6a 0x56c39a84290282 0xbc01840ff9086 0x3fc39a403181a6) (w 0x3fe37380f701a6 0x1674085848f12a5 0x17e40ae87968267 0x2b941d886130d9a)))) (q (q (q (w 0xb42f987430e72 0x1d2416b82db005e 0x50601880ff0e72 0x640ae816b0d89) (w 0x10e41d882b30d9a 0x126c49e88430e86 0x12442448a6515f6 0x1cc439f814108c6)) (q (w 0x4cc39b873d02aa 0x1d24017873901fe 0x50606987350062 0x1c39d838304ed) (w 0x18dc06883cb14ca 0x1cfc27384391132 0x6c08780d30e62 0xb40aa8119017e))) (q (q (w 0x1ce416d802f0e7a 0x1b143a18ae50e8a 0x50407481070202 0x34c39a81330e6e) (w 0x114407f80310e92 0x1b2003c0d30e6a 0x1334268851d0336 0xdb42e5402d8b3a)) (q (w 0x1a8c397402f892e 0xfbc2ad4007800e 0x1b62df88d28063 0x1e8a068c36301f5) (w 0x9427a40d389d2 0xb3c2488148804b 0x87413882aa81f7 0x143c140ff90d2))))) (q (q (q (q (w 0x4060b4834a800b 0x1e720a0c7fb11bd 0x27120a4c7af097e 0x1ff44ab416986de) (w 0x4c243814a8307 0x29404183b704e2 0x2240b5816f013a 0x263204ec10900ca)) (q (w 0x5c18b819300de 0x220b5c22d013a 0x105430e416f93ce 0x51c1d08142830f) (w 0x51e12c80068287 0x4360868105002d 0x1bc20ccc3bf0e31 0x225a0d7c6ef077e))) (q (q (w 0xc0c51641db8196 0xefc2db427989fa 0x15c03d427d8d6a 0xd8428340578356) (w 0x168c20d810511ca 0xa26566882c80f7 0x2abc14ec1d50485 0x10bc40442f18532)) (q (w 0xdbe283841086af 0x1e821c1c4130f49 0x168c0c3438794c6 0xe8641183e0830f) (w 0x27521e5c28d1001 0xdf44f443ef8842 0xc6e254863d0636 0x1c45382690e32)))) (q (q (q (w 0x229c38c43f98166 0x1312202c0b3000e 0x5a208c23f0182 0xfe420288cf04aa) (w 0x17a4134857f0b26 0x29ac30784a9106e 0x5a1fcc2db0926 0x15fc2c988cf0636)) (q (w 0xfe4395431b8952 0x9a413586e504d2 0x16fc1ec89fa87f3 0x145c134819487b3) (w 0x5418789e906ca 0x8c405989cb07b2 0x101628d89b687b3 0x13741cf83a310c5))) (q (q (w 0xc740bb833f0a72 0x20dc2c980b90176 0xfe421382310952 0x101205cc0b304d2) (w 0x71c0e28b0106b6 0x164c05c857b0b8a 0x8c425488370166 0x21aa05cc57f04d2)) (q (w 0xd8c1af8b01067e 0x95400b83d90172 0xfe4254857f0b26 0x17da05cc3f90842) (w 0x223416783fb0b4e 0x15fc2c98ad501de 0x229c37240bb8952 0x2b540774177800e)))))) (q (q (q (q (q (w 0x5240bb8718863b 0x10b42138ab70842 0x2cc2bf83f90172 0x2a642108a068173) (w 0x15fc18b83ff0056 0x2a620bbc4a90172 0x2e40bb801707de 0x5de13484a904aa)) (q (w 0x5da1ecc25305f5 0x2e4254859306ce 0x8c41eb89fa8173 0x5de25480d712ee) (w 0x2a72118c48915b5 0x1c7205cc2650172 0xa5455f4367883a 0x121437287130e32))) (q (q (w 0x5ec003826504d6 0x27a40f081950066 0x1c72019c3650166 0x654289800f0886) (w 0xd9405989e903c2 0x1022019c033066e 0x2ec53585ed04a6 0x12a42c984d909ba)) (q (w 0x2c041b383d88177 0xcc26e84d90176 0x164c4f4836503c2 0x70c20240338952) (w 0x3c2f581450bf6 0x94c47083370806 0x15fc2c98a6b049a 0x218408680b30952)))) (q (q (q (w 0x164c086831906ce 0x17ea05dc0330952 0x5dc0e1890f0bd2 0x12a42bf84bd136e) (w 0x17ea0a2ca6b0166 0x16a42028b010386 0x5141bd871d0c12 0x25bc1b38a6b05f6)) (q (w 0x15fc2c980330176 0xce05c80b30952 0x15e02b81710145 0xc6c2bd83db001a) (w 0x27bc12583630746 0xda429c89bb048a 0x70c0e281dd0bf6 0x164c304837f080a))) (q (q (w 0x2cc13584a90afe 0x264307400d94d6 0xdec00640bb8f42 0x26ec1d18056801b) (w 0xd40e183690a72 0x23ac25e89b703be 0x12a42bf80bb001a 0x2cc132826b14d6)) (q (w 0x34302871c801b 0x1c24435400d94d6 0x65401584a90afe 0xd9405989e903c2) (w 0x26430487a08057 0xbf412e8014806b 0x164c1878317065a 0x6ac12584a90afe))))) (q (q (q (q (w 0xac00684db09b2 0x164c1358a6b006a 0xcc46b80b30952 0x6da006c2690172) (w 0xa5c333402b933a 0x16ac2cb872c8067 0xa5427f89cd126e 0x341348a950e3e)) (q (w 0x15e12f8006806b 0x2a342424035806a 0xd61348727006a 0x223a05cc2690e4d) (w 0x170c11182e50cfa 0x28ba05dc295047e 0x1b2c224807f1296 0xa5422d8add00b6))) (q (q (w 0x4720a2c8a70e32 0x5140aa84391596 0x183c2eb80bb018e 0x229c38c8581084e) (w 0x1c6c0aa80870e56 0x1c5438f86e50e26 0xd4134800d0e46 0x1c132826b0172)) (q (w 0xacc21c408784be 0x108419881a48173 0x9ac13486e48177 0x1084085881e828b) (w 0x17fc210885682e3 0x2ea0bbc57d010e 0x340bb81710aea 0x1c62006c45d010e)))) (q (q (q (w 0x1c4c39588a70e96 0x21c12f800704d2 0x21e132800d028a 0x1cac45385810e31) (w 0x34043860f0e26 0x97c1328007028a 0xd438e803504d2 0x1114007400d84d2)) (q (w 0x41434e403588aa 0x2ee2328220810f 0xd2c42383710699 0x5161438288820b) (w 0x4c00a884f15fd 0x3e229844f001e 0x21d20b8c0f91285 0x5de27f88ad1506))) (q (q (w 0x26b2027c04f05a9 0xed4492419591fe 0x15408241a58772 0x4c049404d809a) (w 0x15628188d88027 0x115449884450025 0x4e00a80128127 0x1d4200ac5b31025)) (q (w 0x1c6a082c74f012a 0x149447841c38842 0x112c22f8012838b 0x77e453878c83bb) (w 0x10ac3028ae10125 0x5fc4fa41e182c2 0x2b6438e42218a06 0x8ac16188b6848b)))))))) (q (q (q (q (q (q (q (w 0x824480422b854e 0x936247872c8497 0x94e22e891b1531 0xb2c24781030c2d) (w 0x49c0a1410382be 0x1c4033807f0d3a 0x37c214812108b6 0x98c4f886e48287)) (q (w 0x2c5412c80070782 0x206212ec59d0666 0x1bc365426385b6 0x76c0bd86b7006e) (w 0x1c1f4869d0622 0x97409b81390e4e 0x40c38c85110dca 0x123c085834304b2))) (q (q (w 0x171c249813308f2 0x40c129872a8207 0x1c6c16d8ac68207 0x124440a41038206) (w 0x4de1d389008267 0x4cc07f887313d5 0x116c03f8491011e 0x112439386b70d96)) (q (w 0x40c38c826302be 0x1282081c72d058e 0x1c74303847d0836 0x1c6209cc72d0206) (w 0x4e438d83bf08a2 0x99439481030e3a 0x9cc036807e8273 0x4e4303849f06e6)))) (q (q (q (w 0x40c38e83bf0e36 0x1b639682650e52 0x181c1658a250509 0x1c6409c81030e3a) (w 0xb6c57b872d00da 0x5c2036c1030e3a 0x21c20441038656 0x21e20a80e71052)) (q (w 0x1fa073c4b307c9 0x50a09cc45b0892 0x23343fc82b501ee 0x5b409c83630206) (w 0x4e6214806d0bae 0x147c23182c50361 0x2c7439089e711be 0x1ca403687270b46))) (q (q (w 0x284180414384ca 0x210c02c869d00de 0x27443658721123a 0x50c050c8cd1436) (w 0x16b439385d705b6 0x50e03681390dca 0x1b940a184150141 0x1c9c2eb82db0272)) (q (w 0x114438e40a180da 0x117439540a18142 0x1a72050c0a10273 0x50e086836f07ae) (w 0x1b9436580cb0f71 0xd24211805b00de 0x13c418b89ad0e3a 0x35c05980070286))))) (q (q (q (q (w 0xe7c1ca835b06c6 0x167c4b784a90366 0x175c4ed89e70662 0x1ca4050871900da) (w 0x32c003415f84ca 0x54c08f816d84b2 0x1c6402d806f0d96 0x250414d406f8142)) (q (w 0xf8c10081d30aa2 0x19d400380cb1586 0x189c35d867304b2 0xc0c18b89950e3e) (w 0x108c372806f0692 0xe540a1871d135a 0xe04278851d073e 0x136406b835b06c6))) (q (q (w 0xb6c39187151602 0x28438c815f0bae 0xcc42d1806d0e4e 0x1fc4a5839681af) (w 0x286c365848d090e 0x21f4231872700de 0x652037c5750dca 0x1bc38e841b087e)) (q (w 0x35c2ba85370662 0x8cc10e893a80df 0xb4c03f82a9010a 0x15bc11a8197091a) (w 0x118c50d86cb0aee 0x103420d871d10fa 0x1c9c19885a3021a 0x15d429b86e50952)))) (q (q (q (w 0x21f40378147090e 0x1be19880d70aea 0x35e423839f0409 0x155c2aa84b11169) (w 0x20f425b41438196 0x28438c41718a06 0x178429e8496832f 0x58c372420180da)) (q (w 0xa6c11f80bf0196 0xec445c86cb0cf2 0x154c2d985b5092e 0xb6c39187150402) (w 0xf7454c850300da 0x65c3958acf0e56 0x117c03f416389fe 0x17d41e641978896))) (q (q (w 0x65e0cb872a8403 0x28419587190402 0x11b4466854f0aaa 0x147c0a084cd08ce) (w 0xc7c39087271246 0x9d2102c06d0bae 0x99439480a10662 0x32c4b04205840a)) (q (w 0x2ce0598006843b 0x8ce435837d0975 0x10ac21281990e51 0x39607280068333) (w 0x994129c25f1151 0x116c54d872b0e32 0x9ac12986e484b3 0x1c6a129c72b04ca)))))) (q (q (q (q (q (w 0x374003425d9012 0x98e14a88ca84bf 0x1c4c39580dd000e 0x1fa06ec0bf04ca) (w 0x27b2139ca0d090e 0xce44f641098212 0x28c403f848d0812 0x1cac45380070212)) (q (w 0x1c4c06e86e504b2 0x1512084c59504ca 0x42c1e7859504e6 0x426084871904b2) (w 0x2fc12e84490e31 0x534098814a84e7 0x36434e809105ae 0x9cc03f849101c6))) (q (q (w 0x24605f825d0e32 0x3a404888650e59 0x55405f871b0232 0x422048c2650e26) (w 0x1b9404883eb0386 0x250a048c25901ba 0x376518807f0a0e 0x42621b848d00fd)) (q (w 0x1c6416089d70e3d 0x94c13287130e4e 0x15c395809104b2 0x149c4a4854a8123) (w 0x88c49b84108263 0x52e2d682870522 0x1e520a6cad105d1 0x240a129c7e508ba)))) (q (q (q (w 0x73450c425983aa 0xa4c0eb82eb139a 0x75e1568006839b 0x1a0c7c18f000d) (w 0x161c00342498492 0x9ce2c6800684bb 0x1a142c58b000d 0x8a4003425b84b6)) (q (w 0x6460c880068453 0x9da0c9c193000d 0xac40034277846a 0xa9e11a88a88513) (w 0x1a150c2a1000d 0x253c003422d845a 0xac64f68006855b 0x262159c70b000d))) (q (q (w 0x8d41aa4099846a 0x3860708006846b 0x1a0f1c1e3000d 0x8dc003424f849e) (w 0x5ae0b58006846f 0x1a115c22b000d 0x214c51a4007810e 0x156445a4087860e)) (q (w 0x7e00f801d07c6 0x4b610c82a90259 0x2a244d488250289 0x13a428485ad09fe) (w 0x112422d8012828b 0x9ec4a48ade8433 0x2abc54485491352 0xaa62d685f5104e))))) (q (q (q (q (w 0x16642fe813f0bf1 0x19426a8784827f 0x2ae1da80aa80cb 0x13ea160c41b132d) (w 0xa3c01942c388d6 0xa3e560875c8067 0x1ffa0e8c1d107ed 0xb2e53182c7939e)) (q (w 0x1e743df82bf0f5d 0xbae0c3878e85ab 0xb1e16a82c70f42 0xb2c3b0826108b1) (w 0x25425f42c7858e 0x9844e7871c8597 0x142c0d642fd8982 0x2bc419885791476))) (q (q (w 0x102420582ff034a 0x28742b58a851466 0x11fc2d1810b0836 0x130417e81050ea6) (w 0x7a415c82c707ba 0x3f409041a5856a 0x1eba033c0670846 0x48614a80fd88ba)) (q (w 0x6b614a838d115d 0x173206fc0df0da1 0x2f453842c78aa6 0xe4431942fd81aa) (w 0x162425d834b06ea 0xf442ba84290626 0x37c17e80d5017a 0x3562278386817b)))) (q (q (q (w 0x37e24885691321 0x55417ec4510f79 0xc1e05e86ff0ebe 0xd1a188c0d91441) (w 0x251c07f839900ca 0xc4410c83b7011e 0x1b7c183814f0626 0x2f437f82fd02a6)) (q (w 0x4f404d8ae280cb 0x3fc14f81290732 0xedc047894710d2 0xc1c0a7821907ce) (w 0x1bfc17e81530dbe 0x2b8a032c065017a 0x53c05280ff0732 0x86404783b7060e))) (q (q (w 0x1bfc17e81530dbe 0x1834177409b817a 0x216409d827101f6 0x23c04d812d0146) (w 0x49c10c845d076e 0x54c36f806501b2 0x53c18382fd0926 0x287a032c0bd0dfe)) (q (w 0x1ca2005c0110016 0x210c3c2401180e6 0x1262005c00b0022 0x15bc13086130d1e) (w 0xc4c2c4886b0fa2 0x1ca403282fd0926 0xcac1a5401188b6 0xc4c43287ad082a))))))) (q (q (q (q (q (q (w 0x1fd417e800b00ca 0xfca005c2190022 0x11a4290832111b6 0x2bec00d80b88023) (w 0x26e22e800a80cb 0x28e235851f1455 0x1cac389824b111d 0xa840c782ac8173)) (q (w 0x1a742af80e304ee 0x6a40d58a0f111a 0xa0c228845d1086 0x175c036859d05ae) (w 0x147430985f8817b 0x117405e872113ee 0xa0c0cd84510e52 0x175c036859d05ae))) (q (q (w 0x36622d821e817b 0x3ee2eb806d04ed 0x72c1ea81750d95 0x21944ad81c081ff) (w 0x55404f82e503da 0x49e1ee84590e46 0x49c094c0a10e25 0x4b61658458824f)) (q (w 0x1c4a045c63f0115 0x114438e80a10e0a 0x9240c882b28143 0x8a407282a1027b) (w 0x3ec38f81a704e6 0x36405e869d0506 0x642ce82d71086 0x43c38a80e91596)))) (q (q (q (w 0x1b4443871281b3 0x396228871d0142 0x20407081d903f9 0x2e434e8901062a) (w 0x1b2c4a5815d1086 0x1c4c0aa803900ba 0x114438e806d0892 0x17602d80a108ba)) (q (w 0x276c21c803310e9 0x4b438a87230e4e 0x5ec0c9871f02aa 0x1cb415981e90e26) (w 0x114438e80a100da 0x25fc2d585ce8067 0x169401982490516 0x118c22e806d025a))) (q (q (w 0x114407282d70b3a 0x8a413980a10e5a 0x75c0c782488067 0xce11482730066) (w 0x49c0d3828b0279 0x3fc05e82830e3e 0x8a401989eb0d3a 0x43c09685a504e6)) (q (w 0x55408c80bf08c6 0x1cb416b859d0e26 0x28403680e51086 0xe4a019c4510e3a) (w 0x223c06081ed0c36 0x4b438a8033057a 0x47402e801b0232 0x284036871302aa))))) (q (q (q (q (w 0x1c9a00dc4510e3a 0x55400d80d90872 0x284396806d0e26 0x1c742d287150e46) (w 0xce415801b88a2 0xb4415a8a3f10b1 0x56c03587730266 0x23c2eb806d0e26)) (q (w 0x1b94009821f076e 0x175c0368713052a 0xcc22d86cb025a 0x1b430984490036) (w 0x117422885a50bae 0x84c0ab888e8037 0x1b438987270036 0x114438e812d0bae))) (q (q (w 0x2914094401b8066 0x4b400d872d00bb 0x106438d401b8066 0x1cb403682770036) (w 0x1b2a019c05d0b4a 0x1a02ec3a5011e 0x1c6c22d81090a0e 0x4e422480330036)) (q (w 0x1c7422e8090800f 0x1e003872908a2 0x84411e81d50a91 0xa343e4401b8526) (w 0x1ae15c88668067 0x1be003806f1531 0x1b44b7851d1041 0x1782050c06f0e56)))) (q (q (q (w 0x28413a88830a76 0x1c9c037872b0b5a 0x1c006872900da 0x1a74187807a80df) (w 0x2ac0ca804f068a 0x167c254843f0836 0xad409f407b8662 0x28600684930e66)) (q (w 0x147c09881f509f1 0x2f62d181b08173 0x13e206cc50710f9 0x1b2a070c94903d6) (w 0x55c03ac6e500ea 0x279413a40e582aa 0x2cc39040fb800e 0x92207dc1ad01f6))) (q (q (w 0x43426b40ff8326 0x324344410d859e 0x43e1ef83e106d6 0x64c01b813b0491) (w 0x211414282290d3a 0x1c38c80bf0196 0xf941b58960806f 0xccc1a08036824f)) (q (w 0x42c43e840b067e 0x43c1e081270b46 0x126438d846308da 0x1c8c382849d122e) (w 0x1c38c81550956 0x221414a883a806f 0x168c06e845f0e56 0x143206ec0f70846)))))) (q (q (q (q (q (w 0xa5c441898f0a82 0x1384558896d110a 0x9d446682cb14ba 0x9ac39480dd0e36) (w 0x12ac00387190e46 0xde01b86e50bae 0x97c11680670d39 0x3e40ad842300e2)) (q (w 0x284c07f869c80cf 0x141c03f82ed0ada 0x117c144859b0846 0xa140038a990896) (w 0xdc126407184be 0xec410e807481bb 0xe143918727125e 0x374072849d0932))) (q (q (w 0x2d203ac0070e32 0x49c36580bf046e 0x1c439386e50762 0x126424e83850e46) (w 0x1c611480070e32 0xde40f1824f0219 0x26c4230856f06fa 0x16742d2861301a2)) (q (w 0x1d403885110166 0xb6c24980dd01ca 0x1c600380370e5a 0x1c438d80fb0595) (w 0x285a038c0070e32 0x17fc2c880950386 0x1cb403887290122 0xde0038719006e)))) (q (q (q (w 0x59404e82b102d5 0x1c4c39386b70d96 0x1a444e14071806e 0x1c84325851f1576) (w 0x15541818a23030a 0x5ec0e980270aa2 0x76c1f083e50eb2 0x1c9c25580710196)) (q (w 0x57c003871900da 0x160c01b87130e36 0x154452c81a080e3 0x40c0ee40758a3e) (w 0x1c43728423013b 0x155410040718e36 0x274455d86ed08ce 0x14144b787210a3e))) (q (q (w 0x14442d688830366 0x1c6c0af80710e56 0x124c25587150e46 0x1c4c03685d70e4e) (w 0x1c60038719006e 0x1c4235806f02dd 0x1c4c132806d0e52 0xde0038719006e)) (q (w 0x16b400688df0e41 0x1ca42bf8199048a 0xb2c01b871d077e 0xf32037c0070e32) (w 0x12ac16583c309d6 0x11c423782cb0b5a 0x15fc0cc824500de 0x1c38c83bf0e52))))) (q (q (q (q (w 0x1be39380370e3a 0x1ec390841b0179 0xdc38e806f0e36 0x209c4108463056a) (w 0x1c84393851f13ce 0x1c74037871b00f6 0x15c3944071806e 0xdc38e880500e2)) (q (w 0x1a74278803480af 0x1cb423e8829150a 0x1bc38d841b00ae 0x1fa01ac0370e3a) (w 0xdc38e8455088a 0x141421d83a080af 0x1b439388830a3e 0x1ec39087150e46))) (q (q (w 0x1c38c80350196 0xe0422b872b0dca 0x1c6c01b871d00ae 0x115c39582a700de) (w 0xdc38e80070e32 0x289a01ac0350dca 0x15ac07a869d062e 0x111402b8507076a)) (q (w 0x106c01a884d08aa 0xdc38e806f0e36 0xde4dc872a806b 0x40c0ee89d70e55) (w 0x108c01a871f00ce 0x27439540578e4e 0x15c389806d1372 0x108c01a871f0e4e)))) (q (q (q (w 0x111428380da80af 0x106c01a800708aa 0x138c27f854c80cf 0x10fc22187210e56) (w 0xe9c1de80ab07ea 0x1c9c01a871f00ce 0x19e2eb806d0e26 0x175c036819d0e25)) (q (w 0x15c37280670e3a 0x94417d406f874e 0x123c3e786571232 0x3404881c30bfe) (w 0x1c6033871d07d6 0x5ec4e1853d13e9 0x197c12e82ad0d32 0x12744b0821d017e))) (q (q (w 0xe6c49787150e46 0x1ca40038719094a 0x1c4c0aa80350e3e 0x1ee1c083eb0dca) (w 0x1c8429780a100b9 0xd44ed806f00f6 0x1c7439380710e52 0x175c036871300ce)) (q (w 0xa2202ec32b00ae 0x1c8c1c0805d043a 0x1c9c0038719125e 0x1c4c033871d02aa) (w 0x15c37285d700da 0x1c8c065818280bb 0x1c38c80350e3e 0x1740ee406f82aa))))))))) (q (q (q (q (q (q (q (q (w 0x12644d4847680bb 0x55449784ff033a 0x1cac460805c80e3 0x19c38e815500e2) (w 0x1c8c2eb806d0e26 0xfac01a871f0e2a 0x17639380570dca 0x241c084850703fd)) (q (w 0x2404156845f03ba 0x252c116828904ba 0x60c36580bf0196 0x276c393871f14fa) (w 0x15c37282db006a 0x1c8c00387190896 0x15c408480d880cf 0xa2412e85d508be))) (q (q (w 0xb6c24985a50c22 0x19c27e805d0896 0xdc02b86e500de 0x1cb439380350e3e) (w 0x1c8c089406780ba 0x1c7c27184a50e2a 0x34390851f006a 0x1c9c1f580670e52)) (q (w 0x51a006c05d0e5a 0x20b44a6854902c6 0x126c2f083a90b6a 0x24bc48b87150e46) (w 0x19e01a871f02e2 0x1b2c4a580511201 0x1461048727041a 0x1c64391821d028d)))) (q (q (q (w 0x1cb4033846d000e 0x1c4c0af892f00ba 0x1c9c02b86e5001a 0xf43c0855a80cf) (w 0x299c25c811f0446 0x1c7c39181470196 0x1b60038719006a 0x2774365890903b9)) (q (w 0x2acc26181d10e56 0x118c2ec806d105a 0x147401a871f040a 0x1c8c03385250a4e) (w 0x245c38a8727125e 0x1cb4006871302be 0x126402b86e500ba 0x19c0a1814680cf))) (q (q (w 0x15c372800d0e26 0x1c38c80350e3e 0x1442818214801b 0x1254336854b0a8e) (w 0x1c543918463133a 0x112c35d820502a6 0x1c4c0af89b90e56 0x1c9c02e872d02aa)) (q (w 0x1b9400680350e3e 0x5b41d0405180ae 0x1c6402e872d00a2 0x340aa8713000e) (w 0x8aa028c0570dca 0x8b409b88690b7a 0x1d644448a8080cf 0x1cac03380cb03b6))))) (q (q (q (q (w 0x1b2c391853d1106 0x1c4c003871902a6 0x15c372800d02aa 0x1cb439380510a4e) (w 0x65a033c49700ba 0x118c2ec890911a2 0x814028851d00ce 0x54c38986cb02be)) (q (w 0xd438f800d02aa 0x1cb439380570dca 0x115c01b400d80ba 0x1cb439380350e3e) (w 0x36006871d00ba 0x1cb201bc0cd010d 0xefc39481e11106 0xd438f872709fe))) (q (q (w 0x1c64006871b0596 0x276c13a4051800e 0x14438e80910e52 0x1c01a800d1532) (w 0x36221800e800f 0x254007c45d0f3d 0x29d201ac47b0f62 0x27442fa8ac50572)) (q (w 0x16b4448851f136a 0x15e12d800680a3 0x1a02ec25b0dc9 0x291402e40678312) (w 0x1c0a02ec2c50dd2 0x1a02ec05d05ae 0x2543d8406d8346 0xcc457e406f8f3e)))) (q (q (q (w 0x1ee134800680e3 0x1fe078800300c1 0x1f2a043ca8f000d 0x139c00440918136) (w 0x27613d898a812b 0x52050c1a50d79 0x20bc003401586da 0x6d400340b38112)) (q (w 0x3363758006817b 0x94a068c2cb0405 0x13cc11a40d98596 0x3762c18a2281b7) (w 0x92072c2f309e9 0x7c4070402585e6 0x3d629381c481c3 0x7a07bc4890255))) (q (q (w 0x12941cd401f8192 0x3e610d80068193 0x1a07dc261000d 0x1dc00340ff842e) (w 0x18e031800680ef 0x1a034c069000d 0x634003410384ce 0x1e03980068213)) (q (w 0x1ce2d0806d09b9 0x902086c2f1033d 0x43e063811b003a 0x2de1ce80b70ed5) (w 0x233c1e9831d038d 0x19c435801706be 0x162429683130212 0x12a420084db0292)))))) (q (q (q (q (q (w 0x1dac1ce85a106ba 0x25c401f8a928227 0x2de05b8112824f 0x30e06183c70c41) (w 0x44e08483170651 0x1c02094c47f0f19 0x2641c1412b917e 0x8c0c2412d87d6)) (q (w 0x11042268a468047 0x13c4d680168267 0x25bc25481b3072a 0x46a027c3310b3e) (w 0x1e3a09bc041008e 0x4e605f80cb14a6 0x4ee26484cb0059 0x426254810910b9))) (q (q (w 0x1f22080c3310201 0x1b41ae413d8522 0x51e2358afa827f 0x79a0a7c9cf0e9d) (w 0x19e033808301f2 0x167424782d71381 0x56e584874e82af 0x123c16b810b09ad)) (q (w 0xcd4118801282bf 0x22ac13c83e482c7 0x4d20b2c0cb03b6 0x16e40ab8a3d040e) (w 0x57c16b810b0c26 0x58a09ac5a5091e 0x58416b810b08aa 0x16c444d4135826a)))) (q (q (q (w 0x27c17281ed0382 0x55e14a8155039a 0x7c01e83c71225 0x57e0658a67023e) (w 0x40c378816182aa 0x58e47780090f42 0x5ae3d581ad0595 0x139c1c181ad0fb1)) (q (w 0x4d40b1876f02d6 0x229c3a0814882c7 0x58c1df81030de2 0x5943744163826a) (w 0x2bbc0a481658206 0x4d40b1815b020a 0x19e28a806682c7 0x4c548849114ed))) (q (q (w 0x57411180f70822 0xad410881ed0382 0x1e542eb8ae7013e 0x1e642ce87930eca) (w 0xb640c5416b8da6 0x4c0338491011e 0x5740b580f70516 0x1e6452a86d308be)) (q (w 0xb5c2ce85b90f22 0x474018835280cf 0x1954018c2230502 0x30403c81c10c2a) (w 0x27c56e81b90422 0x12e4064826f15ce 0x47a0b5c155094a 0x188452a80610182))))) (q (q (q (q (w 0x9bc0b5899b0c5a 0x55425284b90192 0x1d942eb80670f32 0x19e3c687950f26) (w 0x1bbc03381570f39 0x1e542eb878f0206 0x19e09a81630e9e 0x4f411f8af90381)) (q (w 0x214047827c82af 0x2160b380a7014a 0x72451e82070555 0x21407c80ff111a) (w 0xef403b816701ee 0x167414a8add0da6 0x115c3ce82d70906 0x1d3c08186ef0f32))) (q (q (w 0x259c033813502c6 0x29a2033c1630f26 0x11142454085860a 0x106c1de8077069a) (w 0x2960038112811f 0x19e07d806700ad 0x1b40398577161d 0x52207bc0670662)) (q (w 0x12a40d689ff03ba 0x2104089c0f700ce 0x40c07b86f10012 0x1b5407c80ee826b) (w 0x5ec52a8531017a 0x15942bb85790ac2 0x3a4489825702e6 0x46416b805b007a)))) (q (q (q (w 0x5540a184b9023e 0x1e843b487ab0f46 0x19c03685990012 0x34c3d540098196) (w 0x44c00488a70596 0x1d82004c0f7026a 0x56c0828af502ca 0xbfa004c0f70012)) (q (w 0x23ec0ca83d7009a 0x106c21f833100e2 0x524240800c809b 0x13408186f1114e) (w 0xff400483bf00ce 0x19c2d28009009a 0x3603684de8013 0x22aa026c0fb0011))) (q (q (w 0x1c00b40718196 0x3e4053400780d2 0x15a034c15d0106 0x40c096404d809a) (w 0x3dc3c68067098e 0x13fc0114083809a 0x199c34288c5027a 0x10e40e6820b0ca6)) (q (w 0x8e14a8155013e 0x52401181030ddd 0x1d3c07b878d0106 0x1e643c787650f2a) (w 0x24a053c0fb009a 0xa5456e86d3152e 0x1e740338799014e 0x13408186ef0106))))))) (q (q (q (q (q (q (w 0x20e07d874e80cf 0x13602b804d00ce 0x2512033c0e71155 0x13b402640938522) (w 0x2b5c2f340a7891e 0x27409740d38bc2 0x18e03180b2813b 0x1b403985770619)) (q (w 0x1f5c27180908167 0x39e22b87b48123 0x152a046c0ff0119 0x3ec3af40ef841a) (w 0xa4414c866081ef 0x1fcc4eb87ca81f3 0x1d7c3f6845d0136 0xe3c4bc80f081ff))) (q (q (w 0x47c53381b7007a 0x5d2082c0cb02aa 0x127436f83a700d2 0x123c08f805b0d6e) (w 0x4143fa80cb0216 0xfac3f680ff0f36 0x3ec3af81550fc2 0x5a07fc7bd0dfe)) (q (w 0x210c4c989ab0602 0x41620a83cf0b46 0x106c2b583610025 0x4be22b80fe8227) (w 0x3dc09782630fe5 0x3fc15f879b0196 0x72207fc1030dfe 0x23604682a50efa)))) (q (q (q (w 0x248a07fc07b01fd 0x113c3de412f8642 0xadc41a846b026b 0x8843f087830d36) (w 0x1fd413f809b0f96 0x1f2c09780ff0f5a 0x1eb43fa827f0136 0x1aec09a412f81fe)) (q (w 0x244097809b0f96 0x1f5c3fa851f04fe 0x1fcc07f87ad0132 0x1f5c52680f70fda) (w 0x1fd43f687f30132 0x1e6a097c0ff0f5a 0xa8c0cf4135917a 0x4d20adc46f0ff2))) (q (q (w 0x1bfc4dc87cb0016 0x3fc3d6812f0b8e 0x192005c7ed0fea 0xb2032c1190182) (w 0x118c25280e907e2 0x26c47b87ca805b 0x1fcc14a88a70f36 0x1eb43f687d70132)) (q (w 0x4be37f80f701fe 0x31c0608a6d0591 0x3fc3d687e10232 0x1f2c26387ed0122) (w 0x28f428e86bb0136 0x1f2c048846308ca 0x131c04d87f30b72 0x3fc3d687ed02aa))))) (q (q (q (q (w 0xb5c0164135910e 0x3fc3d68135110e 0x26c3e587ed0122 0x16ac4e6402d898e) (w 0x167423182d70bee 0x1f843c1806509fe 0x1960aa80ff0f5a 0x6040328acb0871)) (q (w 0xb42e38a6f0c26 0x1f843c1809b0f96 0x1eb424982db0fda 0xb2a016c15501fe) (w 0xb43cd8065914e 0x1bfc07f87ad025e 0x2e17e80f70016 0x1bfc07f80650f59))) (q (q (w 0x40c005879b01ee 0xb62978ab88017 0x4a032c5b30d35 0x1ec0054013876e) (w 0x1ee19782188017 0x18e00b810700c5 0x24607484630275 0x178204dc1cf14a1)) (q (w 0x1d5a07bc52508da 0xe0c3ec40ff81f6 0x4be06583e4820f 0x1d9209ac9cf0ea1) (w 0x964121413b91de 0x1e720b1c00b082e 0x124267414f829e 0x155c1118165899a)))) (q (q (q (w 0x1eba0b3c09d047e 0x26c0b14135826a 0xa6445282868137 0x26e28f809a82c7) (w 0xb8c105853f02c9 0x67a0abc55702ae 0x4f44da82f108ea 0x56c076814a82d7)) (q (w 0x3b62d68287045e 0x1e920a5c2c7047d 0x1eba0adc7db014e 0x41a0b6c7f7014e) (w 0x1eda0b7c3eb019a 0x1d420b8c4ef14ba 0xb520b9c763014e 0x29c3f4417588ae))) (q (q (w 0x29c3c541838f4e 0x298c3df41898ed2 0xa6414e814a8317 0x1b6c4b786d88297) (w 0x444025418d8daa 0x273c3e6418f822e 0x39c3ec41918f66 0x64e198813e81cf)) (q (w 0x15320cbc0f1021d 0x66e55981999172 0x199c0cd86b70429 0x21420cdc65d0cd6) (w 0x197433d819b0576 0x8fc2a9822301ee 0x67601e811e8337 0x4620d0c4af0481)))))) (q (q (q (q (q (w 0x12bc11e419d833a 0x69e2ab82388347 0x1e3a09ac1350f41 0xec407741a9829e) (w 0x6ae00180f081df 0x154c33b829b047d 0x2c0c35e88510d36 0x125425c41ad8376)) (q (w 0x28d42a985570bc2 0x47c0ce80608363 0x6ce4cf84950c56 0x16cc11f8b0b1171) (w 0x6c40d985e10aa6 0x6ec0d681ed0a96 0x6c629380ef0d76 0x10e022804303f5))) (q (q (w 0x47401f803b03f5 0xee24e850f0086 0x7d42a581ef0095 0xec08b8111092a) (w 0x1ae45438695064a 0x1a6c1ac869f096a 0x21442f380250a9e 0x149c35d8b030d7a)) (q (w 0x63c24c403b8196 0xa6c19281a30bba 0x2a1c34a8227034e 0xd6434f80250cee) (w 0x23b406080cb0d36 0x7b42a4854b0752 0x6c401d81f303ee 0x9629381bb0d76)))) (q (q (q (w 0xee28089a50a8d 0x4d405380350f81 0x12a440d403582da 0x272021c757007f) (w 0x21c40cd88470a3a 0x1d5c19880430eaa 0x10e00581730ea2 0x1d8402180cb0ffd)) (q (w 0xd341eb80068087 0x10fc055847f080e 0x116198859f0836 0x10c012803f0ea9) (w 0x1d440b980450ea6 0x9600580fb0eae 0x84c44983b10299 0x47c0ce807e807f))) (q (q (w 0x294c47340438232 0x1e42025c1070f86 0x12c04387a3020a 0x16cc45c404b8a3a) (w 0xac485854680ff 0x24bc56286670676 0x414473404b8096 0x3f43c6409d820e)) (q (w 0x147404e806d09be 0x178403f849a813b 0x2b1435d86670056 0x2fc065804b013a) (w 0x18b41c7803f0086 0xb0201fc155036e 0x1e8c3d9843f0156 0x10d434d404b810e))))) (q (q (q (q (w 0x176c0d0854d075e 0x89405780ad0bbe 0x10c07882130e4a 0x464292838f0c5a) (w 0x47c02d804b033a 0x63202dc51d01ce 0x1e82025c04b00ee 0x343c6807f88a2)) (q (w 0xb7c4938242801b 0x10ec2d985e505ba 0x50c042869b0766 0x544025800d025e) (w 0x39c28e852500b6 0x6841d5806480b7 0x15242a58a730a02 0x84c02f8225015e))) (q (q (w 0xe3c316804301e2 0x193c0ce811f0232 0x1960ba878e80bf 0xb54032895101a9) (w 0xd441c2841e813b 0x118c04e843108e6 0x1bec1708758815b 0x50c04284310d36)) (q (w 0x34c23180ad013a 0x1aa4359805b00be 0xcc33386650cc2 0x39a02dc03f01ce) (w 0x16c065803f001a 0x1941cf82ae80bf 0x17c16a8085813a 0xfc073805b0196)))) (q (q (q (w 0x16e22787a0807f 0x18b40e087330085 0xcc0aa8665071e 0x17e00181968087) (w 0x2c0b680850019 0x2422b87c0801b 0x10c006800987ba 0xfc0b6815b05b6)) (q (w 0x1174026400d8016 0x34007c0cb001e 0x36005803f02da 0x1bec35e8aa70029) (w 0x149c03582b90a96 0x48200ac20b12fa 0x188c308804d014e 0x1b42d0825709fa))) (q (q (w 0x7e414580e90a92 0x2a9c04f8119056a 0x2c2d2849302aa 0x16a01fc20b05b6) (w 0xb6c0048065030e 0x3c005816d007e 0x3400a815b02da 0x2852006c00b004a)) (q (w 0x211c4d0857705a6 0xcc403686c70216 0x175c007c7d50f56 0x29c3f84015801a) (w 0x3400580150f56 0x4043b2400d837a 0xcc447288ef000e 0x16943ba80050ed2)))))))) (q (q (q (q (q (q (w 0xac53c40058016 0x6dc48b892f0d36 0x39c0aa87d5002b 0x2bd2012c00501fe) (w 0x34005819301f6 0x1e42015c025000a 0x54007403f827e 0x29c002802b02aa)) (q (w 0x2394027402b8016 0x29c15f84150fce 0x64457a40438662 0xcc400584e9027e) (w 0x150c174404f851e 0x225453982130c96 0x18b401e801f00c2 0x32c0db8119023e))) (q (q (w 0x42c4d0405b8796 0x1474069846300da 0x32c02d81510096 0xcc42748043007e) (w 0x29c007403f8016 0xac027803f0016 0x6f4002800d004a 0x3409f8766801f)) (q (w 0x56c0538331000a 0x1d42006c00b001e 0x96006800f81f6 0x940b0845d0f19) (w 0x9600687af000a 0x1ebc01284570f41 0x233c00b400d801a 0x5bc228818a804b)))) (q (q (q (w 0x862015c3eb0292 0x37a01fc4a913fe 0xb5c10c89ff0a5e 0x1fdc1f581490087) (w 0xfac09681070056 0x32c207400d801a 0xa4c04f80e68097 0x1f64025841701fe)) (q (w 0x15dc166830c8097 0xcc40e5806d00e6 0x29ea025c00d0096 0x38c046404f82f6) (w 0x57442180170102 0x1e8c0bd80dc80b7 0x1e242e182430606 0x16402d878d0196))) (q (q (w 0x72c10786d500ee 0x3404c800f0526 0xb9a02cc04b020e 0x1f343f7817f00aa) (w 0x2dc07d8761007e 0x52401587f700da 0x12c08380590f5e 0x4a006c00b001a)) (q (w 0x115c3dd40138776 0x139c04d81668057 0xc9a01fc51f0016 0x6b42c78475026e) (w 0xfc05c83ad0752 0x6f400584e70136 0x15606580828097 0xa3c006813b0096))))) (q (q (q (q (w 0x3ec0b9404b88ba 0x12e005804b00b3 0x12c16580fb0ffd 0x16e06c81bc8097) (w 0x5609d81550029 0x4ec00a81610f31 0x12c02d83eb030e 0x61c0af879e802b)) (q (w 0xfac05380150312 0x5602581550016 0x219409d81610f19 0x54025815508ba) (w 0x16e026806e8097 0x2c00a804b08ba 0x225402988b4802b 0x139c147404b8196))) (q (q (w 0x30c32840538016 0xdb421d404b8096 0x5e42f3854f1332 0x3840d280a10172) (w 0xfac147851f007e 0x4dc0938904807f 0xfa030c00b0196 0x11740d480cb00a6)) (q (w 0x53a01fc3eb037a 0xe1c09a83bf08ba 0xfc47781a880a7 0xfe005805308ba) (w 0xfac01f803502e5 0xc9a01ac00b00a6 0xfe0b28a410a52 0x4078810f0aae)))) (q (q (q (w 0x199434b838f0006 0x6f4019865d0caa 0x257458884d080a7 0x8943108065826e) (w 0x192c0298a730aae 0xcc0de86650c3e 0x244c30a811a80a7 0x155c112817d00ca)) (q (w 0xa4c0a8823f0486 0xfa029c0531592 0x197432a86650d2e 0x19609c87b2807f) (w 0x1a34387830b096d 0x1be252899b0476 0x1ce00a845705d5 0x270c23986950d5d))) (q (q (w 0x153c2d984cd0712 0x14ac15c85e30bce 0x1842e1803e8103 0xfe1e58053094a) (w 0x6f404080730196 0x3400a803507d6 0x18622b838680a7 0xfe0658081007d)) (q (w 0x14e00a805300c1 0x47c00f803d0095 0xaa01ec0cb0232 0x2c02984e7002a) (w 0xafc3b2402b801a 0x344477876d0ed2 0x1e7a015c0150056 0x12e05387c1057e)))))) (q (q (q (q (q (w 0x2c02580d500b5 0x14c004800a80a7 0x54015803505b6 0x4143ce4009801a) (w 0x26c02440158012 0x2af41c585b50d0e 0x28c46f88350282 0x131c147839d0586)) (q (w 0x1ebc005846b0fca 0x221c0068009002a 0x2400a87af08d6 0xae00484c0802b) (w 0xd5c004878702c2 0x11443df4015802a 0x2400a879d006b 0x139c03a83e080a7))) (q (q (w 0x32c3b085a31582 0x1efc1ee81490836 0x23c370405b8016 0xfc272803d02a2) (w 0x1efc3f2878700b6 0x2c1ee81490596 0x24006801500a6 0xddc0448016802b)) (q (w 0x824370801902ba 0x199455387250c42 0x13442182d70382 0xcc3f287870fee) (w 0x3ac074819d1592 0x2c0b681550232 0x1f3427e86a0807f 0x82c1378549154e)))) (q (q (q (w 0xe7401f80538a46 0x210c0038155098e 0x1fbc00587f7009a 0x18840548664807f) (w 0x1f3405280170072 0xc201cc7e50f0e 0x2b7432a86650c2a 0x1bc03c862115ce)) (q (w 0x1e1c01c84a50192 0x1f940aa800b0596 0xc606080c7017e 0xe61498211013d) (w 0xe7401c80530061 0x1fbc0aa800b098e 0x1340158843007e 0x2400a816d0fee))) (q (q (w 0x13401a800b001a 0x2c00480150fee 0x3fc58e800e8013 0x214407a8882801b) (w 0x18ec0d54015904e 0x267c0d9819d0232 0x17d441080ef092a 0x540cf85270262)) (q (w 0x6f4178813d0b5a 0x5a423689f2802b 0x19c44f80270d12 0x1c40ed83c507ca) (w 0x6f4006808307c2 0x9e00485ad05e2 0x9c065800d0105 0xae09e810c804f))))) (q (w 0x1a7c49b8a091189 0x3dc07680f3033e 0x16b40178a39050e 0x11ac3fc802b018e) (w 0xc6249817109c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,56080864927797),(3,1196169),(4,83571205644313),(5,983093),(6,117104834166848),(7,14362001472),(8,4169432591650964299855),(9,14631444625),(10,172884213875440684810342802472072409980948),(11,9798992004),(13,34156213156219589218418733),(15,382835107062423557),(16,1315106069726666765),(17,2535581006945450578922962223013913),(18,75566940623001156706156676),(19,376372159101101055529529548825),(21,314474552821347555626837196820),(22,140203236384934),(23,563017030140936269),(24,314474553079750604641351933977),(25,35738087759892),(27,55531041890309),(29,4169459613798752862285),(30,3689731656997677563929),(33,17114652885),(34,15503990999),(36,3911029531088892821543),(37,968343197238165588),(38,17114497145),(39,7896165786350122614821),(40,314474553079791145835634901057),(42,954798308931608597),(43,52),(44,69277353427008),(46,105013562023960),(47,84023517541915675404058629),(49,108861450231940),(50,67707778448783671742898197),(52,114360820310152),(53,572019281391788079),(54,1892519),(59,1187977),(61,14295818375),(63,117662039146582),(65,14227767360),(67,15973802213),(69,1416249784221415115274001181837011625347334190),(72,631406848107621250440343379991),(73,8389091381),(74,544997684231725141),(79,436884902009765913),(82,138553834242181),(83,17114521721),(85,15101280465),(89,127008023036094),(90,122060220498065),(92,4685981958661636489263),(93,53332421566486),(94,96768164659336),(98,3689691126249694732292),(102,127002116628567),(103,15033172032),(107,1040454122758201510),(109,105561505751093),(114,32039855012066195602448388),(124,14610384314609596538926),(125,193),(127,15435874368),(129,153),(130,1761493),(132,127008962683013),(135,238718269719232517),(137,1108009217821343894),(148,1013432525932642388),(149,83571205898264),(153,1013427027972390936),(155,39034340671495),(158,68723436593172),(159,15504023750),(160,4685981958661636603974),(162,2576175541247758973850308131176501),(163,4685936918815997894663),(165,68723033874452),(171,94295812869173341181542888666997000785742438385156116),(173,1035897191648772182),(177,563012079385419796),(181,21104030014092485191253336869101281300),(184,1008876143908839511),(187,563012082808430652),(193,69277353599062),(194,1315106069726666756),(202,1013429777422925957),(204,8275502925383668336678913469595696),(206,17593863929863),(207,3910998008641085620268),(215,963886878691368984),(222,876630),(223,17046683712),(224,4649056922773817245740),(227,9372081034555299676359),(230,562985691106353184),(237,46732801245209),(239,64685353331867150480482329),(242,10847153946333620658246),(250,508963937866604583),(268,1745102),(281,1135041261885735108),(291,38085332759438776219418673),(298,15503999111),(305,68723839246356),(310,68723503702052),(323,563017031214342189),(327,917568),(340,314474553079809162984198832194),(350,4612122903329531928601),(351,15101255893),(357,8322211925),(379,6308945987),(388,1459221260487196741),(403,1468220762757849094),(414,1040453574210543748),(479,8120885333),(502,4058752127208572772435),(510,1117010369560707136),(536,52232909922324),(540,123314603042287726832926752),(542,69827377619015),(543,127008694296791),(547,69827377635407),(570,468430990793498671),(598,4169459613798484156433),(624,572025878663061551),(637,4685981958661636603942),(762,68727664943181),(778,2435051291319650533380),(781,1787965337157812228),(783,1751958533056086060),(792,3285261),(797,3252503),(800,3350807),(803,3318043),(806,3219749),(813,3350823),(814,1769972931565568044),(818,1819512527466643500),(819,1842030525603495980),(825,14794766178158820032578),(835,468430992672546863),(837,3285317),(845,14942340130748496445506),(847,14610298737421724516418),(853,563012082741321796),(862,572024230469156911),(881,572010484829118496),(957,1012666085185398941849200246788),(959,69825968529475),(980,67793163366038864226610669230240669762),(1020,69827377741886),(1035,10201071640),(1036,524312),(1040,69827377872990),(1057,1745043),(1089,8523849836),(1090,8523849788),(1103,68727664648261),(1107,562996687028002841),(1112,9408947493954839863391),(1118,47834460495897),(1122,68723436593188),(1128,68727664943205),(1134,4058752127208035762198),(1135,572024230469492830),(1144,309519165997544756919495245870),(1146,563017031214735420),(1158,8449491560009778503700),(1168,572019282063188035),(1183,1024107),(1188,69827176046639),(1201,563009331411722260),(1216,127008023158934),(1230,122408425186410819356295234),(1231,119688342092277903713206338),(1232,8523395679381877997718),(1236,8389492827),(1239,68726725025845),(1242,572025879736934462),(1244,69827377897573),(1259,563012082606809141),(1285,129757741752484),(1296,1031443076219043987),(1307,5839020054),(1308,69825498636355),(1312,10847153946333888954374),(1314,69827377504309),(1316,3837386691973973352455),(1325,4686036006804967399511),(1327,3468379737510098706453),(1330,51682885181459),(1334,262474421489161483201370275844),(1347,15089733919008555704326),(1352,4058752127208035393543),(1355,140203236384913),(1367,69827377856572),(1378,69826370871355),(1381,15089828501747556081668),(1390,508942496047505425),(1395,436884902144081945),(1398,1035911485299957784),(1422,15503909077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x11ac21e8a5f0dc5 0xd4049808a806b 0x1fe4017802b0062 0x28e40b8846b09c2) (w 0x242d68493004e 0x1e7a013c009148a 0xbe00580a7163a 0x23142d888f5009d)) (q (w 0x9c02c40318522 0xc412340358016 0x77c3d5809f15ce 0x244538295005e) (w 0x9c0c1815b006a 0x10c0df402f8016 0xd607d80da8063 0xc6013803101fd))) (q (q (w 0xc401cc04d0f3d 0x2c013802f117a 0x1dd401187d48063 0x2f2011c2db01b6) (w 0x8c0368843000e 0x8240e088c502f6 0x36c04f81cd03da 0xb6c14a8155057a)) (q (w 0xbc45e80390062 0x8e0058009004e 0x2c27389210029 0x560048023051e) (w 0x125402380410239 0x23140cf80b908ea 0x13fc328861b030a 0x17d4154899d133e)))) (q (q (q (w 0x26d446f82871242 0x16b400584e70a3e 0x5406380c1051e 0x1640048023037a) (w 0x24c0e040158016 0x7340f68a45004f 0x55415e80db013e 0x2400a82db052a)) (q (w 0x186c07c8884802b 0x29943fc802b018e 0x5c4270846b148a 0xbe24981471472) (w 0x155c52083f10931 0x196c565801d0482 0x10e408c811f033a 0x48a00ec00b09ce))) (q (q (w 0xf242d7843514ca 0x23c40cc403188ca 0x191c33482150062 0xfe33386650c3e) (w 0x43c08d80b10c29 0x134c26783f10aae 0x54c24a83ed03ea 0x2c27385231522)) (q (w 0x1b3c42180628083 0x186c18f801901f6 0x4940208a6503ca 0x19cc34f86590c8a) (w 0x4445e80390d36 0x139c2918a9102a6 0x5ec50540198016 0x3ec01487550083))))) (q (q (q (q (w 0x18c4345807d0612 0x1914321861b09fa 0x299408a85cb11a2 0x119405d85af0062) (w 0x22f401780390032 0x54c01f85231522 0x742738011027a 0xeb42a340198016)) (q (w 0xfc29180190a0a 0x2c09e84e70022 0x8c00a801d02a6 0x6600481630012) (w 0x47419185551491 0x10e45658a870ef6 0x304063800b09ce 0x2a1c3d48a6c803b))) (q (q (w 0x31c2738a9111ba 0x7408880bb0182 0xa642e840298016 0xa4291803f11e2) (w 0x54c08880bb0126 0x440048019003a 0x2c011801509ce 0x134416b80908033)) (q (w 0x1e2c17b8a37099a 0x139c00c82f505f2 0x8c00a802f0016 0x2401a828f0012) (w 0x7340f680268033 0x55415e80db013e 0xbc00c82db052a 0x560048023002a)))) (q (q (q (w 0x3fc0418981001d 0x46407489b9007a 0xe200cc0050012 0xcf200ec04b00fe) (w 0x1143d84023832a 0x741ee804d0f82 0x64147402782b6 0x660058015004e)) (q (w 0x111c04b802103b5 0x20840fb843108e6 0x252429386bd02b2 0x193432e86b30c92) (w 0x3c431c86410c76 0x401b801f0236 0x4f40a585ad0006 0xe0a2800a8003))) (q (q (w 0x76c1f285050189 0x20c00080031106 0x240a58005001a 0x640058015004e) (w 0xafc3c94001851e 0x2c743c740038f4a 0x8a002c7b50f42 0x10fc198841b0252)) (q (w 0x11443c6400d857e 0x540028003001a 0x612000c0010196 0x904326864100be) (w 0xc9c2ab86930d32 0xac21e81370d0e 0x13fc4da814b02d6 0x139c490851f0552)))))) (q (q (q (q (q (w 0xa3c00580590016 0x3c15f80648007 0x248415484ff00aa 0x2400a80030a3e) (w 0xa3c005800109ce 0x400180cb003a 0x600a80090016 0x33c07d845107f9)) (q (w 0xe00583eb0b4a 0x161df84510071 0x24fc00a80030001 0x1400540018012) (w 0x13454b82188007 0xc3da87c10dae 0xa540058add148a 0x36c3bf8050800b))) (q (q (w 0x3600584e705b6 0xcc0a58157047d 0xb6c06d829512c6 0x5a007c00b09ce) (w 0xc4c052834900f6 0x5c4eb87b2802f 0x112442180770026 0x3c05f84510dae)) (q (w 0x1404a800d0072 0xa540058add0b8e 0x291400187ba800b 0x2400a8001000a) (w 0x42c22a81128007 0x11443c680058b46 0x1e3a006c0030196 0x32c00687a1020a)))) (q (q (q (w 0x41318003002a 0xe37e80018012 0x1bc2004c3310165 0x2682002c001000a) (w 0xcc4036800901ae 0x6c02440098216 0x50446f806b0aa6 0x1a405a846309f6)) (q (w 0x2b1436480770026 0x1bdc576851f095a 0x2914380844b0012 0x1c0c37c80fb0dd2) (w 0xc00586f1014e 0xe00080050de6 0x162412a81c70049 0x21c09f81090882))) (q (q (w 0x2062002c5a10952 0x1bd427f8aaf052a 0x6bc22e85d7000a 0xc1df812b07d6) (w 0x1600086fd0016 0x14381802d0265 0x41f581af00da 0x5da002c0030016)) (q (w 0x28840034009852a 0x243405580bf069e 0x2437a83130882 0xfac0d784250dfa) (w 0xc00083bf0256 0x1457688170016 0x437980010016 0xc4c2c48232800b))))) (q (q (q (w 0x1ba2003c5c70952 0x1bf427f80fb135e 0x1e00080070dea 0x1c02680cd0e05) (w 0x2c00180050002 0x125c28e88b0800f 0x3941d6803b113e 0x1aac25b89a90302)) (q (w 0x17437c84a509fe 0x102004c59d0002 0xa544d7826d09fa 0x1c0c00486f50dd2) (w 0x14576801114b6 0x1c37b80950dde 0x437e800b0006 0xb2c095400581f6))) (w 0x40c0008003000a 0xae 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h78 h79 h81 h91 h92 h100 h110 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2536143 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),Z2209,Z3293⟩,⟨(R u78 Z284 78),(R u21 Z1462 21),Z2416,Z3612⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 (R u65 Z1704 65) 101),Z2765,Z3938⟩,⟨Z903,Z1958,(R u121 Z2975 121),(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z41 1),Z1235,(R u100 Z2257 100),Z3325⟩,⟨Z402,(R u78 Z1532 78),Z2486,Z3666⟩,⟨Z613,Z1782,Z2812,(R Z4027 u20 20)⟩,⟨(R u91 Z970 91),(R u101 Z1999 101),(R u121 (R u91 Z3040 91) 121),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2356 110),Z3430⟩,⟨Z462,(R (R Z1579 u15 15) u27 27),(R Z2591 u116 116),Z3854⟩,⟨(R u79 Z761 79),(R u100 Z1853 100),Z2865,Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R u121 Z3144 121),Z4140⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u92 (R u91 Z1425 91) 92),(R u110 Z2376 110),Z3521⟩,⟨(R u78 Z502 78),Z1620,Z2646,Z3916⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1894 101),(R u121 Z2932 121),Z4077⟩,⟨(R u85 Z1109 85),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4156⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1182,Z2218,Z3302⟩,⟨(R u79 Z331 79),Z1496,(R u79 Z2424 79),Z3635⟩,⟨(R u79 Z556 79),(R Z1733 u36 36),Z2770,Z3987⟩,⟨Z922,(R u37 Z1969 37),(R u121 Z2980 121),Z4100⟩⟩,⟨⟨(R Z61 u130 130),(R u121 (R u91 Z1265 91) 121),(R u100 Z2264 100),Z3351⟩,⟨(R u1 Z408 1),(R u78 Z1540 78),(R u121 Z2516 121),Z3696⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1788 u36 36),Z2823,(R Z4031 u20 20)⟩,⟨(R u91 Z980 91),Z2019,(R Z3099 u116 116),Z4128⟩⟩,⟨⟨(R u1 Z104 1),Z1339,(R u110 (R u78 Z2362 78) 110),Z3471⟩,⟨Z474,(R u79 Z1587 79),Z2607,Z3895⟩,⟨(R u79 Z774 79),(R (R u100 Z1867 100) u116 116),(R (R Z2881 u64 64) u184 184),Z4049⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2076 57),Z3167,(R Z4144 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),(R u92 (R u91 Z1429 91) 92),Z2387,Z3545⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2658,Z3925⟩,⟨(R u79 Z813 79),Z1905,(R u121 Z2936 121),Z4083⟩,⟨Z1129,Z2167,Z3239,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,Z2222,(R Z3315 u120 120)⟩,⟨(R u79 Z344 79),Z1507,(R u79 Z2428 79),Z3642⟩,⟨Z566,(R u100 Z1751 100),Z2778,(R Z4017 u20 20)⟩,⟨Z927,(R u101 Z1985 101),(R u121 Z3026 121),Z4116⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1277 91) 121),(R u37 Z2287 37),Z3376⟩,⟨(R Z429 u137 137),(R u78 Z1545 78),Z2551,Z3756⟩,⟨(R u78 Z698 78),(R u100 Z1799 100),Z2850,Z4036⟩,⟨(R u92 Z1020 92),Z2031,(R u57 Z3112 57),Z4132⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1373 91) 92),(R u110 (R u78 Z2368 78) 110),Z3495⟩,⟨(R Z484 u14 14),(R u79 Z1595 79),(R (R Z2618 u59 59) u179 179),Z3905⟩,⟨Z794,(R u37 Z1873 37),(R u57 Z2924 57),Z4069⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u100 Z182 100),(R u92 Z1434 92),Z2399,Z3560⟩,⟨(R (R Z538 u15 15) u27 27),Z1659,(R u37 (R u21 Z2719 21) 37),Z3930⟩,⟨(R u78 Z818 78),(R u101 Z1932 101),(R u121 Z2940 121),Z4087⟩,⟨(R u21 Z1133 21),Z2188,Z3257,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2253,Z3319⟩,⟨(R Z378 u136 136),Z1518,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3651⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1757,(R Z2802 u120 120),(R Z4023 u20 20)⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),(R u121 Z3036 121),(R Z4120 u120 120)⟩⟩,⟨⟨Z88,Z1296,(R u110 (R u101 Z2307 101) 110),Z3424⟩,⟨(R u65 Z447 65),Z1562,(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨(R u110 (R u78 Z706 78) 110),Z1809,(R Z2856 u120 120),Z4041⟩,⟨(R u21 Z1046 21),(R u100 Z2048 100),(R u121 Z3132 121),Z4136⟩⟩,⟨⟨Z139,(R u92 (R u91 Z1421 91) 92),(R u110 Z2372 110),Z3505⟩,⟨(R u78 Z492 78),(R u79 Z1599 79),(R Z2641 u116 116),Z3910⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4073⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),Z3225,Z4152⟩⟩,⟨⟨(R u100 Z187 100),Z1447,Z2409,Z3604⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2944 121),Z4091⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),Z2211,Z3294⟩,⟨(R u78 Z287 78),(R u85 Z1475 85),(R u79 Z2418 79),Z3613⟩,⟨(R u79 Z551 79),Z1712,Z2766,Z3939⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),(R u121 Z2977 121),Z4097⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R u100 Z2258 100),Z3326⟩,⟨Z403,Z1533,Z2488,Z3668⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1785,Z2813,(R Z4028 u20 20)⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),(R u121 (R u91 Z3041 91) 121),Z4125⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2358 110),Z3445⟩,⟨Z463,(R u79 Z1582 79),Z2592,Z3866⟩,⟨(R u79 Z771 79),(R u100 Z1859 100),Z2869,(R Z4046 u120 120)⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u121 Z3150 121),Z4141⟩⟩,⟨⟨Z173,(R u92 (R u91 Z1426 91) 92),Z2382,Z3522⟩,⟨(R u78 Z503 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2648,Z3920⟩,⟨(R u79 Z808 79),(R u101 Z1895 101),(R u121 Z2933 121),Z4078⟩,⟨(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1191,Z2219,Z3306⟩,⟨Z333,Z1500,Z2425,Z3637⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1734 u36 36),Z2771,Z3989⟩,⟨Z924,(R u37 Z1970 37),(R u121 Z2981 121),Z4101⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R u100 Z2266 100),Z3353⟩,⟨(R u1 Z414 1),(R u78 Z1542 78),Z2541,Z3701⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1796 100),Z2824,(R Z4032 u20 20)⟩,⟨(R u91 Z982 91),Z2021,Z3105,(R Z4129 u120 120)⟩⟩,⟨⟨(R Z113 u131 131),(R u92 (R u91 Z1369 91) 92),(R u110 (R u78 Z2365 78) 110),Z3488⟩,⟨Z475,(R u79 Z1589 79),Z2613,(R Z3900 u20 20)⟩,⟨(R u79 Z775 79),(R (R u100 Z1868 100) u116 116),(R (R Z2884 u64 64) u184 184),Z4065⟩,⟨Z1076,(R u57 Z2080 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨Z178,(R u92 (R u91 Z1430 91) 92),Z2388,Z3546⟩,⟨Z516,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2700,Z3926⟩,⟨(R u78 Z814 78),(R u37 Z1906 37),(R u121 Z2937 121),Z4084⟩,⟨(R u21 Z1130 21),Z2170,Z3242,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1202,Z2250,(R Z3316 u120 120)⟩,⟨Z353,Z1511,Z2435,Z3644⟩,⟨Z567,(R u100 Z1752 100),Z2796,(R Z4019 u20 20)⟩,⟨Z929,(R u101 Z1986 101),(R u121 Z3027 121),Z4117⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1280 121),(R u37 Z2290 37),Z3384⟩,⟨(R u65 Z434 65),(R u78 Z1546 78),Z2560,Z3757⟩,⟨(R u78 Z699 78),(R u100 Z1800 100),Z2852,Z4037⟩,⟨(R u92 Z1023 92),(R Z2033 u36 36),(R u57 Z3117 57),Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u91 Z1375 91) 92),(R u110 Z2369 110),Z3496⟩,⟨(R u78 Z486 78),(R u91 (R u79 Z1596 79) 91),(R (R Z2619 u59 59) u179 179),Z3907⟩,⟨Z795,(R u37 Z1875 37),(R u57 Z2925 57),Z4070⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R u110 Z3198 110),Z4149⟩⟩,⟨⟨(R u100 Z183 100),(R u92 Z1437 92),(R Z2404 u15 15),Z3561⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3931⟩,⟨(R u21 (R u1 Z836 1) 21),(R u110 (R u101 Z1933 101) 110),(R u121 Z2941 121),Z4088⟩,⟨(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1220,(R u100 Z2254 100),Z3321⟩,⟨Z391,(R Z1524 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1758,(R Z2803 u120 120),(R Z4024 u20 20)⟩,⟨Z936,(R u101 Z1996 101),(R u121 Z3037 121),Z4121⟩⟩,⟨⟨(R u1 Z89 1),Z1305,(R u110 (R u101 Z2310 101) 110),Z3425⟩,⟨(R u65 Z450 65),(R (R Z1574 u15 15) u27 27),(R Z2588 u116 116),Z3817⟩,⟨(R u110 (R u78 Z717 78) 110),Z1811,Z2860,Z4042⟩,⟨(R u21 Z1050 21),(R u100 Z2050 100),(R u121 Z3137 121),(R Z4137 u120 120)⟩⟩,⟨⟨Z141,(R u92 (R u91 Z1422 91) 92),(R u110 (R u78 Z2373 78) 110),Z3506⟩,⟨(R u78 Z496 78),Z1606,(R Z2642 u116 116),Z3911⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4074⟩,⟨(R u85 Z1105 85),Z2112,Z3226,Z4153⟩⟩,⟨⟨Z188,(R u21 Z1449 21),Z2413,Z3608⟩,⟨(R u91 Z546 91),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3935⟩,⟨Z883,(R u101 Z1937 101),(R u121 Z2945 121),Z4092⟩,⟨(R Z1154 u151 151),Z2197,Z3262,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1170 85),Z2214,Z3296⟩,⟨(R u78 Z288 78),(R u85 Z1490 85),Z2420,Z3632⟩,⟨(R u91 Z554 91),Z1729,Z2767,(R Z3981 u20 20)⟩,⟨(R Z906 u20 20),(R u37 Z1960 37),(R u121 Z2978 121),Z4098⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R u100 Z2260 100),Z3327⟩,⟨Z404,(R u78 Z1536 78),(R u57 Z2490 57),Z3670⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1786 u36 36),Z2814,(R Z4029 u20 20)⟩,⟨Z972,Z2009,Z3052,Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1325 92),(R u110 (R u78 Z2359 78) 110),Z3446⟩,⟨Z469,(R u91 (R u79 Z1585 79) 91),(R Z2593 u116 116),Z3868⟩,⟨(R u79 Z772 79),(R (R u100 Z1865 100) u116 116),Z2875,Z4047⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z3155,Z4142⟩⟩,⟨⟨(R u100 Z174 100),(R u92 (R u91 Z1427 91) 92),Z2383,Z3524⟩,⟨(R u78 Z504 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2649,(R Z3922 u20 20)⟩,⟨(R u79 Z811 79),(R u101 Z1898 101),(R u121 Z2934 121),Z4081⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1192,Z2220,(R Z3311 u120 120)⟩,⟨(R u79 Z334 79),Z1501,(R u79 Z2426 79),Z3639⟩,⟨(R u91 Z558 91),(R Z1735 u36 36),Z2776,Z3995⟩,⟨Z925,(R u37 Z1972 37),(R u121 Z2982 121),Z4114⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u100 Z2269 100),Z3357⟩,⟨(R u1 Z417 1),(R u78 Z1543 78),Z2547,Z3752⟩,⟨(R u78 Z650 78),(R u100 Z1797 100),Z2829,(R Z4033 u20 20)⟩,⟨(R Z985 u81 81),Z2025,(R u57 Z3106 57),Z4130⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u91 Z1370 91) 92),(R u110 Z2366 110),Z3489⟩,⟨Z479,(R u91 (R u79 Z1591 79) 91),(R (R Z2615 u59 59) u179 179),Z3901⟩,⟨(R u79 Z776 79),(R (R u100 Z1869 100) u116 116),(R (R Z2885 u64 64) u184 184),Z4066⟩,⟨(R u21 Z1077 21),Z2086,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨Z179,(R u92 Z1431 92),Z2390,Z3550⟩,⟨Z521,(R u92 Z1637 92),(R u37 (R u21 Z2710 21) 37),Z3927⟩,⟨(R u78 Z815 78),(R u37 Z1908 37),(R u121 Z2938 121),Z4085⟩,⟨(R u21 Z1131 21),Z2181,Z3245,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1203 u20 20),(R u100 Z2251 100),Z3317⟩,⟨(R Z374 u136 136),Z1513,Z2444,Z3645⟩,⟨Z570,(R u100 Z1753 100),Z2797,(R Z4020 u20 20)⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R u121 Z3028 121),Z4118⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R (R Z2299 u46 46) u173 173),Z3412⟩,⟨(R u65 Z437 65),Z1553,(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R u110 (R u78 Z701 78) 110),(R u100 Z1801 100),(R Z2853 u120 120),Z4039⟩,⟨(R Z1038 u116 116),(R u100 Z2042 100),(R u57 Z3118 57),Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1381 91),(R u110 (R u78 Z2370 78) 110),Z3500⟩,⟨Z489,(R u91 Z1597 91),(R (R Z2620 u59 59) u179 179),Z3908⟩,⟨Z796,(R u37 Z1880 37),(R u57 Z2926 57),Z4071⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z3206,(R Z4150 u120 120)⟩⟩,⟨⟨(R u100 Z185 100),(R u92 Z1438 92),(R Z2406 u15 15),Z3602⟩,⟨Z542,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),(R u121 Z2942 121),Z4089⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3259,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,Z2255,Z3322⟩,⟨Z400,(R Z1525 u14 14),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3663⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1763,Z2806,(R Z4025 u20 20)⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1997 101),(R u121 (R u91 Z3038 91) 121),Z4122⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 (R u101 Z2311 101) 110),Z3427⟩,⟨Z455,(R (R Z1576 u15 15) u27 27),(R Z2589 u116 116),Z3823⟩,⟨(R u78 Z718 78),(R u100 Z1845 100),Z2862,Z4043⟩,⟨(R u21 Z1052 21),(R u100 Z2055 100),(R u121 Z3138 121),Z4138⟩⟩,⟨⟨Z146,(R u92 (R u91 Z1423 91) 92),(R u110 (R u78 Z2374 78) 110),Z3517⟩,⟨(R u78 Z497 78),Z1609,(R Z2644 u116 116),Z3912⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1890 101),(R u121 Z2930 121),(R Z4075 u120 120)⟩,⟨(R u85 Z1106 85),Z2117,Z3227,(R Z4154 u120 120)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u21 Z1452 21),Z2414,Z3610⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),Z2753,(R Z3936 u120 120)⟩,⟨Z900,(R u110 (R u101 Z1939 101) 110),(R u121 Z2973 121),Z4093⟩,⟨(R u85 Z1158 85),Z2198,Z3263,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1171 85),Z2217,Z3300⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1493 85),(R u79 Z2421 79),Z3633⟩,⟨(R u91 (R u79 Z555 79) 91),Z1732,Z2768,Z3983⟩,⟨Z921,(R u37 Z1961 37),(R u121 Z2979 121),Z4099⟩⟩,⟨⟨(R u1 Z45 1),(R Z1256 u27 27),(R u100 Z2263 100),Z3328⟩,⟨Z405,(R u78 Z1538 78),Z2511,Z3689⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1787 u36 36),Z2815,(R (R Z4030 u20 20) u120 120)⟩,⟨(R u91 Z979 91),Z2011,(R u92 Z3097 92),Z4127⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1328 92),(R u110 Z2361 110),Z3447⟩,⟨Z473,(R u91 Z1586 91),Z2594,Z3870⟩,⟨(R u79 Z773 79),(R u100 Z1866 100),(R (R Z2880 u64 64) u184 184),Z4048⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),Z3158,Z4143⟩⟩,⟨⟨(R u100 Z176 100),(R u92 (R u91 Z1428 91) 92),Z2385,Z3525⟩,⟨Z505,(R (R Z1630 u64 64) u160 160),Z2652,Z3923⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4082⟩,⟨Z1128,(R u110 Z2156 110),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1196,Z2221,(R Z3314 u120 120)⟩,⟨(R u79 Z335 79),Z1504,(R u79 Z2427 79),Z3641⟩,⟨Z565,(R u100 Z1750 100),Z2777,Z4013⟩,⟨Z926,(R u37 Z1973 37),Z2998,Z4115⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1274 91) 121),Z2272,Z3375⟩,⟨(R u1 Z421 1),Z1544,Z2548,Z3753⟩,⟨(R u79 Z656 79),(R u100 Z1798 100),Z2849,Z4035⟩,⟨(R u92 Z1017 92),Z2027,(R u57 Z3111 57),Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1372 91) 92),(R u110 Z2367 110),Z3491⟩,⟨(R Z480 u14 14),(R u91 Z1592 91),(R (R Z2616 u59 59) u179 179),Z3903⟩,⟨Z777,(R (R u100 Z1870 100) u116 116),(R u57 Z2923 57),Z4068⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u100 Z180 100),(R u92 Z1432 92),Z2394,Z3559⟩,⟨(R (R Z533 u15 15) u27 27),Z1656,(R u37 (R u21 Z2716 21) 37),Z3929⟩,⟨(R u78 Z817 78),(R u37 Z1911 37),(R u121 Z2939 121),Z4086⟩,⟨(R u21 Z1132 21),Z2185,Z3252,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1214,Z2252,Z3318⟩,⟨(R Z376 u136 136),Z1515,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3649⟩,⟨Z576,(R u100 Z1754 100),Z2798,(R Z4021 u20 20)⟩,⟨(R Z933 u81 81),(R u101 Z1988 101),(R u121 (R u91 Z3029 91) 121),Z4119⟩⟩,⟨⟨Z87,Z1294,(R u110 (R u101 Z2304 101) 110),Z3420⟩,⟨(R u65 Z441 65),Z1557,(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R u110 (R u78 Z704 78) 110),Z1808,(R Z2855 u120 120),Z4040⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),Z3129,Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1393 91),(R u110 (R u78 Z2371 78) 110),Z3501⟩,⟨(R u78 Z491 78),(R u91 (R u79 Z1598 79) 91),Z2639,Z3909⟩,⟨Z797,(R u37 Z1882 37),(R u57 Z2927 57),Z4072⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3211,Z4151⟩⟩,⟨⟨(R u100 Z186 100),(R u92 Z1446 92),(R Z2408 u15 15),Z3603⟩,⟨(R u91 (R u79 Z544 79) 91),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1935 101),(R u121 Z2943 121),Z4090⟩,⟨(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3260,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1230 u120 120),Z2256,Z3323⟩,⟨Z401,(R u78 Z1529 78),(R u110 Z2472 110),Z3665⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1765,Z2811,(R Z4026 u20 20)⟩,⟨Z969,(R u101 Z1998 101),(R u121 Z3039 121),Z4123⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3428⟩,⟨Z459,(R (R Z1578 u15 15) u27 27),(R Z2590 u116 116),Z3825⟩,⟨(R u79 Z755 79),(R u100 Z1846 100),Z2863,Z4044⟩,⟨(R u21 Z1057 21),(R Z2061 u120 120),(R u121 Z3143 121),Z4139⟩⟩,⟨⟨Z152,(R u92 (R u91 Z1424 91) 92),(R u110 (R u78 Z2375 78) 110),Z3519⟩,⟨(R u78 Z498 78),Z1614,(R Z2645 u116 116),Z3915⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1891 101),(R u121 Z2931 121),Z4076⟩,⟨(R u85 Z1108 85),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3231,(R Z4155 u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u21 Z1456 21),(R u79 Z2415 79),Z3611⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1703 65) 101),Z2764,Z3937⟩,⟨Z901,(R u101 Z1941 101),(R u121 Z2974 121),(R Z4095 u120 120)⟩,⟨(R u85 Z1159 85),Z2200,Z3291,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
