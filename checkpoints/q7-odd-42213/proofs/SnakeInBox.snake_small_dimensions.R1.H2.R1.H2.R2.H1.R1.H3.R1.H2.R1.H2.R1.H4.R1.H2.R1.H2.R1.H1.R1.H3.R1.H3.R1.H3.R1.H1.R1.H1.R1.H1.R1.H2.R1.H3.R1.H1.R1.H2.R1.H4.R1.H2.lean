import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2722615 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228358203) (lf 1040463) (lf 3391829)) (node (lf 7674638247921714299016) (lf 55531042086981) (lf 68727060930637) (lf 83572547584016)) (node (lf 1302685) (lf 6241787981) (lf 2056403) (lf 138549069316126)) (node (lf 7315234853) (lf 8117540287063797563540) (lf 17249018097) (lf 17046683715))) (node (node (lf 4630585349) (lf 12685058205) (lf 130307766132901) (lf 3375461)) (node (lf 99516071190675) (lf 1630279) (lf 9298240007368015970476) (lf 86871619387416)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 9298276040562678857908) (lf 17046683683)) (node (lf 11879702695) (lf 136903762043081) (lf 3178773) (lf 15772319828))) (node (node (lf 4765048839) (lf 1564831) (lf 57731273498697) (lf 3285391)) (node (lf 17044108140563) (lf 110514274869385) (lf 1974385) (lf 139648178307096)) (node (lf 96218610196615) (lf 5436416017) (lf 17114816699) (lf 13087703092)) (node (lf 11879653521) (lf 1126020867820241050) (lf 3309867) (lf 131956697071716))) (node (node (lf 110512261111943) (lf 140750240579760) (lf 132506789159081) (lf 3473785)) (node (lf 10404369013426501148690) (lf 647235) (lf 9445818464107210014896) (lf 138548935098396)) (node (lf 385059) (lf 14430150867) (lf 2089087) (lf 14362001475)) (node (lf 11363464594523139899412) (lf 139103053766813) (lf 3227973) (lf 17046683755)))) (node (node (node (lf 286739) (lf 1548349) (lf 8523538463) (lf 3539285)) (node (lf 14161191059) (lf 97926681115943859833552900) (lf 110016382146554406048989228) (lf 9664225296)) (node (lf 10537345169) (lf 7315628109) (lf 1728691) (lf 548899)) (node (lf 12684992677) (lf 9003002018649834291348) (lf 3293443) (lf 125357748158536))) (node (node (lf 11074084997) (lf 16980091037) (lf 9003056068993060733092) (lf 3506533)) (node (lf 117110136283283) (lf 56629748359175) (lf 62129856897103) (lf 10201096216)) (node (lf 125905692598437) (lf 909391) (lf 140754200461544) (lf 13423149128)) (node (lf 16040452263) (lf 119311307448473) (lf 3473689) (lf 139652204838996))) (node (node (lf 13356032135) (lf 17114325151) (lf 66528037642341) (lf 3441009)) (node (lf 47830433718279) (lf 119310502125705) (lf 62129722499121) (lf 98966515908636)) (node (lf 92919941079177) (lf 132505178595529) (lf 1711436586065690684) (lf 125356405981236)) (node (lf 3557187603) (lf 68725718605909) (lf 3391797) (lf 876646))) (node (node (lf 92919001391241) (lf 680003) (lf 1925227) (lf 3375485)) (node (lf 120407060603027) (lf 1695949) (lf 9445818463007429755056) (lf 98966650126366)) (node (lf 1433773) (lf 14430134419) (lf 140754603163838) (lf 835651)) (node (lf 1098977826827436180) (lf 139103053652125) (lf 3408201) (lf 139654083887216)))) (node (node (node (lf 1204357) (lf 68723570810909) (lf 1859683) (lf 3211615)) (node (lf 46732801122323) (lf 117111478853765) (lf 132507057823949) (lf 117657408552976)) (node (lf 86871888822416) (lf 15906513101) (lf 16712114389) (lf 14362001443)) (node (lf 8707709976289488437388) (lf 118761685926086) (lf 3449251) (lf 131954818023496))) (node (node (lf 11074183301) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3424615)) (node (lf 99516071190661) (lf 118210990497927) (lf 69826438291535) (lf 117657945423896)) (node (lf 125906229502117) (lf 13893165199) (lf 2056315) (lf 1376358)) (node (lf 62125695672337) (lf 977398781112287384) (lf 3522845) (lf 15772336214))) (node (node (lf 40133315338245) (lf 140200551768223) (lf 136905372803301) (lf 3539313)) (node (lf 1677893641) (lf 119311039013001) (lf 13577312604388730732592) (lf 116558702215196)) (node (lf 128104447402121) (lf 941365585509941392) (lf 141304224653533) (lf 131953475846196)) (node (lf 1532083) (lf 6241820701) (lf 3211577) (lf 16912449638))) (node (node (lf 7379454313395251101828) (lf 1728707) (lf 1007723) (lf 3473789)) (node (lf 1286173) (lf 1695939) (lf 811091) (lf 116558836432926)) (node (lf 1925307) (lf 1531274456545771588) (lf 141304359002353) (lf 1597547)) (node (lf 1458342) (lf 1135028616763637916) (lf 3539273) (lf 1458342)))) (node (node (node (lf 1597587) (lf 16980091067) (lf 13134568226422340206628) (lf 3440993)) (node (lf 46732801155093) (lf 7822338331541218279556) (lf 132507057627309) (lf 136349106503696)) (node (lf 811043) (lf 14832738445) (lf 16980549813) (lf 1925155)) (node (lf 7449485359) (lf 14430126278) (lf 3383707) (lf 117661971955796))) (node (node (lf 1105927) (lf 1564859) (lf 13208364209366475784230) (lf 3244397)) (node (lf 117108525670533) (lf 12101532530700077023300) (lf 140203907735727) (lf 15771828248)) (node (lf 1026919682631049348) (lf 62127843418185) (lf 17114833147) (lf 16644374648)) (node (lf 11879686313) (lf 761947) (lf 3309863) (lf 139652339056726))) (node (node (lf 92918464454791) (lf 2105535) (lf 136904835899561) (lf 3375481)) (node (lf 14563877001) (lf 8560262138234951729288) (lf 132507192107185) (lf 10469859356)) (node (lf 1044931881915957412) (lf 6107603027) (lf 9445872513900345000124) (lf 13422362691)) (node (lf 29140480991253) (lf 68725718556749) (lf 3309887) (lf 16643981419))) (node (node (lf 774704907479523460) (lf 55530505183301) (lf 2056427) (lf 3383707)) (node (lf 8117414155484147122316) (lf 1925339) (lf 2007267) (lf 10604077086)) (node (lf 4094042157) (lf 1531274456545656852) (lf 17249067249) (lf 16643981379)) (node (lf 20938391576) (lf 745503) (lf 3293515) (lf 20938391576))))) (node (node (node (node (lf 286725) (lf 4228341787) (lf 647199) (lf 3424597)) (node (lf 1204243) (lf 55531042021381) (lf 68727060930605) (lf 86871082516496)) (node (lf 10671562897) (lf 7315529805) (lf 2056371) (lf 139648580960286)) (node (lf 7315234829) (lf 9003002018649834406036) (lf 1157564759124410608) (lf 17047249022))) (node (node (lf 2483134469) (lf 16980091061) (lf 9003074085041039229124) (lf 3391845)) (node (lf 117108257235091) (lf 56630151028807) (lf 9298226494919463764140) (lf 10200834072)) (node (lf 10773348923200854310916) (lf 663631) (lf 2039929) (lf 12080971828)) (node (lf 12819243183) (lf 119311441666201) (lf 3277079) (lf 131955623329876))) (node (node (lf 11208302727) (lf 2089151) (lf 66528037642343) (lf 3309935)) (node (lf 47830433718291) (lf 119311039013063) (lf 62129856946257) (lf 86871887822876)) (node (lf 11342766215) (lf 62127843385361) (lf 2072701) (lf 109963242962996)) (node (lf 16174686377) (lf 1810525) (lf 3326251) (lf 136354743648356))) (node (node (lf 92919001325701) (lf 1597507) (lf 136904835670185) (lf 3506553)) (node (lf 87421711769747) (lf 876623) (lf 8892402629997261095088) (lf 139648446742556)) (node (lf 876591) (lf 14698586323) (lf 1720444884832075838) (lf 14362894422)) (node (lf 846776247694688404) (lf 139103053717709) (lf 3211591) (lf 17047576702)))) (node (node (node (lf 548883) (lf 68723570860085) (lf 12913288354633530064926) (lf 3359063)) (node (lf 945853788618653843) (lf 117111747322053) (lf 110016824881924623630434348) (lf 13087408144)) (node (lf 1286297) (lf 7315496973) (lf 1126034062429536434) (lf 1597475)) (node (lf 15906218149) (lf 1761367) (lf 3326211) (lf 13422608456))) (node (node (lf 13221568645) (lf 139100905971885) (lf 9003074083391570215076) (lf 3539301)) (node (lf 86321931657349) (lf 56630687883271) (lf 62129856897071) (lf 13087473688)) (node (lf 99517145063557) (lf 14027448519) (lf 140754200461528) (lf 14228455508)) (node (lf 16040583343) (lf 136903762026649) (lf 3522841) (lf 125358687682646))) (node (node (lf 891803995215036551) (lf 140200551866527) (lf 62129454227529) (lf 3457393)) (node (lf 10256524826167014998022) (lf 128106595147913) (lf 13577312605488510992464) (lf 10469531676)) (node (lf 128104447402149) (lf 132505178579145) (lf 1711436586065559612) (lf 12080431156)) (node (lf 1482931) (lf 68725718605853) (lf 3424565) (lf 1925222))) (node (node (lf 110511187435657) (lf 811075) (lf 893035) (lf 3391869)) (node (lf 981886983952629915) (lf 1679555) (lf 1007715) (lf 10603749406)) (node (lf 1532077) (lf 14698569875) (lf 140754603065534) (lf 1597542)) (node (lf 1098981675319459988) (lf 1135028616763703500) (lf 3424585) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 68723570745373) (lf 6913040483) (lf 3318163)) (node (lf 29139004497941) (lf 125907571875973) (lf 132507057823917) (lf 9664512016)) (node (lf 303139) (lf 14832738501) (lf 16712114357) (lf 15301640227)) (node (lf 1433647) (lf 14497276114) (lf 3482023) (lf 136352864600136))) (node (node (lf 13221666949) (lf 1564735) (lf 108202919607636519910162470) (lf 3457383)) (node (lf 117108257235077) (lf 927851487757353094) (lf 69826438291503) (lf 125354526933016)) (node (lf 125905692565637) (lf 1712209) (lf 8523849851) (lf 1376363)) (node (lf 1369121227842879504) (lf 1117012018962432152) (lf 3178789) (lf 131955757547606))) (node (node (lf 40133852209157) (lf 1564861) (lf 132506789388489) (lf 3359091)) (node (lf 1261021641035644936) (lf 8560262142083443769540) (lf 132507192107241) (lf 117658213859356)) (node (lf 97318121808009) (lf 1080978823360118928) (lf 139104127525053) (lf 136351522422836)) (node (lf 1466515) (lf 8389369933) (lf 3227961) (lf 17046683750))) (node (node (lf 24740957921293) (lf 1859779) (lf 1941739) (lf 3506557)) (node (lf 10478164998020038606868) (lf 1794255) (lf 679987) (lf 117658348077086)) (node (lf 128655344124076) (lf 1531274456545771540) (lf 17249067261) (lf 1925315)) (node (lf 1556646) (lf 1135028616360984732) (lf 3162443) (lf 1556646)))) (node (node (node (lf 106662426886276) (lf 139100906021045) (lf 13134550210374361710628) (lf 3473761)) (node (lf 46732801187861) (lf 8412634141899923931268) (lf 139104127590605) (lf 138548129792016)) (node (lf 1351717) (lf 15906480269) (lf 16443547861) (lf 16107044899)) (node (lf 4228243495) (lf 119311441764553) (lf 3293449) (lf 125358553464916))) (node (node (lf 4764803079) (lf 12819325087) (lf 1908841) (lf 3309933)) (node (lf 117110136348821) (lf 12101532526851584983048) (lf 132507191861423) (lf 131951596797976)) (node (lf 1368103) (lf 7583965261) (lf 16980599003) (lf 16912810108)) (node (lf 132503030833321) (lf 745499) (lf 3326247) (lf 15301656676))) (node (node (lf 110510650499207) (lf 1548465) (lf 128108474212521) (lf 3408249)) (node (lf 118757524668552) (lf 8560262142083443769480) (lf 141303419347177) (lf 15771861020)) (node (lf 1044928033423917192) (lf 5704933395) (lf 9445872513899808129212) (lf 13423370312)) (node (lf 4094074917) (lf 68725718556701) (lf 3350935) (lf 16644923512))) (node (node (lf 918820095555379332) (lf 55531042054213) (lf 1941613) (lf 3408255)) (node (lf 1302559) (lf 1053962173398220994) (lf 2007251) (lf 15771877406)) (node (lf 7315267629) (lf 121510599237781) (lf 141304224751857) (lf 16644595832)) (node (lf 20938948660) (lf 712783) (lf 3342667) (lf 20938948660))))) (node (node (node (node (lf 548869) (lf 12819341499) (lf 1040415) (lf 3473749)) (node (lf 10403094675) (lf 97926090784102505085681668) (lf 68726792429645) (lf 11275468816)) (node (lf 1302681) (lf 6241755205) (lf 1859795) (lf 1376291)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 3227907) (lf 116561655005256))) (node (node (lf 4630683653) (lf 12684992669) (lf 9003074085041039229092) (lf 3424613)) (node (lf 99516339626131) (lf 56630687899719) (lf 1957999) (lf 11275534360)) (node (lf 99517413531813) (lf 7449747535) (lf 25233924200) (lf 1376323)) (node (lf 12819226791) (lf 136903762043033) (lf 3375385) (lf 136353669906516))) (node (node (lf 13355786375) (lf 12819226783) (lf 62129454243913) (lf 3375473)) (node (lf 17044108140551) (lf 114912455614601) (lf 62129722695761) (lf 10469269532)) (node (lf 95668787273862) (lf 7583965201) (lf 68727732019293) (lf 116560312827956)) (node (lf 16174686353) (lf 6241869909) (lf 3211569) (lf 138553766936676))) (node (node (lf 110511187370117) (lf 565315) (lf 1117024664621449416) (lf 3187075)) (node (lf 102815008792731) (lf 876635) (lf 9445818464107209818288) (lf 10603487262)) (node (lf 483363) (lf 14295916691) (lf 140754603163886) (lf 15301640259)) (node (lf 1098981675319574692) (lf 121510330736797) (lf 3227975) (lf 136355548954736)))) (node (node (node (lf 9518817198302440767492) (lf 68723570860061) (lf 761937) (lf 3408215)) (node (lf 1220629) (lf 125907840344261) (lf 110016824868412175078228012) (lf 109960827043856)) (node (lf 1286289) (lf 14027432133) (lf 16980582645) (lf 13422362659)) (node (lf 15906349229) (lf 5839151127) (lf 3350935) (lf 13422649416))) (node (node (lf 11074117765) (lf 139100905971869) (lf 9003074085041038983332) (lf 3359079)) (node (lf 99516339658901) (lf 98530627489893313900199942) (lf 69826572574799) (lf 109961363914776)) (node (lf 125906229469349) (lf 16040730831) (lf 136905574121688) (lf 14362673238)) (node (lf 1450033) (lf 136903761928345) (lf 3326235) (lf 14362132566))) (node (node (lf 1122313) (lf 17114325167) (lf 66527500738633) (lf 3482023)) (node (lf 1253401) (lf 114912455598217) (lf 13577312605488510992432) (lf 13087506460)) (node (lf 97318121824393) (lf 132505178579089) (lf 14020088513050138345532) (lf 12080472116)) (node (lf 12550840499) (lf 6241820749) (lf 3506485) (lf 16107044966))) (node (node (lf 110512261177481) (lf 1614019) (lf 909419) (lf 3416479)) (node (lf 981886983818403986) (lf 1794253) (lf 1007699) (lf 13087522846)) (node (lf 1532079) (lf 1744981) (lf 140204511707326) (lf 876611)) (node (lf 12752142502) (lf 995415378645057692) (lf 3457353) (lf 139654620758136)))) (node (node (node (lf 1204359) (lf 12685107381) (lf 1876069) (lf 3375457)) (node (lf 46731190542357) (lf 125908377247941) (lf 139104396091597) (lf 15771762704)) (node (lf 319523) (lf 15906480325) (lf 16980549861) (lf 835619)) (node (lf 3288719399) (lf 118761685926086) (lf 3514795) (lf 138551887888456))) (node (node (lf 13221798021) (lf 69823216705567) (lf 13208337187768711561254) (lf 3506535)) (node (lf 117110136316053) (lf 963883583311200390) (lf 110621361578709332567638062) (lf 10201382936)) (node (lf 810742502202318980) (lf 7583965263) (lf 8389615707) (lf 1925288)) (node (lf 11879702697) (lf 1117012018828214424) (lf 3227941) (lf 136353804124246))) (node (node (lf 40133852274697) (lf 1564849) (lf 132506789388457) (lf 3391859)) (node (lf 10268876937) (lf 7969930299079227113608) (lf 141303419363565) (lf 125354795368476)) (node (lf 128104447385737) (lf 1728595) (lf 9445872513900345131228) (lf 138550545711156)) (node (lf 1482805) (lf 6241755165) (lf 3309881) (lf 16107044971))) (node (node (lf 42333143965709) (lf 1613893) (lf 1958123) (lf 3539325)) (node (lf 10478164998020038557708) (lf 1925327) (lf 1666398938913718322) (lf 125354929586206)) (node (lf 1417261) (lf 1531270608053633044) (lf 141304358969585) (lf 16107044931)) (node (lf 12752142502) (lf 745559) (lf 3195211) (lf 12752142502)))) (node (node (node (lf 1089541) (lf 139100906021021) (lf 13134568224772871192612) (lf 3490145)) (node (lf 83418980732527781374738436) (lf 8412670170696942895236) (lf 139104127590573) (lf 139647641436176)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 16443547829) (lf 16643981347)) (node (lf 7449468967) (lf 136903762043093) (lf 3178765) (lf 14227914836))) (node (node (lf 2617434119) (lf 17114325179) (lf 62129454243941) (lf 3211631)) (node (lf 117110136283269) (lf 12101532530700077023240) (lf 1080995317913600174) (lf 136349643374616)) (node (lf 1324083581831888902) (lf 5436448785) (lf 16980598971) (lf 17047027838)) (node (lf 16174686381) (lf 14832853203) (lf 3195179) (lf 15301697636))) (node (node (lf 92919001325703) (lf 2105533) (lf 136905372803273) (lf 3424633)) (node (lf 32437673631771) (lf 8560262142083443753096) (lf 141303419347121) (lf 131951865233436)) (node (lf 1044931881915957384) (lf 6107619411) (lf 9335178535360133824700) (lf 14227767363)) (node (lf 3557072917) (lf 68725718491165) (lf 3547567) (lf 16912449643))) (node (node (lf 87420906365063) (lf 46734143692805) (lf 68727060930661) (lf 3441023)) (node (lf 104464276209806) (lf 1679437) (lf 2007219) (lf 131951999451166)) (node (lf 4094009381) (lf 121510330671253) (lf 17249050873) (lf 16912449603)) (node (lf 20938948632) (lf 1040471) (lf 3178833) (lf 20938948632))))) (node (node (node (node (lf 548871) (lf 9224227824150620029082) (lf 8523571231) (lf 3490133)) (node (lf 12013707411) (lf 97926681079912863791333380) (lf 68726792429613) (lf 98965710602256)) (node (lf 1302673) (lf 7315497029) (lf 1859763) (lf 12080021539)) (node (lf 15906250925) (lf 9003002017000365523092) (lf 3252619) (lf 117661166649416))) (node (node (lf 10000343173) (lf 16980091053) (lf 8707908163813707907236) (lf 3457381)) (node (lf 117108525670547) (lf 47833655336967) (lf 69826572574823) (lf 98966247473176)) (node (lf 95119098552453) (lf 647239) (lf 1153058410180968664) (lf 1597608)) (node (lf 11745419407) (lf 136903762026697) (lf 3408153) (lf 138552693194836))) (node (node (lf 13355835527) (lf 17114325167) (lf 66527500755017) (lf 3408241)) (node (lf 47830836387863) (lf 128107668906183) (lf 62129722695729) (lf 11275567132)) (node (lf 97318121824421) (lf 101553901283135817486237712) (lf 1711436586065690716) (lf 117659824472116)) (node (lf 1466419) (lf 8389369947) (lf 3326257) (lf 139653278580836))) (node (node (lf 110512261111941) (lf 581699) (lf 1080992018976014504) (lf 3219847)) (node (lf 120407194837147) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 11275583518)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 1153061709118554302) (lf 15302418532)) (node (lf 1098981675319574676) (lf 139103053717661) (lf 3375433) (lf 138554572243056)))) (node (node (node (lf 1106053) (lf 68723570810925) (lf 23623073872) (lf 3473751)) (node (lf 46730922074131) (lf 125908377215173) (lf 139104396091621) (lf 116557896908816)) (node (lf 1253521) (lf 14832771277) (lf 16712114405) (lf 14227767331)) (node (lf 15906218125) (lf 1540278906820018198) (lf 3416479) (lf 15772221512))) (node (node (lf 13221601413) (lf 139100905906333) (lf 13208364209916567371846) (lf 3408231)) (node (lf 117108525703317) (lf 118211393167559) (lf 69826572574767) (lf 116558433779736)) (node (lf 125905424130181) (lf 16040714439) (lf 140754200363224) (lf 15302197348)) (node (lf 62125695688721) (lf 1117012018962530504) (lf 3391773) (lf 14362173526))) (node (node (lf 40133852209159) (lf 17114325151) (lf 66528037642313) (lf 3506545)) (node (lf 1677910025) (lf 119310502109321) (lf 13577312605488242360368) (lf 109961632350236)) (node (lf 128104984289447) (lf 132505178546321) (lf 1711436585126035516) (lf 15772057652)) (node (lf 12148170899) (lf 8389369941) (lf 3522869) (lf 16643981414))) (node (node (lf 110512261243017) (lf 1630403) (lf 876643) (lf 3441021)) (node (lf 981886983952621714) (lf 1925325) (lf 1007667) (lf 109961766567966)) (node (lf 1925295) (lf 51132995510293) (lf 141304359002361) (lf 1925187)) (node (lf 1556658) (lf 1135028616763703452) (lf 3490121) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 12685107357) (lf 13134568226422340206660) (lf 3408225)) (node (lf 46730922074117) (lf 125908377182341) (lf 139104396091565) (lf 131951059927056)) (node (lf 417827) (lf 15906611405) (lf 16980549845) (lf 876579)) (node (lf 4228259887) (lf 14497276102) (lf 3547567) (lf 139651399532616))) (node (node (lf 7231862348606289805445) (lf 1432179320012783646) (lf 13208364209916567142438) (lf 3178861)) (node (lf 99516339626117) (lf 1646665) (lf 140203907735759) (lf 10201423896)) (node (lf 1026915284316102788) (lf 5436448841) (lf 8389615675) (lf 16107503728)) (node (lf 16174686383) (lf 1794139) (lf 3227943) (lf 138552827412566))) (node (node (lf 9739988966106397196292) (lf 17248542897) (lf 136904835899593) (lf 3252619)) (node (lf 14563877013) (lf 8560226109437932765320) (lf 132507192107217) (lf 10469818396)) (node (lf 792726454291169416) (lf 5839167571) (lf 9445872513900345131196) (lf 139650057355316)) (node (lf 33538661834789) (lf 8389369885) (lf 3326265) (lf 16108052592))) (node (node (lf 9887797121270329483268) (lf 46734412161093) (lf 1925347) (lf 3359103)) (node (lf 14832345237) (lf 1794243) (lf 2056437) (lf 10604036126)) (node (lf 3288703013) (lf 12544200348022960848916) (lf 17249067257) (lf 16107724912)) (node (lf 8120606745) (lf 1040475) (lf 3244363) (lf 8120606745)))) (node (node (node (lf 1409359877) (lf 12685058221) (lf 13134568226422339960868) (lf 3514795)) (node (lf 86321931657363) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 55528894275589) (lf 1695823) (lf 16443416757) (lf 16912449571)) (node (lf 7449600047) (lf 119311441764505) (lf 3326221) (lf 14227955796))) (node (node (lf 4764917767) (lf 1564847) (lf 66527500755045) (lf 3260783)) (node (lf 7822230220957683957892) (lf 12101532530700077006856) (lf 1144045712696787118) (lf 138548666662936)) (node (lf 11745435815) (lf 7583965257) (lf 17114816731) (lf 12080144436)) (node (lf 132503030833297) (lf 14832853147) (lf 3244331) (lf 15772450916))) (node (node (lf 110511187370119) (lf 2105521) (lf 136905372803241) (lf 3449251)) (node (lf 50029859676187) (lf 876621) (lf 132507057660081) (lf 136349911810076)) (node (lf 1044931881915941000) (lf 5839151123) (lf 9445872510601273245884) (lf 14228676692)) (node (lf 33538661720085) (lf 139103053766869) (lf 3178821) (lf 16913358972))) (node (node (lf 927837191354310790) (lf 55530236715013) (lf 62129722662989) (lf 3473791)) (node (lf 10671595673) (lf 5436448837) (lf 2056419) (lf 136350046027806)) (node (lf 3020201997) (lf 9003002018649834406084) (lf 17249050865) (lf 16913031292)) (node (lf 1531963) (lf 712735) (lf 3375445) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x78e0f184fd03d5 0x78a0f5c1cb03dd 0xdc23f8c0b70256 0x18143f9c54709da) (w 0x189c2c885930cde 0x9ec225841f0c4a 0x91c0b947f588fa 0x19b4311423d847a)) (q (w 0x156a3fcc6470fef 0x182a2adc55f09ee 0x19b4335455f8cf2 0x7d23fec6170ff7) (w 0x9342b381f58352 0x109c27c842c8fff 0x10b62538562884f 0xe0c24780330535))) (q (q (w 0x145c29d855506fe 0x13ec1c0436386c6 0x14e42aa43818712 0xdca400c5170713) (w 0x19e433b480386ae 0x151c3fd8646900b 0x74407648078996 0x15bc1c4480983a6)) (q (w 0x1d5424787488713 0x14643f5480b8ea2 0x9140b9480d8a26 0x104c217423b8476) (w 0x1d0c1d38744848b 0xeb43c2480f8ea6 0xea43d248118756 0x1aba409c8110f26)))) (q (q (q (w 0x204c35e86ad074e 0x16be33685ae9027 0x205629c85730ab1 0x205e30586790bfd) (w 0x194e2cc865309e9 0x20662bb857d0fdd 0x149a40dc6670be9 0x110c267481d8ade)) (q (w 0x1fac2b987ec903f 0x93c0f948219032 0x2096231852e9047 0x7ba413c4f10835) (w 0x19b43004829849e 0x20b622d84229057 0x18042c78617081d 0x187630f861c905f))) (q (q (w 0xdfa301c65f0c05 0x14e42ab48318516 0x20d615883969067 0x49409687bf02e5) (w 0x20e608586c2906f 0x1b4241dc6790cd1 0x5ca41ec6c9016a 0xeb43a9483f8372)) (q (w 0x2d43a148418e86 0x19e432248438f0a 0x1d52423c62d108b 0x14b2424c5130a1a) (w 0x2136424884b88c6 0x213e3a980b50f49 0x155a428c48f0ab5 0x1d12429c4fd0a06))))) (q (q (q (q (w 0x17e242ac5190a2e 0x59c17385c10c26 0x21660a181f090af 0x216e05481cf03cd) (w 0x6a42ec1c304c1 0x12e4270485f8562 0x8cc0f74861891e 0x1464111855890c7)) (q (w 0x59c2c685c290cb 0x219e27d83948b87 0x7ca434c24303dd 0x21b6120886b8286) (w 0x5ca437c1d303dd 0x14f40b94871892e 0x2b4057874490e7 0x72c0f3483d907a))) (q (q (w 0xb6418682da90eb 0x21e60c2817290ef 0x6a2e4c66d0b91 0x13ec2ac477b8ef6) (w 0xfa424a855a90f7 0xe8c1d687b490fb 0x1e4c1d2878690ff 0x1934302487f90fe)) (q (w 0x8b40f348818c4e 0x220e09f81f2845b 0x181a442c82f06f1 0x15bc29448878c3e) (w 0x217e137885e9113 0x1972445c1c302bd 0x20ac32d488d8cbe 0x224633c862c911f)))) (q (q (q (w 0x59a449c50903e1 0x211433b45c18b82 0x1982422c5630cef 0x3a41e045938b26) (w 0x223c29240e986d6 0x22560dd815e86d7 0x225e0dc812502bd 0x3d2376c6ed0035)) (q (w 0x62c270489987ae 0x8b244dc46102be 0x572116c1cb0a32 0x19ba44ec4610386) (w 0xf5c2a5489f8cbe 0x228e288852c9143 0x36a452c5770f51 0xc5425048a7811a))) (q (q (w 0x22ae14784289153 0x22b628883a70a59 0x18642f5c65f0bd5 0x1592458c2bd115f) (w 0x195c2c248b38a72 0x10a40c584a0916b 0x62c0af48b78846 0x5ca45cc4a1030e)) (q (w 0x17da10dc21b0456 0x22d6173800d116a 0x22ee20787fd0a95 0x106245ec6570bed) (w 0x72c0f448bf89d6 0x180433685e89183 0xf02462c2b91187 0x108a073c0e707c2)))))) (q (q (q (q (q (w 0x8bc0b943c18936 0x16342c5421d843a 0x162e0e7808a845f 0xb9c2ce86650be5) (w 0x61c26e88a88b1b 0x4b4212815f0852 0x22a6278841689bb 0x163c300862306e2)) (q (w 0x8b6052822c8c47 0x151a463c1d102e5 0x26c1b948c98a66 0x144c29448cb87a2) (w 0x233e3fe840e919b 0x103a468c50d0a51 0xe7429348d3867e 0x15040b945278a22))) (q (q (w 0x17be30f85ee91ab 0xdc22d5c5970b55 0x254364461f84f6 0x2366301866e91af) (w 0x236e2a584ed06e5 0x16442ca866f0c0e 0x322c8c5cb0b9a 0x108a2c2c5870b0a)) (q (w 0x68413045878a1e 0x143c29445cb834a 0x139c18884a28b9b 0x11f43c848dd89c2) (w 0x9ec3a448df8f12 0xc1c2a348e18e86 0x23960e581e491c7 0x1e222cbc5970b9d)))) (q (q (q (w 0x23922e7c28304fa 0x22bc20741318262 0x23a619f82b891cf 0xdca2dfc5bf02cd) (w 0x23b62a388eb91b2 0x19a41b984ed0a8d 0x13ac20b48ef8bfe 0x17de2fb82e691e3)) (q (w 0x152a479c21502e5 0x1804335837109da 0x1934325458f8b1e 0xae247ac61b0cd7) (w 0x9ec225840f115e 0x112c15c48af867e 0x1fdc2f448f784f6 0x23ee01881e691f3))) (q (q (w 0x14a247ec18903cd 0x15f429448ff8af6 0x19342f649018a1a 0x235a2d4c5a90bdb) (w 0xd1434648d78132 0x12742124903867e 0x241e1e88372920b 0x2352484c2430acd)) (q (w 0x14c42b648d588f2 0x1664305838e9217 0x159a2ccc3730bfe 0x1654339490d8a72) (w 0x243e27e81ee8b2b 0x1cf2488c3d711cd 0x22a489c72d07fa 0xd940e980a701c6))))) (q (q (q (q (w 0x38e1ce852c8117 0x14b2451c3ab1145 0x20bc4654915874a 0x14ba417c35707a2) (w 0xe4c3964917875a 0x246e2c881e09233 0xe4a48ec47d0a8d 0x83c2a4491f86c2)) (q (w 0x143c29649218906 0xb9c40d86109247 0x13ec1c9440b8816 0x206e289852c8c23) (w 0x23ca492c6731239 0x19e431048f3843e 0x200c46c854a8cf3 0x249e108809b07b6))) (q (q (w 0x1332071c51101c5 0x144c2954845908a 0x24ae1ed83729253 0x37606e80df10ad) (w 0x7b2496c65f0cf9 0x227c312492f89fa 0x2392499c5491263 0xda41ca48fb91f6)) (q (w 0x9ec4138374926b 0x88c3ef88f2926f 0x85c11281729273 0x18b641d862c842f) (w 0x79241dc8eb0a95 0x23ae0b581cd026e 0x16a615e85a901a5 0x7c249dc66d0c5d)))) (q (q (q (w 0x46c0f1493d8092 0x12c42598856927f 0x133432f86488963 0x6940a244b38c62) (w 0x2506284889303de 0x1662259c4b30861 0x12ca2ccc357054a 0x12ce20984a708fa)) (q (w 0x250e1bb88d90a99 0x105a312c65f0c49 0x24b431849459102 0x18ce3268632925b) (w 0xdd2300c93b0c01 0x24ee15b835711c2 0x189a4a3c47d0a91 0x140c0f346278c9a))) (q (q (w 0x227c32e464d8ab2 0x227e292854b0cbb 0x157c32c49498a66 0x39607282069297) (w 0x7b24a6c27505a9 0x23449f494f8486 0x1494447837292a3 0x254e2478556911f)) (q (w 0x25563d184a70f39 0xe3c20d86790c15 0x182e20982a504f6 0x14920d1c1a310f1) (w 0x141c0f246799296 0xd0c15f487989f2 0x13e428381e89297 0x8be117800c92af))))))) (q (q (q (q (q (q (w 0x3cc07a807301b9 0x242627b890892b3 0x152a4adc2a5086d 0x12942b3495d87b6) (w 0x1ffe29c87fe92bf 0x14924b0c4130861 0x7a22c9c64b0b26 0x196c292464b91fa)) (q (w 0x4ec11981f291fb 0x24fe104893e92c7 0xa944b2c4130869 0x25a612181ea92cf) (w 0x1ffe0e587ff0435 0x18c24b5c8d50acd 0xd0c34046318cbe 0x89c10c81728cbf))) (q (q (w 0x25be04d892a92db 0x5b60b4816d0461 0x7ca118c5030acd 0x16542a749718482) (w 0x12e446a45958c0e 0x1782303c56b0ad2 0xa1c45ec2e7117a 0x25ce0e58828850f)) (q (w 0x23540b9824b0ad1 0x1e5413d87c48497 0x12fe23a84be92eb 0x12f215ac26f0569) (w 0x9bc15944bd88ea 0xa7e136829e8567 0xa6a14cc26d0531 0x9b414e429b84da)))) (q (q (q (w 0x127e239849e853b 0x128a250c4730941 0x144c47244a388e6 0x230628988c092ef) (w 0x122a246c46b0919 0x11ac244448b88d6 0x4f608a813c8913 0xab2144c2650511)) (q (w 0x44c09042ad84ce 0x12d623684b48243 0x48a142c2650509 0x146c45541238226) (w 0x241628a89049157 0x226a4b3c44112cd 0x11cc45c489b8376 0x12ce21e84b29173))) (q (q (w 0x12c21b1c2f706c5 0x144c26e44b188da 0x362c4800c89bb 0xb9a0b3c5bd02cd) (w 0x17d417345898be6 0x17ce2fc82e68b7b 0x13d2173c5fb05cd 0x16c227ac66d0caa)) (q (w 0x19942c445b18bba 0x59e33381668b13 0x16d22dec6670b79 0x195c2db45b58cae) (w 0x174e32b85d28b6f 0x17922eec6570bc1 0x190431f45e18cae 0x166e309859a8bcb))))) (q (q (q (q (w 0x17ca006c6130019 0x176c2d645f38c26 0x16ee2ed85ba8b5b 0x171a2cfc5db0b3d) (w 0x176c2eb45c78bb6 0x176e3b9801a8baf 0x6a178c2f10035 0x9b400d427184e2)) (q (w 0x17d6385801a84db 0x6a2fcc7710035 0x9bc00d426384c6 0x9ce139801a84df) (w 0x6a175c2eb0035 0x1c9c00d42f785ee 0x184e3b3801a8bf7 0x6a31fc75b0035))) (q (q (w 0x1dfc00d46418ebe 0x195e3c1801a8cab 0x6a332c7770035 0x1dac00d46678ec6) (w 0x1aae355801a8cdb 0x6a385c7410035 0x1b3400d468b8d16 0x6600c82fa8037)) (q (w 0xbea009c01305f5 0xbb41b14017802e 0xd8e22c84dc85f7 0x4da26ec4410c15) (w 0x182e0f4864b0052 0x4c00b80190ef5 0x6342ac46cd8fb6 0x4b40e781e88e4f)))) (q (q (q (w 0x1d6e11e81ee8e83 0x1d7e3a182a50e95 0x1d8e3a884a70e95 0x1d9e3e3827b0f2d) (w 0x1e2a3b5c12b03d1 0x1f323b8c44d087e 0x9c23b9c43f0892 0x10623bbc8930286)) (q (w 0xc40f2477f8c4e 0xa123c1c8eb039a 0x13ac2a342858bbe 0x23ae3fb87fb0832) (w 0x22d61ad83591169 0xafa4bcc09506f1 0x254442497b867e 0x239c15f497d87a2))) (q (q (w 0x78c08d841a92ff 0xde41b8808d09e2 0x21ca4c0c82b0fee 0x21ce2ad8559030e) (w 0x260e288839d0a55 0x4da4c2c5390ad1 0x7940f380310316 0x261e2ad85590a06)) (q (w 0x1e0e0e6878303cd 0x262619a833b05cd 0x39a4c5c4a50ac9 0x1232073c53b06ce) (w 0xb9a246c5f30c76 0x262420783cd0802 0x263e12081ee931b 0x264e37f89918396)))))) (q (q (q (q (q (w 0x1c0a4cac3c506e1 0x26324cbc2410486 0x9244c2498d87ee 0xe0a4cdc5731333) (w 0xc5c2ac499d8176 0x26861578390933f 0x10ba418c3e31061 0x26124d1c413094e)) (q (w 0xcec20749a58ae6 0x11ac23684ca934f 0x46420c87129353 0x46c47249ab8226) (w 0x4340808682935b 0x1df423e8416935f 0x26c6132826b0eca 0x26ce23e83cf11d5))) (q (q (w 0x151a4dac2430ad9 0xe6c1c149b788e2 0x14dc2a549b98176 0x158a4dec20d1377) (w 0xdc20cbc1970332 0x20ca4dfc26904ca 0x18dc24549c18ae6 0x17f24e1c46b0b12)) (q (w 0xe4a1a3c3470b12 0x27161b085fd8736 0x181a4e3c5711165 0x15e41218261043e) (w 0x26de23589b69393 0x188a4e5c1790a9d 0x10d24e6c4850502 0x6544b0403f807e)))) (q (q (q (w 0xca421749cf8332 0x8843704327864e 0x88c43a43298446 0xf401f49d18a32) (w 0x274e2098416807f 0x275628c822311c9 0x158a4ebc24304c1 0x15fc3f44237846e)) (q (w 0x15e43f749d98ae6 0x105a4ecc9d90fce 0xd841c349db8612 0x277e23d855493bb) (w 0x5e624381790a91 0x26e628f83611371 0x9b2478c8f10a91 0xd844ce49e1806a))) (q (q (w 0x278e1a082be933b 0x5e624388bf02f1 0x4c00c80170c25 0x272e0bd89ca917f) (w 0x198a4f2c0bd0ca9 0x40407749e78bde 0xe1418983f081df 0x27ae319866093d3)) (q (w 0x1fca4f6c01904dd 0x1222181c2ff0606 0x181a244c5f30c76 0x15e412189c9037a) (w 0x4c00b86668c77 0x9824e4c7b10032 0x90413049ef847e 0x27ce27f856c93e3))))) (q (q (q (q (w 0x181a458c8b1081d 0x21d24fac579047a 0x27de28f82210176 0xbfc2a38931082d) (w 0xe741c949f9890a 0xc4c14d49fb86c2 0x440548383070a 0x27fe29e855693fb)) (q (w 0x280638084050fdd 0x5cc10d84970aad 0x278600b89e09407 0x17ca128c2510c0d) (w 0x17da502c40107ee 0x2652503c40107ee 0x15bc419499586b2 0x282e23e84d09413))) (q (q (w 0x5ca19ec33d081d 0x1f8a506c1bd036e 0x283e23a84790aca 0xe62508c3410d1d) (w 0x8242c74a138542 0x11f43114a159302 0x2f400d4a17879e 0x8840f14a198176)) (q (w 0xabc15889ec9437 0x28760c584a293db 0x105a50fc989081d 0x14d42a342ff85fe) (w 0x21dc14f82d89443 0x28660548a1890ef 0x158a511c2090a9d 0x6ac25e4a25900a)))) (q (q (q (w 0x28a64c288b3144f 0x20024cfc99f1411 0x1fd2515c49507c6 0x1544f14a2d879e) (w 0x24ae04a892a93c7 0x28be13c8485082d 0xab2518c9bf0eb9 0xc8421742ad8082)) (q (w 0x18f425a4321864a 0x18f6154813c864b 0x99c13282b90eb1 0x28d609f81ec9467) (w 0xa0e141809706f1 0x13ac2b684a50861 0x227e276889e946f 0x186630c888d0a49))) (q (q (w 0x14aa51cc32f0565 0xbb41f74a3b874a 0x160429743ef87e6 0x7ca51ec45d07e7) (w 0x14cc4034a3f8276 0x12f42b34a41894e 0x291628883849487 0x211623e85331089)) (q (w 0x1cc2523c357111d 0x111c2924a498886 0x29360e581f09497 0x23f2527c48f0aa9) (w 0x1cc250ac27b142a 0x13c44a14731888e 0x221c1bb494389d6 0x153420b84ed0c52)))))))) (q (q (q (q (q (q (q (w 0x1fdc47e43779286 0x10dc4b185629287 0x258e1528533094e 0x14aa248c49109d1) (w 0x10c06d4a518aee 0x15f42954a5383e2 0x24661ff891894ab 0x1cb252bc1050dce)) (q (w 0x1b9c52b836107fe 0x14240f74a57820a 0x98426c89c094b3 0x136648684b912da) (w 0x2462398c7310e51 0x1b1c373896f06aa 0x25024b7c10b020a 0xffc3968919106a))) (q (q (w 0xd0439481050dce 0x25bc4158617081e 0x246652b872b079e 0x1b9c20289a50e79) (w 0x6a40a2496f820a 0x15cc48649c18092 0x2926524873694af 0x1cea52dc44f0a49)) (q (w 0x1a1248cc91912de 0x2952342c919021e 0x101437349198a1a 0x25be12182410e7a) (w 0x167c4c446858d0a 0xe5c49e894094ab 0x15d429749418a12 0x297e2cf807694bb)))) (q (q (q (w 0x248a02fc05f04e1 0xda41c94a6188ae 0x12a4151842e94c7 0x133c47a840e94cb) (w 0x1a144b4872291eb 0x101408286e68d0b 0x1a14534c73d14cf 0x151c2408a048d0b)) (q (w 0xf444c686170ff6 0x1864207498d8a66 0x147c05a887494d7 0x29be498854e94db) (w 0x262e152898b085d 0x10a2538c341081d 0x233c2a7495792ae 0x4141ff86e694e7))) (q (q (w 0x29d634283a30e5a 0x157253bc23f03dd 0x7440f74a79893a 0x29f608586c694f7) (w 0x25bc1cf89a51225 0x270452b8a6894ff 0x7cc0f785090732 0x29fc4b78523075e)) (q (w 0x15f44c289129383 0x25bc4e08739074a 0x15a24e0ca750d0a 0x14cc39e8a698aee) (w 0x1c8a493c9270a62 0xe94396892703d6 0x1cf2493c3ab0e56 0x175c4938243131a))))) (q (q (q (q (w 0xeac0fe872b0baa 0x33439987250a46 0x7f64e0873b0d0a 0x7f439c844f14d5) (w 0x29d4394833f07ae 0x7f653e89c10e76 0x7ba2ebc51f03cd 0x90c2bc85690a06)) (q (w 0x7f439b8a670e7a 0x1a160d481f283fb 0x1134493c6590a49 0x27062268a14931b) (w 0x15d450ac4510a51 0x6ae0d581f494cf 0x28520fac3610729 0x1ffc2ac457b8af6))) (q (q (w 0x285628985390ade 0x253a4bcc27b12f1 0x13f443442318462 0x15dc53ec52914eb) (w 0x8a41f3881494ff 0x17462e881fa87cf 0x5ca540c57d1305 0x21c42ad4a83847e)) (q (w 0x21c611c8253047e 0x270e20d81811385 0xec2542c18704c1 0x2a1e294852f0a22) (w 0x19dc2654a898b02 0x2a2e1b0837e8cef 0x115c546c3a10a59 0x15a40d588d4951f)))) (q (q (q (w 0x1b9a548c23d0ad6 0x1cf4549c4051322 0x17462de85d0952b 0x25fe4bf80d11109) (w 0x244a54bc47d100d 0x1424024839914d2 0x2a660f781f30a06 0x140c0d58145129d)) (q (w 0x2a6e2bb85690ad6 0x2a7607e810101d9 0x51415981a705e6 0x74c1cc83930742) (w 0x7bc0f9850903a2 0x1cf448984050dce 0x69e4b78a991536 0x7dc39189691529))) (q (q (w 0x7f435281a70e72 0x7f602a894a834f 0x158a373c9690e79 0x25141ba4913925a) (w 0x33c1c7492d84f6 0x18142af85ed0576 0x33e1ab83750bfe 0xde24b7c2091359)) (q (w 0x10f420c49ad84f6 0x1ff42a74a998826 0x1ff61e9848111a6 0x1d9422489431361) (w 0x2a6e21f87689287 0x2a7e1bf80330705 0xf3c4df4aa18a22 0x2541e883789547)))))) (q (q (q (q (q (w 0x2e41488380954b 0x99c22788e8954f 0x167403b4aa984ca 0x2aae09681e28b3b) (w 0xaea556c06f0e49 0x4c13149e793ce 0x10bc3b44aaf8032 0x2ace114855a9563)) (q (w 0x28c255ac06f01b5 0x1d7408586cb07a2 0x2ade14783849463 0x15aa55cc9650ed1) (w 0x89c2ab4abb896e 0x2af624e85150a72 0x2612091c5b50245 0x27a41c145b58ade))) (q (q (w 0x27a628981e68707 0x1c9255fc50f14cd 0x99c4744ac188b2 0x1fe42654ac384ca) (w 0x23e44d847f9882e 0x99c3b2844b0572 0x289c2b44ac584ca 0x143c3b24a278aca)) (q (w 0x2b1e21d84410a52 0x212a564c4631159 0x198c2924acb875a 0x2b36554844f0bde) (w 0x2ada567c05d02b9 0x145c4184ab78a36 0x21ea418c3610736 0xea455a487b8a02)))) (q (q (q (w 0x293e28a8a4e95a3 0x1c92569c5010725 0x10fc2924ad588aa 0x2abe00b8aae95af) (w 0x2aba4ffc48f13fd 0x116c3924aaf8ede 0x12860c784a095b3 0x99413389e70a49)) (q (w 0x254e28a895293cf 0xe4a1f3c51707cd 0x17bc5194adb86ce 0x2b76222842f0c6a) (w 0x2b7256fc3a10a55 0x1d641358267094e 0x2b861a484e695bb 0xd24229828f05a5))) (q (q (w 0xdac1b84ae3855e 0x11342924ae5879e 0x2a2e1478a8a95cf 0xac4574ca6304c5) (w 0x2aba556caad05b2 0xc4213831115b6 0xb7416c832b01b6 0x1da2556caad00ca)) (q (w 0x229c1ba4aaf888e 0x9a4292865b1056 0x2abc48f875d04ca 0x2ab43ac89230ef2) (w 0x13422789e6914f 0x109c094872495d7 0x8fc11c81730926 0xa41314aed8ede))))) (q (q (q (q (w 0x141c0e980430852 0x2bb40f781f309fa 0x1d02575caeb0eea 0x7c23a0c51d0142) (w 0x2bac4534aed83a6 0x248c3bc8aad0eb2 0xffc08286ea914f 0x28ca453c8a70ec2)) (q (w 0x2b0445348e791ce 0x2b5656a8774955b 0x1d6256ccad9114d 0x229c56a8779159a) (w 0x16e2453caad15b2 0x28c202bc0570b36 0x166e292865b1056 0x12d2518c36d088e))) (q (q (w 0x224421a842f033a 0x2b3429285e50cb2 0xe3c1ff80cb0b46 0x9a417082670cf2) (w 0x334135800b000e 0xe7c3b083fd088e 0x1baa005ca310eba 0x129429c856d049e)) (q (w 0x10bc3be878107fe 0x20ac4488aa307fa 0x99c292865b0cb2 0x135421140cb84d6) (w 0x13f428385690ada 0x1bac12788290a06 0xb861fe878107fe 0x32c21d84430eea)))) (q (q (q (w 0xe8c1d487610eba 0x1da4453800b0eb2 0x11142c087748017 0x114417044d5958e) (w 0x208c09d843485c3 0x179c3c086eb1122 0x1dd456183fd07fe 0x1d843ac84d505c2)) (q (w 0x2c3bc83a5075a 0x9ac13388a70ed2 0x11ec1c487808017 0x187c20b83fd0786) (w 0x2b1441587f70a1a 0x112c561833f0bd2 0x1d94135826504d2 0x14342b7852a85c3))) (q (q (w 0x26c44408aa28713 0xff43c045a38efa 0x168e2d183890bcb 0xeb42d1843d0ed1) (w 0x179e3b282e10eb2 0xeac2f2851114a1 0x179e00585e70eba 0x1bac411813b1571)) (q (w 0x22441fe878107fe 0x1de422485250cb2 0x2c3b282670bce 0x4ec41186ea8bcf) (w 0x259433cc78107fe 0x10fc133889107fa 0x229e3b4843f124e 0x28c628883ab0a55))))))) (q (q (q (q (q (q (w 0x277e20b83c313bd 0x1df42868539137e 0x15d4518875d1546 0x18842ff826b04ca) (w 0x2ae60ec84f4955b 0x10d2556caad0bc9 0x2ab444883fd0cf2 0x209233cc26b04ce)) (q (w 0x1d6439283ad0b02 0x23fa33cc6790882 0x19e43b448ff8a1a 0x1dd44538779155b) (w 0x179e00587650bce 0x1d84563c39f123d 0x7ca56cc5e715ab 0x2a6c2cd4aeb8486))) (q (q (w 0x2a6e4f585248b37 0x2c3b28ad90b35 0x2bbe1e886ca8017 0xe940f785090725) (w 0x212c41a814495e3 0x22120a2c3a5034a 0xcfc04680ab15de 0x298c131877501b6)) (q (w 0x1c940a1845f02a2 0x99429681450eb2 0x2c3bc8af1074a 0x18420a2c5e70ec2) (w 0x1d840058779074a 0x5163ae81450bce 0xe4a0a8c33f15b9 0xe940a28aef9126)))) (q (q (q (w 0x179c3b0800b0ef2 0xcc06d400b95b2 0x244455441458056 0x1d6408586cb067e) (w 0x1e022f3c00b051e 0x146c528876902a2 0x546005828f0eb2 0x5460a885e70ef1)) (q (w 0x5441d58acd0ef1 0x546005828f0eb2 0x179e1d589430ef1 0x99c09d84350ed1) (w 0x1d82488c43b04d6 0x93c37583ff0726 0x71c32985330f02 0x244444981f303e2))) (q (q (w 0x10ec4d886211122 0x179c4a187791146 0x5442a1826b04d2 0x179e22f88a282a3) (w 0x179c3bc88a715a9 0x179e39281510eea 0x239a449c4511145 0x1b2c34483d70682)) (q (w 0xa3c3ac810b021e 0x2abc2f387650016 0x5443ba88930ef2 0x179c3b2828f0eb2) (w 0x2d44e841518016 0x1a261fe8ad48bcf 0x5cc365ca851065 0x7cc0e881a912da))))) (q (q (q (q (w 0x90c52b857303de 0x145c3b786890f02 0x1d920a8c1510efa 0x1dd4286857b155a) (w 0x221c5518ac30efa 0x1d640a8875d0bde 0xb8455687748af7 0x1d640a8875d0eca)) (q (w 0x14e44c5876885c3 0x20ac551877d0ade 0x299c3ba8ac30bd2 0xff43c082e10a1e) (w 0x1d640a8875d04d6 0x248a170c57b0c6a 0xe940a2829d1582 0x54400582e10ec2))) (q (q (w 0x298c41a8262853b 0x51600583ad028a 0x19e43ba42e1853a 0x5443ae87650b46) (w 0xb843b0829d075a 0x15ee1d68a6085c3 0xa742bd82e10ed1 0x51433c8760853b)) (q (w 0x10f422087750eb2 0x10ec49187650ed2 0x13543b44145853a 0xa740a283ad0eb2) (w 0xdc42068a32828b 0x196c331882b0bde 0x1d7413282690a4a 0x1de43ac8aaf02a2)))) (q (q (q (w 0x1d6c2f2429d828a 0x74c0e1815f0252 0x1dd444e814304c6 0x1d743b780cb0886) (w 0x1bc005829302a2 0x1c940a28779053a 0x50c57440cb8ed2 0x14942218775113a)) (q (w 0x2341ba882b0cb6 0x32c3b083a301b6 0x9a414e829300de 0x5443ae800b04ca) (w 0x1da439281450ef2 0x4f41a180568017 0x10bc21a8a330956 0x196433188910bde))) (q (q (w 0x1d643b4852513ce 0x99c22a845b0eea 0x3341358007000a 0x2c21d81450ef2) (w 0x5442cd40058e4a 0x143b281450ef2 0x4c00c8640800b 0x1902003c7a1002e)) (q (w 0x792005c09f0156 0x20fa02bc12d039a 0xdf414f40cb836a 0xee417341458066) (w 0x67409e41518612 0xae2135c42f086a 0x120419c8547060a 0xa7e2228a64853b)))))) (q (q (q (q (q (w 0x1aaa170c3cf0b1d 0x1ae400980170032 0xd94054858a8673 0x111c22787cc86fb) (w 0x162e11e890c89ab 0x15540c6820502e5 0x146c54542058ab2 0x14cc10888a08b1f)) (q (w 0x13761ab84dc8b37 0x22c22d1c4630e09 0x8fc51a45e5867e 0x45415284348cf3) (w 0x1c9638a86898232 0x218c2b147659122 0x26ac4988546907f 0x10c2431c71308fa))) (q (q (w 0x2f43b54893894e 0x9ec20d476b8a3e 0x229e08c81131143 0x1c82473c9eb0861) (w 0x9044b486e5080a 0x239c292490d83d6 0x8fc44148e7894e 0x1a2654d86889223)) (q (w 0x250e1b0839b156d 0x15f438d88e70e39 0x239e08c81150afe 0x1c4a4d8c5131475) (w 0x15d429447f58fea 0xc5414c49e788be 0x11643fa871a9467 0x1fd61e7811308be)))) (q (q (q (w 0x224e08c81151125 0x15a401c3cf1005 0x1b1251ac51d042a 0x23405781e10422) (w 0x24343838113022e 0x16841fd858894c3 0x152c18483d7013a 0x2400181e10a92)) (q (w 0x172438b87090226 0x13d4066835d0ff6 0x45c08c890d0e0e 0x2622387148007) (w 0x1b1204ec4470d11 0xc10885a18216 0x1c6a001c90d0e0e 0x1a2638989ab08fa))) (q (q (w 0x26ae21d845908be 0x14a42bb83fd0e41 0x1fdc38289ab14cb 0x7dc38e4a678a22) (w 0x1c1c3878a67150b 0xe00186a3121a 0x1c1c0fb8ad10d45 0x12dc5704a67921a)) (q (w 0x2a8e0fb86a29517 0x24343838a6714c2 0x2984456871c94c3 0x14a2530c7050876) (w 0x144421d8a678aee 0x298438680090e3a 0x1c12004c5330e42 0x14442bb85291356))))) (q (q (q (q (w 0x29863fb85330e42 0x5cc031812702bd 0x50c09f80cb0bea 0x7bc0f981d303a2) (w 0x1a8c2fac2430e32 0x243438381f70e0a 0x298438e85330e42 0x1a22554c70f0006)) (q (w 0x274386846108b6 0x1fdc00487050e2a 0x1c3c0018a610e3a 0x1b92001caa90b92) (w 0x90c12087210812 0x41420286e48013 0x243438381f70d46 0x2742fa8720813b))) (q (q (w 0x17260fb87050d46 0x17d648687070876 0x17d62fa800311f9 0x1c74387851114c9) (w 0x168c38646898bea 0xc31786890e4a 0x14a2001c5f50e3a 0x111438d85110b02)) (q (w 0x1c3c456870d0e2a 0xc21d85f50e3a 0x168e0e881ec8007 0x17d608283ff0dc9) (w 0x84404d83db1235 0x24343838113022e 0x18843b2870c8d13 0x1b9621d89ab08c6)))) (q (q (q (w 0x7ba392c3cf06e5 0x1c82004c4fd0012 0x194c299800914ce 0x1b941e783730bfe) (w 0xd5c08c81170e0a 0x1a8c48687070132 0x1a8c54280030bea 0xe48687070bea)) (q (w 0x982004c3cd134d 0x17d435141178412 0x229c38945f583ee 0x14041c346538e1a) (w 0x265c2da87208dcb 0xc38f83ff07fa 0x1d9625c896c8007 0x295a072c1d101c9))) (q (q (w 0x129439088ad8486 0x46408a84311126 0xc2fa871c9127 0x2212001c90d0e0e) (w 0x107423d84e90666 0x2644d686050c4e 0x1a8c38683cf04f6 0xe941d0871f0e26)) (q (w 0x14bc47f870f0a1e 0x70c22f85270a52 0x243438381190226 0x1c142c080030e22) (w 0x1c4421d80e2883b 0x38c38845278006 0x15dc4c145f58006 0x246e001871111fb))))))))) (q (q (q (q (q (q (q (q (w 0x9d41bf83c311a5 0x18d43fb861d0836 0x1c8425384310c5e 0x1c4c38687151236) (w 0x149c2fa845908c6 0x46408981150e0a 0x14441b0841d0e36 0x149e0018711073a)) (q (w 0x10ec22c84630ca5 0x28ea2fac5270e1e 0x1fd438f46538a1a 0x1c3438a88911126) (w 0x1c142fa84630c42 0x1c3c20e871b0876 0x176411b45f58a4e 0x18cc2028a050cfe))) (q (q (w 0x45452084310902 0x1c240b281610232 0x1c3c1e785330e2e 0x107438d84a70a4e) (w 0x1c7c19f8715088a 0x15dc2be870d0e42 0x1c4429685290742 0x17d420e871b0006)) (q (w 0x218c21e8714822b 0x15dc3908533079e 0x149c387841d0e36 0x143438f850f0e26) (w 0x28b43864119822a 0x1c7c08c852f0742 0x454287850d0e26 0x1c6c00187110226)))) (q (q (q (w 0x17d4293870f083a 0x1c7422688a68227 0xcb425f41158226 0xa6208cc4e109d2) (w 0x172438e4035806a 0x58648687070226 0x58421d8a9b1125 0x1c5438d81130e3a)) (q (w 0xfb424a855682cb 0x7bc438810b04a6 0xd841b381650e32 0xe4c28084fb0a12) (w 0x26b211bc0030e22 0xf4438981151102 0x1c1436284550136 0xe8c387870d0216))) (q (q (w 0x24343838237073e 0x5940b080030e22 0x1c1c089871d1546 0x8a443e4115921a) (w 0x45608a871e82c3 0x276089809d0e39 0x1c3c0018ac70e21 0x45408586c50d12)) (q (w 0x1c1c089871d1546 0x1a242d04115921a 0x113c473871482cb 0x15cc2bf87210e36) (w 0x1a8c1d1870d022a 0x1c1c089871d03ee 0x4560018711121a 0x1c3c08a81650e3d))))) (q (q (q (q (w 0x1a8c0018711073e 0x1c1c089871d03ee 0x21a43904113921a 0x1c441c98509013a) (w 0x1aa2001c1130006 0xc6c2504005800a 0x44e1898144813b 0x2af208ac50d1411)) (q (w 0xe6c2c741458ae6 0x5862bf816082cb 0x258211bc43f12c9 0x7dc0024313887e) (w 0x107628a89fe865b 0x54224ac39b15c5 0x147402b415188d6 0xbee1ef82fa80af))) (q (q (w 0x27f2250c43d1345 0x14e44cf45278a3e 0x1236235848c8b1f 0x261a180c30113f1) (w 0x146450145a18a32 0x5e60bb81788b93 0x149a26cc57309b1 0x15bc2c7452786ca)) (q (w 0x17661ec89cc8b1f 0x1dea181c3d90605 0xe522fac73900c2 0x2752344c9350eee) (w 0xf3417346a3824a 0x644f046a9878a 0x1c1655c83748d8b 0x1c1e31784f71315)))) (q (q (q (w 0x6fe24b81bf09d1 0x259a384c45f11fd 0x30c1c746018c02 0x14a2386c2a506be) (w 0x11f4539470f88be 0x1741384711867e 0x182e28480290c16 0x104c389c2a5085d)) (q (w 0x1c5e3df88be8e2b 0x2aca38cc5390a15 0x13c4447471b8ae6 0x1fbc4b987008e3b) (w 0x3c05f471f8eaa 0xa941c74721802a 0x218e23f84168feb 0x3b2438c3670731))) (q (q (w 0x1daa43ec0fd01fe 0xd04535476b8396 0x55a453c3d71127 0x11d447980cb0352) (w 0x9b41f88386917f 0xe1a473c2eb05ee 0xffc3dc429b8536 0xff438148ff880a)) (q (w 0x1eea47fc8ff0de6 0x159c47f490d888e 0x22fc082825304ba 0x140c28488e700ba) (w 0x147c3a0812d03d2 0x88c1cf876b016a 0x159a45fc221042a 0x25243f1825304ba)))))) (q (q (q (q (q (w 0x1b6c3ed844d07ae 0x11d43df878f0fbe 0x8241d583a908f2 0x7ca48dc2210446) (w 0x147c3bb88e70282 0x246c47982210446 0x2d412988bf0ed6 0xbb41df829a8eef)) (q (w 0x1ddc1b2837d01d6 0x1dac05a851f020a 0x22fc11082150752 0x147c30588e681d7) (w 0x3ac43a429b816a 0x55a075c0b50a3e 0x29bc54c41418282 0x5560aa80da85db))) (q (q (w 0xa6a1bec0eb016a 0x88c3b5815d159e 0x149a14dc12d0442 0x4b40ae829b00de) (w 0x36a14dc0eb04b6 0x2d41be829b0292 0x5ca14dc0eb14da 0xbe402e80cb0282)) (q (w 0x14240e7838311ce 0x854110829b03d2 0x147c536821f0446 0x3ae075876b016a) (w 0x5061a283410f21 0x106c20b81810915 0x64345418189e2 0x85634a80170026)))) (q (q (q (w 0x133a14dc56f1165 0x12321bec195033a 0xe0e26584cf02f6 0xefe27c8505070d) (w 0x256206ec00301b9 0xc258448b8006 0x13e600188b48963 0x1612117c003045d)) (q (w 0xc00645278006 0x161600185c0801b 0x16fa2e0c0030b85 0xc0b345bf8006) (w 0xe001885682cf 0x1ed22e1c33309d1 0x1ac2305c6bd073e 0x182e305839d0756))) (q (q (w 0x1dde3cc83a50d5d 0x27e04f80ab0ef5 0x2ae291860b0eed 0x182e3ca83410d35) (w 0x14f40f8813f02e5 0x16dc09e47778a06 0x118c54645bf8b7e 0x22ce19f84ce90af)) (q (w 0xb9a45ac4591245 0xcfc14348bf845e 0x246e12189a491cf 0x155c2ad853b07d9) (w 0x1d963b28a569247 0x24d60ae802902b1 0x197e35d865f0d59 0x256604c80930da1))))) (q (q (q (q (w 0x19ac25683230995 0xfd42fb44ad8cc2 0x4fc463496587f6 0x25ce0f981ef118f) (w 0x1d6e0f988c70eb5 0x22fa463c23d0ad9 0xea41c0498784ee 0x1cd24c5c2910166)) (q (w 0x10924cfc7d70386 0x11cc1778423006a 0x2242ed403588ee 0x11e447d81e70a16) (w 0x14642ab408988ee 0x155a2edc47308f2 0xff450749a38a1a 0x26ae1d289a78f62))) (q (q (w 0xe624cfc443133d 0xd1453549cd89f6 0x10b6299842c93c3 0x21124fcc1f70e9d) (w 0x11e44d14845894e 0x260c3d049a388e6 0x27fe1e88a6a93fb 0xd2501c50f151d)) (q (w 0x1ec201ac50f01c6 0xa842504a0587fa 0x283e2be89a29413 0x97c23c84750acd) (w 0x164c40f425584aa 0x6b44cf8593868a 0xbe417a81c1042a 0x9543f184a705de)))) (q (q (q (w 0x207e39a81c30fae 0x207c3ed825b141d 0x8042e0481f8fbe 0x251c14f82e702fa) (w 0x22441dc8a2f0832 0x29040cd87f70ff6 0x211423e86470c8a 0x1c5c26784130966)) (q (w 0x1e3c21d84590686 0xbd417788250a5e 0x129c3b7846905f2 0xee400148458a66) (w 0x151c20c817d0402 0x28bc4a3829f0336 0x11a420984b308fa 0x5f622285330ede))) (q (q (w 0x1ec4100c2a50571 0x11642c3803504ea 0x12ce15b847708e6 0x158c259817d0e2d) (w 0x1fec44888050bd6 0x191c32286490fee 0xbbc2228343099e 0x14cc25382f905ea)) (q (w 0x1e3c1d08a0482fb 0x164a0bec84502fa 0xd842854343894e 0x147c0e5847708f2) (w 0x1f6c4cf83428967 0x1f5c12a87e302fa 0xbd40e082150386 0x6b439a82ef05f2))))))) (q (q (q (q (q (q (w 0x5f63e5825f103e 0x11cc23c850d0aa9 0x5bc49c85da835b 0xf0c53542158fbe) (w 0x97e05180da84ab 0x5bc3df88370849 0x147423b847302e2 0x143444441718f7e)) (q (w 0x6b60d687de8687 0x1ae1d1806b05b5 0x6b61e183cf0359 0x1cd216dc0490565) (w 0x12ac001447782e2 0x164e29985488a17 0x14ba2edc3fd0fc5 0x23443ef46499356))) (q (q (w 0x1e3c1d087b0903f 0x2904476833f06ae 0x1f2c21e8533035a 0x1e843f1847d0132) (w 0x143c28889090f7e 0x207c46685290e9e 0x13843eb86490d72 0x14bc239847502fa)) (q (w 0x176e2bb85da8c93 0x24543d8881f8c92 0x282403548378d72 0x19a43c786951122) (w 0x1ec4199833f068a 0xf3c40f88070a8e 0x1efc3d0847d087a 0x1ae441b850f0a22)))) (q (q (q (w 0x129c2be87df0a66 0x1f8c2c087d70f96 0x1efa035c6490aee 0xd419f8445152e) (w 0x1f2c25385330f1e 0x15dc3f185810fae 0x1f7c07187a1079e 0x13e201ac6490afa)) (q (w 0x12844b082830082 0xcd447688910c06 0x264334866f0676 0x10f43a78547100e) (w 0x14b43df851308fa 0x1e841d08a03079e 0xff43d880e3006a 0x14cc3e584a700d6))) (q (q (w 0x15f43f187d70fbe 0x1dbc23485770b02 0x216404440358c92 0x3600685b880d7) (w 0xd43eb845f0e69 0x11f419f8a408113 0xf3c4fd87a088d3 0xd421d878f08d2)) (q (w 0xf5c36d45b98f96 0x6b44fe87b08c93 0xfb44c189a6835b 0x14344d185550452) (w 0xbe417784790fbe 0x289c3f142f988e6 0x22426082f508f2 0x11a41fe81ac8d2b))))) (q (q (q (q (w 0x1f2c21d82f90d2a 0x1e3c22c87bf0112 0x33a0d6c03508c6 0x6b439a40cf84f6) (w 0x16e42ed87b0835b 0xd422c84630f7e 0x15f43ef85770fc6 0xd604481ad0e6a)) (q (w 0x22620b88f90571 0xdfc52280af07e1 0x151c46c861e835b 0x16e630e88d285f3) (w 0x27e2023c0470565 0x85601a87db042a 0x1b6a2edc27b06e9 0xd4453583d7021a))) (q (q (w 0x1f6c19982f505de 0x118410ac215006a 0x11d427284e10876 0x1cd42bc817d08e6) (w 0xbd6230873485df 0x5f4239847509c2 0xd40fb87da8d2b 0x10ec34a82148edf)) (q (w 0x11cc23a84e509c2 0x85635c87d702fa 0x1e8436d89b90f61 0xf0c1e783d707fa) (w 0xccc01a87db14d6 0x1a5421f84768d2b 0x5f427180350fb6 0x1f2c4fc847308ea)))) (q (q (q (w 0x2702239c0350fb6 0x12cc3d08477879e 0x27e401a87db02e2 0xd43ed83fd0f62) (w 0x1f8c239878f0e6a 0x1f5c2bf87df05de 0xff425987b082e3 0x884324894888e7)) (q (w 0x12ce01a87db0412 0x1d3c23b84730f41 0x1f7c22a87bf0ede 0x1f6c17787e30afe) (w 0x1f5c0b88735006a 0xbbc17a878e85df 0x1f5c35c821502e2 0x30c064822e82e3))) (q (q (w 0x14dc10585488187 0x1f6c22187ca8193 0x132a10ac171006a 0x1aa0bdc4cf02f6) (w 0x103a035c5190396 0x24e403542ef879a 0x1f6c0b781f70e9e 0x1f7c39a86b9006a)) (q (w 0x11d423c89b480d7 0x12cc4f886fa82df 0x5bc3f18583080a 0x150c0fb874f042a) (w 0x1ae40b884c100d6 0xd601a87db02fa 0x1ae16582c1084d 0xcf20b8c4eb0861)))))) (q (q (q (q (q (w 0x67c218417d87a6 0x2cc06d419b8336 0x8561d18ab4833f 0x209a160c33305a9) (w 0xacc1cc42cb84f6 0x101408286fa85eb 0xd601a816f0fc6 0x30c11782ab071d)) (q (w 0xa044ed83708187 0xaae29b854882df 0x1b0219ec4cb0fa9 0x8e454144739236) (w 0x1f7223ac03503de 0x12a23cc46b1192 0xd42c5404b80fa 0x8f601a823c80fb))) (q (q (w 0x12ce1ec83c90bed 0x21a2183c3070a9d 0x15a22c1c56d0a06 0x192629c858b8486) (w 0x13fc21146958eae 0x1d5c2b986948d73 0x5ce01a81728d2b 0xd8a11dc0350475)) (q (w 0xd446e4363806a 0x87601a821c8db7 0x23ca37dc035116d 0xd410b4735806a) (w 0x68e01a81a2842f 0x86a3a7c03512d9 0xd4125421b806a 0x1dbe01a87fe8497)))) (q (q (q (w 0x21ca009c0350025 0xd400b478f806a 0x6601a8018802f 0x27d22e4c0350b91) (w 0xd426c47a1806a 0x1ec601a8a0c89b3 0x27b23dfc0351429 0xd454847cb806a)) (q (w 0x81601a82048faf 0x1b12065c0350195 0xd44b946c5806a 0x1f7e01a88c68fb7) (w 0x1d6a3b2c0350ec9 0xd43bb475b806a 0x1dde4db87dc806b 0x1c2a3f1c3cf148d))) (q (q (w 0x24fc2a747ff8026 0x1a543aa481f91d6 0xa0406182e6904f 0xdcc1b889bf011e) (w 0x1b72061c3570506 0x30c3e942838202 0x196c32c882b0abe 0xfec4b486c10a4a)) (q (w 0x1fec40f40c387ea 0x20de080869e903f 0x1a9c3f188458136 0x1ba2439c6bf0d42) (w 0x222604c88d70202 0x22243f181f70ea9 0x30e1ff80c310e6 0xa044b285d303f1))))) (q (q (q (q (w 0x141ab871f15ca 0x7e606181d5019a 0x11f4292881f0cb5 0x1ba404d88388ba7) (w 0x7e406181050e3f 0x41438140c3948e 0x1f8e40b87f483f3 0x1b72061c3ff0185)) (q (w 0x1aec55580950442 0x239a40bc08d0f82 0x18741328a6b0012 0xfec40fc5250cc6) (w 0xd5c572802507ea 0x115428e895690e7 0x40436a48b7825a 0x22dc35986f5012a))) (q (q (w 0x2b9413a8873102e 0x2341ff81a706ae 0x2aac04a8328902f 0x23440b87c50d7e) (w 0x30c1ab888f034e 0x205e09f87348653 0x222435388450d41 0x5c3ff484587fe)) (q (w 0xca442247ff8032 0x4a424984248653 0xca4523484588aa 0x8f412e85688653) (w 0x2aac0f4821f0a06 0x21ce3e0812d0a3a 0x1bd45728275116d 0x22261ab83ff0e02)))) (q (q (q (w 0x20ac1b88025103d 0xfec1fa85250cb6 0x414444481f86ae 0x207e046881f10e6) (w 0x207c08283ff0e3d 0x30e0618329034e 0x11540948493084d 0x207e08288fe8e3f)) (q (w 0x30c19488738716 0x8f430340c3948e 0xa64031815e8653 0x30e48d80c28c0f) (w 0x291c04a81010dc5 0x30c360838b11fe 0x20e60828838812b 0x25604a80c310e5))) (q (q (w 0x9aa061c12f02b5 0x104c20d403f807e 0x1a7c04d86a684d7 0x2784343488991ae) (w 0x107e23e841e911f 0x19b245bc23d0eb5 0xf3c41348c7854a 0x1c1a468c969012a)) (q (w 0xf3c04a47079056 0x1afc4cd86a091af 0x235c46883ff03ee 0x2541e8883891a3) (w 0x1cea468c8d107fe 0x4b447248d99236 0x8b432b48dd8a3a 0x23fc1e8886d0dc6)))))))) (q (q (q (q (q (q (q (w 0x14640e5822311f6 0xe2c0fb87ef0eae 0x1b0446b873d012a 0x23141ba409591a2) (w 0x23444398094845b 0x9840dc875a812b 0x5c00d475b8486 0x2162439c0130032)) (q (w 0x1d3c13048c58396 0x31c4cb81ee91a3 0x239e11c817291af 0x25c2479c3d10dc5) (w 0x4fc0b948f9827e 0x81e11d8971040e 0x146443a88f90435 0x1464111864c9213))) (q (q (w 0x116c065815e8c9b 0x25248ac12d146a 0x50c44e409587fa 0x239e11f88e69273) (w 0x8ba13ec27d130d 0x5ba047c08f012e 0x25e3fb882b0826 0x13320b7c1f70d55)) (q (w 0x29ec0b944cd895e 0x24d409c8158927f 0x255e08586ce926b 0x25b60e1857f04c1) (w 0x17da4b9c1010ddd 0xd2425f49878b6e 0x4ec21887c8933f 0x22440f8846f08da)))) (q (q (q (w 0x268e04a85250cb2 0x268a4d3c1f70d6d 0x149432d84f5038e 0x254237835708e2) (w 0x109c04e8036812b 0x1c1e383861e838f 0x1d443af88af0e91 0x72c32584748ebf)) (q (w 0x1fb24d5c5131347 0x19e439a49b592d2 0x72c4da851303ce 0xffc37449b5811a) (w 0x11643af49b98202 0x14a43878acb1082 0xf4443484fd14a2 0x15dc4dc86c91112))) (q (q (w 0xff44da87530eae 0x239c0f6475f812a 0x26d647388829083 0x1bfa4dfc21f0e6a) (w 0x1fb40f582410812 0x25da4edc09512d2 0x276c4df8475024a 0x180449d49db8396)) (q (w 0x1d2c3a18a3f0e92 0x29d4294845908c6 0xff43ab82430aee 0x2543af89db0ea6) (w 0x1d7e09489048c03 0x187a49dc05d0ef5 0x10923f1c3570fc6 0x5ca4edc48f08aa))))) (q (q (q (q (w 0x86c02b8879120a 0x4b40ad815f0342 0x68623e808880af 0x28ca10dc1970999) (w 0x133621484250066 0x5ca482c19302e5 0x79c0f181cd024a 0x27d62bb87d293db)) (q (w 0x24924a2c94506e1 0xdc44a2888709d6 0x924534492588fa 0x277c1b849f98dd2) (w 0x27f611486c893bf 0x1c1a125c2510495 0x912128c41306ae 0x17413947079122))) (q (q (w 0x115402b89db00c6 0x133202bc12d0e82 0xec2266caab10f2 0x9ec4a2487988c6) (w 0x276e1d68824928b 0x85c11284b90db5 0x27e61ff89f8844b 0x1374306882b0e09)) (q (w 0x104c13d83570fea 0xdd40ec841a89bb 0x76641587f709ea 0x109a20dc2a50941) (w 0x1c1622d812f0526 0x1f6a153c2a7117d 0x17a447b4a058476 0x282608d8a9891ef)))) (q (q (q (w 0x8b249ec93d04dd 0xd5c13d833f054a 0x249613d8924845b 0x1b7a506c5990f9d) (w 0x1fac1088a0f8202 0x7760ee8418942b 0x1af2516c1db0a9d 0x1bfa519c095020a)) (q (w 0x2545198a3f87fe 0x291e1fe87ec9467 0x140c2a58a370f9d 0x208c4148a150276) (w 0x17fc44882490fd6 0xffc37f88870ce6 0xf3c1ab809906e6 0x18045198a470fd6))) (q (q (w 0x101437e4823812a 0x28563f481051053 0xff447f81050d81 0x28ce41185770716) (w 0x2082487c259121d 0x166c1414a3787fa 0x19cc3f482838dfa 0x2641e78373110e)) (q (w 0xd142074a5786ae 0x2984083869c94c3 0xffc52b83fd0e06 0xf3c1b9882b0c2e) (w 0x28da52bc09906ae 0x16045198a57012a 0x28ce30088230aee 0x13743f18545082d)))))) (q (q (q (q (q (w 0x18343fb841304f6 0x13a23f1c3570fea 0x41c34c4a658696 0x29b622c85cc94cf) (w 0x261a492c3cf1249 0xfec1fa803f145e 0x29be24984e8930f 0xff427e88690fa5)) (q (w 0x170a53dc7cd0e1e 0x28cc53d45c388f6 0x24961ab89251046 0x1f8a2dbc5b712c9) (w 0x180420982a5130e 0x181431385ff1122 0x24941e783570c3e 0x8442ca47e3800a))) (q (q (w 0x1e5a2cac3cf1196 0x2496377840510d2 0x276c294810509fa 0x16544ab498788be) (w 0xd5c4ed898711be 0xb4444d4595882a 0x279a36dc4e70db6 0x13dc2c548df94ea)) (q (w 0xff453e86c0930f 0x1f8c2ca86ad08c6 0x16564118a330c02 0x4ec2748a1d02b1) (w 0x104c21882e90692 0x105443487d3097e 0x22440d584a50386 0xd5c04c83730bfe)))) (q (q (q (w 0x13f420a81c30db6 0xff429785290762 0x28cc1c5836d08be 0x16541e780cd1046) (w 0x261c52846db8c02 0xdb41d88a570fc7 0x3344118a330716 0x261e36d86010b2a)) (q (w 0x261c2318a7d14ad 0x28cc30085950db6 0x42c36a45959046 0x4141ff86f48db7) (w 0x1b6a4c3ca6d0d66 0x16544c346db94da 0x1f1a4c3ca331046 0x1f8e29784590fc6))) (q (q (w 0x13f428788690f8d 0x1f8c1d884630a52 0x16544c380cd07fa 0x208c519838b06da) (w 0x1f4411687c48b2b 0x14bc22f84590fce 0xe2c1b682b70762 0x94438787e68fc7)) (q (w 0x1b8404d83d1045a 0x276c3ca87d10216 0x1fbc2318a7c845b 0x1afc04c87e30f2a) (w 0x1fbc53687c5045a 0x28cc300859507fa 0x150c51b422d9046 0x165604a822d04a3))))) (q (q (q (q (w 0x1fb23f1c1010dfd 0x28fa411c3fd1332 0x1ae42aa4987820a 0x1ae628a849b051a) (w 0x1bfa4ccc91b0fd9 0x982411c3ff1046 0x70c24b8a1d91ce 0x2542ca88229467)) (q (w 0x1b40af422d845a 0x20ac3fb89de946f 0x1fd426e860d0a62 0x1376209827b06ae) (w 0x1fdc0ec853113bd 0x26c37141d99056 0x104c13d81d893bf 0xfc19b85b683b3))) (q (q (w 0x7642f4862f0572 0xd5c20984dd04f6 0xfe15285950c02 0xfe01f891b0f8d) (w 0x116401f891b0fa5 0x143400283fd0a52 0xffc377403f8b2a 0x14ac23183b1020a)) (q (w 0xe2c1b6803f0a52 0x14aa01fc5950a1a 0x1434066852910f2 0xfc0ecc36d0716) (w 0x8f201fc1a70b2a 0x13762b48145828a 0x289a2dbc2291029 0xfb4179856509a6)))) (q (q (q (w 0x1434419858f102a 0x1434294810b0a72 0x99413e487986da 0x26c2cc87c884fb) (w 0x1b6448c83ad0f1a 0x21e22ccc03f0216 0x166443cc74d0446 0x1f8408586d907a2)) (q (w 0x166601f857d07fa 0x166435b81d90e65 0x1b620ecc03f0afa 0x29b40d345998216) (w 0x26c49687bd14af 0xeb4085878d0db2 0x11bc23583571232 0x2612496c03f0afa))) (q (q (w 0x1f842be80c7132e 0x1adc496887894eb 0x7641fe87e114ea 0x240201fc03f0afa) (w 0x8ea01fc03f0876 0x7662ab8261092e 0x21e63648889120d 0x1b7a09ac1890269)) (q (w 0x1ce2496c10b07a2 0x112c3f24a75845a 0xd242744a7b8f86 0x14ec3d8828d0d8a) (w 0x572362c4250846 0x13fc3624a838196 0x123c28a8953083a 0x4141ff86f68d8b))))))) (q (q (q (q (q (q (w 0x1f6453a49538d6a 0xfc4c386bc94eb 0x1aec36286b2950b 0x1b143974a8f8d5a) (w 0x1bd2548c7290e6e 0x13a254bc6ef0d8a 0x123c4288923061e 0x102454b4a9b8a2a)) (q (w 0x2a5e08280950876 0x41454b84090df9 0x2a6c12187c68813 0xdb40e1810b04c2) (w 0x2a5c32487e8952f 0x10ec5478a910812 0xff44ec4409812a 0x254221843f0812))) (q (q (w 0x10264a98543150a 0x2a0a4ecc03f14e9 0x2a3e0378a75827e 0x8644ec843b0e72) (w 0x10243a787930d7a 0x6a427049d9807e 0x1d3c24781a99506 0x255c36a80cb00de)) (q (w 0x8a410c86c70dba 0x1e44547873692af 0x1d3c0658860951f 0x1a9435d86c10d66) (w 0x218439e4a918432 0x1d4245472f8e5e 0x1a343c686ef01ea 0xfec53a806900de)))) (q (q (q (w 0xf4446586090b62 0x26c04a843b06ae 0x1ec439781050326 0x2a3c04a843f0876) (w 0x10ec10c82090e9e 0x2a444ab80950886 0x10ec204800507fa 0x276404a843f0886)) (q (w 0x32c0d4407592a6 0x1d44405806f0e9e 0x1d43a186a70e46 0x102411182190a86) (w 0x25421f84430876 0x1d3a03ac95313b2 0x1cdc35d806f14ea 0x110c03a857f0f22))) (q (q (w 0x8644ec80950876 0x25203ac9530812 0x254c03a8a85088e 0x64e22986c480eb) (w 0x208a0d4c6a311cd 0x1026128803f807e 0x6400980170c7d 0x1a360fb874a8917)) (q (w 0x1b163e381930f2d 0x1f4a397c75b0fd1 0x236439e480b8eb6 0x23fa411c3fd0a86) (w 0x21743ad88618482 0x2541c584490e5e 0x1cbe411840907fa 0x1b163ad86c50fd1))))) (q (q (q (q (w 0x1cbc36284431015 0x208c20483fd012a 0x1cbe09f89348d8b 0x1d3c3adc9b5034d) (w 0x1b16362880b844e 0x208e3a884430e95 0x102403a809503ee 0x25246cc6c50afe)) (q (w 0x1b142bf84090ee6 0x1f0422187ba926b 0x24d452488dd12a7 0x15fc204809511b2) (w 0x1b1646c82230d8a 0xfc04a84470d19 0x94401fc6c500ea 0x1d426a809480eb))) (q (q (w 0xfe362803f0afe 0x133203ac41d0f61 0xdb439887bb025a 0x11341118519056e) (w 0x102404a84470876 0xf0201fc6c5007e 0x4a444a4251851a 0x102624b81728783)) (q (w 0x1f2072c0e502e5 0x39203ec49709a6 0x3962ae849d0476 0x142a20ec23b127d) (w 0x14342c744cd8952 0x2e057800a89a7 0x97a285c0f11071 0x9a427c425f873e)))) (q (q (q (w 0x1f626d807c84d3 0x28ca143c265050d 0x11b426644db8afe 0x8962bc8224899b) (w 0x1c52072c51501c9 0x145402b44f98882 0x163e2b088d680af 0x392112c2290449)) (q (w 0x11242e940e5843a 0x174e1e8840e843b 0x155a346c45d122d 0x14f420445578316) (w 0x139a204c5590ab6 0x5ca25dc3490976 0x39427f853d0ebe 0x1b3c04d874281cb))) (q (q (w 0x1b16286881c8a7b 0x7ba38ac27b0111 0x10fc3e9481d8a0e 0x10fc3a548d78f8e) (w 0x1bc44a48d98e92 0x1bc1e088b6912b 0x1acc21f86b48783 0x1dc44868788922f)) (q (w 0x1dce3b989528ee3 0x24363c884430f15 0x11ca49ac53b0aa9 0x1c9c400447387fa) (w 0x1b32393c5170a72 0x12a400c3df07c6 0x29c385404b80b2 0x24fe22784ca80b3)))))) (q (q (q (q (q (w 0xa5400b801904d9 0x9e41534295852e 0xa22153c2bf057a 0x213439145df8bbe) (w 0xf7c1f187fe909b 0x24ee031893a87c7 0x1aea26cc24309b1 0x4940f2495383ee)) (q (w 0x76411d850312af 0x76611181c310ba 0x8ee34c80550f25 0x1d96113823d0ec9) (w 0x1d9411e84970229 0x27665368722936b 0x2092519c53b149d 0x1d3c2044a49874e))) (q (q (w 0x293e1248aba8813 0x1c3414f835d117d 0x7dc34a470d8fea 0x135626a890c8d2b) (w 0x14ba077c0ef01f1 0x12fc27240f98756 0x24361ea840e917f 0xe1a4fec22313f9)) (q (w 0xcec4864a75816a 0x2a162b987e0921b 0x1f221c0c0af0701 0xcf2547c46d09f2) (w 0xc9219ec46b08da 0x13e44b385bd033a 0x841444325951e 0x207a144c2bd0572)))) (q (q (q (w 0x762547c38b1236 0x2a3c23941d98afe 0x116c14782d688e7 0xff434a8472951f) (w 0x1a56150843688e7 0x6a611181a912d9 0x242443680a90cad 0x1dae48d88ff0ed6)) (q (w 0x1daa484c45b1155 0x11cc0d3838b07fa 0x1ad422186ba88e7 0x1f4c22387968ed7) (w 0x1d2c223874292db 0x1ad422386ac9523 0xe061d48380952f 0x2a6e1a4834b0025))) (q (q (w 0x285a551c32f0979 0xcf250bc44b04f6 0x2942554c7d5067e 0x1cca556c86909fa) (w 0x1940cf4aaf90ae 0x2ace0fb874c833f 0x2a163f08a850c91 0x2ace3f089691565)) (q (w 0x9ec4d6888113a5 0xf3c2bb8a6d0f7a 0x3255ac09908d6 0x176c09e805306b6) (w 0x17bc443843112f6 0xaa431086291122 0xcfc13d808913a6 0x1c2422c87d50f7a))))) (q (q (q (q (w 0x11ac55a87dd0686 0x1db4237846d02c6 0xe843c687330132 0x1f8447e879f155a) (w 0x14a428787bc801b 0xe843c685770882 0x1f84006843b155a 0x144c55787ae801b)) (q (w 0x1e7c4ce86d8827b 0x234c1e183cf07ae 0xcfc4d4864f0c3a 0x15d43ea813d0f1a) (w 0x14b429587dd0876 0x4f63d785130712 0xf3c222833f100d 0x15bc2ba87dd0faa))) (q (q (w 0x58e236847108d6 0xf0c1e787bf0fb9 0x2afc4d687bc8687 0x234c32587d5011a) (w 0x19cc301861d0fae 0x144c0e589b70cde 0x1f424f43438686 0x45426984210316)) (q (w 0x1f6466876f12ee 0x58c03e83430fb9 0xe841ce878d0f3e 0x1f64006874d027a) (w 0x1f243f087af1566 0x18b43bb400d8d6e 0xa8409d83cf0872 0x2b1c1cb8aef0f3e)))) (q (q (q (w 0x1f63ee846f08da 0xf3c292865d0eed 0x1e343cf87d9088e 0x1f41d1839f074a) (w 0x1f240068a850fba 0xe8c3c6400d8f5e 0x2234292844700fa 0xf5c2cc407d8cde)) (q (w 0x1f243ee807d08f2 0xbcc198887c80fb 0xe8c20286f905b6 0x14240f983930732) (w 0x4560f781d103a6 0xb6209ec75f0f79 0x85403786890066 0x111c399878d0746))) (q (q (w 0x10e421882a10876 0x239a019c46f08da 0x69c21d843f027a 0x4ec0f885070a4a) (w 0x223431887c90066 0x45411985630cfa 0xce03e846d08e2 0x10ec3e489130865)) (q (w 0xe4c15084fb0a5a 0x11bc2368471072e 0x2bc4119813b074a 0x4563088a3a80fb) (w 0x1f61d2807d15dd 0xce03e80330fb1 0x69a03ec455034d 0x1c24399413d88c2)))))))))) (q (q (q (q (q (w 0xb6e20286f882c7 0x11143e443439322 0x11b4238883e8843 0x11e61aa83988867) (w 0xcc1a189a70e99 0xe6224fc7af001a 0x16664c785758a12 0x10e43e442db85b6)) (q (w 0x224412081f30276 0x11b423583cf11de 0x10e604c82a108de 0x186c33584210705) (w 0xb7c17188d3115e 0xcfc3b6846d05ca 0x116407242df8faa 0x11ac225871481cb))) (q (q (w 0x23e407242e388de 0x1b6417187bd0e66 0xcfc16f83c307a2 0x10e43ee81630faa) (w 0x101437c89fb0f3e 0xb6c150878d0e9a 0x2a843cf40e58fb2 0x10cc1e183cf0a12)) (q (w 0x18cc3fd867f0a8e 0x58e238846b0c5e 0x128421d83f30fa9 0x24643ee8163048a) (w 0xe8450187bd08da 0x17e20b1c7c90542 0xe84158816314c6 0x58c4338aae82c7)))) (q (q (q (w 0x127c3ec80e50742 0x3401986b70686 0xc2c03b400d8f5e 0x3960e9898e8067) (w 0x1c420b1c45f14b9 0x47426642db87ae 0x1fdc3198a9909f2 0x14d41c7860d0c1e)) (q (w 0x11f42a482ab09da 0x19a43108a2f054a 0xb7e1b18a6c8557 0x1d3a171c1f70d5d) (w 0x156a172c2531106 0x1d1a185c497044e 0x1ed21a1c745007e 0x19021b1c6b103ee))) (q (q (w 0x7b2210c473007e 0x9ec4e944338b96 0x11b619784e48873 0x1e4e4803f000d) (w 0x69a237c45b034d 0x1840d3447182ae 0x8062228200893f 0x172e13782710721)) (q (w 0x268a310c23d12d5 0x414378462981ae 0x18c60e887b08c5b 0x1bc4319c4050f51) (w 0x117c1f9464b8486 0x18b455686328c9f 0x21a42818a688c67 0xff43d4865d8486))))) (q (w 0x33431980ab0cfb 0x19fe26684ca8c67 0xaae22084130555 0x222a344c02b1171) (w 0x255c47346d988be 0x1be60f581cb137e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262470492037476332793191841836),(2,548888),(3,9335034403677772824780),(4,193521630486605),(5,707149264137011284),(6,876630),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(25,9887945740058032709636),(26,139105066647721),(31,16979255381),(35,113263121064079),(37,7305671852796144656519),(43,9335137994713458876569),(44,64381941429492603098791988),(47,7785431306752970793092),(53,8707894637619850805385),(58,9445872508951535780017),(62,16175145189),(68,267426484283635819374929559620),(69,117108659953811),(71,15089819494548301324294),(74,66527433515093),(75,126034354081518715711144013),(78,138554573168781),(79,9150292209824074612856),(85,1121515609998917656),(97,8560320667435773526149),(100,1711436585125765173),(101,12483698857),(103,257522056758420681496339882004),(110,2150128559605231334346751075393563),(113,136904768676053),(114,1302675),(115,1139531116677685405),(116,1126020867819806867),(117,117110136447129),(119,544759510679549845812714553484),(124,1153058409375506585),(137,125359158239381),(138,1153058408301781145),(139,140750240481341),(140,77380624486822979772481710),(144,1315079681447600132),(145,1787984030600568836),(152,1099004215777730733),(154,851279296895164548),(158,16175145161),(160,131954817769489),(162,140204712960191),(168,1837528577592639554),(170,8597155608787969843348),(176,139104395829405),(177,1148554810352140457),(178,1031445275377049801),(179,1769972931565568044),(182,1135011022027219100),(183,5608467797629438206005),(184,13208422760010325221414),(185,12483674284),(188,114861087508177387602190381),(189,13577312605488242360365),(190,193522435727377),(192,7383678546518012172228435154403396),(201,9445872508951535886524),(203,1720444884831576111),(205,13208337187768711503919),(207,972894630990520453),(208,2535581006341135292615530331553860),(209,105015844151461),(211,168),(212,139104395632809),(213,16040476847),(214,41875732791396792860792878730764124313),(223,77380587593332631719485585),(227,5111761501465224958596606862622853),(236,9335151512109410754719),(238,107598382910851810972835861),(241,103366241058964),(245,1556661),(250,118761685950662),(252,139648245415966),(254,99136086640974748669124625),(256,99136086636478846428848196),(258,77380587633871626241040558),(259,75564800503421341225181338),(266,968384432145899668),(267,12685000861),(269,945897415875457571913424764975),(270,54709354136824269641654364),(274,77077913376036608451936413),(278,9150346227178059522133),(279,1842008532686258180),(280,1153061708312854694),(283,13208413748962578186278),(285,9150485859658302169097),(286,17114325164),(290,13208364209916567396422),(293,1153061708514033823),(296,76473561146694288360972489),(298,121504155893840),(303,968391028141875336),(305,80273342496835),(308,32039670540121858879045636),(309,13134550211474074664996),(310,108311694327940),(311,109411205955716),(312,116008275722372),(313,124804368744580),(318,262470492295739760873408970758),(321,114856807872571031851278366),(322,14315051745353585434628),(323,262473514794756239832910438404),(324,6653432566578965862614287772098630),(330,1031444175731146949),(332,954875284611965060),(333,140204713124078),(334,7708127775836839348035373819830342),(335,13208377720165357969481),(339,29961965646353279914391515904291907012083186728964),(341,560806112165308058487474028812812339814422),(342,12027664488512367419431),(345,113263121064070),(346,117661570228358),(352,7969898772232433369169),(357,107598235323379625314820132),(365,4612194980715517411357),(367,76171514145718916993065096),(368,1878069769795043388),(369,954846692007116853),(370,16980091049),(371,15053020595190753755202),(373,112709740839044),(374,309519165960709828213360525348),(375,193519751397453),(376,113809252466820),(378,968389382431637638),(379,120406322233476),(380,309521886043794948981476966473),(381,77380587593325485431103688),(383,107598382910851810973065293),(384,37783433336941040001228877),(385,14021056788617746849869),(387,14020088496555383365692),(389,1153060609002799277),(393,13208413752811003355174),(400,13208337187768711651407),(402,487305287043602413890328299680920874065986),(403,1612345848116297807),(404,140754603090092),(406,8120721461),(412,981897982155882520),(414,1657456611449176144),(417,1139528367697461300),(419,2271892346101135253292025345753104),(433,1117010365533306933),(437,22885113960),(443,63140865368410444705342629295335899156),(446,13577312602188096593959),(448,8117526769666905841817),(449,500916249433740747871160036878566971506754),(452,140204713124056),(479,1022438075987951764),(480,77077913376037159012999321),(497,9335047913926496256052),(499,140204712829085),(503,138553297895580),(505,136905372795096),(516,9445872510601608790190),(517,311992929754936902669436469278),(525,108203546837467422882717769),(526,11678351519),(527,107599010140684363212816420),(528,9334710100518767632471),(531,1062977070777794724),(534,14093884498193834369086),(537,1153025970829410479),(540,107598382910852910686052425),(564,314474553079782138637319897161),(566,77380144848943670346965168),(567,15638241481),(568,96768164659336),(569,139102516093015),(570,1458348),(571,6678284371163511169097),(572,14430027859),(580,2271899778577775274351287710793772),(581,981897982156275784),(582,307042076661112988414421516332),(584,77380144830940816776732848),(586,8892362086054467592393),(591,13490004103),(592,13208440776058035019846),(593,1135037413527748780),(598,13909417050859333550159),(600,314470321470415540720478142508),(601,119688268305299409180672066),(602,13503584177088541343790),(605,77380144830928721678827695),(606,131957436039342),(607,139654017433774),(614,279808000370424893023302664236),(617,1148557009912176828),(618,131954818097257),(620,140204713083121),(621,1139543212782223529),(622,1153061709319979237),(634,1878068121400131634),(636,13208364209366677250121),(645,10537345054),(659,1787965337157812228),(670,7379508363184359145493),(683,77380587633871624093409445),(685,1153060608667254972),(687,3383639),(698,14430027955),(701,136904567234713),(705,17114710206),(706,1819512527466643500),(707,9187541525778134745284),(708,14352044320389790793794),(709,17181958394),(710,9924825742699498405954),(711,1148515767353024535),(712,11400650838089163833364),(713,1711437685778645052),(714,9482387620504831451221),(715,3547445),(716,14430027935),(717,1711437685778194461),(718,14315015698960621871108),(719,3350797),(720,77380587534779238151790760),(721,12752216230),(724,257515709381291290243394338824),(725,3547417),(726,3350811),(727,3416349),(728,3547421),(730,140204713124030),(731,1148557009576755357),(732,235852828213321),(733,3350823),(734,14499618272979467206722),(735,3910970977696532979718),(736,1842030525603495980),(737,9445818460804647592017),(739,3350833),(740,77380587633869974691815598),(741,972895726811005060),(742,140754200363237),(743,1026930671908069381),(744,36271685703549354183770164),(745,193519751397405),(747,959370086871089300),(748,15385147564608570695757),(749,12544240880419607224340),(750,3252549),(751,14315123807345938309124),(752,3252551),(754,4169432585602039595016),(755,139102516584601),(757,3449161),(758,3481929),(759,3514697),(761,14942340130748496445506),(762,9150490364358582894712),(763,14610298737421724516418),(764,80273342496875),(765,92368775725188),(766,118211795894473),(768,761165517469425716),(769,3449173),(771,4706043976286440924873786215661721),(773,1135017066924834897),(776,16443441367),(777,1026900988382969956),(780,23690420328),(782,3514721),(783,12544240884268099321929),(784,1153061708312723628),(785,126034501659974905484714052),(786,3449189),(787,3481957),(788,134154982695065),(790,116558500888606),(792,16174702769),(793,136903425990740),(797,17114734773),(798,10847149426239775031335),(799,900800198816596040),(800,954843394345042004),(804,17181958397),(805,116561051631700),(806,1153060607593193620),(807,136905372663977),(809,1153060609539629209),(810,1134987379439861884),(811,1143994578694602878),(814,2089209),(815,8855337958878606925848),(818,1080944183911415920),(819,963850593599782998),(821,3481969),(822,80273342496870),(827,14130714927699797540944),(828,11946811561),(830,136903425450068),(831,500914421643819640010504582637496452988972),(834,16040575151),(836,623994324093810174514926264453),(837,657604719426961424),(838,1153058409979388057),(842,13208765033582005379110),(849,139100369035433),(852,15053020596840490975298),(853,684627416702812184),(860,77380587552798586611278025),(866,1148557009912398040),(869,77380661434358717948068013),(870,1117012568181407864),(876,1121528809709142152),(877,9445854454965506703388),(882,9261364524271848161428),(883,12148080766),(886,711649014467035166),(892,16376045737),(893,623995533130310267332200071364),(898,1062975419631083653),(899,15237506058024618074182),(900,139104932995241),(901,810728206269186100),(902,267918644973839529901292241562628523247377052640264196),(903,1153058410181042345),(904,4612194980716792586300),(905,108202919607636519910301769),(907,1026940575633997924),(908,9408979022453182972082),(909,1148557009039884445),(910,4464580494630958309396),(911,1085493417432424617),(912,954862087519248519),(914,1531292598487629844),(915,9445881522747256512685),(919,70126110063690805383889065),(920,109962438058089),(922,12685058222),(928,1031423831812808851),(935,16980091054),(941,1433772),(945,1080962875139153972),(946,140204713058493),(947,9371972920119111884869),(949,1080947481573662744),(952,125357748330601),(953,131956697145449),(955,208924121587804),(957,1116972980930379896),(959,15680218908594258329636),(961,9003038032051945513128),(967,77380587606836832189685934),(976,17114734764),(984,16174760113),(997,8043748802220925706372),(1005,12752093353),(1007,140204511707308),(1009,136349978918942),(1016,846776247090651269),(1017,114860497212369227316109380),(1018,12618036865013211799574),(1019,3416421),(1020,279807698323500494243930701892),(1021,3416445),(1022,563012080996261948),(1023,981897982156111924),(1024,9335169515514951745656),(1025,1531292598621872148),(1026,3383679),(1027,309521886228302930912586989648),(1028,119858781192347),(1029,2072765),(1030,134702322122872),(1031,8006697641899207491636),(1032,1121515614495211592),(1033,977347095474798616),(1034,1148557009576755388),(1035,103915996913831),(1036,141303955308668),(1037,136904768684213),(1038,1859774),(1039,17047404697),(1040,141295700902008),(1041,1080962874736451636),(1042,1153058408301666473),(1043,98964503232564),(1044,131951999574128),(1045,3416405),(1046,73753182891143743537709225),(1047,391859902194556957),(1048,1139528917520589001),(1049,9445881522748867313852),(1050,118761685852295),(1051,87421375184920),(1052,10267901980),(1053,37783433282889047305846804),(1054,689132662241525788),(1056,11946786982),(1057,7379386762146062336052),(1058,9003096601389706879145),(1059,3023207),(1060,136905640345652),(1061,1121530462131003561),(1062,9187451436739867934772),(1063,9150274193224595308596),(1064,9445872508951536042172),(1065,1153060608666992819),(1066,139104663273524),(1067,1121530462063894697),(1068,11946762375),(1069,1098995419684708499),(1070,1153054008510218409),(1071,968384434159108228),(1072,17047404735),(1073,107598567378292548068548676),(1074,1153060609606779061),(1075,134704671678662),(1076,2089138),(1077,12752068743),(1078,11342700679),(1079,1556627),(1080,14698602694),(1081,981897982155915292),(1082,134153036538004),(1083,574473094970082794893887996036),(1084,102765336197755125747040308),(1085,1153060607593439420),(1087,977365239832690760),(1088,2924885),(1089,12752117929),(1090,414377900331532308),(1091,3514709),(1092,810733705034899477),(1093,1085495064887853192),(1095,54406975089949225511518260),(1096,3383655),(1097,544992735691087889),(1098,72846340826350253208010905),(1099,1044934630963486856),(1100,10478313616807741784076),(1101,77380144857947019029061768),(1102,1085478022457639048),(1103,4612231011163079073852),(1104,107598235323386772274618404),(1105,136904768659609),(1106,1157562007659987028),(1107,4612231011161803563025),(1108,13134568226422340083780),(1109,8560320698775009566884),(1110,17114833134),(1112,3837337142482669453320),(1113,13577312605488242303024),(1114,136904567357609),(1115,17114169513),(1116,76171182140357687318487176),(1117,563017029805277244),(1118,11990861078954968186946),(1119,633902075796053837104043917486),(1120,136901345706132),(1121,2793801),(1122,12148088967),(1123,5387052824446863220807),(1124,1711437685778645084),(1125,1531270608053510173),(1126,140754200363189),(1127,25569230928),(1128,1153060605579886766),(1129,193521630543945),(1130,140204578291884),(1131,1144039658134380649),(1132,1026919679208005684),(1133,114860497212360430753120276),(1134,125906699329705),(1135,140204444623017),(1136,8412616116498780954676),(1137,14020088513049064480837),(1138,134153036538020),(1139,1564844),(1140,12101573076290862891076),(1141,126035128867289459990429732),(1142,37783433354950489835978772),(1143,15200680126069894455316),(1144,940942028867007175288410374204),(1145,1144000075715551317),(1146,4169459613798148735024),(1147,125732454658992389506015302),(1148,11745435807),(1149,1098981675319574661),(1150,140204444410069),(1151,17047404702),(1152,16980582632),(1153,109960827379793),(1154,12483657775),(1155,1531270608053313556),(1156,8449626716386238996644),(1157,140203706007675),(1158,193521630421021),(1159,2105589),(1160,1433769),(1162,1031434827734524040),(1163,1026904286045216792),(1164,16980582616),(1165,2089213),(1166,14020088513050473963612),(1167,14497276117),(1168,14020088513050473570349),(1169,633901773675279400087896686748),(1170,109963109449800),(1171,27649843304),(1172,140754200232117),(1173,12544348966810663755801),(1174,1116976828281233493),(1175,16443228326),(1176,3121509),(1177,1607853794636169276),(1178,9445872510601273245915),(1179,881516070503235676836121051156),(1180,1085478022457393287),(1181,9150346253019401756792),(1182,109413353537668),(1183,111225640025578960065265737),(1184,118761685934248),(1185,1031442526463664276),(1186,267426484283635825972804730953),(1187,14020088513050473963580),(1188,4686036011203080978492),(1189,99136086640974748669059080),(1190,7969930299079226622021),(1191,17114218662),(1192,103366240018453),(1193,1080947481573720117),(1194,1080980467325198420),(1195,9002857884217955950761),(1196,954848886466486293),(1197,108202919607636519171989542),(1198,14020088513048594579485),(1199,1153061709118161007),(1200,13208364209916567396390),(1201,7748766872051073401971520859463753),(1202,1783483732394082370),(1203,13208332683068834390054),(1204,2089141),(1206,1144024264971591785),(1207,134152565792805),(1208,1360031),(1209,109961699459102),(1210,9298185943824139460677),(1211,136901815607460),(1212,102762421323924269040902169),(1214,382849953355243545),(1215,31435465893739874790965273),(1216,1032498818955718821412696924228),(1217,140754200223957),(1218,140754603188414),(1219,136349710483543),(1220,15053052129185043718210),(1221,990909029500002437),(1222,226507516321865),(1223,1458335),(1224,1482911),(1225,136351589531678),(1226,186923084324932),(1227,12818825246),(1228,139104864944248),(1229,17114833055),(1231,9372031488360315429038),(1232,972895731106570441),(1233,16376045716),(1234,17114833086),(1237,16711590036),(1238,12544240884268099248148),(1239,10536337424),(1240,1153058408234393753),(1241,126035128889807458127224868),(1242,1148557009912471743),(1243,208915598762076),(1244,98966583304244),(1245,1711436584052031547),(1246,1711436584052023325),(1247,12685058217),(1248,54708505568571483967103049),(1249,3969701444003846685828913103337775464681340994),(1250,14430150857),(1251,140204713058542),(1252,981902380337037398),(1253,1711436584051941421),(1254,16443433158),(1255,13208337187768912715823),(1256,16980025492),(1257,13134568226422474448964),(1258,16980025508),(1259,140754602655920),(1260,1153058409173909556),(1261,1153058407294771353),(1262,9003002018100078477460),(1263,9371648620261259255829),(1264,544997684298874897),(1265,12101532526851450413073),(1266,76170185763930494244798588),(1267,1148554810553671849),(1268,1121499673456427156),(1269,3088743),(1270,9002857884217687482516),(1271,140750106263727),(1272,140750106263711),(1273,140203706310846),(1274,141303955308646),(1275,14295670941),(1276,9408965514399991914548),(1277,16711868629),(1278,139100904914972),(1279,544992735221383197),(1280,139654889455740),(1281,136904567349449),(1282,11544109215),(1283,1783495278541242434),(1284,13134824936549372452965),(1285,111225787599528250737033264),(1286,614054530654729824689488838676),(1287,136350113136668),(1288,954842291477553225),(1289,14430126151),(1290,139654084108400),(1291,15385147569556373020745),(1292,959366236432547868),(1293,99516809453716),(1294,140750106263724),(1295,123323420617485105528258626),(1296,1711436585126035547),(1297,1711471770639106140),(1298,1860056473280561214),(1299,1153061709118570702),(1300,1153061709319897294),(1301,9445881522748665798861),(1302,14020088505352482889765),(1303,107599010100150317097787465),(1304,140754200207513),(1305,9445872508951536042203),(1306,125906632220841),(1307,8560194570494699405457),(1308,131405062922374),(1309,1153058410180829337),(1310,136905372664009),(1311,136350046027863),(1312,314474553079800153585719410768),(1313,77380661420845721116459182),(1314,9187451443338951557268),(1315,139654620708951),(1316,1153058408100339881),(1317,206716307038281),(1318,1482918),(1319,1153061708514320543),(1320,140204444647640),(1321,972875386315767943),(1322,9924857276693788368962),(1323,17181909221),(1324,1728702),(1325,206716307120201),(1327,15089778950056423038980),(1328,193521630543889),(1329,14497276051),(1330,77380144848956864352297136),(1331,136350113136656),(1332,140204511797438),(1333,66527433556048),(1334,140754200338601),(1335,77380144830940816776495277),(1336,193520221102097),(1337,563009333223882812),(1338,73752592523266994365440153),(1339,1458351),(1340,76473782561666368001245357),(1341,9150666049822886010953),(1342,140754603155688),(1343,17114800360),(1344,139104932782293),(1345,1044937379474096264),(1347,9445854489604217438360),(1348,9187564043775264751768),(1349,77380661380308926490812592),(1350,1121530463204860105),(1351,69218862422772157221511304),(1352,900818889641631796),(1353,12148080767),(1354,17047134376),(1355,900803496478842904),(1356,13134590746619634556964),(1357,1085487370991116421),(1358,8043636202331817787534),(1359,9003002018649834406021),(1361,131957435981998),(1362,1531270607113789465),(1363,8117540287063193264261),(1364,1657456611449176137),(1365,1031427680908943508),(1366,17114800344),(1368,13208364209916231598147),(1371,8449581680390569533588),(1375,140204444623077),(1378,9298185895992430764099),(1379,14430150809),(1380,136903493492905),(1381,1121530461124108441),(1385,16846094551),(1387,206716307038309),(1389,14698610903),(1390,7379269648765816537155),(1391,1153058410180829385),(1395,206716307021897),(1397,2089126),(1398,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a38ac73513d9 0x1732399c74708e6 0x11642fd445188a2 0x11f426482888b9b) (w 0xc8415182b88993 0x140425b82f48643 0x1a32280c5690ad6 0x227c1b9468d8b02)) (q (w 0x59c2e281b28ebf 0x82c26884cb0332 0x12043f9416788fa 0x28e41cc45c584ee) (w 0xab4217476d8ada 0xf1c51042ad8862 0x1dfe275877e8edf 0x1b121e4c3c90a95))) (q (q (w 0x1bea362c3a108c6 0xfe450f45cd8b9a 0xf661ec85c48f7b 0x1dea2e2c29f0005) (w 0x178415647bf83ee 0x15f437d47c98bee 0xe623ebca6d08b2 0x1c5a3f9c27104de)) (q (w 0x130421d84490df6 0x20fc28e8716907f 0x110c336487d8892 0x22be4df88dc911b) (w 0x244e1d08825034d 0x143c37d496b8aee 0x1dfc302445788ae 0x1dea3bfc37311da)))) (q (q (q (w 0xdfc37d83a70842 0x25ee139851b08b6 0x6c44cec3fb0005 0x5f426883c7035e) (w 0x26720d7c34514c2 0x29ac0cc83d3078e 0x1dea4cec4cb09a2 0x122c1d383a902de)) (q (w 0x269e17582f105ee 0x47429a83dd0999 0x3244a3854f0996 0x1fdc3fd866b1532) (w 0x84423e865b0cc2 0x6c199866d0a4a 0xce4037838105aa 0x1dec32a84490f7e))) (q (q (w 0x269c1bf85110a2e 0x98c260897b0c26 0x2724138826f04da 0xbc417b848b0fe6) (w 0xce21c0c5fb05d6 0x145c1f887bf0216 0xbac17882f70a22 0x1b41a9497b8702)) (q (w 0x5ba4d4c2d305b2 0x1dec21083f1015e 0x9b426089a908c6 0x122c3f989c904de) (w 0x17ec17582f105ee 0x9c413683850702 0x8b21c0c9a712f6 0x1c5c22b877b111a))))) (q (q (q (q (w 0x9b42fc82730982 0x272432085fb0916 0xbdc3f98381000e 0x20fa1c2c2f105d6) (w 0x9cc3bd822d0a42 0x19044e4826d0bf2 0xbac17b87f3000e 0x29fc32b452185e2)) (q (w 0xf3c04c88ed0a66 0x11f429083ad0d56 0x7542458385082a 0x19044e483570bf6) (w 0x1fcc1c080070caa 0xe1617882eb05ee 0xe1421d84630459 0x122c3f989c90bf2))) (q (q (w 0x17ec17582f105ee 0x252116c3810c82 0xbdc3f989c9111a 0xe0432082eb05e2) (w 0x1b3423189a88703 0x13042fd822d0702 0xbdc245826f04da 0x26a2116c2eb05e2)) (q (w 0x118c137826d0982 0xbac17882f70916 0x184c21e866c8703 0x1904003860108ae) (w 0x9cc2608381074e 0x122c3f989c904da 0x8b417582f105ee 0xf5c50c83868703)))) (q (q (q (w 0x153a1c2c51f0786 0xe9e23e88eb12de 0x130437d84578c26 0xe1432d87fb0a3e) (w 0x1494300864104e2 0x9b4116870b10fa 0x2724210865504e6 0xbdc1c0877b0fe6)) (q (w 0x115a290c2eb05e2 0x1fec1c2852108b6 0x122c13885250cb6 0x1804320851f0caa) (w 0xe043bd842110fa 0x1fcc4e4827304da 0x1c2c17b82eb05e2 0x1fec1d3422d845a))) (q (q (w 0xe9e1d68a508703 0x19b2116c22d0bf5 0x1c3222bc22d088a 0x1bea245c55f1122) (w 0xb7c38b452188b2 0x22c430b804d0702 0xe1419f851311a6 0xff432b87190caa)) (q (w 0x19b4152851304e6 0x115c0ea86010c82 0x2724116826d04e2 0xbdc17582f10fe6) (w 0x173216fc5fb0396 0x9b413984c10a1e 0xbc43f989c9007e 0x6821c0c2f705d6)))))) (q (q (q (q (q (w 0xe04309827b0826 0x8b41528445067e 0x1fcc4e4803f0caa 0x68617b82eb05e2) (w 0xe0619f8a1711ed 0x59a0d0c1a10cd9 0xaac064820f035e 0x157c3fd866b0c2a)) (q (w 0xcfc3fa860d0c1e 0x14a4309866d0876 0x9cc26085770fae 0x272413682630bf2) (w 0xbdc17582f10fe6 0x6843208511045a 0x195a0b3c2df0e16 0x1fcc4e4816707fa))) (q (q (w 0x59e17b82eb05e2 0x13d454c81d70a91 0x106c31787f70ff6 0x6be209847d0a66) (w 0x7bc44185031485 0x28c435580c7132e 0x19b40d786570aee 0xbdc17887f31392)) (q (w 0x184c16f870b045a 0x190428885430a42 0x9cc13682eb0342 0x184c23e81670982) (w 0x190428885430a42 0x9cc13682eb0342 0x15bc51341678982 0x13041fe86570a72)))) (q (q (q (w 0xbc43f989c9035f 0x59c32a82f705d6 0xa9c027848a82cf 0x12a41c686ab0bd6) (w 0x201c05786690cde 0x29141e183f10a8e 0x9b413185f906fe 0x684320851104e2)) (q (w 0x9e41ae835f09da 0xa9419f808904fe 0xbac17887f31392 0x112c32a847d05ee) (w 0x16a20ebc22d09e2 0x259429382a7809e 0x22413f827906be 0xa9423e844b09e2))) (q (q (w 0xf0c45842ab867e 0x2341178387009e 0xe341fd82ab05ce 0x9fc0eb83ab0d56) (w 0x98c2fc808904f2 0x112c1ae835f09e2 0x1fcc4e482a508fa 0x14442908613067e)) (q (w 0x59c32a84c104e6 0x9b413881a10c82 0x8b417b82eb05e2 0x1fcc4e481af0cda) (w 0x22617b82eb05e2 0x59e28883ab0359 0x1efc044c0890bf5 0x113c4b141a18d56))))) (q (q (q (q (w 0x296c32c88051122 0x1dec2108655045a 0xbc43f989c90112 0xa0d6c2f705d6) (w 0xf2c10682130436 0x6b433641af87ba 0x6b44b48656835b 0x27220d0c1a10e16)) (q (w 0xbac17887f307ea 0x231c14441ad85ee 0x151c24089650bba 0x25413185f9123a) (w 0x17bc32d87fb089e 0x108432a8a5b0cc6 0xbac17887f31392 0xcfc044877b05ee))) (q (q (w 0x133433641d7845a 0x184c23e84cb0192 0x248400583870a36 0xe141eb870b10e6) (w 0xcfc0eb83c307a6 0x1904138826d04c6 0x196c3fd844f012a 0x195452d86610cd6)) (q (w 0xbc43f989c90842 0x2243bd82f705d6 0x2e0d681a1045a 0x8b452d85b90cc5) (w 0x29d20d6c0890ef6 0x4744ce41d78a3e 0x146c309833f0832 0x1fdc13185f9070e)))) (q (q (q (w 0x296c330866b0cb6 0x2c2a2853709d6 0x75c38584210caa 0x19040d081ad0786) (w 0x1dec116844f012a 0xbc43f989c90112 0x9b413882f705d6 0x2bc1eb801a8017)) (q (w 0x19040d081ad0016 0x10842278655012a 0x272411680890ef6 0xbdc17882eb0fe6) (w 0x226276838e8017 0xd5c1b888c30401 0x13b42758944815f 0x12b40d789468343))) (q (q (w 0x1fec23e85331192 0x19ac32c88050cb6 0x6842a341ad8cc2 0x75e05a85d6835f) (w 0x78427784f31075 0xf3c3f7422d8b22 0xdc213cc03f04c7 0x9fe41587f70596)) (q (w 0x5561d281551035 0xaae19b83d3081d 0x5a40c2818b0231 0x6162c084508233) (w 0x195a165c30f06a5 0x21b4502812701ca 0x13bc4a340e58e7a 0xffc4fd87b885bf))))))) (q (q (q (q (q (q (w 0x1ea407287ed0e06 0x11d40e8817281cb 0x1d5c28f86f886bb 0x1cf456386c103ee) (w 0x195a1afc0e50f52 0x26fc0f6885b0286 0x4ac47381cb0a3e 0x7dc39e8757024a)) (q (w 0x153a072c0e50f52 0x7e20f6c2130906 0x1b041af87b907fe 0xb7c0f040e581ca) (w 0x18ac31385970ce2 0x9ba16fc47d1532 0x2992018c031010e 0xbcc1f840878932))) (q (q (w 0xabc009435f85d2 0x180439143858f96 0x19bc3128438870f 0xe3e03181a6871b) (w 0x1c8a0d0c1a105f1 0x15bc4c143cb88c6 0x16d43aa43dd8eaa 0x106e393823c87e3)) (q (w 0x13e43a885b90c69 0xf8c14d84a5096e 0x203c3a5841b0786 0x1d1c1b6856f0a46) (w 0xfc43a4875507ba 0x69a14dc7550712 0x276414d438988be 0x276214dc7550ade)))) (q (q (q (w 0x1a1a1eec7550ade 0xfb40fe83e3821a 0x112c31182f30bd2 0x1b143a188e1144e) (w 0xf743a487450e46 0x26d43a886530d4e 0x14e412382050786 0x11ec14d834309a6)) (q (w 0x15bc11e82271066 0x1d542da88490eaa 0x1d0c42b8722840b 0x1d541b683431092) (w 0xd0e2f08a068537 0xc9e00483270f91 0x1d0c14d880f1099 0xff43ab429b8a46))) (q (q (w 0x2a043aa43dd840a 0x1ba21f8c3dd0e8e 0x1b24080841b880a 0x1d4419f897d0843) (w 0x29b438486a711c2 0xfc43a2857d1476 0x8143ab88490eaa 0xf743a3829b056e)) (q (w 0x11ec21c42058e46 0x1814199862709d2 0xe943538aa512fe 0x110413d86010e8e) (w 0x143c28887490e8a 0x8141eb845f0a5e 0x70c3a585290537 0xf76210858108be))))) (q (q (q (q (w 0x180415083990e8d 0x1d243a2844b0702 0x81427d850f0a22 0xbe4150847887e3) (w 0xbe61e7847d0702 0x109421483150d11 0xa842cc4315825e 0xff43a384050dd2)) (q (w 0xa6417e85d08843 0xadc3a6873f0b0e 0x1d4c1fb840108b2 0x109630e840e8533) (w 0xa6423d88cf0a8d 0xf3c29982f90e92 0xcfc1fe87470e8a 0x1d4c10283dd0ea2))) (q (q (w 0x10bc21286348533 0x10443a58763088a 0xa62212c751067e 0x11642108425062a) (w 0x1d141e782f90e92 0xfc410285330a86 0xff43a383dd0ea2 0xff43a389fb0ea6)) (q (w 0xd044bf42998ea6 0xa6c364810d0d0e 0x238410283cf0386 0x1d1c1d286a7056e) (w 0x279c28887450c02 0x29b43a4874b0882 0x275a0b1c1630aee 0x117c0e1829b844a)))) (q (q (q (w 0x285c4bc87510d92 0x8141e787491056 0x228217cc57714da 0x181436c86270236) (w 0x34446989ad0ea2 0x17a430b82bf009a 0x1d24209844105f2 0x29b44708205079e)) (q (w 0x452068c2b70aee 0x1d1c06886a7074a 0x29b43a484410c02 0x82416d40d18aee) (w 0x92408082610d92 0x1d442a086e90196 0x1d1c4f389f907fe 0x1d2410288fd0a22))) (q (q (w 0x1d2a08ac57714da 0x34608a874501a2 0x34419f81630ea1 0x1c8c3a982990eae) (w 0x11f421e89d281a3 0x1d145648722822b 0xa84250874a82c7 0x219c1e5852c8533)) (q (w 0xe8433488910532 0xb6e50187490ea2 0x58a17ccac9034d 0x1d4416d891d079e) (w 0x280c1d08749147a 0x81429983fd0e8e 0x58e3a980d10e86 0x15dc1d088250e45)))))) (q (q (q (q (q (w 0x10f41c342db8e86 0x143c28887490e8a 0xf2c29443158e96 0x1d1c3a18577062a) (w 0x3440b1875705b6 0x27e43a342db8ea6 0x28f429483a109ee 0x15dc16d875108ba)) (q (w 0x3443a181630eae 0x21c46a40d18ea6 0x2a2c27387ff0972 0x58e2a0853f0f62) (w 0x209216dc63104c1 0xd0c15643158742 0x6ba1c3c8910687 0xd2c24841af871a))) (q (q (w 0x6dc3a78074871b 0x1c1426f815e80eb 0x1ffc53182f7025e 0xac424a834b058a) (w 0x298c38542c5872e 0xac416282dd00ce 0x208c391828f072e 0xb1646c843b1522)) (q (w 0xb16162839b1521 0x13e029804f0a4d 0xccc1a4882304a9 0xf0c1998a6a80a7) (w 0x14c1eeca910797 0xfc61d1839280a7 0xf741cc82c315b5 0x1ccc02987ff077a)))) (q (q (q (w 0xb0c1da4053861e 0xfac1de8adb0732 0xb0e2918053061e 0xfbc16189b90e8d) (w 0xf0439142c380a6 0x10ec54888d91046 0x1d1c1f88a908783 0xb0c1e0875707fa)) (q (w 0x14c18783eb077a 0x11ec40e84228587 0x239c3d087571192 0x1fec391871f0876) (w 0x146c147840f0c2e 0xf0c19988d91046 0x2a4416180530eaa 0x1d7a029c0d10796))) (q (q (w 0x118439142c386d6 0x15fc3a78192877b 0x81446c87528783 0x28cc3ff43cb8a86) (w 0xe3427484bb00a6 0x10ec2bf80750782 0x1d4c41183cb091e 0x1d21e5c543040a)) (q (w 0x9414340758afe 0x1ffc0298934804b 0xf041c684e90976 0x123c22980750afe) (w 0x9742aa43c18a2a 0xf76029853b0aba 0xfae1c187630ead 0x1984364866b0e36))))) (q (q (q (q (w 0x14941e683c507a2 0x1cfc3ff831f14d6 0xf043a884150796 0x14c0b287450666) (w 0x150c10287530e66 0x15744ff89fc8843 0xf74210825109fe 0x1d1419985150796)) (q (w 0x1d4c399805302ca 0xfaa1eec543040a 0x1984364866b0b6e 0x14941e683c507a2) (w 0x1cfc3ff831f14d6 0x1d4428a84150796 0x5943a283330782 0x8143a9873300a6))) (q (q (w 0x106c3ab43c58a86 0x145436485b701ce 0x150c10287530e66 0xfae1e58a6a81cf) (w 0xf442a182050ea6 0x1ccc0b2874501ce 0xf142a182050ea6 0xccc02983dd0622)) (q (w 0x5160a2898480a7 0xf1620281070dd1 0x241fb81b10919 0xf761a284cf0996) (w 0x1d5c3b183c50d0e 0x187420a873f028a 0x1494330866b0cc6 0xf2c3a283c10ea2)))) (q (q (q (w 0x8143a9873302ca 0xf720a2c31f0a86 0x1d4420a83cb0e7e 0xf762a183c10ec6) (w 0x1d5c1ee83c50d0d 0x19ac18f81450ae6 0x1494331861d0cc2 0x1ccc0b287450796)) (q (w 0x1ffc2a182050ea6 0x4ec0368a82828b 0x864253843100f2 0x4d409487570452) (w 0x15cc016855d0e96 0xc7427f8411084e 0x126c128828d0d72 0x1d4429286591122))) (q (q (w 0x8143a983cb0782 0x1d5a016c5150a86 0x1ba403cc4051452 0x4d61e0825d020e) (w 0x1d5a10cc2ad0e95 0x145409a8815078a 0x27fc073413585e6 0x51409a8687068a)) (q (w 0x1ccc0b28745005a 0xf2c2a182050ea6 0xb602983c10ea2 0x1d4c01683c307d5) (w 0xdc2073c543040a 0x862012c907004a 0xe2c07d840b0ec6 0x150c10287530e66)))))))) (q (q (q (q (q (q (q (w 0x178c1e083cb056e 0x1cfc3a683b70b7a 0x4d62b984dc81f7 0x224401284f101f5) (w 0x196419d83351056 0x149407386e90cb6 0x1d1409a8757080a 0x14ec1f083df0d92)) (q (w 0xf2c15b874d076e 0x1d4401683c3082a 0x150c10287530782 0x22441a1874a804b) (w 0x149412886590822 0x1d3439f836d07da 0x14541e582b70716 0x8143a987330ec6))) (q (q (w 0x1d4419a833b0a86 0xe1416940e78782 0x3ee1cd8831051e 0xf2c07880e714d5) (w 0x1ccc07d87450786 0x39e2a182050ea6 0xf8a0a2c06d034d 0xfa43ff831f07ba)) (q (w 0x198c30e80e70d92 0x1d1429286610cd6 0x1d4c39980fb0796 0x4d2073c543040a) (w 0x39c3ab80fb8a72 0x960168053004a 0x96012845b0e45 0x1962016c0410b7d)))) (q (q (q (w 0x19402f40418e0e 0x106020852480a7 0x1b241e8810f111d 0xd843a283cb0216) (w 0x150c10287530e66 0xf2c1b5887880bf 0x1ccc1b0874506aa 0x1962a182050ea6)) (q (w 0x194535834507c5 0x8143a983cb00be 0x263c37440e78a86 0x16dc3ab8509080a) (w 0x17c03280e70786 0xfdc193405f89f6 0x1ccc1c2839681cf 0x4d62a182050ea6))) (q (q (w 0x8143a983950e65 0x289c3ab42198a86 0x224410c84c10532 0x1d241e585250cb2) (w 0x4d429d82f300be 0x150c1028753004a 0xba42608078826b 0x10041a14079826a)) (q (w 0x1ba44cd87570ec6 0x1cfc3a5841300f2 0x130415b838b0e9a 0x149432c889105fa) (w 0x4d401287490796 0x150c10287530e66 0x224414c839480f3 0xf2c39985250cb2))))) (q (q (q (q (w 0x1d4c02f80250e92 0x15cc3ab8543040a 0x1d8c073405f80f2 0x1d3439f899b0eae) (w 0x1d1426082b70716 0x224420987330736 0x1494331861d0cb2 0x943a483cb0e96)) (q (w 0x17c2a182050ea6 0x1d8c456875680f3 0x1ba41fc8327094a 0x198c448861d00f2) (w 0x1d2c20985250cb2 0xadc1c5874d0e7e 0x130401287490796 0x1ccc02f839b0e8a))) (q (q (w 0x17e2a182050ea6 0x70c27082e509b5 0x1d442bf81a708c2 0xf2c02084a500be) (w 0x1d2c15080250e92 0x1062a182050ea6 0xdd203cc3a3072d 0x23c16b82750302)) (q (w 0x21c2073c03900c2 0x8143a987330082 0x1941cc41358a86 0x1e409a87ff02c2) (w 0x150c10287530e66 0x196020805f0ea2 0xe6203cc4b7138d 0x8143a987330082)))) (q (q (q (w 0x270c4e941358a86 0x19c16b827502c3 0xb9c31b80e70e16 0x104c3a6873f0b12) (w 0x1fdc04b83f70e46 0x1d5c292865b1056 0xc7c02083cb00f2 0x1d141b483550692)) (q (w 0x8143a9873306c2 0x17c3a8874b0a86 0x943a4813500ca 0x17c3a883bd0d4e) (w 0x9d44ca816080f3 0x1e41d1805305aa 0x196c41587f7012e 0x1d143a584130a4a))) (q (q (w 0x4d41aa836906c2 0x104032831f0692 0x943a4805f0ea2 0x1d4c399873f0796) (w 0x208a012c543040a 0x10621d815d0386 0x342029c10b0d91 0x50c02e805f8082)) (q (w 0x1ccc453875480cb 0x29ac1a2875080f3 0x1d543a183d7113a 0x3441c5873300f2) (w 0x36c48f80be812f 0x3c402e800f002a 0x10404b400f80a6 0x174068800f0e8e)))))) (q (q (q (q (q (w 0x43c34380530286 0x1d0c1e88892801f 0x1d1c1cf83a30e8a 0x3c03280d1012e) (w 0x50c029810f0d0e 0x184548400f80ba 0x2272020c0d100be 0x148c1d9805380c2)) (q (w 0x12fa02fc00f01a2 0x19627184e90af2 0x1ba42028aeb0ead 0x284c15e4097820e) (w 0x1d0c1a080550bde 0x149433183610736 0x1a1c02983b5017f 0x1a9c0688523012e))) (q (q (w 0x14e02f8041001e 0x1c9c02fc23d1309 0x1ba204bc0d104aa 0x25a073c40510da) (w 0xcfc07387570ae6 0x25e3a880250e86 0xf5c05f83e30d91 0x1d543a1833f14d6)) (q (w 0x3c35380970736 0x34402987510082 0xdcc04787bc812f 0xe6402583550dd2) (w 0x18741e78a610d0e 0x196c33187551056 0xed429280250562 0x14c3a880970e8a)))) (q (q (q (w 0x148c3a6873f0082 0x3c35380d10072 0x10603380c2801f 0x10ec0208aed0e15) (w 0x18444e88228083 0x11d2020c8d90082 0x4a4385804b83a6 0x13a2029c143025e)) (q (w 0x1c7c2498259059a 0x1c2c0e9847503de 0x70c029815f00ce 0x1040a188d91046) (w 0x1060d38a910876 0x69a029c405104d 0xfe4001408f80d2 0x2fe42384ca812f))) (q (q (w 0x162061c52301a1 0xcc454e40598172 0x7440e982b305e6 0xe64120886d131e) (w 0xe6c1b081a70836 0x89c02f40e7923e 0x1d5428b88150ae6 0xf0c073875707ae)) (q (w 0xa5c4ee405f8d92 0x15e42b241358a36 0xcfc4ee875109ee 0x17bc15d82bd04ea) (w 0x17dc02785250cc6 0x1d3439f831f065e 0x1a9c16280e70eae 0x13e15080d1158e))))) (q (q (q (q (w 0x13c3ff853f01d1 0x1644e287430106 0xd8407387570732 0x271417982b2809f) (w 0x13440bb81208107 0x12d419f847d0832 0x19ac1228237033a 0x196433087f71122)) (q (w 0x190c20985250cb6 0x16242f9874b0b66 0x1d2404187ff063e 0x13c385801d026a) (w 0x1cfc02c83990542 0x1d5416283610e9a 0x344073875707ce 0x1c8a027c9c50e86))) (q (q (w 0xe4c1cc8049001e 0x13e1b0804f001f 0xaca007c361001d 0x13c007839905d2) (w 0xf4c1e38361138a 0x1d5c02f83e70eaa 0x28aa007c3c301ce 0x1fec478404f8ae2)) (q (w 0x22a42ed40598fee 0x1fdc415827b08fa 0x20e56b879a80bf 0x3a635880930da5) (w 0x30606080c50a4d 0x4c2090c00b0cc9 0x4c628e88e70e6a 0x58605280b70241)))) (q (q (q (w 0x108a0bbc23d0b45 0x68a0cec51b052a 0xea40cf41a383a2 0xa2c1a582dc833f) (w 0x1bbc22386f6840b 0x9462bc8a4e8433 0xca12ac57d0ca5 0x147c42d40338306)) (q (w 0xa2e10f89568307 0x4c2146c4530719 0x15fc0c94131847e 0xa562bf84088327) (w 0x1cba14cc4490a49 0x9ec13f42ad82d2 0x6b622481ac84ff 0x1f42158c4c70991))) (q (q (w 0x1bd215dc795088e 0x1f12166c6f7087e 0x235a16ec7d1087e 0x1c7a172c2430262) (w 0x1f4218ec1290c0e 0x2643aa431f8886 0xc7c3f343358d7e 0x1b3c22386d6863f)) (q (w 0xdc628988568693 0x117c1c6c5811199 0xbbe19b82ee876f 0x21721e0c5331239) (w 0x5ca1e2c5790486 0xf2e28381d1108a 0x176a1eec1c1146d 0x1fdc49b43e186ae))))))) (q (q (q (q (q (q (w 0x32c0ac43e39056 0x1c3a065c12d146a 0xff43db41598b02 0x10f43ca87c51406) (w 0x29fc3f787e7088a 0x1fba1f4c7d10876 0x10263db83eb87fa 0x1f4422087950742)) (q (w 0xfa40c283f30f8a 0x90c53443f38876 0xfa40ac84f707e6 0x1d5445782dc87d3) (w 0x1fac04a81f7034e 0x2c4050865487e7 0x225418f440b918a 0xb7218fc43b0576))) (q (q (w 0x57a16ec31f0252 0xb7445b431f825e 0xfcc35f87eb012a 0x15a216ec73b07d6) (w 0xf4405743f38a7e 0x42c53686e112ea 0x16544ed8795067e 0x1cec16e86bf0fba)) (q (w 0x11143e840af8fa2 0xfa416e44118f2a 0x104620880ae87d3 0x143c3e2843d0fa1) (w 0x2bc35f84111596 0x1cea057c2dd0e76 0x2bc3f382dd11be 0xcfc10040af87d6)))) (q (q (q (w 0x11643f387d112ea 0x1e5439d82dd08be 0x17a441583e087d7 0x118c1f587c50f2a) (w 0xf8639d82dd08b2 0xb741fe8a7f0fdd 0x2be057809907c2 0x1cec05783e90c01)) (q (w 0x147c05a89a2815f 0x1edc205821485bb 0xf8616e87a7015e 0x42c30589ff0dc1) (w 0x1e9c1f082bb021e 0x23043f543e185ba 0x5543db43e987c2 0x1fac16e87a7015e))) (q (q (w 0x29aa0aac3e907c2 0x102c0aa43e1867e 0x46c17641558e76 0x11f40f381e90412) (w 0xfa611386ca85db 0xde42ed830904d1 0xc6c251430984f6 0x45c2a5431b831e)) (q (w 0x14c4292865b0ff6 0x15e406882430ad2 0x1a1c08bc751038a 0x1d5c16288d30682) (w 0x344007840f01ce 0xfac4e2874287d7 0xfae06882c50c32 0x29ac19f84d90ea1))))) (q (q (q (q (w 0x1d5c06882c5001e 0x1d0c1b6885501ce 0x3e1f58755004a 0x1c4a068c8230a49) (w 0x13ac29a8481099a 0xa12073c54b0a9e 0x279c0d342858b12 0xfae27e83ca858b)) (q (w 0x103a205c51514f1 0x106e19f841187ae 0x30c3a984c101a1 0x109627e855c8843) (w 0x149406180410ea5 0x10ec53788d88083 0x7142bc87a1069e 0x30c3a980d10a4a))) (q (q (w 0x110c261832681a3 0x13c41818547068e 0x187443c840f09da 0x198c41587fb1122) (w 0x1d0c068865b0cb2 0x1d4c3a5873f0e9a 0xf44029810f0186 0x1d14343810d0d92)) (q (w 0x100c1ff8747001e 0x346202875707f2 0x111c535833f022d 0x1d2c202875701a2) (w 0xf4402980c30ea6 0x1d14343810d0d92 0x3461ff8747001e 0x10606180410ea5)))) (q (q (q (w 0x45e2bc81630b15 0x1c8c3a1875708c2 0xccc1a084050ea2 0x14c1e7840f14c2) (w 0x34402086630c3a 0xffc3a3800f0e8a 0x11ec15780648083 0x151c1cc88f90386)) (q (w 0x21e42768355034e 0x1fec415800f0e8a 0x1d4420783330cb6 0x943aa83d714c2) (w 0x1a1c08281010d92 0x187402086e9020e 0x45c3ab40538cc6 0xccc029874707fa))) (q (q (w 0xf5c5308751081e 0x40436480250eaa 0x10437481070d0e 0x1d441de86630c3a) (w 0x943aa83d714c2 0x41c34386630c3a 0x10437481010d92 0x3c1e88744804b)) (q (w 0x2a441a08079081e 0x1a1c36480250e86 0x30c3a981070202 0x198c30e80410dd2) (w 0x9652c83f0801f 0x14e48883eb03dd 0x1c2a03cc067063d 0x1d440e1807910de)))))) (q (q (q (q (q (w 0x292c3a182410842 0x1c8c43688d90876 0x1d4c3a5800f0a4a 0x3e02086e90186) (w 0x8c2020c8e700a5 0xcc402340798486 0x1d43c187b0808f 0x1d60e182230a32)) (q (w 0x3a061c8510b41 0x88c00740d18e6a 0x58e18288e2822f 0x1cd438a818313c9) (w 0xa2c42041c58a3e 0x712181c51f0396 0x11cc181813f0286 0xc0e1e887a6838b))) (q (q (w 0x84446584ed1175 0xf3c20786171056 0x1fa43468796860b 0x1bf434686ee863f) (w 0x2344d5853c864f 0xcc61d6810b1022 0xb121a3c5130c51 0xc7c162c86909fa)) (q (w 0x19cc1a3800f0b36 0x1b3c1988373110e 0xeb43c883570216 0x21fc01f80af079e) (w 0x1ca2198c8110a46 0x1e442c0852f08be 0x276c39b43318662 0xcc6198868d0aee)))) (q (q (q (w 0xd1e494825903d5 0xc7c0828405064d 0x2bc3d3431f8662 0x263c49243278f6e) (w 0xcc62c0870f09fa 0x1ca21dec4050f2d 0x40447f43318662 0xc541fe86d307d7)) (q (w 0x1382210c5810ac2 0x128a228c4e9133e 0xd2c16884d71136 0xf74120811088a7) (w 0x128c0c6811904c2 0x114c27384bf05d2 0x209421080f108a2 0xab42a185610b02))) (q (q (w 0x11740c281d50386 0xf74384832687bb 0x69c18a8a49063e 0x34a1eec5810662) (w 0x1b644cb804d018e 0x128c0c6811904c2 0x114c27384bf05d2 0x14a428782ad08a2)) (q (w 0x26440186090b56 0x70c0ea87b90f52 0x11743848327104a 0x31e2c083151492) (w 0x275c121818d0fb5 0x2a6a156c5810386 0x108611e813907e6 0x1b64210818913ad))))) (q (q (q (q (w 0x2afc15684e905a2 0x20941ee80c7055b 0xcc422e81a70386 0xab2063c1d50b02) (w 0x20940e1845d03aa 0xff436042ad8b02 0xc5435882ad05a3 0x31c35686a50b02)) (q (w 0x1c3c0d340c7863e 0xab600785810a26 0x118c53f40c7818e 0xff43f48737062b) (w 0x20a2198c0c70f22 0xc5427e87e9131e 0xcc43d9873710ae 0x85218ac0c70f22))) (q (q (w 0x1bc48a43318142 0x32e40b80ca87bb 0x25a4210c4050fd1 0x21a42104453801e) (w 0x1eca1f8c3f10a12 0x114c4a983f107fe 0xfc63c883150fca 0x3a210c1f70fc9)) (q (w 0x7ac007445383ee 0x1aec120842108af 0x252210c6fd020a 0xfc4210445d8ee6) (w 0xb6c0f743f1862a 0x10860de808685b7 0x1cb2021c04303e5 0x126445f447988c2)))) (q (q (q (w 0x8e4473823f0f62 0x18ec007448b85d2 0x12460fb86ac891f 0xef2229c9bf08a5) (w 0x41413086ef0486 0x1c7c186831c892b 0xb0c21d877109d2 0x6343ca853d034e)) (q (w 0x12541048227043e 0x1b3c1e8836d037a 0x101445b8796831b 0x6340d381050dde) (w 0xc3620286ee831b 0x844161431d931e 0x3c29e8771092b 0x1b3c27e81cb0796))) (q (q (w 0x1b3c1e88911063a 0x15e43ca8797034e 0xfc4085818d0afe 0xc7643581a6831b) (w 0x1e1a1e5c1050619 0x4143778ac707fe 0xb7616e800e8933 0x6360c684990f09)) (q (w 0x1bba24cc5c9001d 0x6a4007449b877a 0x6a411180c28947 0x63424840c38afe) (w 0x1e5c4c8830c831b 0x6360c6800f12d2 0x2892065c0cb11b9 0x83432c82330962))))))))) (q (q (q (q (q (q (q (q (w 0x104c0f583010426 0x1bd453589490a4a 0x264416686eb0dee 0x101429984610196) (w 0x6341f88a9507ee 0xe62166c561001e 0x298c1b488970592 0x1fc40f586ed11ce)) (q (w 0x23fc36188590442 0x2a4c23089910396 0x15840c683f1080a 0xc064c8800e8593) (w 0xb2600782cd0591 0x27dc166c4050de1 0x286428f89a286d3 0x18449c449187ae))) (q (q (w 0xda436884910d8e 0xb241e783d70602 0x186007818d07e2 0x1edc19381c50e75) (w 0x1844c88a00838b 0x1afa030c561001e 0x20d42e542c982aa 0xf3c1eb86d086d3)) (q (w 0x1cd409f86e68923 0x12b60e5821f1082 0x1f4c27d8a13046d 0x4ec39e81cb0516) (w 0x224409887c711ce 0x8de17285250cb2 0x1ea4072851f11c9 0x235c065873c8517)))) (q (q (q (w 0x8dc0f540cb8876 0xa2c06580950f72 0x1844b484ad149a 0xd2c2454061801e) (w 0xbc425f40cb8486 0xd3c27282d500b6 0x60c1bd8111127a 0x125c06589230bce)) (q (w 0x3dc08981370486 0x64c13089ef13e2 0x274403a80c311f6 0x14640d4822313aa) (w 0x3c0e580610afe 0x1142030c18d07e2 0x1ec424b81a708c2 0xfc42bf818d11ce))) (q (q (w 0x15fc16d823f0472 0x6dc130407587e2 0x1d640580748197 0x69a07bc6330d5d) (w 0x4bc0d34113916a 0x4de04c8802825f 0x63623e844b0341 0xe420c9c3cf06ae)) (q (w 0xe040c682a106aa 0x90c1f441a1879e 0x6de41b86a08353 0x7ae20783ff07ae) (w 0x3a111c67d0f31 0x200c0574237919a 0x2ec50d4239807e 0x9ec02c40bb801e))))) (q (q (q (q (w 0x13c40c6405988fa 0x6363378625082e 0xd4a145c9e9001d 0xb4c16c830f00b6) (w 0x11f40c683c080b7 0x107c1048950831b 0x9ec3fb805900be 0x112c0c640598896)) (q (w 0x1c041e7805f84f6 0x50434b418d8dfa 0x1bd40c686ee8283 0x16242ef418d8de2) (w 0x19a419d838685cb 0x11f421e891d100e 0xd2e2998413094e 0xf4c20680bf0685))) (q (q (w 0x10f420984010696 0x243c41240bf88fa 0x2fa1a1c4630a5a 0x143c23340bf894e) (w 0x25321a5c52f0a56 0x88400743558542 0x11f424082888443 0xe0647d800e8513)) (q (w 0xe5a1c3c4f70dc9 0x25041c942af855e 0xbb6176800e87d3 0x3a056c0ad001d) (w 0x93c1f941cf839e 0x12bc0cb84ce849f 0xc2e2bf830a881b 0x107e304867511b5)))) (q (q (q (w 0x3d2228c45b0e71 0x119e1ed841f0b62 0x3a092c125001d 0x7a400741e583ca) (w 0x79e0f3800e83d3 0x3a10fc21f001d 0x78c00740b5816a 0x122e3f8800e83c7)) (q (w 0x3a05bc0b7001d 0x28400740a5814a 0x2a6054800e8143 0x3a058c0b1001d) (w 0x144c00740bd817a 0x12be28c800e895b 0x3a25ac51f001d 0x4ac00744bb8a3a))) (q (q (w 0x72e0e5800e8257 0x3a0e6c1cd001d 0x75409c412d825a 0x8ae115800e8273) (w 0x3a263c80d001d 0x25dc00744c991ca 0x135e4b4800e89a7 0x3a0b6c1d502d9)) (q (w 0x260400744d99326 0x13764e8800e89b7 0x3a26fc9d5001d 0x2aac00744e190ea) (w 0x139e432800e89c7 0x3a277c9b1001d 0x1a8c00744f38e82 0x3ae075800e89eb)))))) (q (q (q (q (q (w 0x1c8227dc9c1001d 0x11dc00744ff83aa 0x144e526800e88ef 0x3a10ec21d001d) (w 0x245400745159346 0x14760ea88888a33 0x3a28fc8dd001d 0x15c00745218c9a)) (q (w 0x75e0eb800e80af 0x3a0ecc1d9001d 0x24a400745278df2 0x60e0c1800e8a57) (w 0xcd2098c131001d 0x22bc00741d583aa 0xede1db800e866b 0x3a1b8c371001d))) (q (q (w 0x554007416182c2 0xd1e1a3800e82ab 0x3a164c2c9001d 0x714007438d871a) (w 0x30e061800e838b 0x3a198c331001d 0x16400743dd87ba 0x1661ed8494801f)) (q (w 0x1bea24ac4f10861 0x24c41bb452d88a2 0xe6c4d0437793a6 0x1bc1aa453b86c2) (w 0x18943958245022a 0x19a433783331122 0x10f44aa83c1100e 0x9163d1847d0a66)))) (q (q (q (w 0x81a1aac3ff0f31 0xe040908085006a 0x72c27084f510da 0xd543788117095e) (w 0xb3c1c840358946 0xfc057406b80d6 0x2be108895c810b 0x17ca103c3350e71)) (q (w 0x17541908a2f080e 0x7ec2f4862f0c4e 0xf6c1bc84db0c0a 0x7ee209844104f6) (w 0x1b7c24580a50ef5 0x1f3c0f1808d03f6 0x21642938125098e 0x1f0c3bc800d0e72))) (q (q (w 0xffc23a821f040e 0x7ee26b87ed0396 0x1ce2103c4050fd9 0x6a210fc35d1222) (w 0xc143f541a98ae6 0x1fb443484fd0352 0xd0408586df080a 0x87e10f810f0d32)) (q (w 0x1b4a065c5790195 0x1a42167c10b114e 0xc86087840f0682 0xf3c222847d035d) (w 0x41432e88fe835f 0x189c13543558f6a 0xe460d780be84d7 0x4c60e5813103dd))))) (q (q (q (q (w 0xca429f84211391 0x1e1c23c8a8b0b16 0x96c3b287b7059e 0x1a441aa87b30af2) (w 0x14c3d5425b821e 0xd5412d843f0e5a 0x15e412182db0f5a 0x114c1e240538f66)) (q (w 0x14c35887b30e5a 0x15e422f8a8684b7 0x1ed4063872d056e 0x14e3d9805304b6) (w 0x4cc215818f006d 0x4ce1ff8700818f 0x1c7c020418f8f6e 0x69a020c28f034e))) (q (q (w 0x147c0d3425b825a 0x2a605481e8859f 0x1ed2194c1c3034d 0x17d21e2c94307fe) (w 0x1bfa053c0a70172 0x29e0538101078a 0x1b415a835305a5 0xb4e00a81a7138a)) (q (w 0xb4c3bd804500b5 0xdfc1af8451004e 0xa3c28d8505156e 0x146c29680a70082) (w 0x2872022c041051e 0x69c2a9855102a6 0x62c2fa836506fe 0x114445584230052)))) (q (q (q (w 0x64202dc28f0a36 0x1d3c0a4814d093a 0x1ec48881f108ea 0x2adc01381a700da) (w 0x11402d85070a0a 0x4a41ae4045814e 0xc5c22d84271222 0x146c1b2837f034e)) (q (w 0x19c0d3405b851e 0x11402d85f500cf 0x52440e8908808b 0x69c51f89710482) (w 0x116022839b0f6a 0x141c4f986790979 0x16e121830f0df6 0x2a3c15a804915d5))) (q (q (w 0x69c22d89c500b6 0xa3c28d80f106be 0x2072024c0450082 0x69c22d86fb0486) (w 0xf94020828f0a36 0x1ed2024c0490dbe 0x1243f683fd138a 0x16e0e081a68093)) (q (w 0xba418882b5151d 0x1b622d80411172 0x21b4036881d1059 0x114147851b0482) (w 0x28fc39c804902ca 0x11602481650f6a 0x12602283fd1331 0x5941cd82af1001))))))) (q (q (q (q (q (q (w 0x11602280490f6a 0x24fa01dc03b045d 0xe941f44049867e 0x1ee1be817080db) (w 0x201444884a7081a 0x29e330866b0cb2 0x53613b83370571 0x54e0cb819502e1)) (q (w 0x69a0b8c19b0b89 0x14743574195836a 0x45c0f3419792b2 0x78a0cdc1cf095e) (w 0x22dc0d341b58256 0x79e09581a68383 0x9ec220826b0c09 0x1014360422f935a))) (q (q (w 0x9ae12086a10486 0x69a094c129034d 0x101435042af8e12 0xc3e29a83c885a7) (w 0x10e204bc403012d 0x7c01d43118882 0x1a7a00fc2bf0572 0xc0c370403b87a2)) (q (w 0x3242c243038922 0x1e8c1e886dc862f 0x1ea401f87b886a7 0xba417983ec807f) (w 0xbce33b856285d3 0xd740dc886104c1 0x202c48d81a71222 0x135c3dc43658afa)))) (q (q (q (w 0xdf42b0881e86fb 0xdfe08388fe86fb 0x19b21e2c15f034d 0x8840f143c9888e) (w 0xfa6129845687cb 0x69a1f6c125034d 0x11640d3440780ba 0x1a7445386e2881b)) (q (w 0x2b41f244518f2e 0xc04325845687cb 0x43c5088a6a88a7 0x506481814088af) (w 0x1f1c22cc4050de9 0x66e050819a88b7 0x117e0a084d514d5 0xe8c19880b106d1))) (q (q (w 0x4ac42f887686d3 0x1bc230888b0a32 0x224a198c3310746 0x190434583c9079e) (w 0x187c3cb44618c7e 0x11e644f87c70f52 0x1154248894906d6 0x222c1f282090876)) (q (w 0x3ac058812b036a 0x6d64a484788257 0x10c44de82130961 0x1f1c3dd835904ee) (w 0xdcc1bc871d0daa 0x196c3fd882b09f6 0x115c29286591122 0xdae24880cd000a))))) (q (q (q (q (w 0x100401c85cf04d1 0x18fc1b983790bb2 0xdac42187970f12 0x8240f1808d0142) (w 0x20ac3fd8777036a 0x115409d85250cb6 0x150c0e1888b02ae 0x135c1be83310256)) (q (w 0xe60d380eb0922 0x126c22984fb08b5 0xe40968491020a 0x135c1be80eb0662) (w 0x4b43b84039834e 0x70c01c843b02be 0x69c075837d0662 0x9fc34740398216))) (q (q (w 0x2b9c535865b0682 0xcc422d849b089a 0x3ac02b84af03b2 0x15e08d8155021e) (w 0x148427380d715a5 0x140c0e684988257 0x15c0ab81e5034a 0x15fc130812b0786)) (q (w 0xe40aa84af022e 0x69c0e184d706fa 0x15e0cd85ca8073 0x15c0aa8a6308c1) (w 0x174075833101b2 0x69c1be806900c6 0x42c18140398072 0x15c257852680af)))) (q (q (q (w 0x43c22f406381d6 0x1e8c4aa88b280d3 0x18c03441178f52 0x18c1b4821480c7) (w 0xe61be81a70072 0x1fb4031c4050dfd 0x4ae1b88069820a 0x1e240abc0bf0f15)) (q (w 0x6320cdc78d0f2e 0x3ac2a18405020a 0x22940d087c6831b 0x3ac1d284ef031a) (w 0x1fb402f87c2831b 0x140cd818d0f4a 0xe409580eb019a 0x22d2095ca1506fa))) (q (q (w 0xcd4095418d874a 0x4ac26385268257 0x24b43d2412b8072 0x4ac02b80eb04aa) (w 0x15e075803906fa 0x4b422a893b02bd 0x41437f412b89e6 0x3ac3d281fb02bf)) (q (w 0x15c19883b70f26 0x69c075803906fa 0x234c3f2403989ae 0x3ae27181a680af) (w 0x8720cdc82d034d 0x11743cd87a30606 0x6d61ff86f0834b 0x291a0e6c4dd02a9)))))) (q (q (q (q (q (w 0x135c01c81cb0516 0x76416e81a483b3 0x3ac01c81cd0a86 0xebc06d40eb8216) (w 0xe41c581cb03ae 0x11d40928070834b 0x78c01481cb14a6 0xab408781a501b2)) (q (w 0x184523402981d6 0x1a3401c82b70982 0xa626b80eb0052 0x1f0a038c4ad074d) (w 0x29dc06840eb808a 0x69a014c1cb0052 0x135c52341258c9e 0x69618f803900c2))) (q (q (w 0x110c04a41cd856e 0x7661d6834283af 0x1f0a0f2c6010071 0x75c0f2843d03b2) (w 0x7340d383dd0072 0xeb412287a883b3 0xc0c0e684c100e2 0x5541ee879b015a)) (q (w 0xe41c581d9006a 0x1c60d38029016a 0xa640d684d70f51 0x1e6c0aa8071109e) (w 0x76441e879f006a 0x140d383dd039a 0x33401480b50716 0x4140da40358072)))) (q (q (q (w 0x2d40aac03900e3 0x35c1a341ad8052 0x25b404a41cd8052 0x4b444541d98fda) (w 0x13543b8873100ba 0x1e4c31f80950876 0xa405080b10072 0xd60e681ad006a)) (q (w 0x15c3e181c30255 0x7342238441034e 0xd411c882b0c2e 0x6b404280b50922) (w 0xe4014808d015a 0xd404a815e806b 0x73401c81ad07fe 0x222c09687ba806b))) (q (q (w 0x69c26a805d006a 0x2c415b844d0792 0x15e21d80290142 0x69c26a83dd0f75) (w 0x15c01a83f10892 0x17426081a480bb 0x15e01a87cf00ae 0xe402b8601034d)) (q (w 0xe601480b502aa 0xd420283010ded 0x27d406b852a80af 0xa401a803900ae) (w 0xd62bb86da8053 0x42c01cc3fd0dc5 0x121421c40578cba 0xfd43e38441064a))))) (q (q (q (q (w 0x1418f87e9030a 0x18143138891019a 0x19cc2cd87d307f6 0x232c2ff865d110e) (w 0x1761ab802900ae 0x15ec3cb844501cd 0x153c4de847d0f8e 0x166c3e9805d03da)) (q (w 0x17fc44388910ce6 0x15c10883db1196 0xd5c01480cd000a 0x2ab41de40578cba) (w 0x1b202ec3a50dde 0x41402e83a50686 0x176291805706aa 0x1b8a036c3050da9))) (q (q (w 0x1b42878a51060a 0x1f1c0c681a680db 0x148c1aa83a50342 0x15dc01a834a8143) (w 0xcfc03680f10142 0xe9401484c10342 0xadc291805706aa 0x4943f4403580ba)) (q (w 0x148c02b8355074a 0xd541d2812480db 0x2942050c52300ae 0xe9403680ad8c22) (w 0xd4291805706aa 0xd541d281a0806b 0x20a402e852300ae 0x1760508035020a)))) (q (q (q (w 0x69c0c681050de9 0x174291805706aa 0x280201ac035080a 0xd5412a8561020a) (w 0x15e01a8523010a 0xe9402b80ad0fdd 0x148c042835504aa 0x212c0d34035806a)) (q (w 0xd601a863280af 0x1761fe8ac706a9 0x172036c463034d 0x7e202ec0350a46) (w 0xd428883ab14a2 0x153a02ec3ff00ba 0x247a050c21107ae 0x148c02e83550756))) (q (q (w 0x15fc17d4035806a 0x2c60ad81a680bb 0x64205ac13d05b1 0xf5c45d40d7837a) (w 0x24840b8842c81cf 0x1fec44888050192 0xf4c1e386470c8a 0x11f42098a410996)) (q (w 0x1114253833f0a66 0x12041e98a4081e3 0x111422787ce8257 0x72c42c81a6825b) (w 0x50e0a181a682ab 0xc420adc3ed0991 0xdec2e541718612 0x4840fb84dd0186)))))))) (q (q (q (q (q (q (w 0x30e32a84730cce 0x145c0908159034d 0xbc417b80c30d9a 0x172a061c65505d6) (w 0x11cc0acc667073e 0x30c19c80350ef6 0x195417582f705e2 0x30c3f980068187)) (q (w 0xbc4175865505ee 0x30e09b8084800f 0x1222065c2470195 0x994142413788d6) (w 0x54e0cc8152831b 0x69a0c8c4810561 0x6ec0d341a58372 0x49e09381a6835b))) (q (q (w 0x69a0a3c147034d 0x1bc0d3414f829e 0x4fe09f81a680df 0x69a0a4c149034d) (w 0x5740d3414b8296 0x12ec12d842882bb 0x6e6194815c834f 0x10a205ac06f0169)) (q (w 0xf120ddc07d0a36 0x42c00d40d581aa 0xb5c1998305037b 0x184c31f81a700de) (w 0x1c21d843f088e 0x1904137827304da 0xea408783508387 0x26320e6c2f105d6)))) (q (q (q (w 0x18fc33389671122 0x1940e680b50b96 0x9b409081690316 0x4ec178826f0c26) (w 0x259a032c1470296 0x4e4014414793d6 0xea416c406580ca 0x4a4032866c8273)) (q (w 0x12942bc8620839b 0x22442c9843701ca 0x149432d86590ff6 0x11ec085801b0422) (w 0x199c0ce81a7054a 0x19b45638065088e 0x48400381cd027e 0xdb417882f704e6))) (q (q (w 0x52c09c863f0276 0x6e136826f0292 0x9b400d81670ef5 0xbac13880070a86) (w 0x1444294401b85ee 0x16043bd81210712 0xea405a40658ef6 0x199c0e18094816b)) (q (w 0x9bc05a86410fe6 0x2d6336812104da 0x1e209cc24305b5 0x259c252813b0af2) (w 0x484563866709f2 0x111c29286591122 0x29ca03cc0b50c7e 0xd040de821107ae))))) (q (q (q (q (w 0xca40ae808f0d16 0x18fc211801b08f6 0x10428d807d0376 0x1c139826d0242) (w 0x195c1fe8158800f 0x1c309866d00f2 0x77c4d640078052 0xf3c415827f05c2)) (q (w 0x70c336401b84f6 0x19043f98667012a 0x5341924007800e 0x1c01a877a80f3) (w 0xafa05ac16f000f 0x189c02683110b86 0x146c215404d878a 0x4840fb80648293))) (q (q (w 0x33a032c0070d56 0x4840c286130882 0x1aac03286410132 0x2c18a82a5000e) (w 0x1dec3f986670cda 0x484156800b816a 0x2c18040658ef6 0x10142478656816b)) (q (w 0x2c09080b50dda 0x33e1518170816b 0x1ad2090c1430169 0x20d404f414d806a) (w 0x27e03783a301b6 0x5660978293038d 0x59e35f84730d5d 0x36a0b7c4c109a9)))) (q (q (q (w 0x257c189417180de 0x2bac434813b0a06 0x50c575419d8486 0x86c11a802c834f) (w 0x19ec2178431085a 0x14cc253862f0c8e 0x6f625680568377 0x7cc0f881a302b9)) (q (w 0x70e0a181b88347 0x2c20e6c1d310d1 0x50c24f80b18346 0x121c08e841883cb) (w 0x83c243893303f3 0xe64195846c83f7 0x8561f688e68413 0x27320a5c14b0231))) (q (q (w 0x2b1c17489230566 0x214c18c81f10286 0x239c185849701ae 0x70a06bc32904c2) (w 0x8c20e1c49f027a 0x32a10dc4b9027e 0x298c05a40cb82da 0x366203838f01b2)) (q (w 0x1d3c1ae814b01ad 0x155a06bc10b027e 0x140c27e88e704a6 0x35c0f881f308e2) (w 0xca403a82b701b2 0x3660d481c081af 0x1fdc188414b8a2e 0x6b4274416d8bd2)))))) (q (q (q (q (q (w 0xca0d4c07d0926 0x3d406f80230b1a 0x4c05a403381e6 0x1322009c019002e) (w 0xca41f48261042a 0x660218470802f 0x10e203838f0015 0x37e0c3818b0789)) (q (w 0x4860d181270241 0x1e320c3c1d30085 0x8ac0ad418b9552 0xdbc00f415b895e) (w 0x140c3b6401f8122 0x90c0d38a5903de 0x68e14f827c8123 0x1620d6c3cf14c1))) (q (q (w 0x41436140598136 0x8563b2813883e3 0x8760e081210789 0x8ae2bc82150d7d) (w 0x90c09c821b042d 0x8c62bc869f0437 0x8c2028c0511295 0x1b4a115c22b00b2)) (q (w 0x148c1b1810b0ba6 0xcfc29286630c3a 0x135404a87870f66 0x10c1e242358122) (w 0x84411681cd0236 0x42c1e783490136 0x25421d80850652 0x9140fb8a96848b)))) (q (q (q (w 0x8d42608053012a 0x1c417142358122 0x1c604882350f32 0x3c25288ad0389) (w 0xb3c09d87ab12c2 0x2540e583e9129e 0x149432c88910cb6 0x2543d987ad0f0e)) (q (w 0x3e038809109aa 0x2543b884bb002d 0x3c260857900a6 0x20a007c0710122) (w 0xb3c09d879b028e 0x1e640e583e9129e 0x24400787850f3a 0xa04431400f80e2))) (q (q (w 0x17dc240854e802f 0x236a038c4b3061e 0x20e1e7882b0ff6 0x24635f81ad0d01) (w 0x70409081a501a9 0x1bc0e683a302e2 0x4a40bb890481ab 0x10bc213813b005a)) (q (w 0x151c266847b0862 0x13b4278835902c6 0x1c94105820f04ea 0x20ac1e7808306f2) (w 0x1964448865b0ff6 0x434048402d8a4a 0xfc429286630c3a 0x35415b80fb03ee))))) (q (q (q (w 0x16435f409188de 0x24407d81f70d3e 0x246007846f01aa 0x244090c1f70ed5) (w 0x246007846f01aa 0x961218025001d 0x196c47587fb1459 0x1afc14c83cf08fa)) (q (w 0x246c3b981f70d66 0xadc1f88091004a 0x2340164025801e 0x3ec005832702b2) (w 0xcb403781cd034e 0x1eb43d782b707e2 0x3c2378025012a 0x9404a852306c6))) (q (q (w 0x13b40ef8372805b 0x247423e89b30a9e 0x2463fd882b079e 0x1eac048891b064d) (w 0x254292865b005a 0x3c15b83f1004a 0xf140d281c0804b 0x69c336802d825e)) (q (w 0x1dcc090806f039a 0xfc4012843b0886 0x9626b800f056e 0x7340d3802d0015) (w 0xb8c016c46f00de 0x48c00f004a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262470492037476332793191841836),(2,548888),(3,84122438516868),(4,193521630486605),(5,80273342496821),(6,876630),(7,140201961259129),(9,14631420108),(11,107598567378292548068614221),(12,855780697365053575),(13,126035128849273411139608629),(15,67963434172373460583078148600001634325),(18,1148549860602880085),(20,1253428),(22,1148543812550991925),(24,896314743211597958),(25,25942869597531857995722190438660580716985209487376),(26,2039961),(28,139648446423068),(29,702645110995329048),(31,1144053407936053374),(32,132506520821961),(33,84122438541365),(34,1117018615965098104),(35,13423403151),(36,13577348635934931648585),(37,1409171),(38,38824794912303859213349429914801790344666483859524),(39,1148557009375371469),(40,99136086640974748669059077),(41,140202094755926),(43,136905573990601),(44,4612231011162609066013),(45,1450129),(46,9335137989218249908424),(47,38388006967745193089605705),(48,66527970263092),(49,136350046085240),(50,80273342496888),(51,13490004101),(52,139654620979320),(53,584376917478918245403633942665),(54,16712016073),(55,13490135177),(56,8032775075259019681438149892390972),(58,1144053401694109768),(60,267917366304869876094748912469190785681353681272356930),(61,7464813136390581461053062255345711),(62,16175145189),(65,1878069769794977812),(66,8322211925),(67,77380144830927622167199917),(68,1540298698364862486),(69,117108659953811),(71,10268844169),(72,9408920467410749694005),(74,66527433515093),(75,32039338422156341312585759),(78,138554573168781),(79,9150553444991278194808),(80,1711436585125715997),(82,86321663205428),(83,113945944480637461352546351),(84,9002970472558433034292),(85,1121515609998917656),(86,140204444418263),(87,14020088513048594522141),(88,15570616456),(90,9798992004),(91,86321663090740),(93,117108995498036),(94,117107988668468),(95,2576175538829649066693219033088066),(96,14647012049144898576388),(97,1531271707766464537),(99,604183958513249633632395526277),(100,1711436585125765173),(101,9408974517200865165365),(103,484618584835427695060126926621661791830020),(104,12685000756),(107,633902076238798216715943485552),(108,17114833140),(110,2150128559605231334346751075393563),(111,130307698565256),(113,136904768676053),(114,139649050722388),(115,563017028999807005),(116,7895909108658213396501),(117,1117009819066105956),(119,544759510679549845812714553484),(120,2576175538829649066693218160623669),(123,136903425425432),(124,1153058409375506585),(137,16711983320),(138,13134644792563942072388),(139,911200644558977386960178978864),(140,9445877012551364354213),(144,1080947481573662773),(145,1787984030600568836),(146,16712081624),(147,11611185285),(148,15369347237),(149,38388006967746843095203917),(150,136347026006089),(151,15369281669),(152,1876020),(153,138549069316183),(154,8449599695888791535749),(155,277331515718263861816842534956),(156,140754603090108),(158,16175145161),(159,1433767),(160,131954818285649),(161,1368199),(162,13490069641),(164,8707894651364685938852),(165,17114833109),(166,16710942744),(167,15637815463),(168,1837528577592639554),(169,115465624213968196416708655),(170,1105972),(171,4056796395283413875934186313416770),(173,16979959860),(174,127555161342088),(175,136349710483486),(176,1080950232232017972),(177,1711436586065436741),(178,1031445275377049801),(179,5608368711287790272536),(182,12138444045892268499017),(183,109959283875945),(185,12483674284),(188,114861087508177387602190381),(189,13577312605488242360365),(190,193522435727377),(192,7383678546518012172228435154403396),(193,117110606028852),(194,16712081637),(195,98416559464501),(197,1657456617690325096),(198,262470492258846274375459053572),(199,138552827691132),(200,6653432572926306143529196893814833),(201,4612194980716457140297),(202,1450159),(203,954848893110493205),(205,9003074083391570256068),(206,13209021818476499361893),(207,117111478493317),(208,65289926922153753148301385),(209,487303126926414804873430434729844025737222),(210,1450157),(211,2089095),(212,1153054011127627949),(213,16040476847),(215,4612194981816908292169),(218,116558836457556),(219,83564897206296),(220,132506721763464),(221,566250962586455696292783301408684681560095),(222,136903694819380),(223,77380587593332631719485585),(224,2089132),(225,16174882951),(227,5111761501465224958596606862622853),(229,1466420),(230,2089107),(231,12013690932),(234,9297843628468399939605),(235,544997684231725141),(236,9372062992111659311189),(238,107598382910851810972835861),(241,103365100077108),(242,15570903175),(243,11074052148),(244,1098976176620339252),(245,12987192443760200515608),(246,14020088508101261893661),(248,85772174868508),(250,118761685950662),(252,107599010100150317097590829),(253,37783433336941040000999469),(254,99136086640974748669124625),(256,99136086636478846428848196),(258,72846340893926240267346056),(259,139654620708895),(260,77380144848947518839054512),(266,140754603188465),(267,12685000861),(268,900806795013726238),(269,140754603090077),(270,1148545460140654728),(271,74959046060272253382598687),(272,12684861492),(273,136903560691796),(274,77077913376036608451936413),(277,631422263424530912749254254616),(278,37782326446705681499455508),(279,31133566511757490439618580),(280,1148550406331400216),(283,140754200363060),(284,186922815889428),(285,9150485859658302169097),(286,17114325164),(293,1153061708514033823),(295,140754602909855),(296,140203907473567),(303,968391028141875336),(305,1144052852273684565),(309,12819038232),(316,1143983580826493013),(321,114856807872571031851278366),(323,262473514794756239832910438404),(324,54504919637412299927881258994663759942),(326,9445818459157327061168),(330,1139544862318362798),(332,206716307120229),(333,77380661380308927899893917),(334,7708127775836839348035373819830342),(335,13208377720165357969481),(339,257515709381291290243394338823),(341,193522435727433),(343,16980582641),(345,113263121064070),(346,117661570228358),(349,1135017065582633065),(352,7969898772232433369169),(353,37783396443447943907213332),(354,17114800369),(356,138546787024920),(357,1080985420631228560),(358,116558836785236),(360,139648177987608),(361,86871620182040),(365,140753663148220),(367,309519165776233357734404456468),(369,954846692007116853),(370,2150183033198864486649485104529412),(371,15053020595190753755202),(372,121510263644316),(374,4949348694679860699544089774489652),(375,193519751372873),(377,314473646385444452012183388222),(378,968389382431637638),(380,16711852233),(383,107598382910851810973065293),(384,1302580),(385,138552693456989),(386,562996688034635805),(387,14020088496555383365692),(389,139104395952301),(390,109961767018568),(392,13134568225872584286281),(394,16711024712),(395,1000370404307623117354906796076),(397,138554371768461),(398,1556615),(400,12987471682330595868745),(402,487305287043602413890328299680920874065986),(403,138552828133500),(404,1974449),(414,1657456611449176144),(420,900805695502098460),(425,1080980469271363677),(426,117658012811350),(430,1425580),(431,138553297854620),(434,16980582614),(443,20771378191899166632398626289141383188),(447,17047404689),(448,1098981675117879348),(449,500916249433740747871160036878566971506754),(450,981902929958609095),(451,1130524467044843668),(452,16712081641),(454,136905372794932),(456,2576175538829649066693219033194562),(479,1022438075987951764),(480,14020097521898996146268),(482,127555161325704),(485,109961431474248),(492,114860497212371975625351241),(496,544997684298874953),(497,126034354072502719557697556),(499,140204712829085),(500,1548340),(501,17047404701),(502,11611185204),(503,138553297895580),(504,16107044936),(505,140754602909886),(516,139654889914492),(517,9335178527112722612397),(518,16712016101),(520,193522435751965),(525,1585335795895050269),(526,11678351519),(527,15938549880221713530900),(528,9445818460806594502829),(530,9335178530961013309619),(531,1062977070777794724),(534,14093884498193834369086),(537,1153025970829410479),(552,628933992003986649728834019432),(556,125354929807460),(557,139653278842980),(563,4612068857383009550348),(564,314474553079782138637319897161),(567,15638241481),(569,139102516093015),(570,1458348),(571,4612231009513341788212),(582,307042076661112988414421516332),(584,116558702551133),(586,13208364209916567248934),(591,13490004103),(592,13208440776058035019846),(598,16712114228),(602,16443416628),(606,131957436039342),(607,139654017433774),(612,134153036398644),(614,279808000370424893023302664236),(617,136901815468084),(618,131954818097257),(619,2089012),(620,136347495333918),(623,16979886132),(639,954848892909838389),(640,77380661380299580172124294),(645,10537345054),(649,1359924),(650,16375775284),(669,118211795869897),(685,1153060608667254972),(687,3383639),(698,14430027955),(705,17114710206),(708,14352044320389790793794),(709,17181958394),(711,1148515767353024535),(715,3547445),(717,1711437685778194461),(718,14315015698960621871108),(719,3350797),(724,257515709381291290243394338824),(725,3547417),(726,3350811),(727,3416349),(728,3547421),(731,1148557009576755357),(733,3350823),(735,3910970977696532979718),(736,1842030525603495980),(739,3350833),(749,12544240880419607224340),(750,3252549),(754,4169432585602039595016),(758,3481929),(759,3514697),(761,14942340130748496445506),(763,14610298737421724516418),(766,118211795894473),(769,3449173),(776,16443441367),(782,3514721),(783,12544240884268099321929),(785,126034501659974905484714052),(787,3481957),(790,116558500888606),(798,10847149426239775031335),(804,17181958397),(814,2089209),(815,8855337958878606925848),(819,963850593599782998),(821,3481969),(831,500914421643819640010504582637496452988972),(834,16040575151),(842,13208765033582005379110),(852,15053020596840490975298),(870,1117012568181407864),(904,4612194980716792586300),(935,16980091054),(941,1433772),(946,140204713058493),(947,9371972920119111884869),(949,1080947481573662744),(951,208915598770267),(952,125357748330601),(953,131956697145449),(959,2535568626940742411793932958859284),(967,77380587606836832189685934),(976,17114734764),(1007,140204511707308),(1009,136349978918942),(1019,3416421),(1020,279807698323500494243930701892),(1021,3416445),(1022,563012080996261948),(1024,9335169515514951745656),(1026,3383679),(1028,119858781192347),(1033,977347095474798616),(1036,141303955308668),(1038,1859774),(1039,17047404697),(1040,141295700902008),(1044,131951999574128),(1045,3416405),(1047,391859902194556957),(1052,10267901980),(1071,968384434159108228),(1075,134704671678662),(1076,2089138),(1079,1556627),(1085,1153060607593439420),(1088,2924885),(1090,414377900331532308),(1091,3514709),(1096,3383655),(1100,10478313616807741784076),(1105,136904768659609),(1106,1157562007659987028),(1107,4612231011161803563025),(1113,13577312605488242303024),(1117,563017029805277244),(1118,11990861078954968186946),(1128,1153060605579886766),(1129,193521630543945),(1139,1564844),(1140,12101573076290862891076),(1143,15200680126069894455316),(1145,1144000075715551317),(1146,4169459613798148735024),(1151,17047404702),(1152,16980582632),(1153,109960827379793),(1157,140203706007675),(1158,193521630421021),(1161,140754200223945),(1163,1026904286045216792),(1164,16980582616),(1165,2089213),(1169,633901773675279400087896686748),(1171,27649843304),(1173,12544348966810663755801),(1174,1116976828281233493),(1175,16443228326),(1191,17114218662),(1194,1080980467325198420),(1197,108202919607636519171989542),(1200,13208364209916567396390),(1205,140204444410057),(1206,1144024264971591785),(1209,109961699459102),(1210,9298185943824139460677),(1212,102762421323924269040902169),(1214,382849953355243545),(1217,140754200223957),(1219,136349710483543),(1220,15053052129185043718210),(1221,990909029500002437),(1223,1458335),(1228,139104864944248),(1232,972895731106570441),(1234,17114833086),(1238,12544240884268099248148),(1239,10536337424),(1243,208915598762076),(1245,1711436584052031547),(1250,14430150857),(1253,1711436584051941421),(1255,13208337187768912715823),(1262,9003002018100078477460),(1263,9371648620261259255829),(1264,544997684298874897),(1265,12101532526851450413073),(1274,141303955308646),(1277,16711868629),(1280,139654889455740),(1281,136904567349449),(1284,13134824936549372452965),(1285,111225787599528250737033264),(1286,614054530654729824689488838676),(1287,136350113136668),(1297,1711471770639106140),(1299,1153061709118570702),(1303,107599010100150317097787465),(1311,136350046027863),(1312,314474553079800153585719410768),(1315,139654620708951),(1322,9924857276693788368962),(1323,17181909221),(1327,15089778950056423038980),(1328,193521630543889),(1329,14497276051),(1331,136350113136656),(1333,66527433556048),(1336,193520221102097),(1337,563009333223882812),(1341,9150666049822886010953),(1342,140754603155688),(1343,17114800360),(1344,139104932782293),(1347,9445854489604217438360),(1348,9187564043775264751768),(1349,77380661380308926490812592),(1350,1121530463204860105),(1355,900803496478842904),(1359,9003002018649834406021),(1361,131957435981998),(1362,1531270607113789465),(1363,8117540287063193264261),(1364,1657456611449176137),(1368,13208364209916231598147),(1375,140204444623077),(1378,9298185895992430764099),(1379,14430150809),(1389,14698610903),(1390,7379269648765816537155),(1391,1153058410180829385),(1397,2089126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x28206ac5730339 0x224406a87a708fa 0x149432d86590ff6 0xfc408586d10886) (w 0x1e6c3ce800f056e 0x9417180250122 0x1ac213402589ae 0x1e840948493078a)) (q (w 0x2a2c146801306ce 0x1ae2bc813d0652 0x92c1f980870025 0x4e2bc8a8b0492) (w 0x21e03781cd0439 0x1ac04389170455 0x702048c329027a 0x4f403783c50312))) (q (q (w 0x6a43d040d58652 0x245c2bc83050666 0xc9c04a80d50462 0x3c260809100a6) (w 0x942bc81390eca 0x20418d84e88123 0x1fc088834f028a 0xca4545801300d6)) (q (w 0x242009c579027a 0x354357406b83ee 0x3c035813903ee 0x182035c0250af2) (w 0x9403582b70982 0x684359400f801e 0x1ab2012c6ad0d76 0x1f7a035c6bb089e)))) (q (q (q (w 0x1fe0b4824d0d0a 0x7bc2b68aa30ae9 0x26ea03fc50300fe 0x97c42f40818416) (w 0xd84037819f072a 0xd8417a40918736 0x160a06ac00f034e 0xd8406a8399065e)) (q (w 0x7ba06ac00f0486 0x271406a407f80fe 0x4bc1e240d5801e 0x3f400a80ec81f7) (w 0x245a00ac0470566 0x2e409a40ed83ee 0xe640808014826b 0x162c29f87a102d6))) (q (q (w 0x15e4121856b096e 0x1e0598006802b 0x1ea2005c86f0015 0xaa406740b391e6) (w 0x6cc13d84a100a2 0x29c459817b0706 0x1b5c2e3801f094e 0x20ac17783d10d52)) (q (w 0x1964448865b0fee 0x19ac331861d0bde 0x258200fc33f0cc2 0x12342dd84a10c7a) (w 0x1240bd83d502a2 0x1e744aa86d102a6 0x2cc200801f022e 0x2014448833f14d6))))) (q (q (q (q (w 0x19843358aa90cb2 0x404350401f8a4a 0x1b04028c4050093 0xf82053c0d50216) (w 0x33e06a87e90166 0x7a01dc03b0d5d 0xcfc53583b90922 0x1bf200fc00501aa)) (q (w 0x29ac20281410206 0x1e8c35d86dd07a2 0x7e05380cf003e 0x1ab406a83cb0f2d) (w 0xc7200fc1f7003e 0x7dc05340cf8482 0x35e2bf80d6814f 0x1b0437180590fde))) (q (q (w 0x1a7a081c4c101aa 0x101420783d103e2 0x45e29286630c3a 0x51e082810f0d05) (w 0x546380859b0d85 0x1a020a3c405028d 0xd040a386a1020e 0x29c0818405022e)) (q (w 0x18b2081c1f7003e 0xb8c06a87a9080a 0x1d43ca41038206 0x40c3c286cf00b2) (w 0x35400f84c1014e 0x16609483c4803f 0x25b2053c13f0e9d 0x42c54b410381aa)))) (q (q (q (w 0x35a08bc1f7003e 0x61c1e240d781aa 0x8b410c811b131e 0x35c15d84050422) (w 0x10ec1a483d10136 0x2a5c26a832902de 0x7dc00f81170206 0x1e14223879c81af)) (q (w 0x1da200fc01f01ae 0x143454640d795ba 0x140c212410380da 0x10f40758792822f) (w 0x14a2075c7cf025a 0x4041664129881a 0x18e40c0412d8606 0x34c1ba811f0182))) (q (q (w 0x16ac41587f707c6 0x1544f185f10bd2 0x1c04220810d0d36 0x1df43e887c512ea) (w 0xf3c08081d50d7e 0x130418a8303079a 0xe841578185025a 0x10ca092c9fb024a)) (q (w 0x1434094412d847e 0x29c2ac41298afa 0x263c120850303e6 0x1bc40a3c57d0a1a) (w 0x278a0acc3c3080a 0x156c34b847b02da 0x1f0413d8229021a 0x5a61f887cd0dba)))))) (q (q (q (q (q (w 0x1bda0b5c4a705e5 0x8cc0b5816f880a 0x11ec096878f04c2 0x156c48185030a62) (w 0x10ec114810d0ab2 0x4b6286857d0a52 0x5a409684050d85 0x10ec56f83c3028e)) (q (w 0xf44286857d0a52 0x494540812902b2 0x1ab413d87f8825b 0x10f456f810d0cbe) (w 0x11ec09486b30826 0xf4434f82290ab6 0x1ad435786bb094e 0x15f428683c3025a))) (q (q (w 0x1aca092c1251502 0xf3c37840f181e2 0x4042b084051402 0x49609289fb0606) (w 0x1fa42db89fb06a5 0x362094c50d0786 0x5b40fe40d98a1a 0x4342ad869d08f6)) (q (w 0x1e5c3b387c70452 0x3643e987a90166 0x10ec56f89830786 0x4a42868529081a) (w 0x3662a18821055e 0x1b042db89fb0075 0xee1e1850d01b2 0xa6a06cc2630f51)))) (q (q (q (w 0xc0c1c48329030a 0x362094c0d90aee 0x364094824300fe 0xee092803b13f6) (w 0x102a092c10100c5 0x74409f81730e9e 0x9044c781f30a06 0x4b603183c30253)) (q (w 0x37c013802b13b9 0x11943a7841d022e 0x33c0f9800b027e 0x9e28b8241131e) (w 0x4b41e189c500c6 0x1d6c14a402b8076 0x145c1e1802b0616 0xac0a587ec8057))) (q (q (w 0x49436f402b8076 0xac3d283d101bf 0xae01d89990076 0xac3f583d701bd) (w 0xe6c55340df8076 0x1fdc0ee80d2822f 0x49632886470b56 0xe1c12e802f01dd)) (q (w 0x15b42b581ff0a7e 0x132c0d884a5099a 0x4420981251416 0x1de43e7847d0172) (w 0x8ec12181350f86 0x29ec08682b70d32 0x30409a87e50d7a 0x1de43ec84030bee))))) (q (q (q (q (w 0x45c3c9833f003a 0x40435e86ff0fca 0x37c3f683c707a6 0xf3c3d283d70dbe) (w 0xf0c01d802b0fd6 0x69c121800a8023 0x37c3f68011005f 0x15e410d40118076)) (q (w 0xf5c36f80110183 0x37c3f6802b0fd6 0x2b1c3d240118076 0xd4008892d0057) (w 0x5943e140118022 0x18c09480268077 0x9e4e2814b0fda 0xb1c06fc0670789))) (q (q (w 0x5cc1da81a5024e 0x74409f85750726 0x263c0f9800b0a12 0x101437f80cf0482) (w 0x1fb441086488017 0x9e2a180270016 0x234c3c980bf0075 0xe2c2cd86730c3a)) (q (w 0xee3bc87d90022 0xa7c266807b0005 0x14dc24188910cd6 0x185430d84eb0a6a) (w 0x234c3fe88bb14e6 0x1de43ec8793067e 0x4fc25e856c80f7 0x14ec54f84f7125e)))) (q (q (q (w 0xbc121807b0736 0xd84075803b0fda 0x8443e780110f4a 0xeec52a402f8fca) (w 0x5fc01180f300ee 0x8b42d8833b068a 0xbc20f830508ce 0x4401387eb0422)) (q (w 0x24c3f287790fb2 0x3f2013c6bd0dbe 0x263c1cc8809008e 0x17f420286ff0482) (w 0xd841ef814b0fda 0xbc0058998805f 0x271403d400b804e 0x84400887cf01d6))) (q (q (w 0x9c00583ef0fd6 0x19fa005c7e50dbe 0x90c03f40278ede 0x40437f84050fda) (w 0x29c130400b8016 0xee120802f83e6 0xc2c24b82091001 0x15fc194802f11ce)) (q (w 0xd34491404786c2 0xba425f861109ca 0x8fc129830b092e 0x11c1da802f11ce) (w 0xca42bf803b0222 0x4fc47388d0805f 0xd3c0a281b9037e 0xba023c329027a))))))) (q (q (q (q (q (q (w 0xec0888047042a 0x3d2017c3290afe 0xcdc1a085890b3a 0x22ec1fb84010b62) (w 0x8442cd85330cea 0x11c00a87ec808f 0x1de43ec80110f26 0x5409e80de802b)) (q (w 0x5cc00e812702ea 0x74c0e8813f00ca 0x9044c781f30a12 0x140200ac329019e) (w 0x69c12180cb0026 0x1bfc20287ed0af2 0x24c01787eb002a 0x4e00586bd0dbe))) (q (q (w 0x40437f80c1040d 0x71a005c00b0026 0xac0054013825e 0x2c10f815e802b) (w 0x18a00ac793002a 0x1a6200ec00b020a 0x21ea017c345021e 0x8f417489a1044e)) (q (w 0x208429c89a5144e 0xac1b6801d0fda 0x150c00580150746 0xae016800a803b) (w 0x132c201819901b9 0x16c433580f31416 0x47433a86710502 0x10f416f80a106ee)))) (q (q (q (w 0x26c01587c308fa 0x10143f68ac70f4a 0x4401781050dfe 0x84400587790fb2) (w 0x1fac36f87cf0fca 0x16200ec015003a 0x8c023402b88de 0xb6233822d02fe)) (q (w 0xca404380690015 0x2c00a801d027a 0x7404f800a803b 0xf64001400b802a) (w 0xe41587fb0102 0x5619f827b1109 0x90401d814f03e5 0x143400ec57d0a52))) (q (q (w 0x20a400a830c805f 0xe740cb82cd08b2 0xca00ac57d14ae 0x105c00b82a303b6) (w 0x17b431388e913c6 0x9ec30486050b62 0x1c0c4bc8413045e 0x1fa43cb87a90dc6)) (q (w 0x1b043e987c70f02 0x10ec017800d002a 0xe2c2be8a570a52 0x561ce81970a1a) (w 0xcfc13d80991109 0x404186810105a6 0x40416684591052 0x541ce857d14ae))))) (q (q (q (q (w 0x278c086869c802f 0x1d9c4d686050bda 0x2642228a570f8e 0x20643f487970f52) (w 0x5400b86c10fa6 0x2c0088543073a 0x5e10880e6802b 0x1bc400b81010da1)) (q (w 0x1e9c19f8533080a 0x1f42017c7a30f0a 0xe0a019c6d7060a 0x54c19e817b0006) (w 0x9dc44888050cd6 0x186c20083f704f6 0x221447a86170c2a 0x1114253833f11a6))) (q (q (w 0x35c19f80330007 0x2a92019c011067e 0xcec3018023050e 0x8b4233832307ee) (w 0x166c10880170cde 0x1e5436780bf0a66 0x1ab43ac878d0f16 0xce008838b0066)) (q (w 0x1b743f382110059 0xcc3ba87d507e2 0x2c1ce802f032e 0x4040b7402d8022) (w 0x14404c8003008f 0xe74017833f01ae 0x164202897280b3 0x164080882880b3)))) (q (q (q (w 0x540058011005a 0xaa406282a6805b 0x13c41ac835b0346 0x224408083730e06) (w 0x221430b86151056 0x111404c87e111a6 0x1fbc19f83050dc6 0x1fa43cb87a900b3)) (q (w 0x5401686c10fa6 0x56005839d0022 0x5600a865d0015 0x1ea2016c4050e01) (w 0xbe48c89fb005e 0x1f343e980470065 0x5401780991232 0xc02c40338016))) (q (q (w 0xe19f8ac50132 0x221c20286730505 0x1fa43f387c1135a 0xbc04c80330006) (w 0x5408989190022 0x3c435f40038016 0x1adc35a86bb0d82 0x24640898003000a)) (q (w 0x2a001c0150016 0xe0018015015a 0x1fec3358a2f004d 0x186c105820f0fee) (w 0xcfc46987110c2e 0x1eea013c47d0826 0x2462017c4450896 0x1e22019c00b002a)))))) (q (q (q (q (q (w 0xcc3ca80bf0226 0x1d6400a838b0f2e 0x1e44005878b0f1a 0xe005865d0006) (w 0x1f4c3dd805f0f39 0xc01a800a802b 0xe8428880568007 0x1ea405f879a8067)) (q (w 0x263c0b740478f3e 0xb202fc7d300b3 0x11a016c7ef131e 0x1fec0dd40478eba) (w 0xf0423e81fb0dd6 0x116421e84130722 0xe2c0068533131e 0x24bc12b815c801b))) (q (q (w 0x217c21a80670276 0x22444338a630542 0x10f4209847d11de 0x3436087c70132) (w 0x13f402f802d008e 0xe2c02b8a031226 0xcc03683a1056e 0xc00580110206)) (q (w 0x25ac00182b707e2 0x2c01a800b0006 0x14a427e802c8007 0x361c48581055e) (w 0x160429484fd00b1 0x542016c3890fa6 0x278c3398683021a 0x6c4d685e9110e)))) (q (q (q (w 0x1014378809904f6 0x6e22082d30a86 0x181408d85ed0099 0x26413d89ad045e) (w 0x110400d86c10f52 0x14a427e898f08b6 0xca418a858101c6 0x3401683890982)) (q (w 0x440058003030a 0xd4001800b058a 0x291c3da40038016 0x8ec069400b8006) (w 0x4608686de801b 0x2c00dc91b0fd5 0x11141eb807a805b 0xffc3f140338f26))) (q (q (w 0xca023c0030f6a 0x11c36f40338422 0x1f3c01687e50066 0x29cc1a28a66805b) (w 0xf5c50740338422 0x1ed451f800b0036 0xcc50740478006 0x11f402383ff0dfe)) (q (w 0x1143e1800b0036 0x1f9400187b5005a 0x8c23e81228037 0x2840f6822d00e2) (w 0x16c404282111132 0xdcc44386730c12 0x1a6400883570132 0x1f643bc83fb14c2))))) (q (q (q (q (w 0xdcc41586170fca 0xd5c02386bd0132 0xc3da801b0f4a 0x94402786cc8023) (w 0xecc02e83fd0fda 0x6e00880030f6a 0x1cc1fd81370a99 0x110407a83f50112)) (q (w 0x16a42d787fb0abe 0x341a085a70b4a 0xa943bc86990476 0x41c1eb87930f6a) (w 0x1b3417e80030982 0x441288579049e 0x283c10886bd0126 0x1f3c00d87eb0016))) (q (q (w 0x2641e78a0c8017 0xc3da80850d7a 0x2e3c9800b0f4a 0x15e42c785030b15) (w 0x2c00883fd0fda 0x2e00187b50d7a 0xfcc36684210381 0x1ed41fe87ed04a2)) (q (w 0x3609e82410006 0x440068579148d 0x28fc00187b50016 0x22f2005c0030f6a) (w 0x134426782890952 0x1ed44c3800a801b 0x28c003400b8006 0x4606d81e5000f)))) (q (q (q (w 0x1b4a00dc09d0291 0x1024299801707fa 0x1a72016c0030282 0x72019c69107fa) (w 0x179200ec00b0a22 0x154152844507ae 0x1fa43cb87b90dc6 0x102401686c10fa6)) (q (w 0x4441d88003003a 0x5a00ec0030066 0x1ecc3698787067e 0xdfa00bc3fd0a66) (w 0x246400ec01d0006 0x5c3db402d8016 0xc1fe80178f72 0x9c08987c68067))) (q (q (w 0x1e5c3f7844507ae 0xcc3e987810fd2 0x2c00180170072 0x2c01a801d005a) (w 0x78200bc00b0cba 0x40e4807702fe 0x26242d6859f01c2 0x8442088a61121a)) (q (w 0x80c1dd840507ae 0x187444c80f3085a 0x19cc2cb85b1100a 0x1ee42cd86750cd2) (w 0x1eb43d787610f66 0xd943db83d70422 0x14a2000c00b0006 0x15dc2c584f700da)))))))) (q (q (q (q (q (q (q (w 0x3a4000800b003b 0x600b800306aa 0x1b02013c0350d6d 0xd4359402d806a) (w 0xbe448087a68067 0x5c005808500da 0x229429740358002 0x5fc52f40399026)) (q (w 0xd1419d89890046 0x20bc1fa8467045a 0x8e1eb82110136 0xadc03682f90071) (w 0xbe43d440398046 0x1e043f08023008b 0x229453e404787fa 0x130c1338ab0809b))) (q (q (w 0x28401184eb098a 0x18bc33989b7015e 0x30c4178083110e 0x8e04983d70422) (w 0x13603682f90099 0xadc1f880470046 0xff401c402387fa 0x1415b83f1004e)) (q (w 0x400b800b0046 0x19743714001806a 0xc369800b07fa 0xd5435840018002) (w 0x8e1b287b6802f 0xfac1f381010265 0xc00580230002 0x9c08081b4804f)))) (q (q (q (w 0x2c01180850002 0x53c13040278006 0x140c0d5894f042e 0x14a4121858b0ad6) (w 0x33c05a40358aee 0x40400040398116 0x11c01a88fe808f 0x2c00085110006)) (q (w 0x19c24f80b4806b 0xffc08086fc808f 0x13e00187b30002 0x1e1c0d781130f55) (w 0x9c00587ad0f32 0xd400180cd0762 0xffc08086f480ab 0xec4000800b0226))) (q (q (w 0x15401a8003019a 0x1e740c9878a80af 0xc4444085da80b3 0xc11183570132) (w 0x15402b805908fa 0x15e0058027006a 0x15402b83ff12e5 0x142c02440558002)) (q (w 0xc02a801707fe 0x40437940498002 0x29fc3dc4055880a 0xc000806d00aa) (w 0x1ea202ac0490016 0x26ba026c3fd009a 0xffc415861714c2 0x2c02680c3079e))))) (q (q (q (q (w 0x9c02480350002 0x74016400180aa 0x2c001801707fa 0x602780490002) (w 0x33400182b7150d 0x2c00085810712 0x2c00084c1062a 0x160407c8a86803b)) (q (w 0xc00580010712 0x2c15b801d01ee 0xfd41fd8324804f 0x228c17c86ac806b) (w 0x2c0008389003a 0x7400580f7004e 0x22442f68078804f 0x17fc30283f507f6))) (q (q (w 0xcc15284410c3e 0xf3c1ab8005029a 0xff40164049810a 0x40058033157e) (w 0xb6001801d002e 0xb420a83fd0091 0x5c00084c10016 0xc540138003003a)) (q (w 0x600580010982 0x7cc09d86950ae9 0x129c4488241131e 0x2e0fb80008007) (w 0xc16940178d6a 0x196400b83fd0d62 0x1ac35d86c10a4a 0x7600082b70016)))) (q (q (q (w 0x273c0c88179062d 0x17cc00682e50bba 0x3615e80210bee 0x272c21a803d0b7d) (w 0x134427580890956 0x120414e80810996 0xa94100800d07a6 0x19ac1fa801707f6)) (q (w 0x1fec2af88910bde 0x196433186610fee 0xcfc0b385250cb6 0x1ac35d86b70d62) (w 0x3541b6800b000a 0xadc000801d001e 0x8602987b8803b 0x9e3e980d50f59))) (q (q (w 0x1afc2bf803b05a5 0x435880d50d82 0xb600e800b0652 0x1b042cd80510d3d) (w 0x196c3fd800b01aa 0x400b84470a4a 0xb600586b1005a 0x12944ad403387fa)) (q (w 0x7cc281813b0ace 0x1b042bc826b03de 0x1964448801d0066 0x5c223802d0a4a) (w 0xae200bc00b0002 0x7619b83d3060e 0xb64ad84a50ad5 0x1fdc23f82ff0995)))))) (q (q (q (q (q (w 0xce330866b0cb6 0xee3e380d50f55 0xf63d980d50fd1 0x1e5a01fc00f007d) (w 0x1ea2024c78701aa 0x8141c2404d801e 0x74c0fa8adb008e 0x1ab409e839b131e)) (q (w 0x11a027c0170016 0x46c4c783c503a6 0x13c3578197045a 0x1ab409e869f07ae) (w 0x404194800b002e 0x1b04169800b0d76 0x11e005800101aa 0x1ac40238211036d))) (q (q (w 0x35436084050016 0x11e00580010d62 0x5c00080d500e9 0x2c35880470d7e) (w 0x1dac0018926808f 0x1ac406a86c10d6a 0x11c26080010016 0x1ac406a86c105a6)) (q (w 0x282001c0010016 0xccc34f84e908f6 0x11e09c81eb044a 0xcc0b184a51215) (w 0x10643b7811f031a 0x5c209847d022a 0x196c3fd87f70d6e 0x4a019c00b04d6)))) (q (q (q (w 0x1a8401c80670172 0x2140b3401387fe 0x13e07680008073 0x13c020800f05a1) (w 0x2c00180170d5a 0x15e4023404f8002 0x10401c8329027a 0x2c35680950d5e)) (q (w 0x187432d87fb002e 0x402785250cc6 0xc00582d10006 0x10409080008083) (w 0x11ec40e819a808f 0x1fec135869f0142 0x5c356828f0cb6 0x1b0401986b30a36))) (q (q (w 0xe435a83fb07fa 0x1abc02086bb0a4a 0xc0008047012a 0x150c009404f8016) (w 0xcc359828f08de 0x1ad41fd83fd0d82 0x10435d85250072 0x402380950d5e)) (q (w 0x5c00586ad0006 0x16c1e24003809e 0x42c001400b811e 0x1bc1d480108027) (w 0x1b5c45386928023 0x1f43c440178f16 0x4ec0c4802d078a 0x2244575835d033a))))) (q (q (q (q (w 0xca400085250cb2 0x90c16d81cd0086 0x43c00b85790006 0x4001810b0196) (w 0x1f401a87c6802f 0x1144108800b003a 0xc06680050dc6 0x1964448865b0ff6)) (q (w 0x429286630bde 0x1f4c3cb82a50982 0xdb400b80e50216 0x2e000800308e6) (w 0xf142328297018d 0x207427e81a5024e 0x10c05a88690382 0x69c0e68243000e))) (q (q (w 0x5e00180010a46 0xfec47482ab0019 0x1fa415283f5067e 0x62c00b87d30f2e) (w 0x17bc30e866b0016 0x19843fb87fb1122 0x149432d86590cc6 0xc1b680cd000a)) (q (w 0x3ec05a400b8002 0xca40d381cd0086 0x10ec3b884d512da 0x2e00180010016) (w 0x11cc0058105031d 0xb02005c0030002 0xf0c1af840f056a 0x73405a82911316)))) (q (q (q (w 0xea4037810b034e 0x198c30e88ff0006 0x2c08284730a4a 0x42006c0010006) (w 0xc005800d0876 0xdc1df801a8017 0x25a006c12f052e 0x11f44e780c903f2)) (q (w 0x3401d84131416 0x1a44538817d0786 0x1407f86f30212 0x199c00387af019a) (w 0x1ee40e68043034e 0x1fdc024833f0982 0x1964448865b0ff6 0x198433586630c3a))) (q (q (w 0x8422180030a4a 0x150c000800b004e 0x1b4c1eb8320800b 0x198c30e8049000a) (w 0x8422180030a4a 0x16000800b004e 0x1ee4002891b0f6d 0xb2c16a40058016)) (q (w 0x246c1af4007856a 0xa444c5810f000e 0x130400283a90216 0x73401086670086) (w 0xc00587b9034e 0x158440f8002800b 0x7643d44005800a 0x1b8c108822c800f))))))) (q (q (q (q (q (q (w 0xf14085811b13be 0x10ec3f480d90652 0x25404281d700de 0x1ea401f87d3000e) (w 0x4002800f0a46 0x1bca003c3fd0006 0xc3dc8405020a 0x1c0028001001e)) (q (w 0x1e41c8002800b 0xd740f782590231 0xf141cb813f0062 0x36c194813d0372) (w 0xf444f0400b80de 0x101400386f10d06 0x36c27f800b07e2 0x1bc048810f020a))) (q (q (w 0xc00080d5056e 0x7a003c0050026 0x4003800d958e 0x2a003c0050006) (w 0x278401e400b8386 0x43c00580b30d3a 0xe2c00980030122 0x400280d5000e)) (q (w 0x40028003001a 0xe7c1d1801e800f 0xc00280070002 0xd740d2802a800f) (w 0x2c0588773027e 0x406a83a300de 0x1c21d80050006 0x140018001001a)))) (q (q (q (w 0xe0e780a88003 0xa002c0010175 0x41c640038002 0x2e0428022800f) (w 0x3600089f5046d 0x78a007c00103d1 0x405e40118002 0x5e00084ac8027)) (q (w 0x72a00dc0010969 0x4264401d8002 0x8600084d2803f 0x135a015c00101a1) (w 0x426c402d8002 0xce00084de8063 0x11da01ac0010701 0x428940378002))) (q (q (w 0xee00085148073 0xbb201ec0010305 0x4164403f8002 0x10e00080608083) (w 0xc02023c0010149 0x411040498002 0x1460008160809f 0xa2029c001016d)) (q (w 0x40f340298002 0x15e00083ec80ab 0x56a02cc0010261 0x40de405b8002) (w 0x17e000815480bb 0x2d2000c00107d1 0x1254495405380a6 0x196c32c882b1122))))) (q (q (q (q (w 0x13602687a480c3 0x6c01e80350169 0x4c02a800e806b 0x401a400f8036) (w 0x11d2009c01d00be 0x2d201ac01d00b6 0x17c02b80550096 0x101402486f0807b)) (q (w 0x1304028404b8026 0x17c01e80430022 0xf04380404f809e 0x196c3fd84050dea) (w 0x1dcc292405180b2 0xc0c02184c100a2 0x13e02c836d009e 0x1c02023c04700a5))) (q (q (w 0x101402c86f5006e 0x12c0248035009e 0xa0423f86228097 0x84c10685c0809f) (w 0x12c202803080a3 0x17c023803a8063 0x1aea01dc031002e 0x1adc35986b50722)) (q (w 0x172025c0590156 0xe2400340538742 0x101402486fc800f 0x55c3ca4055800e) (w 0x1643ac87890f1a 0x12c01280f680af 0x9602c80290082 0x1e9c4ba897d0dc1)))) (q (q (q (w 0x20140a9404180b2 0x185447a80511122 0xb9c36a841b01ce 0x11a409583f708d6) (w 0xcfc2538a410802 0x10400a80590a66 0xbc19f80d7004a 0xec009830300ae)) (q (w 0x15400380530ac2 0x5601a80590062 0x1ecc15b83891511 0x540188029062a) (w 0x1e6417c8786804b 0x1eb43b080230722 0xbe02c87af0f56 0x1b4c3fb8a090009))) (q (q (w 0x11a426583d70c8e 0xe443cc802f067e 0x9421e84a708fa 0x8c3d687ab0f5e) (w 0x16401880150ec2 0x112404a400587fa 0x240278616802b 0x288c0104009879a)) (q (w 0x1dfc443811b0ce6 0x10f401f808d0472 0x11f41ab801d002e 0x1400987a8802f) (w 0x65411f80188027 0xc05a802b0286 0x39400d800f003e 0xe002801d009a)))))) (q (q (q (w 0xa6401384cd00c1 0x1b8c1fc8213041a 0x11c00482c30276 0x1fbc06c808d0072) (w 0x438180330022 0x54024805f007a 0xdb43e387810892 0xa436087ed0006)) (q (w 0x1fba000c059000a 0x10c01e8033006e 0xc3e387ed0002 0x60168059000a) (w 0x40368a7f0089 0x9e400b4003800a 0x1f1c3dc80030016 0x1b418a800d14fe))) (q (q (w 0x1400082b700a6 0x1c000400380b2 0x6bc01a87ee8003 0x1e5c00980010fd2) (w 0x1400187c70fa6 0x2d00b2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h44 h47 h48 h58 h59 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),(R u48 (R u47 Z2390 47) 48),Z3708⟩,⟨Z402,Z1729,Z2767,Z3895⟩,⟨(R u96 (R u80 Z806 80) 96),(R u37 Z1907 37),(R u121 Z2940 121),Z3979⟩,⟨(R u21 Z1083 21),Z2165,(R u96 Z3308 96),Z4101⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1538 96),Z2580,Z3775⟩,⟨Z488,Z1765,Z2803,Z3919⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),Z2998,Z4015⟩,⟨(R u85 Z1156 85),Z2257,Z3412,Z4119⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u91 Z1585 91) 96),Z2650,Z3823⟩,⟨Z513,Z1848,Z2859,Z3939⟩,⟨Z968,(R u48 Z2029 48),(R u121 Z3144 121),Z4037⟩,⟨(R u96 Z1225 96),(R Z2325 u111 111),Z3524,Z4144⟩⟩,⟨⟨Z177,(R u96 (R Z1654 u92 92) 96),Z2692,Z3862⟩,⟨(R Z644 u5 5),(R u37 Z1878 37),Z2907,Z3959⟩,⟨(R u21 Z1049 21),(R u121 Z2093 121),Z3211,Z4083⟩,⟨(R Z1313 u58 58),Z2365,Z3635,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1500,(R u47 Z2401 47),Z3715⟩,⟨(R u65 Z441 65),Z1737,Z2776,Z3904⟩,⟨(R u80 Z814 80),(R u37 Z1913 37),(R u121 Z2944 121),Z3989⟩,⟨(R u85 Z1107 85),Z2169,Z3325,Z4106⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1542 96),Z2591,Z3782⟩,⟨Z495,Z1775,Z2812,Z3926⟩,⟨Z922,(R u47 (R u37 Z1972 37) 47),(R (R Z3100 u92 92) u123 123),(R Z4022 u20 20)⟩,⟨(R u85 Z1168 85),Z2264,Z3436,Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1589 96),Z2658,Z3828⟩,⟨Z521,Z1853,Z2875,Z3944⟩,⟨Z1018,Z2043,(R (R Z3180 u58 58) u64 64),Z4042⟩,⟨(R u57 Z1245 57),Z2335,Z3564,(R Z4148 u115 115)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1677 1) 37),Z2700,Z3873⟩,⟨Z651,(R u101 Z1889 101),Z2911,Z3964⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R (R Z3260 u111 111) u123 123),(R Z4089 u115 115)⟩,⟨(R Z1338 u92 92),Z2375,Z3653,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1519,Z2488,Z3752⟩,⟨Z469,Z1753,Z2791,Z3908⟩,⟨(R (R u80 Z825 80) u112 112),(R u101 Z1934 101),(R u121 Z2975 121),Z3997⟩,⟨Z1128,(R (R Z2217 u111 111) u123 123),Z3333,Z4110⟩⟩,⟨⟨(R u65 Z69 65),Z1551,(R Z2616 u59 59),Z3787⟩,⟨Z499,Z1800,Z2823,Z3930⟩,⟨Z927,(R u101 Z1997 101),Z3105,(R (R Z4027 u20 20) u115 115)⟩,⟨Z1198,(R Z2271 u112 112),Z3458,Z4128⟩⟩,⟨⟨Z154,Z1599,Z2684,Z3832⟩,⟨(R u28 Z579 28),Z1862,(R Z2885 u64 64),Z3950⟩,⟨Z1025,(R Z2059 u112 112),Z3198,Z4046⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u48 Z2342 48),Z3582,(R Z4152 u115 115)⟩⟩,⟨⟨Z190,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨Z671,(R u101 Z1894 101),(R u57 Z2926 57),Z3970⟩,⟨(R u85 Z1073 85),(R (R Z2138 u44 44) u58 58),Z3292,Z4093⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R Z2379 u112 112),Z3660,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1530 96),(R Z2563 u58 58),Z3760⟩,⟨Z475,Z1760,Z2795,Z3915⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),(R u121 Z2979 121),Z4006⟩,⟨(R u21 Z1133 21),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3341,Z4114⟩⟩,⟨⟨Z88,(R u96 (R u91 Z1580 91) 96),(R Z2620 u59 59),Z3813⟩,⟨Z503,(R Z1839 u44 44),Z2841,Z3935⟩,⟨(R Z934 u81 81),Z2023,(R u121 Z3132 121),(R Z4031 u20 20)⟩,⟨(R u96 Z1219 96),(R u47 (R u37 Z2278 37) 47),Z3505,Z4132⟩⟩,⟨⟨Z173,(R u96 (R u80 Z1642 80) 96),Z2688,Z3858⟩,⟨(R u80 Z609 80),Z1868,Z2889,Z3955⟩,⟨(R Z1037 u92 92),(R u57 Z2070 57),Z3207,Z4079⟩,⟨Z1296,Z2346,Z3611,Z4156⟩⟩,⟨⟨(R Z294 u69 69),Z1724,(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨Z722,(R u101 Z1901 101),(R u121 Z2932 121),Z3975⟩,⟨(R u21 Z1078 21),(R (R Z2143 u44 44) u58 58),(R u96 Z3299 96),Z4097⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R u48 (R u47 Z2386 47) 48),Z3668,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1461 21),(R u48 (R u47 Z2391 47) 48),Z3710⟩,⟨Z406,Z1732,Z2768,Z3897⟩,⟨(R u80 Z808 80),(R u37 Z1908 37),(R u121 Z2941 121),Z3980⟩,⟨(R u21 Z1086 21),Z2166,(R Z3311 u112 112),Z4102⟩⟩,⟨⟨(R u1 Z41 1),(R u96 Z1539 96),Z2588,Z3776⟩,⟨Z489,Z1771,Z2804,Z3920⟩,⟨(R Z906 u20 20),(R u47 (R u37 Z1960 37) 47),Z3052,(R Z4017 u20 20)⟩,⟨(R u85 Z1157 85),Z2258,Z3427,Z4120⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u91 Z1586 91) 96),Z2652,Z3824⟩,⟨Z516,Z1849,Z2862,Z3940⟩,⟨(R u91 Z970 91),Z2030,Z3158,Z4038⟩,⟨(R u96 Z1226 96),Z2329,Z3525,Z4145⟩⟩,⟨⟨Z181,Z1659,Z2693,Z3863⟩,⟨Z645,(R u37 Z1880 37),Z2908,Z3960⟩,⟨(R u21 Z1052 21),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64),Z4084⟩,⟨(R Z1335 u92 92),Z2372,Z3644,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1507,(R u47 Z2408 47),Z3716⟩,⟨(R Z455 u75 75),Z1749,Z2777,Z3905⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1915 37),(R (R u121 Z2945 121) u123 123),Z3990⟩,⟨(R u85 Z1109 85),Z2170,Z3327,(R Z4107 u115 115)⟩⟩,⟨⟨(R u65 Z65 65),Z1544,Z2592,Z3783⟩,⟨Z496,Z1785,Z2813,Z3927⟩,⟨Z923,(R u101 Z1985 101),(R (R Z3101 u92 92) u123 123),(R Z4023 u20 20)⟩,⟨(R u85 Z1170 85),Z2265,Z3439,Z4125⟩⟩,⟨⟨(R Z139 u75 75),Z1595,Z2659,Z3829⟩,⟨(R Z533 u27 27),Z1854,(R Z2880 u64 64),Z3947⟩,⟨Z1019,Z2049,(R (R Z3181 u58 58) u64 64),(R Z4043 u115 115)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2339,Z3566,(R Z4149 u115 115)⟩⟩,⟨⟨Z185,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),(R u57 Z2923 57),Z3967⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),(R (R Z3262 u111 111) u123 123),(R Z4090 u115 115)⟩,⟨(R Z1340 u92 92),(R Z2376 u112 112),Z3654,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1520,(R u57 Z2490 57),Z3756⟩,⟨Z471,Z1754,Z2792,(R Z3911 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),(R u121 Z2976 121),Z4001⟩,⟨Z1129,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3335,Z4111⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2617,Z3789⟩,⟨Z500,(R Z1814 u115 115),Z2824,Z3932⟩,⟨Z928,Z2011,(R u57 Z3106 57),(R Z4028 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z2274 u112 112),Z3488,Z4129⟩⟩,⟨⟨Z156,(R u96 (R u80 Z1635 80) 96),Z2685,Z3833⟩,⟨(R (R Z587 u16 16) u44 44),Z1865,Z2886,Z3951⟩,⟨Z1027,(R Z2061 u112 112),Z3204,Z4047⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u48 Z2343 48),Z3583,(R Z4153 u115 115)⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R Z694 u16 16),(R u101 Z1895 101),(R u57 Z2928 57),Z3971⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2140 u44 44) u58 58),(R u96 Z3294 96),Z4094⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z2381 u112 112),Z3661,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1533,(R Z2565 u58 58),Z3761⟩,⟨Z478,Z1761,Z2796,Z3916⟩,⟨Z883,(R u101 Z1941 101),(R u121 Z2980 121),Z4009⟩,⟨(R u21 Z1140 21),Z2251,Z3357,Z4116⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1582 96),Z2647,Z3816⟩,⟨Z504,(R Z1842 u44 44),Z2842,Z3936⟩,⟨Z936,(R u48 Z2025 48),(R u121 Z3137 121),(R Z4032 u20 20)⟩,⟨Z1221,(R u47 (R u37 Z2291 37) 47),Z3506,(R Z4141 u115 115)⟩⟩,⟨⟨Z174,(R u96 (R u80 Z1646 80) 96),Z2689,Z3859⟩,⟨(R (R Z615 u75 75) u92 92),Z1869,Z2896,Z3956⟩,⟨(R Z1039 u92 92),(R u57 Z2074 57),Z3208,Z4080⟩,⟨(R u28 Z1299 28),Z2348,Z3613,Z4157⟩⟩,⟨⟨(R Z295 u69 69),Z1726,Z2753,Z3882⟩,⟨Z724,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z3976⟩,⟨(R u21 Z1080 21),Z2156,Z3301,Z4098⟩,⟨(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R u48 (R u47 Z2387 47) 48),Z3670,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1475 85),(R u48 (R u47 Z2392 47) 48),Z3712⟩,⟨(R u65 Z437 65),Z1734,Z2770,(R Z3900 u20 20)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u37 Z1910 37),(R u121 Z2942 121),(R Z3981 u20 20)⟩,⟨(R u85 Z1103 85),Z2167,Z3321,Z4103⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1540 96),Z2589,Z3778⟩,⟨Z491,Z1773,Z2806,(R Z3922 u20 20)⟩,⟨Z920,(R u37 Z1961 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4020 u20 20)⟩,⟨(R u85 Z1166 85),Z2259,Z3432,Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1587 96),Z2653,Z3826⟩,⟨Z517,Z1851,Z2871,Z3941⟩,⟨(R (R Z985 u81 81) u115 115),(R u48 Z2031 48),Z3166,Z4039⟩,⟨(R u96 Z1228 96),(R u48 Z2330 48),Z3546,Z4146⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1666 1) 37),(R Z2694 u115 115),Z3866⟩,⟨Z647,(R u37 Z1885 37),Z2909,Z3961⟩,⟨(R u21 Z1053 21),(R u121 Z2100 121),(R (R Z3258 u111 111) u123 123),Z4087⟩,⟨(R Z1336 u92 92),Z2373,Z3645,Z4162⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1510,(R u48 (R u47 Z2437 47) 48),Z3718⟩,⟨Z459,Z1750,Z2778,Z3906⟩,⟨(R u96 (R u80 Z817 80) 96),(R u101 Z1932 101),(R u121 Z2973 121),Z3993⟩,⟨(R u85 Z1111 85),(R u47 Z2183 47),Z3328,Z4108⟩⟩,⟨⟨(R u65 Z67 65),Z1545,Z2593,Z3784⟩,⟨Z497,Z1787,Z2814,Z3928⟩,⟨Z924,(R u101 Z1987 101),(R (R Z3102 u92 92) u123 123),(R Z4024 u20 20)⟩,⟨Z1182,Z2269,Z3449,(R Z4126 u115 115)⟩⟩,⟨⟨Z141,(R u91 Z1597 91),Z2661,Z3830⟩,⟨Z565,Z1857,(R Z2881 u64 64),Z3948⟩,⟨Z1021,Z2053,(R Z3183 u58 58),Z4044⟩,⟨(R u121 Z1268 121),(R u48 Z2340 48),Z3569,(R Z4150 u115 115)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),(R u57 Z2924 57),Z3968⟩,⟨(R u85 Z1066 85),Z2117,(R (R Z3263 u111 111) u123 123),Z4091⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2377 u112 112),Z3656,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1527 96),Z2541,Z3758⟩,⟨Z472,Z1755,Z2793,Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u121 Z2977 121),(R Z4003 u115 115)⟩,⟨(R u21 Z1130 21),(R (R Z2220 u75 75) u123 123),Z3337,Z4112⟩⟩,⟨⟨(R u65 Z71 65),Z1569,(R Z2618 u59 59),Z3791⟩,⟨Z501,(R Z1817 u115 115),Z2830,(R Z3933 u115 115)⟩,⟨(R Z930 u81 81),(R u48 Z2019 48),(R u57 Z3111 57),(R Z4029 u20 20)⟩,⟨(R u96 Z1213 96),(R Z2275 u112 112),Z3491,Z4130⟩⟩,⟨⟨Z159,(R u96 (R u80 Z1640 80) 96),Z2686,Z3835⟩,⟨(R u80 Z602 80),Z1866,Z2887,Z3953⟩,⟨Z1031,Z2064,Z3205,Z4048⟩,⟨Z1288,(R u48 Z2344 48),Z3586,Z4154⟩⟩,⟨⟨Z262,Z1712,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R Z697 u16 16),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3973⟩,⟨Z1076,(R (R Z2141 u44 44) u58 58),Z3295,Z4095⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u48 (R u47 Z2383 47) 48),Z3663,(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z1536,(R Z2566 u58 58),Z3762⟩,⟨Z481,Z1762,Z2797,Z3917⟩,⟨Z901,Z1957,(R u121 Z2981 121),Z4011⟩,⟨(R u21 Z1142 21),Z2252,Z3372,(R Z4117 u115 115)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1583 96),Z2648,Z3820⟩,⟨Z505,(R Z1843 u44 44),(R Z2855 u115 115),Z3937⟩,⟨(R (R Z957 u20 20) u27 27),(R u48 Z2026 48),(R u121 Z3138 121),(R Z4033 u20 20)⟩,⟨(R u96 Z1223 96),(R u101 Z2307 101),Z3519,Z4142⟩⟩,⟨⟨Z175,(R u96 (R u80 Z1648 80) 96),Z2690,Z3860⟩,⟨Z621,Z1870,Z2900,Z3957⟩,⟨(R Z1040 u92 92),(R u57 Z2076 57),Z3209,Z4081⟩,⟨(R u28 Z1302 28),Z2349,Z3620,Z4158⟩⟩,⟨⟨Z331,Z1727,Z2764,Z3883⟩,⟨(R (R Z776 u75 75) u111 111),Z1905,(R u121 Z2934 121),Z3977⟩,⟨(R u21 Z1081 21),Z2161,(R u96 Z3303 96),Z4099⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R u48 (R u47 Z2388 47) 48),Z3689,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1496,(R u47 Z2398 47),Z3713⟩,⟨(R u65 Z440 65),Z1735,Z2771,Z3901⟩,⟨(R u96 (R u80 Z811 80) 96),(R u37 Z1911 37),(R u121 Z2943 121),Z3983⟩,⟨(R u85 Z1106 85),Z2168,Z3322,Z4104⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1541 96),Z2590,Z3780⟩,⟨Z492,Z1774,Z2811,Z3923⟩,⟨Z921,(R u47 (R u37 Z1969 37) 47),(R Z3099 u123 123),(R Z4021 u20 20)⟩,⟨(R u85 Z1167 85),Z2263,Z3433,Z4122⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1588 96),Z2655,Z3827⟩,⟨Z519,Z1852,Z2872,(R Z3943 u20 20)⟩,⟨Z1016,Z2034,(R (R Z3179 u58 58) u64 64),Z4040⟩,⟨Z1235,(R u48 Z2332 48),Z3551,Z4147⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1672 1) 37),(R Z2696 u115 115),Z3868⟩,⟨Z648,(R u37 (R Z1888 u5 5) 37),Z2910,(R Z3963 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),(R Z3259 u123 123),Z4088⟩,⟨(R Z1337 u92 92),Z2374,Z3652,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1518,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3721⟩,⟨Z463,Z1752,Z2790,Z3907⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1933 101),(R u121 Z2974 121),Z3995⟩,⟨(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),Z3331,Z4109⟩⟩,⟨⟨(R u65 Z68 65),Z1546,(R Z2615 u59 59),Z3786⟩,⟨Z498,Z1796,Z2815,Z3929⟩,⟨Z925,(R u101 Z1996 101),(R (R Z3103 u92 92) u123 123),(R Z4026 u20 20)⟩,⟨Z1192,(R Z2270 u112 112),Z3452,Z4127⟩⟩,⟨⟨Z150,(R u91 Z1598 91),Z2664,Z3831⟩,⟨(R u28 Z573 28),Z1859,(R Z2884 u64 64),Z3949⟩,⟨Z1022,Z2056,(R (R Z3184 u58 58) u64 64),Z4045⟩,⟨(R u121 Z1271 121),(R u48 Z2341 48),Z3570,(R Z4151 u115 115)⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R Z670 u69 69),(R u101 Z1892 101),(R u57 Z2925 57),Z3969⟩,⟨(R u85 Z1068 85),Z2135,Z3291,Z4092⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R Z2378 u112 112),Z3658,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1529 96),(R Z2562 u58 58),Z3759⟩,⟨Z474,Z1758,Z2794,Z3914⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u121 Z2978 121),Z4005⟩,⟨(R u21 Z1131 21),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3339,Z4113⟩⟩,⟨⟨Z87,(R (R Z1574 u27 27) u32 32),(R Z2619 u59 59),Z3810⟩,⟨Z502,Z1818,Z2840,Z3934⟩,⟨(R Z932 u81 81),(R u48 Z2022 48),(R u57 Z3112 57),(R Z4030 u20 20)⟩,⟨(R u96 Z1217 96),Z2276,Z3501,Z4131⟩⟩,⟨⟨(R Z162 u20 20),(R u96 Z1641 96),Z2687,Z3854⟩,⟨(R u80 Z604 80),Z1867,Z2888,(R Z3954 u115 115)⟩,⟨(R Z1036 u92 92),(R u57 Z2067 57),Z3206,Z4049⟩,⟨Z1293,(R u48 Z2345 48),Z3587,Z4155⟩⟩,⟨⟨(R Z270 u5 5),Z1723,(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R u80 Z710 80),(R u101 Z1898 101),(R u121 Z2931 121),(R Z3974 u115 115)⟩,⟨(R u21 Z1077 21),(R Z2142 u58 58),(R u96 Z3297 96),Z4096⟩,⟨(R u28 Z1410 28),(R u48 (R u47 Z2385 47) 48),Z3665,(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1537 96),(R Z2567 u58 58),Z3763⟩,⟨Z486,Z1763,Z2802,Z3918⟩,⟨Z903,Z1958,(R u121 Z2982 121),Z4013⟩,⟨(R u21 Z1144 21),Z2253,Z3380,Z4118⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u91 Z1584 91) 96),Z2649,Z3822⟩,⟨Z510,(R Z1844 u44 44),(R Z2858 u115 115),Z3938⟩,⟨(R u91 Z967 91),(R u48 Z2028 48),(R u121 Z3143 121),Z4036⟩,⟨Z1224,(R u101 Z2311 101),Z3521,Z4143⟩⟩,⟨⟨Z176,(R u96 (R u80 Z1652 80) 96),Z2691,Z3861⟩,⟨Z622,(R u37 Z1876 37),Z2901,Z3958⟩,⟨(R Z1041 u92 92),(R u57 Z2080 57),Z3210,Z4082⟩,⟨Z1305,Z2361,Z3632,Z4159⟩⟩,⟨⟨(R Z352 u69 69),Z1728,Z2765,Z3884⟩,⟨(R u80 Z804 80),(R u37 Z1906 37),(R u121 Z2939 121),Z3978⟩,⟨(R u21 Z1082 21),Z2164,(R u96 Z3305 96),Z4100⟩,⟨Z1447,(R u48 (R u47 Z2389 47) 48),Z3707,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
