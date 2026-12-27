import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2542541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 10773132750418740527108) (lf 5436448837) (lf 2089087)) (node (node (lf 84122371432581) (lf 16913031292) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 52232641372183) (lf 3391773)) (node (lf 10537312403) (lf 828761849185206420) (lf 193520556818524) (lf 3359063)) (node (lf 120407194837147) (lf 69823216672799) (lf 13429788191944845393964) (lf 9664118800))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 30239724199943) (lf 6376005711) (lf 1148555359906676926)) (node (node (lf 918828892453707908) (lf 15435915366) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719375) (lf 14698569883) (lf 3522857)) (node (lf 17044108140551) (lf 136351858458776) (lf 15637979301) (lf 3408225)) (node (lf 103914654638229) (lf 1614019) (lf 140203773452495) (lf 10200989720))) (node (node (node (lf 1006706695) (lf 12080037940) (lf 1006706695) (lf 1006706695)) (lf 10920940888539839889416) (lf 8781650092566125265038) (lf 3293443)) (node (lf 6493974569610265067656) (lf 16040452239) (lf 69825498701911) (lf 3473719)) (node (lf 118208171532435) (lf 4094074909) (lf 131407143297191) (lf 3342703)) (node (lf 122606218076311) (lf 56630687948871) (lf 2056371) (lf 10469425180))) (node (node (node (lf 13356032135) (lf 876598) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 123159329751244) (lf 3457297)) (node (lf 14161240211) (lf 97318457409680) (lf 140202833862863) (lf 3293509)) (node (lf 101715631349909) (lf 1135011022429913260) (lf 16712016103) (lf 3219847)) (node (lf 123705863938193) (lf 1477237857080344584) (lf 16980599003) (lf 10603749406)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 6241755205) (lf 210015244501054)) (node (node (lf 756683911430455428) (lf 126458199326806) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 1540282755446259734) (lf 3178789)) (node (lf 10537345173) (lf 1396149973036613654) (lf 123710025113761) (lf 3539287)) (node (lf 981871590655615122) (lf 105015844126878) (lf 139104127393965) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 7449862223) (lf 141304224751841)) (node (node (lf 87420906365063) (lf 139653412798566) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 53332555816989) (lf 3260715)) (node (lf 47830433718279) (lf 1414164371881811994) (lf 127558517031076) (lf 3514795)) (node (lf 846764701413228684) (lf 5167947781) (lf 1076488969238724782) (lf 123155503644696))) (node (node (node (lf 2617368583) (lf 123157382692916) (lf 2617368583) (lf 2617368583)) (lf 101716168335525) (lf 6510223439) (lf 3416479)) (node (lf 7674638256168252850312) (lf 3288719401) (lf 69825498701855) (lf 3277117)) (node (lf 963857191810515078) (lf 8389107741) (lf 1071984270166769830) (lf 3457393)) (node (lf 8191210140627843104918) (lf 118211393151111) (lf 137454121795762) (lf 123155772080156))) (node (node (node (lf 22541666164743) (lf 17046683702) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 1761491) (lf 3227925)) (node (lf 29138736029715) (lf 837768498751226002) (lf 122610245099679) (lf 3424585)) (node (lf 720660063086346376) (lf 1564735) (lf 136355080093864) (lf 3383707)) (node (lf 303139) (lf 745549) (lf 9372081034554964132026) (lf 126454441230366)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 12148056197) (lf 14027432133) (lf 141304358985951)) (node (node (lf 86321394720901) (lf 138552827412566) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 122060220809366) (lf 3227943)) (node (lf 10537312389) (lf 1396149973036613654) (lf 140752589668512) (lf 3293533)) (node (lf 51129237020685) (lf 175926021685296) (lf 7449927759) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 16040730831) (lf 141304157634784)) (node (node (lf 96217938911367) (lf 16913358972) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 12839492374438441861148) (lf 3375413)) (node (lf 47832446984199) (lf 12550824091) (lf 61029808136231) (lf 3457383)) (node (lf 52231030431767) (lf 13758931077) (lf 7047094321) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 128105521225897) (lf 6510223437) (lf 3547567)) (node (lf 1812111379) (lf 401453) (lf 69825364418591) (lf 3408193)) (node (lf 153933305790484) (lf 103916399665309) (lf 860263) (lf 3252619)) (node (lf 88521357631641) (lf 1035941177349128326) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 1532067) (lf 14430134419) (lf 3293463)) (node (lf 29138736029701) (lf 101716973740181) (lf 140202699579551) (lf 3162443)) (node (lf 828750302635262088) (lf 4228309039) (lf 1941739) (lf 3539327)) (node (lf 1466531) (lf 1695949) (lf 141304224768237) (lf 138549069316126)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 13758931085) (lf 1153061709118554334)) (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 1794139) (lf 3408169)) (node (lf 1237015) (lf 136901614280857) (lf 1892579) (lf 3277151)) (node (lf 10478164998020038606868) (lf 21475328048) (lf 69826438291535) (lf 10200834072))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 1035923583015338118) (lf 13893165199) (lf 3219847)) (node (node (lf 927837191354310790) (lf 139654620758136) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 53332690034775) (lf 3506485)) (node (lf 118207768879251) (lf 4094124085) (lf 13208364209916567142438) (lf 3211631)) (node (lf 105014166282395) (lf 6912860231) (lf 1657385142991847472) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 1597494) (lf 10134610055) (lf 10134610055)) (lf 8560118005452542083208) (lf 663569) (lf 3211535)) (node (lf 12013707411) (lf 401425) (lf 123710025195679) (lf 3522881)) (node (lf 101715094462613) (lf 139100905971885) (lf 991337) (lf 3473785)) (node (lf 123705863954585) (lf 7046995977) (lf 140754200363192) (lf 10940039198))) (node (node (node (lf 2751668233) (lf 1925187) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 14094467220) (lf 3473689)) (node (lf 86321931657363) (lf 101716973625493) (lf 9371950412022486253726) (lf 3293515)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 1941613) (lf 9663963152)) (node (lf 29139809902597) (lf 1794243) (lf 1153060609606910140) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 99517413531813) (lf 6241787981) (lf 69826438225983)) (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 188022797295686) (lf 3522845)) (node (lf 12147925139) (lf 846776247694688404) (lf 1585320401457348688) (lf 3424599)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 16980484301) (lf 9664225296))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 7449747535) (lf 141304359002361)) (node (node (lf 1171471) (lf 15772467302) (lf 1171471) (lf 1171471)) (lf 7449485359) (lf 16846119067) (lf 3162411)) (node (lf 30238650343447) (lf 136351858360472) (lf 15906414757) (lf 3440993)) (node (lf 6936696433977169445004) (lf 1630403) (lf 140203773452463) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 1712209) (lf 3318163)) (node (lf 7674566190327676371080) (lf 8781505959783715618958) (lf 53332690001951) (lf 3506487)) (node (lf 118208171532423) (lf 8389107765) (lf 1071984270166999238) (lf 3375473)) (node (lf 122606218043535) (lf 56630687883271) (lf 1859795) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 1925174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 114912791199888) (lf 3490065)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 123710025097375) (lf 3342661)) (node (lf 101715094446217) (lf 1135011022429913244) (lf 15638257833) (lf 3391869)) (node (lf 123705863905425) (lf 1477237857751449608) (lf 16980598971) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 12148088997) (lf 7315497029) (lf 1720444884026638398)) (node (node (lf 9887652997286160605188) (lf 14362173526) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15906250925) (lf 1540282755446259734) (lf 3227941)) (node (lf 99516071190661) (lf 170428463505446) (lf 141302345375905) (lf 3178845)) (node (lf 981886983818403986) (lf 139650796044462) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 11274731560) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 100949364644900102929432590) (lf 141304291885304)) (node (node (lf 113809185431687) (lf 16643981419) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 68725987057741) (lf 3309867)) (node (lf 47832447000599) (lf 12819341499) (lf 129757540286628) (lf 3539297)) (node (lf 846763051944411276) (lf 1459208065340948484) (lf 1144045712696787118) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 53331750412305) (lf 3449251)) (node (lf 7674638256168252833928) (lf 401455) (lf 69825364451415) (lf 3326271)) (node (lf 1253401) (lf 33538661785629) (lf 1071983720075411622) (lf 3482023)) (node (lf 8191210140627843104910) (lf 127007486173319) (lf 1024121) (lf 126454307012636))) (node (node (node (lf 1677795335) (lf 14362001475) (lf 1677795335) (lf 1677795335)) (lf 1433763) (lf 1794259) (lf 3277077)) (node (lf 29139004465171) (lf 1482805) (lf 140202699612319) (lf 3457353)) (node (lf 828750302635278484) (lf 4228341815) (lf 1925227) (lf 3441023)) (node (lf 319523) (lf 745551) (lf 2072701) (lf 10604077086)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 15906513101) (lf 141304358985919)) (node (node (lf 95117487743109) (lf 139652339056726) (lf 95117487743109) (lf 95117487743109)) (lf 12684992653) (lf 118211594469526) (lf 3309863)) (node (lf 12147990677) (lf 1396149973036613654) (lf 1153045214564843680) (lf 3342685)) (node (lf 51131384569877) (lf 21475344444) (lf 7449927727) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 783718705347707014) (lf 14027448463) (lf 3162371)) (node (node (lf 113810124955783) (lf 17046683755) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 12839492372788972978204) (lf 3391797)) (node (lf 84023517438318590189256710) (lf 16845856923) (lf 1612349146718330950) (lf 3506535)) (node (lf 10551960965571011592206) (lf 1613957) (lf 1657385143260479568) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 53331750395921) (lf 3383707)) (node (lf 1812127763) (lf 3288670225) (lf 105785658223678075989245982) (lf 3440961)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 7047274537) (lf 3375481)) (node (lf 88521357631633) (lf 1035945575395639430) (lf 25233924200) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 14161584277) (lf 3375385)) (node (lf 29139004465157) (lf 103915996995733) (lf 140202699514015) (lf 3195211)) (node (lf 1269787) (lf 4228309023) (lf 1958123) (lf 83572547584016)) (node (lf 1859747) (lf 1794253) (lf 141304224768189) (lf 139648580960286)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 15906480269) (lf 1153061709118554302)) (node (node (lf 112710479093893) (lf 136354475212896) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 6376104027) (lf 3424553)) (node (lf 17044108140563) (lf 136901614182553) (lf 15906660549) (lf 3293535)) (node (lf 10478164998020038557708) (lf 1597507) (lf 69826438291503) (lf 10939990040))) (node (node (node (lf 13221798021) (lf 136350717116456) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 16040845519) (lf 3227907)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 69825498701915) (lf 3522869)) (node (lf 87421443301511) (lf 4094124061) (lf 131407277777095) (lf 3260783)) (node (lf 105014166282391) (lf 6912925767) (lf 1657384043480219696) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 14362001462) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 6510223377) (lf 3293455)) (node (lf 10403111059) (lf 97318524493969) (lf 123710025162959) (lf 3547567)) (node (lf 88520954929289) (lf 139100905971869) (lf 8121032745) (lf 3506553)) (node (lf 123705863954577) (lf 1477237857751449668) (lf 17181909176) (lf 92369580261406))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 14094467220) (lf 3490073)) (node (lf 99516071190675) (lf 103915996881045) (lf 1843297) (lf 3342667)) (node (lf 10404369013426501148690) (lf 8523341855) (lf 8389501005) (lf 10939924496)) (node (lf 29140078338053) (lf 1925339) (lf 140754468946108) (lf 12080930868))))) (node (node (node (node (node (lf 548883) (lf 1335363) (lf 548883) (lf 548883)) (lf 95119098552453) (lf 7315529805) (lf 210015244632158)) (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 188022797295638) (lf 3490079)) (node (lf 86321931657349) (lf 846777897163456660) (lf 193520556818512) (lf 3473751)) (node (lf 120407194820755) (lf 140200551866527) (lf 16980484269) (lf 13087408144))) (node (node (node (lf 2483134469) (lf 17046683683) (lf 2483134469) (lf 2483134469)) (lf 56628540137479) (lf 6375989319) (lf 141304359002337)) (node (node (lf 9961593105863934074886) (lf 136354877866086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243495) (lf 1126021967331868826) (lf 3195179)) (node (lf 47830836387863) (lf 4228358203) (lf 129757943185604) (lf 3473761)) (node (lf 720662262378037388) (lf 1728707) (lf 131407143362735) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 6510223439) (lf 3326211)) (node (lf 7674638247921714299016) (lf 1450033) (lf 69825498701903) (lf 3522871)) (node (lf 711652314142883974) (lf 4094009373) (lf 1071984270166999206) (lf 3408241)) (node (lf 7010483411371519295630) (lf 98531217821735768159698950) (lf 1859763) (lf 13087506460))) (node (node (node (lf 1122313) (lf 16643981366) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 123159329751184) (lf 3522833)) (node (lf 1220629) (lf 12148170899) (lf 140202833862815) (lf 3211591)) (node (lf 101715631349897) (lf 1135011022429847708) (lf 136904835915945) (lf 3416479)) (node (lf 1008894837687255184) (lf 1477237857751433224) (lf 17114816731) (lf 117658348077086)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 11342749829) (lf 7315628109) (lf 1720444884026638398)) (node (node (lf 9887797121270329483268) (lf 15772336214) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 122609976533143) (lf 3309861)) (node (lf 10268876933) (lf 170428463505430) (lf 140752589668560) (lf 3244381)) (node (lf 981886983952621714) (lf 4228358193) (lf 1957999) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 14027448519) (lf 141304291885280)) (node (node (lf 96217938927759) (lf 16644923512) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 53332555702301) (lf 3326251)) (node (lf 47832446984211) (lf 12685107355) (lf 129757942939812) (lf 3359079)) (node (lf 846764701413179532) (lf 1679557) (lf 7449747505) (lf 10201423896))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 128104984289445) (lf 6510223437) (lf 3482023)) (node (lf 1204243) (lf 3288703017) (lf 52232909938719) (lf 3350935)) (node (lf 13745439023113) (lf 68723570745373) (lf 1908841) (lf 3506545)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 991285) (lf 10469859356))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 1728659) (lf 3211543)) (node (lf 15944596496389) (lf 33538661720085) (lf 140202699579599) (lf 3490121)) (node (lf 828746454143238280) (lf 4228341791) (lf 893035) (lf 3473791)) (node (lf 1351843) (lf 745539) (lf 68726792364093) (lf 15771877406)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 14027432077) (lf 141304358887647)) (node (node (lf 112709673787525) (lf 126458870415456) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 122060220711062) (lf 3326247)) (node (lf 12147925125) (lf 101716973658265) (lf 1153045214564843680) (lf 3211615)) (node (lf 51131384569869) (lf 175926021685296) (lf 8523735119) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487970) (lf 14966972615) (lf 3187075)) (node (node (lf 113811198697607) (lf 17047576702) (lf 113811198697607) (lf 113811198697607)) (lf 16040468655) (lf 12839492374438441746460) (lf 3424565)) (node (lf 84023517546408279781031942) (lf 9224227824150620029082) (lf 1612349146718330918) (lf 3539303)) (node (lf 10551960982613777399830) (lf 1630279) (lf 1657385143260479536) (lf 139648178307096))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 794705) (lf 3178765)) (node (lf 10134659219) (lf 401449) (lf 123710025195735) (lf 3473729)) (node (lf 153933305790472) (lf 139100906021021) (lf 8121032807) (lf 3424633)) (node (lf 123705863954589) (lf 5436399625) (lf 141303956185273) (lf 139648446742556))) (node (node (node (lf 1677860873) (lf 15436636262) (lf 1677860873) (lf 1677860873)) (lf 1053944579064430754) (lf 1720516) (lf 3408153)) (node (lf 10182728842672787832836) (lf 103916265447589) (lf 9371954918371161194702) (lf 3244363)) (node (lf 32437673631771) (lf 8523341879) (lf 1925347) (lf 85771570872336)) (node (lf 1351717) (lf 1794255) (lf 139105067180221) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 1695823) (lf 1153061709118423230)) (node (node (lf 112711552966797) (lf 138553498501216) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 16846151899) (lf 3457321)) (node (lf 30238247673875) (lf 101716906541208) (lf 15906709701) (lf 3318163)) (node (lf 88521223397525) (lf 565315) (lf 69826438094895) (lf 92369177608216))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 14966972559) (lf 3252619)) (node (lf 10035389090457605750792) (lf 12819226767) (lf 53332690034719) (lf 3359031)) (node (lf 118208171548823) (lf 8389107771) (lf 128108608413863) (lf 3285391)) (node (lf 122606352326807) (lf 5839052807) (lf 2056419) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 15033172022) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 123709085573265) (lf 3326223)) (node (lf 12013723795) (lf 97318390276241) (lf 140202833862871) (lf 3178821)) (node (lf 101715631349911) (lf 139100905906333) (lf 860201) (lf 3539321)) (node (lf 88521223381137) (lf 1477224662940811272) (lf 16712007864) (lf 98966650126366))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 1605780) (lf 3522841)) (node (lf 10268876947) (lf 846777897163571364) (lf 53332690051153) (lf 3457357)) (node (lf 87421711769747) (lf 69823216705591) (lf 8389500973) (lf 92368640737296)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 139105000063164) (lf 442403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611218085) (lf 5436448781) (lf 210015244632126)) (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 188022327394326) (lf 3522847)) (node (lf 99516339658901) (lf 34638307581975) (lf 193520556802128) (lf 3490135)) (node (lf 837756402579759250) (lf 140200551768223) (lf 15906480301) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 5302181903) (lf 141304358969569)) (node (node (lf 9961593105864873598982) (lf 138553901154406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3154436111) (lf 68725987057755) (lf 3244331)) (node (lf 30238247673863) (lf 4228341787) (lf 129757943185572) (lf 3490145)) (node (lf 846764701413228692) (lf 1613893) (lf 140203773255855) (lf 117657945423896))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 663631) (lf 3350935)) (node (lf 7674638256168252850316) (lf 3288719401) (lf 53332689936415) (lf 3440955)) (node (lf 963853893275631750) (lf 8389107757) (lf 1044962122311188646) (lf 3441009)) (node (lf 8191075032088930599054) (lf 127008023109831) (lf 1728691) (lf 117658213859356))) (node (node (node (lf 1140924423) (lf 16912449590) (lf 1140924423) (lf 1140924423)) (lf 1532077) (lf 123159329734800) (lf 3178773)) (node (lf 15944596496403) (lf 12550824083) (lf 140202699612375) (lf 3375433)) (node (lf 6789122479188201341064) (lf 1135011022027194524) (lf 16712016041) (lf 3359103)) (node (lf 1335331) (lf 647245) (lf 17114816699) (lf 123155906297886)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 12148121765) (lf 100344827939109294114897932) (lf 141304358985967)) (node (node (lf 9887797121271134789636) (lf 136353804124246) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 122060220809414) (lf 3211559)) (node (lf 12147957909) (lf 170427993604118) (lf 123709957996704) (lf 3277149)) (node (lf 1286173) (lf 175926021685296) (lf 8523735143) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 14966989007) (lf 141304291852512)) (node (node (lf 113810124972175) (lf 16912449643) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 68725987057693) (lf 3391789)) (node (lf 47832447049751) (lf 12819325083) (lf 1892455) (lf 3424615)) (node (lf 1302559) (lf 13758931077) (lf 7315529777) (lf 15771828248))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 128105521160357) (lf 663629) (lf 3514795)) (node (lf 1543675923) (lf 3288703017) (lf 69825364418639) (lf 3375425)) (node (lf 1261021641035644936) (lf 95509714816837451367415836) (lf 8121032807) (lf 3539313)) (node (lf 8191210140077751713934) (lf 963883583311200390) (lf 1024053) (lf 15771861020))) (node (node (node (lf 1677795333) (lf 15033172035) (lf 1677795333) (lf 1677795333)) (lf 1925295) (lf 14698602707) (lf 3277079)) (node (lf 29139004497941) (lf 1387141674136010772) (lf 122609976598687) (lf 3539273)) (node (lf 828750302635278472) (lf 8523341883) (lf 909419) (lf 3506559)) (node (lf 1368227) (lf 12175328519692063703106) (lf 1711436585126035516) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 1925155) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 15906480325) (lf 141304358887615)) (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 999917328870719638) (lf 3375401)) (node (lf 6641530511650192507012) (lf 136901614280873) (lf 140752589553824) (lf 3244383)) (node (lf 10478020865789331144716) (lf 21475344432) (lf 8523735087) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 1035920284480454790) (lf 16040714439) (lf 3195139)) (node (node (lf 113811198828687) (lf 138555109113976) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 1826911) (lf 3473717)) (node (lf 87421443301523) (lf 1548349) (lf 1612345848116068390) (lf 3309933)) (node (lf 10551960982613777367054) (lf 5839118407) (lf 1657385143260282928) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 548918) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 6510223377) (lf 3293453)) (node (lf 10403094675) (lf 3288670225) (lf 140202833862875) (lf 3506497)) (node (lf 153933305774088) (lf 103915996946589) (lf 7047274537) (lf 3449251)) (node (lf 88521357598865) (lf 5436383241) (lf 17181909224) (lf 10603487262))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 1720468) (lf 3424537)) (node (lf 10182836931262867980292) (lf 103916265447573) (lf 9371954918371161129118) (lf 3260747)) (node (lf 50029859676187) (lf 4228243487) (lf 2056427) (lf 86871082516496)) (node (lf 29140078370853) (lf 1925327) (lf 140754468946156) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 5436465223) (lf 1153061708313116862)) (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 14967070875) (lf 3506473)) (node (lf 47830433718291) (lf 136351858458792) (lf 15906709669) (lf 3375457)) (node (lf 88521223348365) (lf 581699) (lf 110621361574202983892762670) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 10920940892388331929636) (lf 16040714383) (lf 3260675)) (node (lf 10035389090457605734408) (lf 16040583343) (lf 53332690001999) (lf 3424567)) (node (lf 118207768879239) (lf 4094074925) (lf 127008828350631) (lf 3309935)) (node (lf 87421577519247) (lf 6912794631) (lf 2056403) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 15435874358) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 123709085556881) (lf 3440913)) (node (lf 12013756563) (lf 97318457409704) (lf 123710025162911) (lf 3227973)) (node (lf 101715094462601) (lf 851282596235411612) (lf 8121032745) (lf 3187075)) (node (lf 123705863938201) (lf 12101532530699875680264) (lf 17114833147) (lf 10603642910))) (node (node (node (lf 92919001325703) (lf 16912449603) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 1761367) (lf 3293467)) (node (lf 99516339626131) (lf 846777897163571348) (lf 1585320401457348688) (lf 3359055)) (node (lf 102815008792731) (lf 69823216672815) (lf 7315497005) (lf 98965710602256)) (node (lf 10773132748219717271556) (lf 1679437) (lf 140754468831420) (lf 1335350))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a45ec3730725 0xcdc2fe48bf8776 0x19dc3ab87229183 0x23161c086089187) (w 0x231e146828f0345 0x138c0e6805f0881 0x9b415882b5031a 0x194c38084889193)) (q (w 0x27a465c1550ce6 0x130c24448cd8832 0x2346276848e919f 0x1b9c469c7690e01) (w 0x155c1f0848911ab 0x1cc429b48d78776 0x122446cc7050c9a 0x236e1dd8557043a))) (q (q (w 0x19cc46ec7690d79 0x544470c30d11bf 0x239626488c491c7 0xc2a3b1c7650ec5) (w 0x7f4130837f042e 0x18d431e86890d4e 0x239e00386330c76 0x181a474c5c50a89)) (q (w 0x82c18148eb8b1e 0x312476c5c708e6 0x23be1fe80a10156 0x61a478c5bf0c31) (w 0x6320c3c19d01ae 0x23ce0d281ad065a 0x121447ac8d30ce5 0x23e603a815511ef)))) (q (q (q (w 0x1c0c325876b0c11 0x1e3c169883a91f7 0x6a47ec07b00fe 0x11d423b80390202) (w 0x24062df847691ff 0x4bc18649038bee 0x241e2ef85f6920b 0x1d9a484c13d0921)) (q (w 0x4ec00d490b8ed2 0x4bc243490d826e 0x233e09288ce921f 0x2154488c623120d) (w 0x1772489c85110a6 0x7640b74915862e 0x24663b28680922f 0x1b4248dc10f08ed))) (q (q (w 0x1d84379491d8eca 0x24862ef85fa923f 0x1d9c491c7690e3d 0x20ea493c505124b) (w 0x17ea494c3150632 0x24ae31285df06b2 0x1ad2496c6230bad 0x13c424846b58eae)) (q (w 0x211c3ee885508d2 0x24c64918700925f 0x1ca439349338906 0x141449bc6d7126b) (w 0x1aca49dc3951273 0x24d4281491d923a 0x137c248493d8ede 0x20a418d8850927f))))) (q (q (q (q (w 0x177c2fc49299252 0x250e1ba86089283 0x24824a2c7690d9d 0x237436749478c4a) (w 0x252e1cb830b1293 0x1ef24a6c1d10389 0x1efa4a7c7d10636 0x7440e34951821e)) (q (w 0x25562bc85fc92a7 0x1d0a4abc10f1051 0x256e39689598ed2 0x21424aec10f1081) (w 0x190c338495f821e 0x19c64a483968c87 0x21524b0c10f10a5 0x1c7c2824963821e))) (q (q (w 0x1aac38e86f892cb 0xbfa4b3c26107de 0x25ae081896985ca 0x120a4b6c1030035) (w 0x191c3564427884e 0x4240b446ad84c2 0x25c6234847692df 0x9d24b9c35b0bf5)) (q (w 0xda41cb49758bc6 0x2426278890892ef 0x1f6a4a8c10912a1 0x24dc1cb497983a2) (w 0x20aa4bec50512f7 0x9d24bfc841062a 0x1d943594981850e 0x207c43e801a9307)))) (q (q (q (w 0x26162ef897290fb 0x11ea4a2c9450ecd 0x188c2ec49878b8e 0x77c0e887e69313) (w 0x7b40f782589317 0x1d563ab8754931b 0x764288498f8da6 0x264e0ef81689323)) (q (w 0x12924cac7690e59 0x1aac13049978bc2 0x76427285148d57 0x1d9e4ac87669333) (w 0x12124acc94511d5 0x1c7c4cdc6530e02 0x5c24cfc505133b 0x1f8c00d49a1820e))) (q (q (w 0x4f409f81390fb2 0x21b448687e48fc7 0xe4a3f1c7e31016 0xecc00d490d9292) (w 0x194c35e830e9347 0x25b608a896c934b 0x6a4d3c03708f9 0x252a4d4c10d01fa)) (q (w 0x188c449837505aa 0x26b61d984789357 0x11da4d7c4690921 0x252418449a99352) (w 0x26a623489a88613 0x21024d8c5bf0c41 0x26a24d9c7a10632 0x173c3d949b583de)))))) (q (q (q (q (q (w 0x26e625b8942936f 0x11d24ddc3751295 0xdd418549bd875a 0x2706486830a937f) (w 0x15e429349c386ea 0x1ed431189b6938b 0x1d5c36949c79386 0x105c2c549c98d36)) (q (w 0x10d424f84f49397 0x1c224e6c1cd038a 0x273e362848b0ca2 0xe624e3c9c70bad) (w 0x194c36789d185aa 0x8544e387a093a7 0x35400d49c78682 0x11d423b84910072))) (q (q (w 0x275e234849d13ab 0x271e3cf853d138d 0x27124ecc4691379 0x157411f85bb03ea) (w 0x23fa4edc45505aa 0x1840f783a30b7e 0x1ce24eec9c70f2a 0x8fa4efc3ef123e)) (q (w 0x11a447f49e183ea 0x1840f783a3079e 0x27961d383da93c7 0x1b0c32787070905) (w 0x279e1ba84c10616 0x27024f4c6cf0725 0x18843d983690686 0x1e844f387b50c46)))) (q (q (q (w 0x278c1e384350f4e 0x1e7c4e3879513ba 0x175c2a08215076a 0x1d244ed49c18a7a) (w 0x1b54325864d0d36 0x7d4293464d8da6 0x271e2ae82d5047e 0x27141d382f908f1)) (q (w 0x1d1c37685bb07b6 0x1a6c34f864b0c9e 0x162c31085bf138e 0x1ebc1da83f1086a) (w 0x271e2ae82d508aa 0x1e544edc3490731 0xb5432689c713c6 0x175c10a86230f66))) (q (q (w 0x8cc15b82630f3a 0x1840f785dd062e 0x271e10a89ba8c9b 0x1dac381c7570e05) (w 0xb544e349dd8906 0x26cc3ce864d0f6a 0x17744e082eb062e 0x193629f85410a7a)) (q (w 0x120a4e0c37b072d 0x1d5c37449c78e02 0xf8c4f6c72313d7 0x18624f8c50513df) (w 0x1d5c35f49f38bbe 0xc2c4fac76b0d7f 0x1dc3b949f78c12 0x271e26089c693f3))))) (q (q (q (q (w 0x149429482910b15 0x27f61ac827493f7 0x1a6a4c3c9870601 0xd4c4fe49ff8eae) (w 0x280649a850493fb 0x1414491c9230d79 0x280e1b984c30626 0x1292502c4c10905)) (q (w 0xdd41cb4a078302 0x282e2c185269413 0x28361aa835d04e9 0x1414492c9250c11) (w 0xdec508c4c9141f 0x71c197838a9427 0x191c3224a15839a 0x191e17280e28c8b))) (q (q (w 0x974294828b1395 0x272e18b820b0a4e 0x1b0c383c7290e0d 0x25a607f8968942f) (w 0xe4a50cc37513ed 0x28762808a1b926e 0x141a499c9330a01 0x14f42eb4a1f88aa)) (q (w 0xabc12582329443 0x288e2f382748497 0x1224512ca17061d 0x1ca43764a278256) (w 0xf8c515c69f1453 0x157422a8a2d8486 0x194433e4a2f85aa 0x552519c1571463)))) (q (q (q (w 0x116c2824a358232 0x18f431d8006946f 0x18f603c8a2e8c77 0x54251cc17f0391) (w 0x19443504a3b8232 0x1b1632886c48d43 0xf8a51ec22d04e9 0x1e451fc4550aba)) (q (w 0x1aee32886ba9483 0x14a2521c9ed0a0d 0xf6a522c1f5074e 0x1a9c1304a4788aa) (w 0x292603c83e08d4f 0x9d237ac6f507dd 0x1d22525c35706a2 0x293639287498e96))) (q (q (w 0xf6a527c5070b76 0x13ac5034a5193da 0x19443a74a538bca 0xbfa328c6d90b76) (w 0x1d2c3754a55851a 0xba252bc6790dd7 0x295c0ab40df81be 0x194c35e89be94b3)) (q (w 0x6b252dc5050e3e 0x18f44154a5d8122 0x2986369839694bf 0x298e03c80750ef9) (w 0x299603c8a59147d 0x299e0ab88c30a0d 0x239a534c5850a4d 0x237c0aa48e783f2))))))) (q (q (q (q (q (q (w 0x18d4319800691bf 0x1a763a5869c94d7 0x28942434a6d8cf2 0x288a537c12b144b) (w 0x49c0aa4a238aee 0x29ce3ab867694e3 0x29de0a88a758da6 0x3940a84a79872e)) (q (w 0x1f5253ec11914f7 0x28d253fc7c113ce 0xdcc1884a8180ca 0x2a162ef861a9507) (w 0x1f7a125c1ef0495 0x1bc0ab4a87824a 0x239a545c0f11513 0x474093837d059e))) (q (q (w 0xc3c18582430482 0x194c32786bd0d3e 0x157451f86e70dda 0x216c423889300f2) (w 0x21ac404888b1062 0x285454080c8859f 0x1f1c3c3867303a6 0xd0416282d90ca6)) (q (w 0x270c4dd822d0d7a 0x10b41ba82cf0616 0x211c42d87e50872 0x8541da83a3079e) (w 0x132426084b700c2 0x239e0728476859f 0x2a363398a8182a2 0x7bc1d1846913a9)))) (q (q (q (w 0x188c16789d580c2 0x18f441842cf896e 0x1c7c32989c6951f 0x296a4e3c4550a0a) (w 0x2a463e08a5b88aa 0x23409a80d3032d 0x18e41ff86550cda 0x1a8c35283fd0c6a)) (q (w 0xb443ef826109d2 0x1d41bd836f06f2 0xe4c1cc80210086 0x1b5c177815102ae) (w 0x193c34086b30cee 0x1c8c39386490c96 0x3bc22a85050e42 0x21041e389d50682))) (q (q (w 0x216c3fe886110c6 0xb3c54883a314b6 0x296c42d408d842a 0xe8c04688ff08d2) (w 0xb3c030821503de 0x288416783b5138e 0x1d7c344408d8c9a 0xb4400381fd0c66)) (q (w 0xe64010811d024e 0x1b5c177815102ae 0x192c32786b30cee 0x1c8439187270c92) (w 0xd0422a863d0a0a 0x278c3ea82cf81de 0xed45138893078e 0x18ce4418825042a))))) (q (q (q (q (w 0x12dc4ea8a6f1125 0x8541da88690c66 0x2884046862310aa 0x25c41e7408d8c9a) (w 0x11b44d146338746 0x1844b6847708fa 0x23604683a303de 0x188231ac53d1229)) (q (w 0x279c21a883f1202 0xed41d18831079e 0x8cc41582b712e2 0x1844b68541042a) (w 0x18e631a83a303de 0x121a324c3b30a51 0x4ac4e9864b8e02 0x193410a83b5151e))) (q (q (w 0x18e619b86390c6a 0x85431c83b514bd 0xd9231cc6350c9a 0xe8c31c846911fe) (w 0x98c046806103de 0xec00d463984da 0x11f42e3846d0606 0x184327c96d08ee)) (q (w 0x18e631c83a303de 0xe64336ca7502a9 0x8ca340c0790cef 0x1840f786350c72) (w 0x1ace095864a8c73 0x219a380c4b70921 0xe8c1e748ff8b9e 0x69a4e3c0611347)))) (q (q (q (w 0x23447f49d382fa 0x141408c870093ab 0x1c06234871f151a 0x289e2488119061d) (w 0xb3c32984b70d7a 0x278c22a87d30e02 0x8541da83c708d2 0x23443f88210c9a)) (q (w 0xb3c5378890859f 0x193410a83b50b9e 0x1412167c9d5011a 0x552329c4891262) (w 0xecc23e470194ae 0x184424e84f493ab 0x132430444f5886a 0x20c4260883e8c23))) (q (q (w 0x296e0be80e294af 0x854167863d1051 0x18f631c864d076a 0x9d452fc3850c41) (w 0x74c06180971446 0x130c25787dd0f7e 0x1dfc22a86530a0e 0x55442a806500ea)) (q (w 0x1da4339871f13ce 0x214c420812b0c96 0x18f411682cf108e 0x15041da81ef042a) (w 0xfdc31c808d0c9a 0xf1c21c842d086a 0x28ce519872a8c7b 0x22f449781191501)))))) (q (q (q (q (q (w 0x1ca436d86d70cfa 0x115428387270e56 0x11fc10a83491386 0x210442984af08d2) (w 0xf3c16789e30f7e 0x18e4046864d0746 0x2742046c0610c7a 0xb3e39387290dae)) (q (w 0x21544f389a9108d 0x26cc18c88530c46 0x7bc10a85dd0bae 0x14f403083a3076a) (w 0x118231cc08d0296 0x77406080c90132 0x193649b85068c7b 0x28ba33ec0810185))) (q (q (w 0x1054230472780ee 0x1a5a4f1c0c90182 0x1af635e8a6f8ed2 0x23403083a31369) (w 0x20ac4f38830936b 0x2a3e18d85dc951b 0x24ea548c08d0a7a 0x29fc3ef834106f6)) (q (w 0x1e0406481dd03ae 0x28bc22a806500ee 0xb5430084c113ce 0x216c4d585d68f03) (w 0x10e421683b50f02 0x2a441198a8d055e 0x14f41da81ef042a 0x26d41e78639011a)))) (q (q (q (w 0x11da3c0c0610746 0x4bc50149ab88da 0x1e4c06481d70fe6 0xabc517806500ee) (w 0x11545488233107e 0x854311889310d2 0x10b404683b503de 0x1841d183cf0872)) (q (w 0x14f44da87810bae 0x280e0c081a68f03 0x18b253fc2d30f21 0x252a546c4fb0c02) (w 0x1fc416c894b86e6 0x2a460ee81d10f22 0x19403b863d0f21 0x8cc41e82b9145e))) (q (q (w 0xf1c2ee831b0496 0x1841da81ef042a 0x1e0429e808d09f6 0x19406487908c7b) (w 0xf3c5178727085a 0x92c119883d0572 0x7bc10a85dd0636 0x23403083a3076a)) (q (w 0x2a443c0863d0a7a 0x2343c08867042a 0x11dc15b89b08c7b 0x177418d81610466) (w 0xe8c0f783cf086a 0x2a3445d854100c2 0x26a429e808d0f02 0x23403083a303de))))) (q (q (q (q (w 0x1944f187909353 0x20f415c8a2f0e4e 0x177418d824b0466 0xed40f78215078e) (w 0x14f404684fb00c2 0x17224d8c9a90f02 0x13ac06f818b01c2 0x1fc40e681c509ea)) (q (w 0x1da43258119025e 0xadc16a83990d9e 0x8cc41e826d0572 0x219c03083b503de) (w 0x26a44d88a8f1122 0x22ec31e87d30682 0x13ec29f853d151a 0x1e0431c82eb011a))) (q (q (w 0xc2a0e2c53d0bae 0x173c0e244f586e6 0xfbc48f8714838b 0xcb41b0453f89a6) (w 0x18e62f38a5e86c3 0x121a31ec2d30731 0x1772189c313142e 0xd423c464b8632)) (q (w 0x3140b081dd0142 0x1dfc03285bf0192 0x10b43938a2f0c42 0x8541e783f1086a) (w 0x150403083a3076a 0xae415b89e710aa 0x92c423823304c6 0x26cc18c831b1252)))) (q (q (q (w 0xed42e881ef042a 0x714046814b00c2 0x23629e85dd136a 0x7161b1826706cd) (w 0xe5a125c5cf1091 0x173c44e43098612 0x22ea1b3c84906c7 0x150631483cf8b9e)) (q (w 0x28840468715913e 0x14a420b85268e4f 0x247e1d3847c8f03 0x143a327c3370c9d) (w 0xe624d4c435085a 0x1a6c3ab86d30c9e 0x85403c855d0486 0x1ed403083a303de))) (q (q (w 0xc5c41f82d50c96 0x1c9c42a853d0bba 0x14f432583668c9f 0x193c313808d0c46) (w 0x1acc42e43679442 0x157412186970ed2 0x8541e3888700f2 0xd9c3d482d5076a)) (q (w 0x234510864f0c4e 0x1a6e53b83988a7b 0x1ace313862306c5 0x1c9e0468a210c9e) (w 0x11e229ec53d138d 0xe9c4b689b188d2 0x1a7c39486ed07c2 0x14f403c855d0486)))))))) (q (q (q (q (q (q (q (w 0x1ea416a83a3076a 0x1840f7821506ce 0x193c31387271092 0x92a1b3c08d1442) (w 0x20cc311889d0c6a 0x2884327862706ce 0xdec304424b811a 0x29b40ab436789a2)) (q (w 0x14f603c855d0486 0x157431ac0790485 0x1bb622c83e28c9f 0x1812393c0ad0191) (w 0x1d9c2dc49b58b1e 0x28863ab876a938f 0x297e2b085190a8d 0x9d253bc0970359))) (q (q (w 0x136c2474a8d8b46 0x11bc26a848e9523 0x2a5623484929527 0x187254bc46b0315) (w 0x10dc2d54a9989ca 0x2a7614781ac9537 0x1d1a4b6c3a312d9 0xbc1804a9f8eae)) (q (w 0x2312550c10b02e2 0x1dac3064aa389a2 0x14e2306c72f0eae 0x43c1804aa58b1a) (w 0x2aa61ea85b8954f 0x14ca510ca210e5d 0x1d2c398460d8c1a 0x1cb6537872c8e63)))) (q (q (q (w 0x11e2537c3b50a95 0x15842ee4aab8062 0x2abe08782fe955b 0x1ba2558c1070609) (w 0x2a7e2dd86e9953e 0x2ace03b845907ca 0x121455ac8d30ea5 0xcd60bf8334956f)) (q (w 0xb6016802f0609 0x22c255cc17f034d 0xac44c04abb8bf2 0x260602b85468563) (w 0x11e255ec4b70399 0x171417e4abf821e 0x2b0e1d383e49583 0xc02562c45907c9))) (q (q (w 0x11a455f4ac78b8a 0x191632280069593 0xf92565c4dd0929 0xeec1894acd80ee) (w 0x2b461368364959f 0xe54569c9450c15 0x1ba41f14ad58b1e 0x2b5e22c858f0b72)) (q (w 0x52252aca550601 0x122a0a4c00b0012 0x2b5256cc76f0e0e 0xdec56a4adb85aa) (w 0x163c2da4ad589a2 0x2b7e2c6862095bb 0xe5436cc6db0db1 0xa1c16f4ae18ee2))))) (q (q (q (q (w 0x1cbe3ab872e95c7 0x22923abc4590ee5 0x1b6c3434ae58a96 0x2b9e28e85f68d0f) (w 0x1f02574c98f072d 0x1f2a575c8670692 0xc02576c8a70692 0x11f448185c70a46)) (q (w 0xe5a577c10f1236 0x4bc4334af18db2 0x16f42954af38fe2 0x9d41c2861c95eb) (w 0xd44664af79446 0x8de0f78236919b 0xba211ac1ef0469 0x15dc2f442e983e2))) (q (q (w 0x16a62b985a88bd3 0x8ca1e8c3a307a1 0x7bc11c423383de 0xf4e1d183d28473) (w 0x162a2d5c5730b55 0x7b4109458b8ae2 0x37e19880de8427 0x2a6a158c1ed0561)) (q (w 0x15b42c04a9b8ae6 0x89e0f582268b03 0xeaa114c1eb0451 0xe7c1e243ab873a) (w 0x167e2b7859e878b 0x8020fec1e903f9 0x7a40ff420183d2 0x2a0e0978a8283ff)))) (q (q (q (w 0x275a213c4cf084d 0xb5c55943f987f2 0xace15988c893af 0x23ba464c55115ad) (w 0x190400348ef802a 0x18de31b80068c83 0x982003c63f000d 0x1a94130463f8d46)) (q (w 0x98635482608d47 0xca2142c6af0509 0x1bc41f743298d8e 0x1aa637983ee8d4b) (w 0xfba357c6f707dd 0x1bec1f746c78df2 0x103e37e840e87df 0x10ae3b486ff0855))) (q (q (w 0x1982142c7650509 0x1d2c20746618e96 0x198e3948662881f 0x1a1233dc7290cf5) (w 0x1b6c34146858e52 0x199636d86648d07 0x1a9231fc75f0c7d 0x1d8431b46a58ebe)) (q (w 0x1a8e3b086a28c6f 0x19a2354c7610d51 0x1d4434546698ea2 0x1a463a886908d17) (w 0x1cea36dc7510dbd 0x1cf400346df8e7a 0x98639e8260800f 0x195a357c73d0d5d)))))) (q (q (q (q (q (w 0x1c7432d46578e3a 0x19fe38e867e8cb7 0x1c42370c71d0dc1 0x1c7438d46f18e3a) (w 0x190638e86408de7 0x1b2a363c71d0d8d 0x1b3432e46cb8d9a 0x1a5636686948cbb)) (q (w 0x6a1d2c3a50035 0x200c00d43a18742 0xe6e1cd801a8d9b 0x6a1d1c3a30035) (w 0x220400d46f7905e 0x1bee442801a8df3 0x6a37ec86d0035 0x21d400d46ff90b2))) (q (q (w 0x1c6e3d2801a8e23 0x6a38ec8710035 0x1e1400d4729908a 0x6e3e2801a8e77) (w 0xff200cc01907f9 0x3c1fe473d900e 0x5600a83fc801f 0x37a1fec81b0e79)) (q (w 0x79c36640df83e2 0xe6e402839a8d9b 0x1be237bc7f70ded 0x209c37d46f99046) (w 0x1bf640586fc8df7 0x1c4237fc7ff0dfd 0x1e6c38d47119026 0x1c76407871c8e37)))) (q (q (q (w 0x1cea394c7fb0e51 0x1eec00d473b8ef6 0x1cf62ae89d68037 0x272a159c0110565) (w 0x24477474b8ace 0x24144a4838e8ea3 0xd0c3e9475f86e6 0x6443e47618682)) (q (w 0x1d96456800f002a 0xc323b4c3731209 0x1e163b8877b8d8a 0x1e9609783811546) (w 0x1f1626b84e10029 0x2412401c2950bf5 0xd9417f48078702 0x206e2e085e714aa))) (q (q (w 0x20be10582e50601 0x1bda422c98f0725 0x212a42cc0fd021a 0xafc1c4486d8776) (w 0x21c62ef89f30c3a 0x21a243ac58f1095 0xc02440c37b06e6 0xd243df48858412)) (q (w 0x11b41d048ef8686 0x275e23e891b1397 0x1fba3afc3410ebd 0x15e44604aa38246) (w 0x2b5e08c84929567 0xf9257cc3370731 0x290c1f24afb88aa 0x2bf625b84969487))))) (q (q (q (q (w 0x17fc2fd828b12e9 0x2bfe2ef861c92eb 0x1822580c11d0c75 0x11441f74b038976) (w 0x16fc2494b058892 0x2c260768156960f 0x1402585c9550b75 0xb8c19a4b0d897a)) (q (w 0x5541838242866b 0x16e43018504961f 0x15b42b785b49623 0x7ac0f4823e9627) (w 0x13a42378a06962b 0x5040714b178bc2 0x5f41728b1988e2 0x28c45874b1b81fe))) (q (q (w 0x1d3c5884b0f8d42 0x1c3374b118e56 0x1cdc2c04135826a 0x474186466f8d8e) (w 0x2c7e34e8758963b 0x2bfa590c4bb0a01 0x139c3b24b2389e2 0x2c9e2f185fa964b)) (q (w 0xd3e1a782610d91 0xe82364c0a90399 0x1c3354b298152 0x2cae0898476800f) (w 0x12a45904b2d88d2 0x2cbe20c80a09643 0x1822598c58f0a69 0x87429b4b33896e)))) (q (q (q (w 0xe04264860a966b 0x40c08a839a966f 0x13bc27487649673 0x2cf607386409677) (w 0xc3a59fc58f0a65 0x5437d4b418436 0x16ca5a1c8b5001e 0x25c0604b458af2)) (q (w 0x2d262288506968f 0x2d2e2b6856f0b65 0x2c025a6c4290b65 0x7ac5134b01824e) (w 0x48c1864a2788d2 0x2d464858672969f 0x18225a9c6870369 0x16bc2834b559216))) (q (q (w 0x2d5e27784948b5f 0x2d660a0814310f9 0x2d6e14f82a30c0d 0xc125aec0e502ad) (w 0x4644d74b5f8646 0x15cc15d89fc96c3 0x7a41204b6383de 0x1c07b4b6583d6)) (q (w 0x2d9e0268536800f 0x2da621284290a65 0x1d725b3c04b16cd 0x1e41204b6b9462) (w 0x2dbe22286f496db 0x18ec38780e70965 0x17ea5b8c6f50d5e 0x18125b9c3030b82))))))) (q (q (q (q (q (q (w 0xa840db4b758ade 0x2dac2e942a1853e 0xf8a5bbc15516d7 0xdbc1c94b7980f2) (w 0x2df6067800696f7 0xe4a5bfc03b0741 0x29c25c0c33d06da 0x9c1204a7180d2)) (q (w 0x2e161d389b09707 0x9125c3cb6b02a1 0x91258fc5d3163e 0x1d6a5c4c15714da) (w 0x44c23d4b8b9452 0x7b45bf4b8d88d2 0xe644c785d296ff 0x2e3e25b8494931f))) (q (q (w 0x2e3a5c8c75d0ba5 0x18225c7c119076a 0x48c1874609898a 0x2e5646181549727) (w 0x1aaa5bdc33d16f5 0x1bf25cbc2c7059a 0x223400c800f002a 0x14144f683e49733)) (q (w 0x2dee36c8b7a93db 0x90a5aacb550d9d 0xdc45cdc3971392 0x2e7e2de8620973b) (w 0x125a5d0c6d90725 0x2e961da8ba388d2 0xe4a4f7c9ef0a0d 0x2d744d84ba796aa)))) (q (q (q (w 0x1cac1d38a3116bb 0xe4a5d4c50513da 0x250a5d5ca730da6 0x29d40ab4bad9216) (w 0x2b4e5698396975f 0xc325d8c5e30bf9 0x1cb41214bb391ba 0x19e437583e4976b)) (q (w 0x2ee62df8474976f 0x2e9246fc8df0621 0xe9c1f04ba58232 0x2ef61ad87ce9777) (w 0x1cd25dfc3750619 0x12ec3634bc18d8a 0x12ec37a4bc3898a 0x1b141854bc5898a))) (q (q (w 0x2f2624d84d2978f 0x2d0a4e4c9c9071d 0x25c25a1c8b50032 0xed456b4bcb81ca) (w 0x220c27887e095af 0x2f3e3118940979b 0x90c536ca6d02a9 0x1b64587839697a3)) (q (w 0xb54282872b17a7 0x2f5e216846097ab 0x22d25ecc4af0a01 0xbf25edc5770c32) (w 0x2f6a5eec1f103da 0x17041804bdb8ae6 0xf1637283c497bf 0x1b9608c83b5092d))))) (q (q (q (q (w 0x55c5f0c8c30a09 0x125c2e1854697c7 0x2f9e1e6849297cb 0x2fa608981150035) (w 0x2fa25f5cbb30d9d 0xdd45d94be98206 0x150c15d823297db 0x29cc5304bef8a8e)) (q (w 0x123c25b8a0e94c3 0x2fb43678396941f 0x8741844bf186ea 0x2fd6081847897e7) (w 0x16a25fbc21d1735 0x25641cb4bf9857e 0x2ff623883a497f7 0x186a5ffc0990359))) (q (q (w 0x2a40604c01870e 0x30161bd8ad29807 0x48c3f24c078992 0xf6c21285049813) (w 0x1ac0aa4c0b888a 0x48c1b9830c981b 0x2da65b48504981f 0x6de0918373036d)) (q (w 0xc2a608c06504ad 0xc3a609c3710446 0x1a9c3208b01044a 0x107c2994c158d56) (w 0xf6a211cb690846 0x14125b4c39f073a 0x139c2474c17898e 0x150c12585449833)))) (q (q (q (w 0xf4260dc6010497 0x268a29dc53b086e 0x123602f8435091a 0x8a260ec9350eb5) (w 0x148c23d4c1f8262 0x308e2d4861a9843 0x176a612c6290bb5 0x16405c4c278c4e)) (q (w 0x4ec37b4059887a 0x12dc24140b9826e 0x30a62e38abe887b 0x2322550caa10062) (w 0x1544c048c98776 0x26064ce850080ab 0xf424cec08102e1 0x30ae2498491086a))) (q (q (w 0x4ec0b74c2d88e2 0x14ca617c07b03ae 0x182a1dcc5910772 0x29342834c318b1e) (w 0x14c0b84c338b72 0x16142fe4c3582d6 0x30e64ad8538986f 0x151261dc5cd1051)) (q (w 0x1412046c543011a 0x2040b34c3d8986 0x14642924c3f820a 0x310e2bc8c418ac2) (w 0x311608a81030ded 0x1f6a623ca210a69 0x14640464c4989e2 0x4ac2424c4b8ac2)))))) (q (q (q (q (q (w 0xedc213842a989b 0x16ca213c8d30b2a 0xe9c23a442b8ece 0x313e23484748ecf) (w 0x2b12464c0751191 0x234c2434c5180ea 0x3156510860698a7 0x315e0de81c10349)) (q (w 0x316625384b91301 0x121a62dc1eb0615 0x1d43c14c5d8256 0x19fc0bc4c5f82aa) (w 0x14642e441798d56 0x318e1ba888298c3 0x319623a803908ed 0xc1417f82e516fd))) (q (q (w 0x31a6077815098cf 0xc5c0aa80791059 0x31b659c847698d7 0x31be288862718c5) (w 0x31c626888fb0915 0x11dc639c0d70735 0x23ea63ac4a118ca 0x291a63bc4c106ea)) (q (w 0x1bac1ce839f0a9a 0x31ee2c68c4a98f3 0x4bc1b384d115b1 0x1dec3844ad9873e) (w 0x31f60958c5d0ef7 0x31fe30f82c10399 0x210a639c10d18e5 0x15645234c818b9a)))) (q (q (q (w 0x174a641c39d073e 0x174a55acc5d156a 0xe7c4874c858ab2 0x321e2ef8620921f) (w 0xc0a644c9d50735 0x322e2e688430422 0xe62646c0e108ed 0xe92647c2d1067e)) (q (w 0x201423b846d13aa 0x82c1824c9198e6 0x62a64ac3151927 0x23ea64bc32d06b6) (w 0x32661cf8a050982 0x1c2264dc5cb10fd 0x11a44844b5396a6 0x327604081689213))) (q (q (w 0x26c4794c9f820a 0x77c0ec818891e7 0x4bc1cf8c709943 0xe7c5a9848a98e3) (w 0x328e1cf848696a7 0xe6a652cb8b07c1 0x732653c019001e 0xe7c59a4ca98866)) (q (w 0x2e2e5c585d29957 0x3172656c4e50c3d 0x21ac657c75311a6 0x32ce19685fa9963) (w 0x32d606b81110735 0x234c65bc7531909 0x14ca65cc39f18ba 0x21aa65dc58f18aa))))) (q (q (q (q (w 0x1dea65eccb9127e 0x35c6464cbf8256 0x322c64b88429983 0x8241914c8b8b9a) (w 0x320459c82ff0606 0x63c0c58331065a 0x33041cd85d118ea 0x171c64542099922)) (q (w 0x8243e18cb508ee 0x31d464d8cc10736 0x14142d885328413 0x168c25b839910e6) (w 0x1b64398871f0b1a 0x1c144698a850c3a 0x31740c683870e12 0x21ac19b832d141a))) (q (q (w 0xe7c65a89710bf6 0x177c3118879100a 0x188c659818a8663 0xcc443745b18bbe) (w 0x28340c683871532 0x177c2d885fb065a 0xcc643c88050c46 0x21ac2d8c46918c9)) (q (w 0x220c1ba839b1932 0x32d44ea43318662 0x17ec196818b1917 0xe6c3148c650b7e) (w 0x326608689d4992f 0xcc43d1810d1911 0x215c1cd8c9710de 0xcc6104887b18ea)))) (q (q (q (w 0x542644c45d0a29 0x10d42494c9791ea 0xc6417f44358922 0x325e64b848a9967) (w 0x122c38486c51209 0x75c04381669987 0x331e3118afe998b 0xe62198ccc10661)) (q (w 0x1e4416825b058a 0x5540328c7918d6 0x28c436c8705042a 0xe7c62e87090256) (w 0x210c59c897110d6 0x2894437887f0b9e 0x25c4435839f0256 0x21fc2e788431672))) (q (q (w 0x96e3e1887f0692 0x32cc59cc5cf1085 0x171c070818b065a 0x96c3d18c7308ee) (w 0x322c1cd425b90fe 0x17746358b3898e7 0x1c24518870518f2 0x31e6095839f18ba)) (q (w 0x21ec1988c7304b5 0x323442b8c750412 0x31d442b825b196a 0x96e198820910f6) (w 0xe4a639c5571955 0xb4c1cb4c7597d6 0x32362c685329917 0x32ce2e7864b1085))))))))) (q (q (q (q (q (q (q (q (w 0x330a65ac6270bad 0x21ac660c373025e 0xe7c27284dd0fc2 0x28842994cc3896e) (w 0x32ee1cf8cba9993 0x332e65d8aad10e5 0x33244da4ccd86ea 0x250a664c39f0b1e)) (q (w 0x2ce2667c7310eda 0x175a668c82d062e 0xdd45784cd38ac2 0x1b4c4ff864e95e3) (w 0x151410a8cd5872e 0x2bc43b886070b1a 0xb5466985d50a32 0x210c4398317105a))) (q (q (w 0x33341ba85cf1976 0xcc443f8c910f46 0x2bc642b820910f6 0xe5a666c12b0915) (w 0x1b644168cd785aa 0x250c4218771062e 0x12dc43f83750b9e 0x336e2a685dc99b3)) (q (w 0x2d3a666c39f1999 0xdd44754cdd8702 0xc5c2ae882c99bf 0x1774104887b15e2) (w 0x82443d8af10a9a 0x2bc6198887f1672 0x210c670c5cf10fd 0x1e45da43318662)))) (q (q (q (w 0x21cc16a8cab043a 0xc5c2a68561105a 0x189c19885db0bae 0x32443d18af11106) (w 0x215c104887b04b6 0x96e0ed85148413 0x1242198c469091d 0x21ca578c48f00be)) (q (w 0x32466558bb58ac2 0x1e41f086e7132a 0x153442b839d073e 0x33962b3882c99c7) (w 0x33245e64ce399c6 0x11dc0848189035e 0x12dc24f83cd10e6 0x4fc2348af10926))) (q (q (w 0x8240088ce30f46 0xf2424a4ce38a9a 0x33a61b9839699cf 0x32ea675c46915e1) (w 0x1a143614ced8aa6 0x33be1b981b50d0b 0x31ca678c1231726 0x1e8c6788bcd199e)) (q (w 0x2f3625b821d1966 0x333e0918cef181d 0x20b42e789151085 0x2f366758173179a) (w 0x220c2c783750c19 0x15441cf85d70c46 0x32ea306c857096e 0x183443f4cef86ea))))) (q (q (q (q (w 0x82442b8ceb179a 0x10ec2d5460d99c6 0x2f362a385430462 0x125a678c42f0029) (w 0x10ec27b4cf38286 0x17424f85490c2a 0x175c2498af10286 0x220a67ac5c3079a)) (q (w 0x2bc4314862719b2 0x170c67a85d70bba 0x2b2c5e6849499b3 0x33d61e6854700ba) (w 0x33642a3805d1529 0x338c3068873079a 0x124a306c20910ae 0x189c6694cd980ba))) (q (q (w 0x4bc1b98b5299c7 0x33de2c3821296a7 0x541d685250a52 0x192c06f85c90942) (w 0x183c63c87a30636 0x177428c8c4b0b42 0x824004885710f2 0x338c437860d10d6)) (q (w 0x334c2b0862310fe 0xe7c63b8a0498f3 0xf8446a8c5c99f3 0x20b43d1855d00f2) (w 0xe741cf83170632 0x332e2a68cca99f7 0x173c4218cfb0bba 0x33ee314887f06ea)))) (q (q (q (w 0x33e64418cf910de 0x334a67ec1d50a21 0x21ac42b8c7919f2 0x16f460d4c798c1a) (w 0x220c2a88cee99f3 0x12dc2864cef8c4e 0x14742eb4cff8886 0x552680c90308fa)) (q (w 0x76c62f4d0380ea 0x110c2a883da98bf 0x1bac62f85171a0b 0x317438487051462) (w 0x317e1ce839f0256 0x139444185511991 0x1e8c0ec8511096e 0xcbc6114c5f98be))) (q (q (w 0x63427c826d0666 0x144428b849f085e 0x118c286418d8022 0x78c1fa83f3093e) (w 0x12dc5a943339942 0x14325a9c7e102e6 0x1c143758b531a0a 0x63419987a318ba)) (q (w 0xe741cf8cef18be 0x21ac439886f0022 0x18645fc861c831b 0x2d4e2a689148667) (w 0x2fe66768cbb105a 0x822611c37519d9 0x31e442b860d031a 0x317e1cf8c5c831b)))))) (q (q (q (q (q (w 0x31cc3998a29148d 0x32861ce839f0aae 0x250a65dc31b0bb5 0x15445234cc98982) (w 0xe7c62e87050dd6 0x159c2ee4ced873a 0x1e8c683c31b1a0b 0x13044da4ced99da)) (q (w 0x33b4650882c9a13 0x21ac63c8873031a 0x2e2a0c6c8570c1a 0x21ec306cc830ab2) (w 0xf2424b4b8b831a 0x178c251818a98f3 0x320e08484768947 0x1fc18f4ca188d2))) (q (q (w 0x342e2df85fa99db 0x174a686c4a108ed 0x326c43d4d0f8ea6 0x246c65c87a29937) (w 0xa540c5835f0942 0x128c2fd85f7065a 0x31f61cf8c7c9973 0x9b400a84e31429)) (q (w 0x5a40c583ad00a2 0x246c08784a108fa 0x4443c85cd1086 0x21bc0ec818d10f6) (w 0x1e8c104813b1716 0xdd463887e118fa 0x4465c86251106 0x215c0c6887b0412)))) (q (q (q (w 0x33c265ccb8b10de 0x17dc28b8511082e 0x1cf41ad895499e3 0x1fc3c1882d063e) (w 0x4ec0b5816900f6 0x220c1ba8c710fc2 0x11f42df8cf10c4a 0x77c0848d0d08ee)) (q (w 0x634104839d10f2 0x2e2c4378cb910ae 0x18946318c7c92ab 0x210c4c2888298c7) (w 0x318c63e85cd06ea 0x21ec65c89550f46 0x2e2c4378857031a 0x127c26f818892ab))) (q (q (w 0xf242c18014893f 0x50c19684950bfa 0x127c25181890316 0x303a0c4c8790022) (w 0x127c57844a38d8a 0x6260c484a10022 0x21ac2348b2b1901 0x12862df8af0893f)) (q (w 0x2554435849f0311 0x63443d8b8b10de 0x25243b441898412 0x7643f088bd0413) (w 0x6340c48c9a893f 0x1e8c0ec87e08313 0x6361cf8c5d121e 0x243e43c8015194d))))) (q (q (q (q (w 0x162a4aac13f19cd 0x14642944b8b852e 0x11a465885d298c7 0x215c2ac839f08ee) (w 0x464032816898e3 0x28a40c68ca307c2 0x174c3a9875b11a6 0xe7c23b846910d6)) (q (w 0x31c43d18559073a 0x32f43f0418d90ae 0x11a40a881190246 0x28c44698c5d10d6) (w 0x1e8c2e9875d0ea6 0x3942ac839f021e 0x243a0c6c857031a 0xe42638c4d509b6))) (q (q (w 0x17942524c7d86ea 0x10c430f4c9b89ae 0x13644874ca3885e 0x6346404ca789c6) (w 0x4bc4e78806831b 0x273e2df85f6900f 0x10442098c8188ea 0x243c23589969963)) (q (w 0x332c3254cb99962 0xdd42e788430632 0x189c314888310fe 0xc642ed4cbd8a1a) (w 0x2ab467788729997 0x3382673c3191996 0x5844b84ce18c52 0x76466184f90bb6)))) (q (q (q (w 0x339c4218ce10a2e 0x13e61f983f1197a 0x21cc3608731167d 0x1f842a68565169e) (w 0x33841cf84df0bae 0x2cfe661888306ea 0xc7265eccbf1999 0x32f443585db167e)) (q (w 0xbac661888306ea 0x63443d8ce10f46 0x13e428684b710ae 0x215c0c6887b19c2) (w 0x28c463585da967f 0x1e8c666812b0e12 0x2d444a14c6b89f2 0x25c40728079029e))) (q (q (w 0x220c0918317105a 0x137c26e85db0fc2 0x13e43d18c6b10d6 0xa9c0bc414f896e) (w 0x6dc0da8349068e 0x48c45e8b811726 0x333443584df0fc2 0x1b6436286870e06)) (q (w 0xdd44a187710ed6 0x189c314888310fe 0x21dc40084b7029e 0x13e43d183ed000a) (w 0x78404c81a8800b 0xd2416c87c30f06 0x62445e8397066e 0x220c1ba862910fe))))))) (q (q (q (q (q (q (w 0x63443d88570c4e 0x1b3c46e8c0e829f 0x143a0a7c857029e 0x8544e1417983aa) (w 0x163428c85610a8a 0x242c475860710e6 0x1f0c1a483930d9e 0xdd40a787e102f2)) (q (w 0x189c314888310fe 0x210c00284f90f46 0x215c0c6887b167e 0x5e66398872829f) (w 0x210c002814f0a19 0x63443d8857167e 0x21ec6488856800b 0x33942a68995031a))) (q (q (w 0x2efa0a7c18d10f6 0x53c2eb41b58256 0x21ea0a7c18d10f6 0x96a153c18d0bae) (w 0x1e0c3f083ed89ca 0x90c36280731726 0x87465582d50e6a 0xc6418b87a3105a)) (q (w 0x13d44cc87e089f3 0x1cd43628857063a 0x13e411d821d1956 0x1a5c153854d184e) (w 0x215c0c6887b029e 0x21ec153888319ca 0x159c43d414f831a 0x20b227cc2a7031a)))) (q (q (q (w 0x215c0a784f91846 0xb6422c85b8829f 0xa9c0a78bb490ef 0x1f820a7c18d10f6) (w 0x135c26c8883100e 0x1f82153c4b7073e 0x31c44358ad9194e 0x201e14a858a8fc3)) (q (w 0x215c3138cfb1105 0x2b660c6887b029e 0xf1c487880507f1 0xc5c28c8cf517de) (w 0x2fe443985610bba 0x21ac670884306ea 0x53c313888315b2 0x215c002818d10f6))) (q (q (w 0xf1c487846f094a 0x2b644358cf517de 0x15842ee83170a32 0xdd43f08bf910e6) (w 0x189c67088831086 0x62442b8005029e 0x2ce2002c18d10f6 0x2bc20a7c46b18da)) (q (w 0x23541ee43f988de 0x53c1fc886b18ba 0x215c1ce839f00f2 0x14420a7c0050886) (w 0x210c6708343093e 0xfe4435846b1236 0x127e0c6887b10ae 0x319423b80fd0735))))) (q (q (q (q (w 0x53c3d1849f08d6 0x8542a58872829f 0x1a844ca824318e6 0x1dc1ef86ef0dce) (w 0x10b43c1855d05ae 0x53c487845d0862 0x110c42b839d073e 0x297c439414f800a)) (q (w 0x26541218c73042a 0xf7c37786e70d42 0x157424fc2d700ee 0x243c22e842d0f06) (w 0x1f86221839d073e 0x53c2de85c30949 0x21ec00287e10312 0x1e0a0a7c857031a))) (q (q (w 0x243c22e842d093e 0x127e221839d073e 0x153424f83f51971 0x140c488570bae) (w 0x21ec0a7887f0c52 0xa9c487414f831a 0x53c638842f10d6 0x21aa0a7c00510ae)) (q (w 0x175a0c4cc71054e 0x13e441642a78ace 0x15942ee449f829e 0x2fe418b887309f3) (w 0x33844418c6f1086 0x127c285c6270a16 0x63443d88570312 0x6260a7882d000a)))) (q (q (q (w 0x243c217850b054d 0x63443d88570312 0x53e0a7882d000a 0x6263998a2916d1) (w 0x21ca24fc5510a66 0x2654639850b9882 0xf7e03b83df0dce 0xf7a3f0c9eb0da5)) (q (w 0x20b42ae839d073e 0x63443d8857054e 0x1e0c20984110886 0xf7e002814f08be) (w 0x104c1ef8cef0a15 0x215c002814f0822 0x31ca002c18d10f6 0x215c2b088730312))) (q (q (w 0x1443784550a9a 0x16e20a7c5d719ca 0x31ec439418985aa 0x1c1c3b78d090c0a) (w 0x21bc260839f0906 0x1d242db418d800a 0x142e16a882c87bf 0x1bbc3c1c6d90731)) (q (w 0x20b41a1855d16d2 0x1774325831b1086 0x15840bc882c91ab 0x2da437389950ace) (w 0x142c46a41798a9a 0x317c3d185dd0636 0x21bc22a817910fe 0x6344418623000a)))))) (q (q (q (q (q (w 0x2ce2285c857029e 0x21cc41685190e96 0xf742a8855d00ca 0x142c38286eb07b6) (w 0x220c311887f08aa 0xe7443c839f031a 0x6360a7800510de 0x25c463280d50735)) (q (w 0x141425b849115e2 0x2904668439b88d2 0x17741cd872313d6 0x21ac42b8179073e) (w 0xe6e002886f031a 0x5e41cd8cb30f45 0x14437845510ae 0xe6e4ca853682f3))) (q (q (w 0x127e1cf858f093d 0x215c285c3750c0d 0x2da4373890b18f6 0x21bc22a849f10e6) (w 0x21fc3118883000a 0xc323a5c14f02f2 0xf1c31948d58232 0x5442478af101ca)) (q (w 0x19ec3b8860b096e 0xdd418686c30d8a 0x249c305463388d2 0x46424884b7121f) (w 0x177418d87a30c66 0x20b4625858d08d2 0x21cc3a5854d0aba 0x220c1ba8455093e)))) (q (q (q (w 0x215c0bc887f0c46 0x21ac0a7800510de 0x8744f3414f831a 0x6362a685d282f3) (w 0x21ec002860d10dd 0xd044c74005829e 0x183621b8618829f 0x123a319c4c30a01)) (q (w 0x43c4b8474b87a2 0x215e23784908f47 0x1e0a1cac2d50729 0x188c2ed478385aa) (w 0x2b66312890693cf 0x2ce6018803902d9 0xc0227bc3f309ed 0x2a1259fc20b01f6))) (q (q (w 0xa3c1094b518b1a 0x2ed61a1839296d3 0x2ff219ac3850669 0x2fe624a8491079a) (w 0x2ff610582e305f9 0x308e206849b07dd 0xee262fc03b0425 0x28345d843b98aa2)) (q (w 0x6438d4bb184ea 0x31ae3d7800f002a 0xc32636c32f0315 0x31c646e8c6f8256) (w 0xa54639c32b04e9 0x3062648c5fb0bee 0x31b40e34c1988de 0x4c45a081fc98db))))) (q (q (q (q (w 0x1aac35386410d16 0xb0421f85a8994f 0x32ce26084849957 0xb5429b872d1629) (w 0x15342b088110776 0x173c3fc472d83d6 0xb644bd8a369973 0x28de22a850492f7)) (q (w 0xb543bc80870fe9 0x1b3c1c84cbd85b2 0x330e3b888ea997f 0xb644ed4ccd8d8a) (w 0x33862e7882099a3 0x1b3c672c90b06cd 0x33be2c7881099cf 0x2d925d5cbab02a1))) (q (q (w 0x2d962a6807914da 0x312678c45513dd 0x22120cfc0c9033e 0x172c40e4885822a) (w 0x342616a8b1499f7 0x34462e9875d0d42 0x344e07d810b0d99 0x344268ac4b70909)) (q (w 0x14d44084d118ab6 0x346635e89be9a2f 0x2bfa68dc55b1a11 0x316c412836909ba) (w 0x2cc268ec1eb137e 0x171c1804d1f83d6 0x32de46e8cb69a43 0x2bbc3128825137e)))) (q (q (q (w 0x1ff40f58c25103a 0x209468c8d1a95df 0x2642691c1eb0c4a 0x2a0c41287d709ca) (w 0x7ac34b88dd137e 0x20743fa8d231a36 0x20245778319062a 0x343a577c7fd0f46)) (q (w 0x15640f589bf11ba 0x189440e88251a47 0x2022692c7fd0c52 0x7ac68e830f0256) (w 0x2bbc3cc8d25196e 0x15342eb4d1d8ffa 0x349e68e881d1a4a 0x1394663836918b5))) (q (q (w 0x2e4c4df87d7104a 0x1a5c46e8d1d103a 0x7ac69380790482 0x1ff4577879903d2) (w 0x349e095830e95df 0x1fd4694c3170bb5 0x349468e881d15de 0x34761078a6895df)) (q (w 0xc3c360869d16d9 0x1fd40f481eb0256 0x1ff42eb854d1a52 0x2db4665879896db) (w 0x2d945c78bd496db 0x2d9603c8455145e 0x20242ed83190f32 0x1fd42eb854d16da)))))))) (q (q (q (q (q (q (q (w 0x20343fe81eb1a52 0xdd43fe4b6d95de 0x207469187fc971f 0xda45914d2396da) (w 0x7ac5c98c5b0fae 0x348c4128cb71647 0x20743cc87fd1012 0x32dc1874d2396da)) (q (w 0x20743cc8d230256 0x348e0f587fd16da 0x1fd2692c55b0ba5 0x207469183151a22) (w 0x321440e4d1196da 0x156440e4d2396da 0x346a695cb6d1a53 0x2074691875d0d42))) (q (q (w 0x344c6624d2d96da 0xb6412987790456 0x27f44c782c5197a 0x344440b81e7066e) (w 0x34ac0f5830f0232 0x1f5c69687f50416 0x1d743628c5b06e6 0x1ff45b6881d1a46)) (q (w 0x32f40878c94997b 0x202265ecd2d0fea 0xc3c412812b1646 0x1e6465b81eb137e) (w 0x2db440e87fd197a 0x16ec559898e9647 0x1fd2559c2d908b6 0x174c40e83171a12)))) (q (q (q (w 0x1b0446e869d0ea6 0x1b043988b3096db 0x32de0f58b31937e 0x32f616a84f90fe9) (w 0x13c424b806104a5 0x55c366880900ca 0x45408185c70256 0xc1417e879901ca)) (q (w 0x1fd43eb820b03ae 0x346c3bc83730232 0x1d245598c5b061e 0x177c3628a310d42) (w 0x174c317875d0eb2 0x20343fe81eb0ba2 0xe5a662cb2315de 0x204446e86cf197a))) (q (q (w 0x20941ba8cb7137e 0x7ac662881d0c46 0x311a65bcb230ffa 0x311e0f588eb0b1e) (w 0x32f61cb894918b5 0x2c2a662c2c50ffa 0x174c3ac874908aa 0x20942ef8623103a)) (q (w 0x20343fe8cc506ea 0x32dc1628b2315de 0x1dc463d8606996f 0x20343fe8c5b0d8a) (w 0xdd4623881115de 0x2bbc3fe88250c5e 0x13c40e64cc59646 0x1b3409580a91012))))) (q (q (q (q (w 0x43c08a81030f32 0x1de43eb820b060a 0xda41b981190fea 0x316c1878d1b1566) (w 0x1d6436286a10e92 0x188c40e85d30eba 0x7ac65b8cc50bbe 0x2c8c577880d0ffa)) (q (w 0x16342d18d16996f 0x12b429f4cc583d6 0x141428384810936 0x14d429b84230b5a) (w 0x3314161822d1022 0xc3c3eb8369015a 0x1fd43bc88bd0726 0x1b643628995126a))) (q (q (w 0x1d6c16282d505b2 0x174c4c7875d0ea6 0x7ac3008623103a 0x20923bcc8151002) (w 0xd6c3dc87791386 0x7ac65b833713fa 0x20343fe881703ce 0x289a0f3cb2315de)) (q (w 0x1e64095880909e2 0x1a8468d87f5062a 0xdcc2e987d70eba 0x2e3c4128623103a) (w 0x79c5b68c5b061e 0x79e59187fd03d6 0x1de65918aef0c5d 0x1e62400cb5303cd)))) (q (q (q (w 0xb5465e48158c96 0xdd43bc88010fea 0x34a23bcc8250ffa 0x2c8c0f387790c46) (w 0x1b0434e864e83cf 0x189c41282d5137e 0x1ff40f585610bae 0xc643cc83170fea)) (q (w 0xdd42a98c468ef3 0x1fd43fe8627104a 0xed45654801862e 0x26fc29b8119104a) (w 0x7ac46e8995061e 0x205c34b8d08902f 0x204440085d70a9a 0xc5c3fa87fd0ef2))) (q (q (w 0x20060f58b648ef3 0xc3c29b84f11749 0xdcc46e89950fae 0x18b458a8cbd0d2e) (w 0x79c3fe81eb05aa 0x1de440688010bae 0xc5c3fa83190f32 0xc5c3fa85530ffa)) (q (w 0xdd44fa86069003 0x205e3fe81eb137e 0x32f4587874f0b71 0x1e416a84550aba) (w 0x20044088c4b0b1a 0x1fd43cc8779101a 0x1de63fe83170632 0x1d3c3ccc4550b71)))))) (q (q (q (q (q (w 0x200616a8b150d42 0x1fd4513c7791a09 0x1de466d48019002 0x1242400c8011597) (w 0x1f5c27886210b7e 0xc3c1b483730232 0x2c5434b88dd18b6 0x163451387f505aa)) (q (w 0x2b2c3fe81eb1002 0x1f5e3bc8c27101a 0x205c2ee856119dd 0x1de63bc87d7104a) (w 0x1f5e08c83b515f9 0x2022400c4b71369 0x1fd240bc7790e5a 0x349a40bc8170ace))) (q (q (w 0x31ec4084a2783d6 0x2452565c605136a 0x289c40a4aef902e 0x1ff4684869711ba) (w 0x202457787f5102e 0x24543fa47798ef2 0x1de640b87790aba 0x33ea40ac4570a0d)) (q (w 0x79e0f388210ef2 0x10dc4d147799972 0x207248ac545102f 0x347c408481d8b9a) (w 0x18a42eb4811904a 0x2bbe3bc8821144f 0x11ea57ec3370bf5 0xed45024b238b7e)))) (q (q (q (w 0x1c7c4858aca96a7 0x175c31188250982 0x2bbc40687791042 0x188c41284c1146e) (w 0x20343bc88210bae 0x31dc6594acb95de 0x28625b2c12b15df 0x159c5654a1983d6)) (q (w 0x1fd43968aca96db 0xb6c393472d96da 0x2db668584769597 0xe4a5c7c42f0a2d) (w 0x100c2594ba586f6 0x1fe4396881c988f 0x2f2c404472d83ce 0x2c441cb4c5b8e5a))) (q (q (w 0x209440684551623 0x2042406c6230c52 0xbbc57e85df0ac2 0x20840f485d718b6) (w 0x2c5434b89950ef2 0x203416a81e70ff2 0x2c5434e86a10daa 0x15743bc882105aa)) (q (w 0x1adc34e8d0883d3 0x33aa0f4c55d03d2 0x40450c86cd096e 0xd043dc897118ca) (w 0x79c3fc81eb1386 0x1cb440487fd08d2 0x20943118ce083d7 0x79c3fc85d703d6))))) (q (q (q (q (w 0x20740f487f50ace 0x1620f3c1e70ff2 0x106c5c540598386 0x7a62b68c228387) (w 0x206a0f5c315167d 0x4461646cd8bbe 0xace1fa82b28e5b 0x19ba3bcc10f13ad)) (q (w 0x133c213466f8ada 0x119c1f88464884f 0x7ae17281ea88cb 0x109a233c6231241) (w 0x3b459e4427888e 0x16fc61047b983ce 0x1fd62fd85ff16e6 0x1fe6089890112e5))) (q (q (w 0x27ca3fec07913f1 0x105c2ff48098c4a 0x204647a8c5c901b 0x206e1dd811f090d) (w 0x14ca40ec3250615 0x4ac0a948218776 0x23d608f8484904b 0x1c7a4ebc3bb090d)) (q (w 0x25b423b49f998a6 0x73c0e8818a9433 0x4b41874b15839a 0x2cfe154859e967b) (w 0x26725c5c2790401 0x130c449499d8216 0x13043f94c238992 0x1722611cc230fca)))) (q (q (q (w 0x168c310460f8c1e 0x4bc2688484985b 0x31ee2e5889c98b7 0xc0465bc5c708ed) (w 0x152c2b98a8c9973 0x2e3e5c78510951b 0x19ba65ec62313e5 0x33162d985b904fa)) (q (w 0xe42493c9271369 0x31ca670c37517d6 0x6940d382bd0526 0x20ba149c1c912a6) (w 0x5045fc42bd8206 0x20be00b800b09be 0x18124a9c9c70c15 0x76c0e349c78996))) (q (q (w 0x494266848498e7 0x33be2e1847a899b 0x140267dc12502a9 0x29aa684c5050806) (w 0x79c31b4a6b83ce 0x19160f386448c6f 0x190231dc1e70c75 0x79c355464183ce)) (q (w 0x1ab60f386ac8d57 0x18fa353c1e70d4d 0x79c351463f83ce 0x9860f382608d47) (w 0x259a09ac1e70269 0x79c5cb496783ce 0xd3e0f3834e972f 0x1a5b8c1e716e1))))))) (q (q (q (q (q (q (w 0x79c5be400783ce 0x2c060f38b0096fb 0x329a60ac1e71829 0x40437b41e783ce) (w 0x18461bd8610994f 0x342e32086930451 0x311c357c6af0e1d 0x311e32086aa8e1f)) (q (w 0x1dc2688c4570f21 0xdec3088ba19742 0x344e22a89528c23 0x6400780150e39) (w 0x19141f74d179132 0xe641b58b969a37 0x1d542e94d1f8726 0x349e2e085f69a47))) (q (q (w 0x34a614b82950359 0x2a5a51ec1ef1479 0xf4424a40e181c2 0x98c136835e952f) (w 0x8bc1e685469a57 0x12fc25c86f49a5b 0xc344a488bc9a5f 0x45423d494986e6)) (q (w 0x34ce4ff876a9a63 0x154c10e8607047e 0x8545374d358b1e 0x34de02b89a294df) (w 0x30a269cc5cb1161 0x43c61a82ff18ce 0x151403085429853 0x34f62ba85731a77)))) (q (q (q (w 0x213a679c3cd19e5 0x1af41214d3f8b9a 0x350e10e830a9a83 0x351667584690e95) (w 0x17da6a3c57d12cd 0xf6a6a4c5770ae2 0x15844514d4b8776 0x353e1da85489a9b)) (q (w 0x1492561c0791585 0x9a462fc52718be 0xf2134c5750ae2 0x354e0488d518766) (w 0x12126aac3b30a55 0x1dc1214d57825a 0x17c02d8b149ab3 0x16c50a4b158022))) (q (q (w 0x4ac5f84d5b80be 0x130463b848897e3 0x357e1b4861a9abb 0x35862a282150615) (w 0x15d42b8820b0a4d 0x22d427886209ac7 0xda41b983750fda 0x1ab26b2c5730aee)) (q (w 0x22fa6b3c339067e 0x24741c84d6991a6 0xc040838364923b 0x1e45cd42fd85fa) (w 0x35b610e89be9ad7 0xcf46b7c34712cd 0x15cc2bb861a9ae3 0x35d634586a69ae7))))) (q (q (q (q (w 0x9126bbc37510c5 0xd0c55d4d7980f2 0x2aee2b88577066e 0x1d4a66cc06119b1) (w 0x1ab43a0439b8736 0x35f62c989669af7 0x149a6bfc2ed0731 0x8ca6c0c5750ae2)) (q (w 0x32fa69ec5451a7a 0x34f265fc8dd05aa 0x34f62ba826f0ae6 0x31ba6c1c5cf109d) (w 0xb5466a490d921a 0x15dc272861899ab 0xc641344d858ae6 0x249a134c5dd0636))) (q (q (w 0x36262608d8788aa 0xdd46c5c7850c15 0x228a6c6c4c10256 0x15d42b9808d1b12) (w 0x18a444c8623116a 0x249c45a4d8f8bae 0x12dc22a88a30c46 0x2346c7888d1a8a)) (q (w 0x15cc2eb86291132 0x275a6c7c3f70aea 0x14c44fb4d9191a6 0xdd46c684c11aba) (w 0x11544b249f78256 0x234c25b8c4c9abb 0x359434b8621111a 0x87466a864f06d2)))) (q (q (q (w 0xc5c431883905aa 0x177413487af0aee 0x15d42b98c1b1146 0x9a66c788b11b06) (w 0xdd445182d51a69 0xc5c4318d3d1072 0x7d413488b50bba 0x363c4588d831b02)) (q (w 0x12bc65087ce84d3 0x115426084fe989b 0x33564ad882089ff 0x34d613485671071) (w 0x12541e8838b1629 0x12dc26487ed027a 0xfec1fb827304de 0x7d4122438b916a))) (q (q (w 0xe9c395852b0d42 0x15d42b889ed0a0a 0x2de4298879887f7 0x1b4c36a89eb0e92) (w 0x18841b48d6b072e 0x158445183fb096e 0x9a42a685730aee 0x34d403c845505aa)) (q (w 0x1a8436a8b10962b 0x1ba43cc4b118d3a 0x228c1d3858f07ca 0x9140fa85610a56) (w 0x1e458a88b51622 0x9a42a685750ae2 0x2c4622a8d3505aa 0xda425b83371275)))))) (q (q (q (q (q (w 0x188c5428cbd1282 0x34d416a85710ae6 0x7744d04b1588aa 0xd243c6884f0f9e) (w 0xe6403280770686 0xb54134854d07f6 0x22c458887af1a6a 0x141439586d9162a)) (q (w 0x279423e43fb88aa 0x22343e783bb0212 0x24d42838c4d095e 0x153436986d713d6) (w 0x18841b4839704d2 0x2c5445883fb096e 0x34d416a85730aee 0x228c58887af08aa))) (q (q (w 0x28021fdc2690ac2 0x22343cc874d0716 0x15344518d890b1e 0x115469a82d504d2) (w 0xfec45a8b110f5e 0x1d0a1c5c2690ac2 0x29d467d43fb9ad2 0x35dc56949a1872e)) (q (w 0xb5461388b50b1e 0x228c69a838b1132 0xcca4f2c2690ac2 0x22641fb85770c4e) (w 0x35dc5fd438b8716 0x22d44518d3505aa 0x12dc13485610716 0x2ebc1cc438b93ca)))) (q (q (q (w 0x27963138d8487ef 0x4ac500c7851285 0x27744da4a7586ea 0x2c4619b839093bb) (w 0x9a24eec3bb13b9 0x11544be4b158ace 0x12dc58a883905aa 0x22d430d836917b6)) (q (w 0x15dc134838b0baa 0x27941c44baf8ae6 0x9cc1378baf1132 0xe2c2ea88b50c36) (w 0x9be2b9857704d2 0x1b3c46e8d431a99 0x9ce16a8abb0722 0x287a4f2c37517ed))) (q (q (w 0x33346a14a339466 0x2ebe2b082689577 0x8744758d330c9d 0x23aa5edc2d506ea) (w 0x2f6c4314ae195c2 0x20e45d788a30f5e 0xf42451c26f162a 0xdd4139405b80b6)) (q (w 0xc644318839109e 0x175413788a30636 0x2c02134c2690716 0x358c41c426f80de) (w 0x13142cc860484e7 0x191437183aa8717 0x228e46083928b33 0x11341f284090a0d))))) (q (q (q (q (w 0x1f3c1ad85fc962b 0x2ebe03c83e48f9f 0x2f6e353821b0c75 0x2c12626c57115b1) (w 0x33362808505094e 0x34ce08f81290c89 0xe4269ac05f1345 0x35361a38d3d85a2)) (q (w 0x358e2dc827d0b65 0x1d6c6bbc935146d 0x22b455b85d29b03 0x2ade3d7812b04d2) (w 0x360e13485591159 0x360c55b8d651119 0x15dc4514ab790c6 0x1b6455b88b10ae2))) (q (q (w 0x9a445685d30eba 0x9a445685cb1b06 0x2ade20685b29147 0x352431281b51169) (w 0x174c3ae86c510c6 0x22c43d78269115a 0xb2c3554d499132 0x213c17985c89b0b)) (q (w 0x11a42fe84770b9a 0x15c42bb8d49111a 0x22c413488ad0aea 0x4ac022830e85e7) (w 0x15ac5b88a1e8aeb 0x12e425f87af10f2 0x1f3a6a4c01f1146 0x15dc2288507095a)))) (q (q (q (w 0x15d46a447cf8ae2 0x218c095815102aa 0x1f3c3ae8a310d8a 0x22b42e9875b126a) (w 0x22c417987af04d2 0x359446a89ae85e7 0x223443188a3096e 0x174c3ae86c505e6)) (q (w 0x22b469f8269115a 0x9a4456855904d2 0xbce13488ad0b96 0x1ebe210842507b5) (w 0xdbc35548a3874e 0x26546874d4986f2 0x15dc46083909a1f 0xc5448b4d658ae2))) (q (q (w 0x1e3446a82f3010e 0x359416a82d91072 0x1e3645886d90d8a 0x22c61348b911159) (w 0x1b143c689050fd9 0x1e3643183751162 0xbcc3c687a31119 0x1fb608782f28f1b)) (q (w 0x9a445685cb0f19 0x22c608889d48f1b 0x22b444c878d1a7d 0x313469c478d84d2) (w 0x22b43c688b51132 0x156c139478d84d2 0x1e342a68269115a 0x9ce13488ad1a7e)))))))))) (w 0x174c4318bad0ea5 0x130413488ad116a 0x3c6c273116a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,19949194611137382822494212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,846777897163235461),(42,1044962122310688903),(44,122607224676495),(45,126457663250575),(70,9187550532977523703905),(92,6198822165229935296552),(111,12081062043),(112,116010960257179),(154,212945636025492529259076435972),(164,117658348609669),(167,544992733073637405),(188,38387195238940657773371433),(195,837758051981418645),(196,1657385142991847465),(198,25234841721),(207,62870636581021727692275848),(218,1396185709312139289),(219,10551960978765486694414),(225,16913375373),(226,138551150149788),(243,421967749017640905964235219188644524998660),(244,15053034108739421585474),(245,99517144965267),(254,1315075283132653572),(255,1315079681179164676),(256,1315079681447600132),(260,176477455179807),(265,810742502202318980),(275,10846928735012546469894),(276,10847144907794660253702),(281,95668787273862),(282,126455515512999),(283,126455112851590),(284,126455515504774),(293,9187550532977523703934),(301,9445746397715199418513),(304,1806001728584532012),(308,2040043),(311,14647012062339038109705),(313,1925216),(322,126034501461787381667758092),(329,38884421972781735581290032291088875668),(336,10551960975468025602070),(339,17181909161),(344,1053947328648847525),(345,557135889458790364289495687303),(350,101167217844371),(359,23689920553),(372,102266662445202),(377,1925272),(382,623978001639660807331530440857),(388,279253416688271382),(393,3210048754887929675798),(404,1891545932383084570),(408,14899929286),(409,9445881521098660233422),(410,77078245219249011094184093),(423,307041168527758110209454997532),(432,1135011022027194523),(433,138553498271797),(435,210015244443679),(453,1720444883556900943),(458,175926021685289),(461,1697914241036107814),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(469,178125984538628),(476,24025817167),(482,14462706768234515324934),(487,139654889193525),(488,126457663250566),(489,126458200121478),(495,1914090322020401200),(502,9445881507353287975057),(503,15053020595190753755202),(507,270242367599181832),(508,122060489285767),(509,202866808307799),(510,119860593524899),(519,128452353245149422426816524),(529,13209454081026391023695),(531,227057674674255),(533,1724939137671037008),(538,118211594543254),(542,188031454339142),(562,15034097808),(563,140204713124028),(582,14966907031),(591,69825901232195),(592,138003609215111),(593,238047958655001),(614,1540281106178498585),(634,170427993604127),(635,9371954918370355814558),(636,136904701313193),(639,1585336894333091927),(645,210015244632119),(669,131407277514886),(670,216195324652494868),(671,2555846082063747991168796903096350),(672,9482770505096359821365),(698,11437373169105750794247),(704,1639378441399271468),(709,138554371571884),(716,2804215883863232135172),(719,13503584176538181550126),(724,131407076245678),(725,139654017433774),(727,1585326998728441905),(728,1761413),(756,1144052860663316666),(772,1720444883154100286),(774,9445881521098123239623),(775,9482775003198496850098),(776,69825498415135),(793,1585320401323089951),(794,10920940892388331929625),(795,1769950938648330244),(796,1148548761762881695),(797,1787965337157812228),(798,175925887311889),(799,1751958533056086060),(800,1823994134176776196),(801,3318039),(802,1842008532686258180),(803,7748447747163028619411),(804,127558516768901),(805,136904768397465),(806,176478126571600),(807,1333091880732508185),(808,1445714860993806384),(809,3579091736498750930966),(811,3318029),(813,3318031),(814,3350799),(816,3481873),(817,3514641),(818,3547409),(820,3252501),(822,176473294159880),(823,37480722203628425615786028),(824,20871364656),(827,270242367599198216),(829,3514649),(830,62870046267194771252543621),(831,3318043),(832,270242368672964630),(833,3547421),(834,2547999),(835,3547423),(837,3252517),(840,3252519),(842,3350823),(845,270242367599198228),(846,3481897),(848,3547433),(849,1769972931565568044),(850,14352044320389790793794),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,1842030525603495980),(855,12876304794493026664514),(857,1157565308677652533),(858,3449141),(861,3547445),(862,2548009),(863,3449143),(866,3547447),(867,14942340130748496445506),(868,67102393472023290447011975),(869,3350847),(870,9408969982265559056532),(876,3547457),(877,3252549),(879,3285359),(880,3318085),(882,999917328869679127),(884,3023177),(885,3481929),(886,1477237857079926792),(888,3318109),(889,3318111),(890,14610298737421724516418),(891,756685010740740136),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,80273342496822),(896,180871340670984),(897,3449175),(899,3514711),(903,2515281262251981717995589676318748),(904,1035908187637710950),(906,9482770505089715798069),(909,684627416702812184),(910,1008886589873487968),(915,62870636662092569238446216),(916,810728206269186100),(918,126458266828947),(919,3449191),(920,3481959),(925,657604719426961424),(926,59378191638545),(932,3481969),(933,8486502191235264528518),(936,38884340957047103400135936313234882695),(938,3449209),(939,83572548050968),(943,3209981195945246973981),(944,138548934582325),(945,3416445),(946,1117012568181407864),(947,1720389),(948,170430141227039),(956,815240603264663684),(957,188570405363734),(960,127558517104804),(961,29058629673),(962,210560637919254),(966,139653748162647),(972,1657385142991986736),(977,14429888665),(978,69824827285535),(983,1477237858758156356),(988,14942159953224739758086),(994,9408893443614701092999),(999,12987647367802012835917),(1003,968389374981496855),(1008,2695489),(1009,689133764974657566),(1014,15772065941),(1018,1153060605445709972),(1020,140754468380829),(1022,83572547723273),(1024,210021687222375),(1025,1153060609606918317),(1027,138554371571901),(1028,1148557009174143198),(1030,1153060606586691772),(1032,1265559328744988697),(1034,193520556802065),(1035,131406002446470),(1037,1540287703248216083),(1038,1396149423549374502),(1040,1612349146718330967),(1042,10330568524683177787400),(1047,1040455223410417811),(1058,25300549692),(1067,122060489285782),(1068,756688860038086696),(1078,1035926876180766772),(1080,9445881522747390509214),(1082,1035926878865449012),(1083,202317522337809),(1086,1116972980930379896),(1088,17046167583),(1090,828761849185247365),(1105,1477288986652958799),(1112,1286277),(1118,175925887426591),(1119,188023401332823),(1120,139105000063037),(1121,2892057),(1122,1720444882952577055),(1123,6383316631413488566420),(1124,4685936913315822510097),(1125,3468379737509561810952),(1126,108313439240333),(1127,12618009843414641926169),(1128,1148536116574019782),(1129,3383639),(1130,170434436251703),(1131,31133308234813112372609032),(1132,1544791853705510950),(1133,3800452665381587591190),(1134,3383607),(1135,2287643984011888607240),(1136,154485544902678),(1137,279253415144636436),(1138,1720444883153903647),(1139,1720341),(1140,1071984270166614182),(1141,210015244574782),(1142,950367835888459945),(1143,98966516506685),(1144,1153061708313116883),(1145,539803820480350808250998997125),(1146,1540282755445891091),(1147,154487692648470),(1148,423386195406536721),(1149,188574767759422),(1150,9150274186628532469809),(1151,16911876149),(1152,2056340),(1153,140754468831380),(1154,1396163717401862175),(1155,140754603188460),(1156,140202162249881),(1157,3383679),(1158,391847256468676633),(1159,4685968444013859700798),(1160,140204713124076),(1161,8707673920001390084148),(1162,70126220951341722831732870),(1163,8301863582922177691784),(1164,3416349),(1165,14094344345),(1166,169878707732528),(1167,1212485),(1168,140754603188412),(1169,2892087),(1170,194072325898302),(1171,572013784035213392),(1172,833250051756556328),(1173,1148557008301367469),(1174,140204713124072),(1175,6641503475754548494366),(1176,2892119),(1177,436900847076171846),(1178,3514721),(1179,2892097),(1180,176478126587984),(1181,3579091732649252192304),(1182,1724931989905834064),(1183,1013428127752511638),(1184,1153061709319864508),(1185,210015244501047),(1186,3137857),(1187,140204712927420),(1188,32989040074774),(1189,30239791300639),(1190,57429843203460139597349006),(1191,6825997952935096811548),(1192,84122639171612),(1193,38387453524886736060530736),(1194,999917328669024391),(1195,756688860037414952),(1196,176480139927614),(1197,3023207),(1198,84122639188020),(1199,1116976830227611700),(1200,1134991228737126452),(1201,1143998427991883828),(1202,226505905651792),(1203,262470492037476332793191841836),(1204,846777897163399315),(1205,103366442524819),(1206,896315842521899142),(1207,720662262310944904),(1208,1761428),(1209,1153060609606459549),(1210,77380587561783242991714466),(1211,21476401200),(1212,6198831174628346757150),(1213,53332622688273),(1214,436900846270660656),(1215,833250047327371304),(1216,436900847076171798),(1217,3416373),(1218,1153061709319413917),(1219,882806694182420628),(1220,1148557009912398008),(1221,725165861937872926),(1222,1044936279962443912),(1223,66527433293872),(1224,1153045214564442265),(1225,8301741982433502462088),(1226,3383655),(1227,1139532766213980314),(1228,9445881507353287975065),(1229,227055460081686),(1230,6789217058628868120709),(1231,436900846740570134),(1232,3210012718392718598152),(1233,117661570228358),(1234,227052842434582),(1235,13154689157),(1236,123708951290016),(1237,1212563),(1238,14094073989),(1239,14899929238),(1240,14430011540),(1241,1121498015665127448),(1242,210015244574814),(1243,138548666081304),(1244,210021687222327),(1245,69822679744550),(1246,1720525),(1247,170432825581606),(1248,175930383663135),(1249,69823015346214),(1250,127558516768877),(1251,1720444884026613847),(1252,163281637965872),(1253,950367834143244420),(1254,5152286701149998147341654684778638),(1255,140754468831443),(1256,21475328041),(1257,6936696435076882399379),(1258,1212549),(1259,188023401275414),(1260,1761485),(1261,175930249445405),(1262,69825901346903),(1263,13540387581146570522690),(1264,10921215642752396894246),(1265,67707446749699107198189704),(1266,38387232159432809294143496),(1267,140204713124024),(1268,27649359932),(1269,3449161),(1270,3837359668177857445896),(1271,3837359667078345834504),(1272,3837359668177857462280),(1273,1153061709319880926),(1274,3137847),(1275,4685936918815998140441),(1276,194069641347094),(1277,9298212983020935807172),(1278,9335106447525834768546),(1279,3449129),(1280,572008833883758614),(1281,8080520668986331078804),(1282,1540300898059345990),(1283,9224371956382669463709),(1284,175930383720496),(1285,1139538264241840292),(1286,9335106447525364908189),(1287,64987511328579827870072894),(1288,572010484359217183),(1289,69825498578975),(1290,76774980683611986398986382),(1291,2810167),(1292,945865335302799494),(1293,23689936956),(1294,436900847075967036),(1295,23623114844),(1296,3137895),(1297,1148555905367113890),(1298,391851654179504150),(1299,139104932921569),(1300,3514697),(1301,2695465),(1302,31435023104310517017395208),(1303,436887649513685000),(1304,3547417),(1305,436899743067701256),(1306,153941761531912),(1307,23623114846),(1308,67102393593621030745907350),(1309,153941761531924),(1310,8634116660276118233255),(1311,1477234008789426184),(1312,1477234008789426201),(1313,3837359667078345818120),(1314,127558515990565),(1315,1477237858892300356),(1316,12101532525202183102489),(1317,8633927506343123763357),(1318,3023201),(1319,3984965147614998298672),(1320,1589827848435712068),(1321,1148538315596882077),(1322,828761849185280148),(1323,9371909852130196578344),(1324,180871340654600),(1325,63475173286816934754680979),(1326,6936696433976766767237),(1327,136904701427878),(1328,18858098736),(1329,92368640614409),(1330,436887649513578516),(1331,3579082725447514095624),(1332,1139538264241578148),(1333,1751936540138848260),(1334,163279154626568),(1335,1071983720074371111),(1336,1261038134985170951),(1337,3449113),(1338,572008835561480217),(1339,6936754982421794029713),(1340,279249566853939220),(1341,153941627314198),(1342,153941762547737),(1343,1134986279256465449),(1344,153945720954902),(1345,1396163716931960863),(1346,1153061709319880894),(1347,711616573504430103),(1348,153933305774085),(1349,153935184863237),(1350,631419243840446821342454792354),(1351,136904768299161),(1352,1013428127752904902),(1353,123709756727494),(1354,14430027926),(1355,8486502191234995634310),(1356,9445881521098324426911),(1357,139654017376430),(1358,6936754985170774499476),(1359,1481743658012770352),(1360,6789217058628868055173),(1361,9150296695275450998807),(1362,13208945174268497936422),(1363,828761849185206425),(1364,13577299091388610510857),(1365,115458654150789),(1366,16711999672),(1367,846777897163571353),(1368,6936804533563037032601),(1369,111230510583013615382306833),(1370,4464580488032411901977),(1371,13577299091390087168077),(1372,6936818032816711508116),(1373,572013781686083625),(1374,7010483411371250794591),(1375,115461875736729),(1376,1022420481855627428),(1377,12101951378660031537177),(1378,1477237856945709064),(1379,1022418282630906004),(1380,118210654806169),(1381,62870599741582824055120008),(1382,12101532530699741241361),(1383,3800421126440300625942),(1384,1135011021691650204),(1385,572017632124321840),(1386,4685936913316628004895),(1387,118211593429015),(1388,140204713017569),(1389,4685936917165053018153),(1390,13577375654783514107952),(1391,1148555358832672879),(1392,572013781686124592),(1393,97318457376933),(1394,74962182484208473156288614),(1395,1153060609606885573),(1396,25300549680),(1397,138548934582326),(1398,1135033560404377661),(1399,572010484828921878),(1400,122060220809351),(1401,1134993975838171159),(1402,138004548583588),(1403,633902377769191254640641196191),(1404,21476384816),(1405,1477237858892283912),(1406,140754468945981),(1407,1153061709319749822),(1408,14647012062339038109700),(1409,1720444883154198590),(1410,15053020599039849799746),(1411,138003139313814),(1412,1261023840260128773),(1413,111230510583050449021698096),(1414,1585320401323122719),(1415,1072087508416986776079123554312),(1416,175934544527408),(1417,202317321011248),(1418,12987985065750416695304),(1419,1139531116677685405),(1420,7932901679850289528979),(1421,968373436358566035),(1422,1396149973036507155),(1423,4464580466589988847624),(1424,1585336894333083677),(1425,16845930644),(1426,77078171589914098054824056),(1427,140754468438203),(1428,59545574077252983581696132),(1429,14094344349),(1430,14429888669),(1431,887303695062114436),(1432,572014334193360934),(1433,210021687222334),(1434,13208337187766832390185),(1435,14093884489946423025695),(1436,887310291930628229),(1437,9150589481488032718968),(1438,1396163716931960851),(1439,13503584176538181550119),(1440,1396146123806261255),(1441,1144034165945630846),(1442,1657454962383061072),(1443,53199119357155448965939336),(1444,193520556802125),(1445,202317321011280),(1446,13577290084190966644815),(1447,1396149973036556313),(1448,1153061709319487599),(1449,1540340482491293783),(1450,176480139853886),(1451,968387732626989206),(1452,9150553421901131186296),(1453,210015244132399),(1454,1261126106317266952),(1455,74960337607122626161082516),(1456,14899929111),(1457,1139542110049312935),(1458,572010484828921881),(1459,1612345848115683335),(1460,810740302977540228),(1461,18858582120),(1462,140754468438164),(1463,119687567288490562035482690),(1464,168797668150216573936684183442075429158916),(1465,9445872479811256221844),(1466,210015244607582),(1467,544992731194376200),(1468,12101532530699875459097),(1469,238052791263291),(1470,19949194611138482535448580),(1471,108312969494662),(1472,175930249535519),(1473,89464347758918367367462917),(1474,14429618245),(1475,544992731194376212),(1476,31433842382078812268691464),(1477,1315079681783144452),(1478,118210654806173),(1479,140752589545632),(1481,1396146123605008409),(1482,194065480204296),(1483,1819512527466668073),(1484,981902380337037398),(1485,3837202016899514548232),(1486,31434100668027089981849608),(1487,1148548762098712766),(1488,25703202876),(1489,122060220711062),(1490,175930383761439),(1491,69825297104956),(1492,64983600163954495997550600),(1493,279256163923705876),(1494,227057674731575),(1495,12101532530699741241369),(1496,76473266007766068068892829),(1497,227053312335894),(1498,175930249560117),(1499,1265568675265019912),(1500,2056388),(1501,1477288986652753928),(1502,1139539911026057244),(1503,170432825581590),(1504,2941239),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,238048428613670),(1508,105785658223679725256687646),(1509,1761301),(1510,76775349875234927529214087),(1511,1148557009912430780),(1512,31433842382079911780335624),(1513,130870057143775310284791816),(1514,257520848090832956003411238920),(1515,123159329734855),(1516,1585335794821480477),(1517,17613609726801645310645872814238875652),(1518,103366442524835),(1519,1130504673687797908),(1520,154487894032464),(1521,3579091732646768836616),(1522,70126220933327874010955926),(1523,1040449725516660871),(1524,99515802632220),(1525,176475777458198),(1526,227057674412054),(1527,8560329705973257404550),(1528,572004985123242009),(1529,3800308532600855928854),(1530,115461875736723),(1531,31435871618512959398289416),(1532,8523395679379461947524),(1533,69825901084720),(1534,846779546632364201),(1535,7564011834922329342097),(1536,9445881521099196719263),(1537,53198639737299335484866695),(1538,572017632124207135),(1539,572017632325533727),(1540,7895918079571503816727),(1541,12987985065750416711748),(1542,153933305790471),(1543,170427993546777),(1544,8560081976655523119113),(1545,170431214968879),(1546,421967749342159459622661945971799740268548),(1547,1585320400517718047),(1548,140202431144134),(1549,9408961004756541432034),(1550,3088737),(1551,727939573918184966781059522583),(1552,130306222104724),(1553,1144031963700273247),(1554,139104932864184),(1555,140204444491960),(1556,846777897163423897),(1557,1035946125889290374),(1558,9408965504507206680751),(1559,828749752879423623),(1560,1720444883556876350),(1561,4058752123909836505136),(1562,828750302635262087),(1563,139104999669933),(1564,13614192579538177277990),(1565,98967321780264),(1566,1585320400987488287),(1567,55616491367525793297211525),(1568,136905037242564),(1569,136904701411437),(1570,815243901531111464),(1571,262463237744553761983627837444),(1572,9408843898517549547550),(1573,136905171460193),(1575,1761476),(1576,1477237856945774609),(1577,227054990180374),(1578,197370860912702),(1579,8227964015537009361036),(1580,563003285842878486),(1581,1540300897387995167),(1582,1540278906014588953),(1583,8707908162161353261224),(1584,137454457340082),(1585,127558852575396),(1586,1720453),(1587,7268863942938726662278),(1588,1261037034668236822),(1589,981897982155882520),(1590,4503234731599910820776388678795406),(1591,1396163717401862169),(1592,1860034479021023257),(1593,68010268423848631332905102),(1594,34088887443478),(1595,1544804497686716471),(1596,8191322758109539254407),(1597,138553498476640),(1598,1441221703773904944),(1599,633902377326325282232486584470),(1600,140754468831428),(1601,14094147737),(1602,3080313),(1603,1148557009174118590),(1604,9445746397715132317841),(1605,175926021529617),(1606,1612420065218322502),(1607,21475270701),(1608,77380587633866126736605346),(1609,846777897163497620),(1610,846776247090618516),(1611,3468379737509561810964),(1612,1253509),(1613,1148541614736162970),(1614,5903647236803349586053),(1615,5903665252851260727429),(1616,14429692057),(1617,1153061706366836926),(1618,1697914238821498888),(1619,6198813155830516449320),(1620,67103094659984316997820566),(1621,16040902799),(1622,9445881514501254660255),(1623,1697904892972556313),(1624,140754468610253),(1625,1540300898059345942),(1626,140204444549345),(1627,1466516),(1628,101167217803412),(1629,140754199847065),(1630,1148557009912447198),(1631,170978219360297),(1632,423386198426705951),(1633,237503035269182),(1634,7464233776522854857858349510787138),(1635,1148557009912316094),(1636,1720444883154165815),(1637,140754199945369),(1638,123323420671528301392281666),(1639,423368603623178265),(1640,175930249289745),(1641,17181909223),(1642,1661888742619406423),(1643,21475344425),(1644,118211594215559),(1645,16711614569),(1646,1396185707164459033),(1647,210015244574775),(1648,571990141716267030),(1649,140204444541153),(1650,227057674674207),(1651,176480139796511),(1652,175925551824927),(1653,14899929223),(1654,9150418325457316421767),(1655,15235317908),(1656,468427693735067656),(1657,8523395679382683246727),(1658,8560329705975069728903),(1659,8744680027829260558468),(1660,9408970018003512787175),(1661,1261055726500126728),(1662,1153045214564442269),(1663,140752588628049),(1664,140754468937876),(1665,153933305790481),(1666,16711614633),(1667,16711491737),(1668,193520556818509),(1669,252559716987521837668862312452),(1670,14698111124),(1671,24093073512),(1672,1134986279256858705),(1673,38387453524888386267496496),(1674,188031454339094),(1675,1008926177124515936),(1676,163286000001062),(1677,262470492037476332790507159556),(1678,1139538264241643693),(1679,14906410421716219519017),(1680,950360688592978068),(1681,28253823080),(1682,25233924137),(1683,140754468831411),(1684,1067448230181314708),(1685,103915929854108),(1686,8560329705974398263431),(1687,119687567288493311217205314),(1688,115461875736709),(1689,15089828501747556081668),(1690,117661570228375),(1691,117661570228361),(1693,1071984270166999175),(1694,175926021685293),(1695,15772057721),(1696,11474343214599618478088),(1697,1396172513494884393),(1698,126458737123534),(1699,2535571103424878000936832075251758),(1700,1819524075560099884),(1701,12101532543345400348740),(1702,175930249560109),(1703,1071984270166507591),(1704,738671712145571973),(1705,6051239202691822452869),(1706,129757540024453),(1707,1540282755446136851),(1708,10920940892388331929617),(1709,76774980796209673731825799),(1710,27649646686),(1711,1153061709118554175),(1712,93700532715274969096372279),(1713,1657385142991847469),(1715,1842030525804879918),(1716,227056064118871),(1717,3837202016899514548249),(1718,1396185710385881129),(1719,2535563670948496279326199804018734),(1720,309517049676330112222436499502),(1721,140754603040958),(1722,1319612968828518444),(1723,28790497374),(1724,10920940892388331913241),(1725,1652879341253935148),(1726,2251609940426824538008949281472556),(1727,1441181021038223381),(1728,25300836446),(1729,1925225),(1730,1819512527466668076),(1731,69825901371486),(1732,69825901371479),(1733,4685968442362444570646),(1736,227056064061462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542541,get4 s2542541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22663a9890b1369 0x1e3245ac6d919ad 0x18c416a89771ae6 0x174c3ae86d909f6) (w 0x25de1398269115a 0x259c2fe84a91779 0x15dc28285010892 0x1f3c43c85710ad6)) (q (w 0x12e44b349b584e6 0xb441b589b5097e 0x15ac4c78393053e 0x1f3c3ae86d910f2) (w 0x218c2e9875b126a 0x23041398269115a 0x15ae42785710aee 0x15cc2bb8d5f0725))) (q (q (w 0x174c3ae86d90f1a 0x32522b8c269115a 0x1fb441c8571066e 0xbcc2b589770c62) (w 0x9cc134884f09f6 0x15ae098863a84e7 0x3d6535866701e9 0x9a445685cd04e5)) (q (w 0x15c642285d284e7 0x9cc44687a305e5 0x9a613488ad1a7e 0x9a2139c2830b75) (w 0x10842dc42699b06 0x189457f42f38852 0x229c4c288a88843 0x2e2c12145738f96)))) (q (q (q (w 0xb642dd42418482 0x199e16a8b128aef 0x9123c6c01f1705 0x25ca013c01f004e) (w 0x177c42e87c10c4a 0x7dc19f82ee8f9f 0x18e05480628fdb 0x20e61b683770d4d)) (q (w 0x2d0a155c2ab014d 0x7643db48458bc2 0x218e20585ba909f 0xfba019c03316d1) (w 0xbba431cb0510c6 0x2c2a1a5c1f70696 0x168c4044879866e 0x22b6096830c911b))) (q (q (w 0xe4a4bbc5850425 0x9a413a49858326 0x1d46134875084eb 0x292a4dac2691419) (w 0x9a44fd4a0d84d2 0xac613482b093f7 0x2bda4fec26913f9 0x9a40074a4b84d2)) (q (w 0x25d61348974801f 0x6200ac2690029 0x9a43e2401984d2 0x2bde1348c908f8b) (w 0xa4a5b4c2691761 0x9a451e429384d2 0x16ec151859e84d3 0xb242dd4a3d8b66))))) (q (q (q (q (w 0x1be25c1c5b30b3e 0x4644eb4b8b826e 0x2ec600787289723 0x1aaa5dec2d50b75) (w 0x6437f4c4d86e2 0x6437c4c91801e 0x6400a87109a73 0xed42434d3f801e)) (q (w 0x6400a8bb09abf 0x359608c816a9763 0x35ce00780190ded 0x9d26c1c40b0b65) (w 0x31b40e64d8d870e 0x318a636c13b0166 0x5469c4c638ac6 0xcfc3554d39801e))) (q (q (w 0xd243de4d8f8672 0x36561de84869b27 0x365e0f881ed0601 0x187a63fc38718fd) (w 0xe1c6164d99870e 0x366e63f8a4a985b 0x1f226cac1311b29 0x1dd2427c98b109e)) (q (w 0x1dda6cec1d103ae 0x1dde6ce87b703ba 0x1ef26cec08702e1 0xcf42b8497992f2) (w 0x318e1058c629b3f 0x6fc4da82db0181 0x368604881a5035a 0x9d26d1c0ad0181)))) (q (q (q (w 0x69c04b8da582fe 0x324a6d3c9b5035a 0x5f41494c9386b6 0x36a64fe85fa8527) (w 0x36ae27584f31a2d 0xc2a6d6c5930b69 0x36be2cf8b3f06e2 0x32426b9c0151ae5)) (q (w 0x2ae413a4c91802a 0xa941144ab9936a 0x36ce59e88ad1b63 0xa4a6dac0d50e51) (w 0x1fc1294293826e 0x1a541144db78456 0xa4e00b82928d2b 0xef4243804307c1))) (q (q (w 0x1d6c514875311a6 0x8bc2b182589b73 0x13642718bb09b77 0x36fe2cb85b49b7b) (w 0x151a6e0c40307b5 0x370e2b28915922a 0xf26e2ca9b0a89 0x16e26e3c52d0386)) (q (w 0x81c5344dc9949a 0x4dc09d887c9b97 0xae415b81cc9b9b 0x117422f87648573) (w 0x9d451183349b9f 0x236646c8c5c866b 0x1d926e8c12b02a1 0x1fc43e4dd389c6)))))) (q (q (q (q (q (w 0x375e27587649bab 0x9d2558c35b1561 0x29a413a4dd98b0a 0xabc4fe8bfd1582) (w 0x275a560c25904ba 0x4dc37f49319262 0x21403f86f897fb 0x149c20b858a9bb7)) (q (w 0x41c50683049bbb 0x377e36c874e820f 0x181c6f0c58d0a89 0x82c4c68ac09bc7) (w 0x24c64988a1e931b 0xc14171820304e9 0xfc3204ac185fe 0xf043294de58e3a))) (q (q (w 0x14d26f3c4bf0892 0x351a6f4c5930446 0x3fc3e04d478af6 0x27ac5624deb8dfe) (w 0xe5a6f6c74700ea 0x130c4c04def9bbe 0x298653081549be3 0xe5a6f9c07505b2)) (q (w 0x169c3104df58596 0x294c3b284f31bef 0x2edc0aa4df98b8e 0x37ee37583e2976f) (w 0x20226fecd910ce5 0x13843b24dff8b42 0x13cc6eb4e0189ae 0x1dee3bd89d69baf)))) (q (q (q (w 0x36fa701ccc706d2 0x1ac0a94dbf8596 0x2e2e09d8b8a9c0b 0x1882703c58d0a91) (w 0x2ff2704c1cd1956 0x4dc37d4bfd8276 0x18e413a4e0b8276 0x141c49b83989c1b)) (q (w 0x315662a85349c1f 0x97412c82af0471 0x16cc1d38c428473 0x28e61c28a3884bb) (w 0xfda41cc63b1071 0x33f2621c07505b2 0x1a446974cfd89ca 0xf0c1e08d1a9c23))) (q (q (w 0x346e1da8e068783 0x16ca703c2d9072d 0xb6c13a46e98dd2 0xb441cc4e1385ba) (w 0x8941e18a249c2b 0xdac1b88c469c2f 0x31361b58c4c988f 0x38662d183871509)) (q (w 0x30c270dc9b5128d 0x16144a04e1d86f6 0x388601082ee9c3f 0x312a711c45707c5) (w 0x4940a84e259536 0x38a64da85fa9c4f 0x29362d98a4d0a09 0x285270bc1311c2d))))) (q (q (q (q (w 0x38ae2d2843b087e 0xafc16089cd14bd 0x2b124e6c5ab0576 0x10ec57f4ac580ee) (w 0x2732716c5df0c36 0x205c5f749cd9c56 0x38c63a487989c5f 0xe1c4fe8e1f1495)) (q (w 0x11245b84e1f95fe 0x2c605882749c67 0x25de29289770a51 0x20fa71ac05d0a8d) (w 0x168c2a24e378ab6 0x38ee2ad88349c73 0x38e271ecdc50a8d 0x1ed271cc27504d2))) (q (q (w 0x84a71fc31d1312 0xe146c64e418012 0x5e61dd81789b1b 0x363a721c5a91509) (w 0x391e10b8e458c82 0x17da6ecc5e31bb1 0x13ac6b94e498b06 0x17dc2de8c5e9c97)) (q (w 0x350c4fa8c3098bf 0x393e202866e9c9b 0x16342c78c4b10bd 0x85c33889be9ca3) (w 0xdd416a86411b1e 0x177c57e83989ca7 0x395e03481549cab 0x145a72cc07917c5)))) (q (q (q (w 0x37642ff4e5b83be 0x390a6ecc9b50bf6 0xcac1af4e439c5a 0xfde03c83f69cbb) (w 0x15bc5898cd51141 0x397e30185b899ab 0x363a4bbc3a712ed 0x31c43394e618596)) (q (w 0x9c5158afa9cc7 0x18a428b4a2b803e 0x16446be4e6583b2 0x399e49c83989afb) (w 0xbba52ec10514b9 0xf2c2a3491d923a 0x2cbe01a8b2e9cd3 0x2b72333c55b0ccd))) (q (q (w 0x283419a4add8a9e 0x2b162ae8ac4866b 0x31b2560cbdd1581 0x16847154c6d8022) (w 0x15b62b68d469c57 0x35f21cfc39f0781 0xc6d943c18ade 0x35f62e08df89a8f)) (q (w 0x3682431c39d10c5 0x32dc17f4da1801a 0x31b265bc35b0226 0x3e41494c6d87ea) (w 0x36ce0928df08527 0x218a6bec3871af9 0x74c6d048639626 0x2bfc4468af69627))))))) (q (q (q (q (q (q (w 0x209603c882495ff 0x14d2438ce1f10e1 0x7740b8453592b6 0x368622e8d7292b7) (w 0x15126f8c07502ad 0x26fc08c8215139a 0x273628c8601177e 0x374a6fcc5a70ec9)) (q (w 0x22c2074dd389b2 0x103e21b8d348117 0x2f061858bc10a6d 0x19ca69ac553047d) (w 0x35ec2cf4e1f934a 0x1ce0398a609af7 0x21c2530c21d145d 0x375c6cc48718c46))) (q (q (w 0x381a6ccc81f066a 0x37da326c45b0c9a 0x306a6fbc4f3070e 0x39ae28c85610b42) (w 0xe22567c21d159d 0xcae6958e430656 0x144a2cbc59715a5 0x1c22289c1d51ba6)) (q (w 0x1d243604e6d978e 0xe5c63886ce9cdf 0x39ce2ba81549ce3 0x1b4c73ac8dd14e6) (w 0xb2c3564e778d9e 0x27f45604e7985a2 0x39ee2ad88329583 0x9d273ec4d90a21)))) (q (q (q (w 0x17ea593c9fd164e 0x23dc0a84e7f8b7a 0x35242cb86aa91ef 0x3a0608f88f68b2f) (w 0x165e19c833f0b2d 0x165a52dc46d14b5 0xed45dd45979cc2 0x1bac52f85291777)) (q (w 0x2e2433c821503ea 0x158428c81570a7a 0x219416a855d00f2 0x331c3da4e839056) (w 0x14141b484b70982 0x1d3436c8935072e 0x11542c685b90e9e 0x1ea462582d50aba))) (q (q (w 0x1ec43ce8561144e 0x37242824e839d06 0x3a1608089aa9b93 0x2f8a461c8c302a1) (w 0x1922743c07908aa 0x55a744c3b3134e 0x2dae03c855f16d6 0x241a745c5cd1081)) (q (w 0x2152401c5df1006 0x17343cf4e8d8b9a 0xe4c73083969d1f 0x30ea748cd491cc3) (w 0x3a2c7414e939a4a 0x24408881ac9d07 0x3a5e05781cc9d2b 0xeb42954e9989c6))))) (q (q (q (q (w 0x45c23b4e9b8b06 0x3a7e2e688489d3b 0x190474885971c29 0x2f8c395806f0db2) (w 0x175a750c4550a0a 0x4a47504ea38aca 0x13047408861000a 0x21a426088f710d2)) (q (w 0x210442e8ea30c46 0x2e9247bce8310ca 0x37ec33c4ce799ce 0x3a8615580bc9bf7) (w 0x23dc4328565144d 0xb1460848f79d06 0x3522608c39902ae 0x20c5894e8385a2))) (q (q (w 0x146410686489627 0x19ec3ad8c849d47 0xd146c283969d4b 0xd143554d858676) (w 0x3a0c1cc4ea78676 0x234c6594e838726 0x18942728afe9d53 0x97c6c74aff8bbe)) (q (w 0x1904748ce911d06 0x23de74588f69d57 0x18a756c4d90949 0x23dc3d04eaf80fa) (w 0x3a967528dd091ef 0x4043944eb191ee 0x274e08089d29d67 0x22e24cdc12b1335)))) (q (q (q (w 0x3ad640f87ef15fe 0xf7275bcd15198d 0x8a428383bd0812 0x1a9c4b38691089a) (w 0xe6275cc4b9097e 0x9e619f82ef04f2 0x8a42ba8eb90909 0x4ac00286a70d22)) (q (w 0x3aee6e888f69d73 0x8a475ec04f18b9 0x9e475fc6a70d22 0x260c11d852f1156) (w 0x19ec36b88d30cea 0xc3c637837106d6 0x4ac75d867311ba 0x3afa760c8f71d62))) (q (q (w 0x4ac5df830f1166 0x3adc637837106d6 0x31bc1b48ec104f2 0x260c46e88d30dae) (w 0x3aec33a86730cf6 0x23dc11d812b0a5e 0x266e260899a9d6f 0x3aee0fa856304ad)) (q (w 0x10bc1618da50395 0xdcc4864da58862 0x266c49688549d7f 0x289c42481510ce6) (w 0x4ac75b88510aca 0x209275bceb111ee 0x3b0641d86c30cf6 0x3ad65df87691d69)))))) (q (q (q (q (q (w 0xf92760c12b1d82 0x115421284b910c6 0x1e45328e870aba 0xdac1b886ad05aa) (w 0x1bac3a487ed18de 0x19cc33c898311ba 0x3b0444d81510cea 0x2ab409588ab1076)) (q (w 0x3ac475b88f7063a 0x3b061da8a5e90c7 0x15741f0800912ed 0x15141da84371346) (w 0x25de28c856114be 0x19ec31186d71ca9 0xb545f8815110aa 0x20a475888510256))) (q (q (w 0x218e47b8eb710c6 0x2fc65c78cb11761 0x1ec272ac4551779 0x218c758c79f0b9a) (w 0x3b0e3148cd29d6f 0x1dac3818b5314bd 0x1dc436289bf042a 0x3adc76187a91992)) (q (w 0x26fa47bc8f710c6 0x2bda5a9cbbf183e 0x331c3cb8c1f870e 0x177c3cd84b70986) (w 0x15944964ec58c46 0x3b1c2b08e3e9d8f 0x218c75b88f70f6a 0x16f62de8de290c7)))) (q (q (q (w 0x219247bc0151345 0x10dc47b4de38b9a 0x9a41d685470a8a 0x16fc2f185e108f6) (w 0x226a47bc5630a32 0x17343e84e3f8b9a 0x912763c0ef1d6f 0x641d04d7f9afe)) (q (w 0xecc1d683fd002a 0x3c40348eaa9d93 0x4a4755406981d2 0x11f2755c0e901e2) (w 0xef44654ecb9d92 0x247c57d48cb80d6 0x210248fc0790aba 0x36046424de39bc6))) (q (q (w 0x395a766c4c11b03 0x4a44654e578252 0x17842358a069d9f 0x16946a78c5c9da3) (w 0x2b406380990eca 0x158c6e58ab905b6 0x373c0ea881f0a32 0xd9c3f784b71da2)) (q (w 0x1b143b886c30e0e 0x37cc3c787d1177e 0x8b444d83750256 0x1e3c44d81d51b4e) (w 0xd9c3f783751be6 0x4ac5df86c50ee2 0x1c1c242881f0fa2 0x32cc0958bbf0d86))))) (q (q (q (q (w 0x17345df86c30e0e 0x86c7234d4f8256 0x1b3c1768069047a 0x1b0446e8ce10d3a) (w 0x22ac41d8bbf05aa 0x4ac0728d4f0b9a 0x3a407880ef000a 0x8f60958cb280d3)) (q (w 0x4ac6428bed0ea5 0x378c431806910a2 0x79e0fb81e680d3 0xbb62b28a2710b9) (w 0x1b5a659c8d31966 0x3aac2608d4f9aee 0x32cc002886110ba 0x28da659c565144e))) (q (q (w 0x32cc38f82ed0982 0x35fa176c06910c6 0x19e433d869d0dae 0xb5403c855d02aa) (w 0x193c10a89769967 0x1b4c4f589ff1066 0x218c23f814d1d56 0xb5444b886f00d2)) (q (w 0x3b0c4198cb31066 0x25de176806910c6 0x13044168d4f1d55 0x1cac36c8eaa9a9f) (w 0x11544f68505073a 0x2dd42ae814d0982 0x2dd46a784c11216 0xe7675484c11216)))) (q (q (q (w 0x218c1ce84c11ab9 0x3792176c97705da 0xcdc6c78e9513a6 0xa6c48681d3112e) (w 0x37cc3c481d31b4e 0x1407480f101ca 0x1f9c07787c9101e 0x2efc361870718b6)) (q (w 0x218c176812b06ea 0x12121cec0691d86 0x2bbc1ce497798ee 0x267a176c2ed0256) (w 0x3b0c42484c108aa 0x5521cec8410256 0xe7403449ed8ce6 0x38646ec406985da))) (q (q (w 0x11f42358ec885db 0xda42b8439d88ee 0x189419b85a30c36 0x15642ef89471c36) (w 0x21943e0886910ba 0x218c07780690ffe 0x31de57f87b696eb 0x22e20f3c00503cd)) (q (w 0x168c70d4d4f8b9a 0xdcc54c8a850fb2 0x189419b890d06d2 0x38fc6a785df128e) (w 0x218c07780691d6e 0x1a46a74b7596ea 0x1ce40f48a3c9a9f 0xe9c6dc86370c8a)))))))) (q (q (q (q (q (q (q (w 0x287c6c084bf08fa 0x1d6c49a855908aa 0xb0a51ec7590e92 0x8b416d80ad070e) (w 0x35de0e98da70b46 0x12dc31085a11d91 0x23e66f988f906d2 0x1fbc60789231879)) (q (w 0x1e3c659883b1aee 0x219422a812b11f2 0x11f423585cd103e 0x3b1c2ef80e508ee) (w 0x23e66a7886316ea 0x38ca491c12b150d 0x5542828d09008e 0x49446784cd0c66))) (q (q (w 0x22cc4418c230fe6 0x1a846bf404788fe 0x120428248cf8db2 0x233c377872b1482) (w 0x1e422a82d51966 0x2dd641f8a878aba 0x2641b48da508c1 0x8b46c780c1121a)) (q (w 0x98c14d82db1596 0x1e4c0e98da7015a 0x19403580750c82 0x2b2e44188b3104e) (w 0xdac1b88c8f1d71 0x1b5c3958c6f061e 0x28c446e88d30dd6 0x55433986790cf6)))) (q (q (q (w 0x4ac459852f1596 0x2dd4761889f0476 0x3b0c44f80e901e2 0x3bc3ea80e511f2) (w 0x2b2e034886910c6 0x19ec3838935008d 0x11c3618768808f 0x227c4348acb0fe6)) (q (w 0x3b0c07880690bd6 0x1fda023c86311f2 0x2f840aa4acb950e 0x1f2440782ec96eb) (w 0x1c7c68589a497c3 0x2434465850506e2 0x17ec5258337096e 0x232e09585df1006))) (q (q (w 0x26962d084f31979 0x1f0422a8a871195 0x3c4077852f0f76 0x1eee70c800501d2) (w 0x7bc0f98dc31595 0x11fc3dd82ed0026 0x3bc761862317c2 0x1414251872a85db)) (q (w 0x1f043db84c308aa 0x3afc42e44a38f92 0x4c6e147bb8fce 0x168c18e8e2904d2) (w 0x14642b08c4b0bb2 0x188c2fd83551006 0xcdc3dd83558bbe 0x188c17684a30bf6))))) (q (q (q (q (w 0x11fc76180470bbe 0x11e47c886301de 0x3942978a3d1909 0x218c07680e71086) (w 0x21543fd8aff1092 0xbb6023885100d2 0x128e6428c1d143d 0x2acc4148d770efd)) (q (w 0x1d645148749123e 0x177c2ac8c850eb6 0x21443fd8aff1092 0x218c07282ed0f7e) (w 0xbb6023806910aa 0x1b643ddc8bd1081 0x251c19b8c850eba 0x1f74428806910aa))) (q (q (w 0x2142465c04705da 0x232c42484c31b02 0xbb602382ed0fba 0x292c27585831761) (w 0x1fec2f589131006 0x17444d28e1910aa 0x1eea465c8550c46 0x188c2ef85fb066e)) (q (w 0x1154282872b0db2 0x232c3ee84c310aa 0xbb4761884900d2 0xcb41af4069808e) (w 0xd401880c285db 0x104c4e7847a8f77 0x1a445a948cb8822 0x1407a48f98d4e)))) (q (q (q (w 0x247e0e98da681eb 0x34242828b2116dd 0x273e0348eb0934b 0x28ae2ae80291455) (w 0x182c10a8d1b1409 0x2374469890b137e 0x15944b283750982 0x1ea422a87b50982)) (q (w 0x24ea4b2c7a11d86 0x28ac09880cf1ca6 0x1416a837515de 0x25943ce84550982) (w 0x3b0c3d487b50f5a 0x1a43cf88630f42 0x12b44b3493b939e 0x115416a8e6692cb))) (q (q (w 0x28f60988484940b 0xdc416886a70c76 0x234c1c9839906d6 0x1414395871f0db2) (w 0xd543ca80f301d6 0x1eb4002847f15fa 0x1e7c76287a10bbe 0x218c76187a908aa)) (q (w 0x1a44e7893b0c46 0x15e42218bbc80d3 0x1df21aac5f70a2e 0x53c431c2d505b2) (w 0xed4757414f83c6 0x110c20883db08c6 0x24ee1d38c6d0a1e 0x3aea4e7c0a90185)))))) (q (q (q (q (q (w 0x1aec1c882ef058a 0xb6c6ad4a4b8db2 0x143c2a4825708c6 0x14642b18e9b18da) (w 0x250c30384b70b1a 0x292c3b882ef03ea 0x219411788b906ea 0x17842358eac9597)) (q (w 0x3241948dcf02e6 0x1a3c3c786a30152 0x8a416282d905a2 0x1b444df8391053a) (w 0x1ac44c186b511ba 0x22ac11d852f1596 0x22e44328375007e 0x292c3848c5b0fde))) (q (q (w 0x253c11783750682 0x173445c887d10ca 0x434084816302c2 0x8ec03480e501fa) (w 0xb643af4163863e 0x77c3c787ef129e 0x37520b9c1e303b2 0x21940b98169010a)) (q (w 0x58c23b846d0b9a 0x58e034831f0476 0x292c3f7870918b5 0xdd4117807f122e) (w 0x31b4231850e82e7 0x250c25b85191d36 0x7d40ec8c2f1216 0xe4448e87ef0d9e)))) (q (q (q (w 0x5cc41d82d50ebe 0x21f43e883750682 0x4242e688b910ca 0x5ce07280fd021a) (w 0x1f4447e875f0fdd 0x77c2e6886510fa 0x5b42368b3903b2 0x5cc23b847d02d6)) (q (w 0x11d20b1c06902c6 0x73449d832f01c2 0xed421e80a918e6 0x381c3bf41739d5e) (w 0x1b644698a2902e6 0x15643ae87530eb6 0x42418f822f190a 0xdd407e810d0e52))) (q (q (w 0x214442087a50fba 0x2ba4749417390aa 0x5bc617807f10c6 0x3f4086872902e6) (w 0x1e943ee837500d2 0x76442a88511082 0x215403487a50fba 0x1ca20b9c1631082)) (q (w 0x5a40b5803119da 0x234c62d87dd03b2 0x11f4642846d0ea6 0x2144420817308ee) (w 0x58e034816310aa 0x25220b9c5cd10f9 0x21943e887ef0682 0x4240b9813b0b9a))))) (q (q (q (q (w 0x5ce08c80fd021a 0x11f42e683b310f9 0x1a40b9847708da 0x1044218801482e7) (w 0x134438384848653 0x219475a87ef0d86 0x5cc09d85cd1172 0x5ce0b1811900d2)) (q (w 0x4dc09d8c990e51 0x215442087a50fba 0x58e034816302e6 0x21220b9c1311681) (w 0x11d20b1c1631c7e 0xff4197c3a50742 0x23f600780190d6b 0x1740b44917802a))) (q (q (w 0xf2c04f8a5f00f6 0x17f438e8d171a52 0x34342df80350832 0x6b46418e8508fa) (w 0xd043e48109034e 0xc6c27c4419866e 0x23742b089cc923b 0xe4409786cf0fce)) (q (w 0x106442e837519c2 0x247441982d508fe 0x16342ae88768833 0x1e2428c85610a8a) (w 0x26fc3f3821503ae 0x1b5446e8749120a 0x21741ba83970d9e 0x247441982d50832)))) (q (q (q (w 0x58c7618849113e 0x11ac23b416380d2 0x21de23584748833 0x1c7a0fec02503f9) (w 0x35a4339493b9ad2 0x292e46e8768939b 0x1722565c0750f1d 0x7cc1fe8ae988d6)) (q (w 0x3446674afd83e2 0x27b663889ec9673 0x2d06097812b0f2d 0xe2613182670711) (w 0x541d2811708f5 0x3b241fe8019001e 0x177c60f40198b06 0x2dbe6fd815696a7))) (q (q (w 0x2892380c70107c5 0x2f861dd8a25843a 0x110262dc07919f5 0x1f1447e4c8f87a6) (w 0x320c17648fd89ae 0x251c2358c9b1236 0x8741dd88d885db 0x23c448d8e5c9937)) (q (w 0x14340ef84311946 0x152a651c4e1171e 0x16941188cb38796 0x33b606a8116999f) (w 0x3436638867319f5 0x22fa68dc2d30ebd 0x2b9c43b4d4f896e 0x14745dc48778bc2))))))) (q (q (q (q (q (q (w 0x3202573c5ff0bf6 0xe925dccec90032 0x392400a8c8187fa 0x11d474288b10b7e) (w 0x289a5dccec91772 0x398c7134d5b95ce 0x154441a4d6986e6 0x13846ff4d7f8aba)) (q (w 0x36e62ab8c9a9b4f 0x347a5cbc6c7172d 0x12b42834dc39d4e 0xe5a6f1c44d1bab) (w 0x370c1b882c7858e 0x292c38f86329b87 0xb1e1bc82c68c67 0x20aa6f2ca4b0e3d))) (q (q (w 0xb44228896706d6 0x37ee14f882d106e 0x19bc4b382ad0b69 0x2f765ee87fa855b) (w 0x186c15bc2b70a89 0x153c71d85190b46 0x24d46ea4dff8a9a 0x37ec1b5875b12ce)) (q (w 0x263c2b885d305a2 0x27f43de829b1bfe 0x12e44158c3b0ff2 0x20fc2ef8d81097e) (w 0xcdc41687f7106e 0xb542ad898e9bab 0x37ec7668dd49bf7 0x248441f4dd5866e)))) (q (q (q (w 0x381e2bc8e549bff 0x174c3ac87490bfe 0x38da6ffcdd51bfe 0x3b346ea8dff1242) (w 0x37fe19b898e9bab 0x375473d883305aa 0x15e42b48c5e9c33 0x317e2e8852f15ba)) (q (w 0x375470c8921113d 0x1d643a48adc9243 0x1c7466785d3112a 0x40c08a8b271a2e) (w 0x15e42c285830bc2 0x17fc2fd8e7f0fea 0x39ec2e68849101e 0x20cc16a89211c32))) (q (q (w 0xb4462647f59baa 0x2c2a490c3990726 0x248419b8ea70596 0x12fc25c8dd58d8e) (w 0x20b422a8d811bc6 0x1abc2594e19906e 0x386e03d81668d5f 0xe62036c06d1611)) (q (w 0xeaa166c345059a 0x115451f83db00e2 0x167c12f866e947f 0x1ce451f83bb1706) (w 0x15bc35286a90dba 0x28a40028455198a 0x174c3ac87490eb6 0x2c26084847c947f))))) (q (q (q (q (w 0x14ac29685190ad1 0x9141d3857903ea 0xb5c03b8acd0b76 0x2b362e6884a85af) (w 0x1d7436c8e191055 0x1d643a4875b126a 0x17ac51f85df0ba6 0x174c3ad89351bc6)) (q (w 0x360425c84bf0982 0x13ec3fa85d10c5e 0x12e42548500947f 0x247c61688349707) (w 0x1df43ed83bb0212 0x2ef41ed87f70f7a 0x38662ef840d0812 0x3864357856f1989))) (q (q (w 0x142f584550a0e 0x12dc25f84b90986 0x18bc2ef8ab31b02 0x28a427d87f50ba2) (w 0x1d643a4875b126a 0x20aa70cca3f0ba6 0x30b455c4e339242 0x54441a809701ca)) (q (w 0xb1424083bb0182 0x102403285bb07b6 0x1abc0548b15081a 0x22c425184550dee) (w 0x2acc3be81d31d0a 0x295c3de87db0bbe 0x20b43fb88370f3a 0x1d74518847f0bd6)))) (q (q (q (w 0x1d243ad89351452 0x28fc70c85d30eb2 0x130c25c84bf096e 0x87459f4a3f9b02) (w 0x1cfc1c1823f0b6a 0x97c13f82830d96 0xc941568b050d8e 0x177c585800508a2)) (q (w 0x37ec3178397066e 0x130c51f82d50cce 0x360426084bf0972 0x13ec3fa85d10bd6) (w 0x1d243ae86a10db2 0x97e2ac85d30eb2 0x2c12156c4ad16e1 0xe0e28285010952))) (q (q (w 0x37d2365c3151581 0x1b1c4908ea706e2 0x324e18a8c92947f 0x21c18a85631319) (w 0x1dd63ba87bf0f96 0x1b2a2b5c12d0ad5 0x1b2e3ee87d9021e 0x1b1c3eccea71241)) (q (w 0x32dc14d87b71bc6 0x1f743f586cb062a 0x378c6ea46cb800a 0x2d4c30f47eb88aa) (w 0xf6c01183aa9bab 0x30742e9402387c6 0x1dfc6bb886c983b 0xeec3ba8c930ff6)))))) (q (q (q (q (q (w 0x2544357840907b6 0x177c00285eb0fd6 0x28a45598b4b0a0e 0x24d436587590e92) (w 0x174c3ae86d90eb6 0x12fc25c84c30b9a 0x1b2e2ef825f1b02 0xc043ea85c10fd5)) (q (w 0x258c10583151562 0x115436588b310aa 0x1d6436c89350e92 0x17342e9875d0eb6) (w 0x12fc260800504be 0x34ba365cd810972 0x10243bac0230db6 0x130c3ef47eb87b6))) (q (q (w 0x324e3658d811563 0xecc15a8db70dfd 0x2b041c389870c42 0x21044ae820b03d6) (w 0x8ec4bf85df0ffe 0x12dc12f8c930b9a 0x1b2c43486cb1b02 0x2482365cd810982)) (q (w 0x28fa4aec6c71b1e 0x4ac4eb497f9bc6 0x31a60958c68930f 0x324e2d9840d0d5d) (w 0x35de28283d50911 0x39c31d8de31a5e 0x23b423e4e19803e 0x25fa71bc1131656)))) (q (q (q (w 0x38da71dc0051706 0x38ec3ca8e3f86b6 0x1eb43cf8d81097e 0x24d43ae86d904be) (w 0x173436585d30eb6 0x1d4c4698d769c77 0x35de2e9875b126a 0x38645a5c4551695)) (q (w 0x1d6c49a875311a6 0x21b2723c7590e92 0x1d4c469848700d2 0x24d464985069ca7) (w 0x324e3ac87490eb6 0x38fc3e68adf08aa 0x1c58e83691ca6 0x12dc25f84b91c8e))) (q (q (w 0x5542ba801f1aee 0x17ac71d812b02a2 0x1b142ef800504be 0x1b2c2e9875d1462) (w 0x18bc3fc46cb8b9a 0x38643ea85cd10aa 0x8f40aa88b30aea 0x24d471d812b02a2)) (q (w 0x1d6c3628a3111a6 0x1b2c2e9875d0ea6 0x8f627d85d1000a 0x3a2a365c0a90df5) (w 0x1fac25147cd847a 0x1d6c51484550776 0x8f46c088610ba6 0x378c4ef47eb800a))))) (q (q (q (q (w 0x38dc2d987c10b3e 0x2c2c16585fd0af2 0x12fc430825f08aa 0x1f7c61689fd0972) (w 0x1ffc43485df096e 0x1d243ad89350f9a 0x217c26185d30eb2 0x8f46c084c10fd6)) (q (w 0x1a43d5423d800a 0x8f62ac823c84bf 0x17223e6ca4b0ea5 0x38e41a982e311da) (w 0x40c23b47eb8bbe 0xdd42b848ed88da 0x29261dd8a4893bf 0x208256fc23d1d3d))) (q (q (w 0xeec59a4b0b932a 0x1d4c4ca823d10ba 0x8f444a88330ba6 0x163c4104b358ab2) (w 0x2c2a6bbc83f1043 0x174c3a98b0b8b1e 0x328c1768d729c33 0x2b644a388030b06)) (q (w 0x38e657c89469c6f 0x32c44224e3b85aa 0xd565c7851706aa 0xd540ef814f0fa9) (w 0x9dc727414f90aa 0x317c56e8189138e 0x38ec0a7858f084e 0x1d7436c85eb05aa)))) (q (q (q (w 0x1d643a487531216 0x1461d8e8f0ba6 0x32bc415414f8ab2 0x7e42cc43558776) (w 0x193c1228841043e 0x29245bc840105aa 0xd540028c9b00f2 0x1d7435083bb1036)) (q (w 0x1d6c514875311a6 0x156459a814f0ba6 0x1f6c6398862829f 0x2b7405a84b70232) (w 0x275c0c58ec919ca 0x15e41d983a1117e 0x11ac41f835313fa 0x2db4481847d08da))) (q (q (w 0x1e74087891b1c6e 0x2d646987f90fee 0x1b640878af916d9 0x1ed2422c2d50eba) (w 0x1d7436c88451c72 0xa0c1cc484585aa 0x6244e384050cde 0xa0e2c7842715ba)) (q (w 0x1405a82d5108a 0x242c3ae86d90bd6 0x174c3ac87490ea6 0xeac69986e2816b) (w 0x10043e0806d02aa 0x326c03c8a4916f2 0x28a405a8355000a 0x174c3ae875b1462))))))))) (q (q (q (q (q (q (q (q (w 0x15640a787f90776 0x26546bb40b5966a 0x14942e18474829f 0x2ef41ed8579074e) (w 0x87c015859886ab 0x2de43278245089e 0x206c03c8a49043f 0x78c28744018776)) (q (w 0x116445f8793096e 0x10043da83550886 0x1d7435083bb05aa 0x1d6c514875311a6) (w 0x142e987590e92 0xd5416a828286ab 0x242c3a4814f000a 0x1d743a987590db2))) (q (q (w 0x18942ac85eb0ba6 0x2cd42e88569016a 0x69a0a7cacd016b 0x28416f835b0566) (w 0x78c22e80c30192 0x1de43c580ab00f6 0xecc68e8ec9158a 0x170c23583a7075a)) (q (w 0x53c087891b08fa 0x20d42e885690f56 0x174c3ad8a291026 0x53e2ac8b35016a) (w 0x3a9a141c1b510bd 0xa0c0a742b38f72 0x1b643628e3b1152 0x2d441a85d30eba)))) (q (q (q (w 0x294a05ac559166a 0x33fc2dc414f88d6 0x163c3ac87491132 0x1e0c3ae43558ba6) (w 0x10164b187b48803 0x1c6a213c3410725 0x1ee43ec4599822a 0xe7c62946e382a2)) (q (w 0x328c1768eca8e37 0x2b642c289470c4a 0x43400a86b49133 0x226465182ed01fa) (w 0x16142c189470c4a 0xad46db42ed95b2 0x13ac1d986210e3a 0xe1c6fb8d1708f6))) (q (q (w 0x1ad4410889e8d6b 0x1b644ca88bd0fce 0x171c2e9875d0ea6 0xc0456083370b82) (w 0x2b1c1828e9b10ba 0x7ac105810f062a 0x173440787a91092 0x1ad611e80b50ab2)) (q (w 0x11dc10583151a41 0x337a44cc40510aa 0x271e3a989039216 0x17341768e191131) (w 0x226605a86b50ab2 0x16cc221825b0ead 0xe1c272861f0b1a 0x1b643a488bd0f2e))))) (q (q (q (q (w 0xcdc642875d0eb2 0x251c4958579164e 0x1e6c3da8ad90c4a 0x1d4c585825b8f3e) (w 0x1ad444c87a10ba6 0x2ad235ac5590b9a 0x8f442e87578776 0x234c4c348998a9e)) (q (w 0x18dc3dc8a889257 0xe5a4c3c68f0d26 0x261c11382cb054a 0x21a2152ca310db2) (w 0x2a946ea47cf8f9e 0x248c152862509ca 0x1f3c00287ff10d2 0x24ac4208d910252))) (q (q (w 0x8ec11e83bb1036 0x2654469875d1132 0x173458585d30ea6 0x1ad405a85d30ea6) (w 0x171c55342a58a9e 0x212c105891b062a 0xa9405a87ab0b9a 0x1ad673986e2816b)) (q (w 0x27f442f829b0256 0x251c2e6884b0ae6 0x21cc2f588a90c4a 0x8f444a88131142) (w 0x1d7451886c50db2 0xa0c05a82a50ba6 0x2d42e9875d0d8a 0x15c205ac559054a)))) (q (q (q (w 0x31c2141c36f0676 0x2bfc41f42a586ea 0x31dc3ea45738fb6 0x29c43208d1e8f9f) (w 0x1f3c0a880e701da 0x199e45e85730cce 0x7d43e7c2d51af1 0xcdc4a38305107e)) (q (w 0x1a8451886d90cce 0x174c3ac87490eba 0x2112333cd97196e 0x1902422c7b50c4a) (w 0x1e7244cc7b91512 0x1fdc2b94845908a 0x2d44228e2716d6 0x15ce2e9875d1462))) (q (q (w 0x28c4422cdd11055 0x1ad43ea492b81ca 0x1ad6002812b1166 0x544753811f1131) (w 0x218444c86aa930f 0x47c1a282cb000a 0xa0c2b883970252 0x1d7451886d902a2)) (q (w 0x30842fe42838ba6 0xc0a4ebc5c10b8e 0x2a262fe8a538a46 0x8f4419855f1bfd) (w 0x36ac6168e0c954b 0x160c2c285b50b1a 0x1f9c55285fd0af2 0x18bc16a85df0ed2)))))) (q (q (q (q (q (w 0x1fd440780b50ba2 0x1d643a4875d0d8a 0x8f4419855f0ba6 0x1c722dac23d10ba) (w 0xc540f5898d00fe 0x227c152885c8feb 0x1ea42e987530fd6 0x2b7c63185590fea)) (q (w 0x16d42b18ea31b96 0x2d428c823d101e 0x2d7c4eb82fe8b6b 0x1a417681628feb) (w 0x27f211ec0b5047a 0x1ffa4c6c3a1199e 0x1fdc41382d518fa 0x1b645448337131a))) (q (q (w 0x3b242ac85d30eba 0x171c236846b0766 0x246c176847d0b7e 0x199a4c6c519021e) (w 0x4ac002855913be 0x26342e883230f3a 0x275e2da823d016a 0x96c552c2d518f9)) (q (w 0x4ac552866684b7 0x1d7436c89d704b6 0x1417585590ba6 0x2d44c685d10646) (w 0x1fd419b85b5047a 0x8f44c685d10646 0x20aa12dc0b50b6a 0x96c2ac85d30802)))) (q (q (q (w 0x8446aa4401866e 0x20ac3e787a08ccf 0x7d42e9875d0d42 0x96c2008b5f0ab2) (w 0x16d411e898d0ba2 0x24ac3ce425b816a 0x335c2ac85d30eba 0x174c1ba875d0db2)) (q (w 0x2d44c685590ae6 0x16d411e825b01ca 0x2d411e898d0f42 0x24ac3ae44018b6a) (w 0x10045b585590ba6 0x16d212dc25b01ca 0x8bc734423d847a 0x11b423583a51d92))) (q (q (w 0x3a8c28c847708fa 0xc540878d970ac6 0x23a415a82568803 0x15ce134827500aa) (w 0xcdc2ac89df0f69 0x1b1451886b48f9f 0x1ad6642875d0db2 0x1ad41ba82a513d1)) (q (w 0xa6c1ad83370f9e 0x1ee40948c0c8d6b 0x1b645188c111d06 0x21844348c850eba) (w 0x9a435a87a10f82 0xcdc1a9835b13fa 0x82c28c85631b96 0x15cc1d04129800a))))) (q (q (q (q (w 0x2a22134c2e505c6 0x100423f88f70252 0x82c63182690fd6 0x158c7518dcb047a) (w 0x4a605a851904b6 0x15c41a2833b11f1 0x1d6436287491b7e 0x1e542e983750eba)) (q (w 0x8ec3d68559080a 0x3942978ea505d6 0x28c44c38c1084d3 0xa0c3ae83790db2) (w 0x21844348559190a 0x1413487a10f82 0x44c1d0803f045e 0x1fac09480e50206))) (q (q (w 0x15e46318dcb1d46 0x158c28c820b0a4e 0x2d412d823d0802 0x177c6d38afc8253) (w 0x174c3a982a5104e 0x4a43cd87ff0ab2 0x100428c820b1d36 0x2d42da825b047a)) (q (w 0x4a64ee883e816b 0x299211ec3751c99 0x1b5c51f425b950e 0xa0e1b7896684d3) (w 0xa9636786730dc5 0x21921b7cde51879 0x20aa200c8b906ea 0x5c22b9c83f06ea)))) (q (q (q (w 0x26ba2dac0650eee 0x173c45746b589ba 0x1f3e4a286068eef 0x313a3f5c1b102a1) (w 0x3b2423a47f59d92 0x136c26a87f48fff 0x163428c8d6091d3 0x215447586071096)) (q (w 0x312a47bc3730c4e 0x8744d7884b0c2a 0x1da41858119108e 0x21244728855061a) (w 0x1b3c46e890b11ee 0x23961a48373117a 0x23de36b8935143d 0x357c52f48f98726))) (q (q (w 0x85410e83071096 0x7d42ae823e9257 0x8fa4a2c5190a4e 0x212c2a982430042) (w 0x24ac59e8641128a 0x17bc2bc857d189a 0x234c3b189ff02e6 0x1b3c36886d311ba)) (q (w 0x242442382d50732 0x1447c837510aa 0xc6c414884d0baa 0xc643ee814b1366) (w 0x26cc4728349095e 0x52c2ea831b1052 0x46415c41738632 0x85403083110466))))))) (q (q (q (q (q (q (w 0x163428c85430a8a 0x242c4a18607096e 0xe4442586cf11ba 0x21541ba82d515c2) (w 0x5cc424862703b2 0x26cc1a488e50fba 0x52c3df88531052 0x5ce18c85d50636)) (q (w 0x2af215cc21717b5 0x2a6c30582bf0582 0x85452f85450b1a 0x22ec5df89bf0232) (w 0x229c28c862703b2 0x17542e7889d0fe2 0x1b3c46e8d431216 0x5cc3b082d50722))) (q (q (w 0x12dc2c68ad28583 0x46410a89af0a8a 0x189c45d8bbf137e 0x227445388910a32) (w 0x1b3c46e89050baa 0xb042e787610722 0xe4436788dd1a86 0xb060b9876105aa)) (q (w 0xb04472c5cf1079 0xd8a160c1730636 0xf3c2ea8173196a 0xb060b982c106ea) (w 0xd8e2718ca90a1d 0x11dc23180d71651 0x11ac28781c9039a 0xeb41b18ec909b2)))) (q (q (q (w 0xb0447f40d78766 0x15743cc42c182e6 0x24161b989a086c7 0x15142a180610465) (w 0xfcc1fa84628467 0x24ae28881db0a1a 0x61a4a2cddf0b6d 0x11ac23b84a5065a)) (q (w 0x14442f085fb0bc2 0x377c5de41879256 0x55437283e2894b 0x1d743ad8a311452) (w 0x7c40f985c88dcb 0x1fcc45e88689257 0x263626a8186930f 0x3a724d0c5cd111d))) (q (q (w 0x2fa4ebc4690b62 0xe8462749df832a 0x2a2626d8c8893d3 0x352a552c0791729) (w 0xf1c2a14ab58aa2 0x7c0a84abd8b42 0xf0c46c401f82aa 0xdd463a43c3844a)) (q (w 0x2c7400f86449583 0x1b3c36988dd14e6 0x6dc3428a828c8b 0x5540038041008a) (w 0x35a43398b39003e 0x10609584c31496 0x14fa0dbc4dd0841 0x141428382f30936))))) (q (q (q (q (w 0x17f42ef862e8843 0x15842a146858bfe 0x129c1f74ac58a32 0x2b7e14e830a95bb) (w 0x2be61d183a5091d 0xda41ba81b70df5 0xb5e22c82d6836f 0xbfa57ec4d9030d)) (q (w 0xbac19b834912a2 0x2c9e1a0861095ff 0x912594c5610a51 0x272616980771392) (w 0x2cd62a98c3906c5 0x2ce661e84c31275 0x2b825afc3c10b65 0x37f40a84b6d85aa))) (q (q (w 0x151a5cac0ef16f3 0x2ec25edc1ef03e6 0x211a608c4ed09ce 0x1e45bb4c21816a) (w 0x30e62c7871096ef 0x30ee0f981ef0a95 0x208a62fc5cf0e51 0x99417e4c638b9e)) (q (w 0xbf613881ed03e2 0x317e4f3882318be 0x95411c808705c1 0x7bc0f6801304ca) (w 0x5c62f423984d6 0x24aa12ac013001a 0x24ae2ef82e188d2 0xc6439485cf1046)))) (q (q (q (w 0x5c006801304aa 0x3400b86fe84ab 0xc6417e4c5f8026 0xbf62f585cf0ff6) (w 0x7b40f88319154d 0x163c71886c098e3 0x1bdc3888d4305aa 0x3400b8567155a)) (q (w 0x203c2a683750026 0x317c4138c250bba 0x7bc7128a5e98e7 0x39bc0c44c7784d6) (w 0x31dc388858f1a86 0x4c006801708aa 0x31de2ae882706ea 0x1d241218aa90a71))) (q (q (w 0x350c360869d0e62 0x334c388858f043a 0xb5463b880f0c52 0x317c41383750aba) (w 0x4c006831b0dee 0xbf44118c73002e 0x159c11c425584aa 0x207c29782398636)) (q (w 0xbf455d86f685fb 0x340098c5f06ea 0xd0c1c842fd802e 0x208c6a78cbc9553) (w 0xeec29c858d1552 0x237439887070d9e 0x202c6a186c10d86 0x1ca417e86fb04aa)))))) (q (q (q (q (q (w 0x154c10e881f18e2 0x4c006801705aa 0x2aa63118e4284ab 0x9541b48abb98c6) (w 0xbf437d852f04d6 0x1e6c40f8c710e52 0x956009800d002e 0x14bc12a82390fed)) (q (w 0x1bda11cc81f0f36 0x1154329425585aa 0x8e437f42fd8776 0x8e600b800d0026) (w 0x158452f892d1b89 0x8e440985cf1046 0x7bc40f8c710e52 0x5c3cd826b03e6))) (q (q (w 0x245211cc013001a 0x24560f981ef0026 0x208a631c4091b81 0x31ce05a8c718b96) (w 0x13744044c779016 0x7cc0f6852698fb 0x31ce63982389947 0x1bf42e687a30ff5)) (q (w 0x32a6009800d002e 0x32a2657c5830bf9 0x8e63cd823918e6 0x1e6e11283bf0a71) (w 0x1ca2639c42d07a1 0x7b43c04ca98b9a 0x172c662478183e6 0x10342b185a9083a)))) (q (q (q (w 0x1d240c485b30fee 0x3604642849b0eb2 0x1634402826b0946 0x4d266bc4550a9a) (w 0x6c40678481009e 0x55c31a80271482 0x1a844f5839702aa 0x1d3c3a386d91462)) (q (w 0x1e416a81891b92 0x335c40f85670dee 0x2014009800d002e 0x115411c854d0b1a) (w 0x6245e9874e804f 0x1fda027c07905aa 0x8e422a804f0ace 0x182209ac58d0a9a))) (q (q (w 0x23aa0d8c3b91442 0x2f72510c3750eda 0x126c4ae87fb062e 0x141419b881f081a) (w 0x24d41c98c85143e 0x1dac3b786d90eaa 0x1d242d988eb0ee2 0xdd440c88051442)) (q (w 0x11542c7804f0fee 0x1e62027c5510472 0x6c40274a219bde 0xdd42c78a210596) (w 0x1e042c5404f8aa2 0x1f841cb41b18a4e 0x18c23c0c2d51482 0x209c520c61f190e))))) (q (q (q (q (w 0xda425b858d0c06 0x321e495882697a7 0x3405a8cd78dfa 0x352266fc013002e) (w 0x339640c88051786 0xdac1d387af12cd 0x187c65180270a56 0x33944138cdf0c62)) (q (w 0xb441658579081a 0xda45e987990b66 0x206440281f303da 0x126c25b845509f6) (w 0x1d6c51484a31b02 0x15642e987590e92 0x4c00b800d10fa 0x17b45a68966804f))) (q (q (w 0x20644028d9f0956 0x1d643a4849b0ae2 0x1b641cb82cb05a2 0x55a5a6c5d30eba) (w 0x3946f5815104de 0x363c75387fb0606 0x340f886c70dea 0x206440281ed0026)) (q (w 0x321a137c3370472 0x30e44134bd3898a 0xed4495858d1876 0x9bc2568c631926) (w 0x208c05a86fd17a6 0x28a41cb82cb169a 0x1d6c24d86d91462 0x174c6c084a30eba)))) (q (q (q (w 0x3400b85590ae2 0x115440c88050026 0x2d3612a8a2084df 0x3400b804f0dfd) (w 0x380c388404f8026 0x1bfc09a812b122a 0x11fc2608827197a 0x8e4009800d002e)) (q (w 0x9bc40f8cd7096e 0x13c009800d002e 0x4c00b800d0e22 0xed43c086f6809f) (w 0x5c2a2854b0aca 0x7cc0f78013001a 0x15945a641358472 0x4c00680170a9a))) (q (q (w 0x2f6c4968a9a8f03 0x13c09a858d0f02 0x13e137881f04d6 0x1e04305892d104d) (w 0x1bf25a6c1350b1a 0x30c441388bf1256 0x234c4858b4d0e22 0x5c02785050e3e)) (q (w 0x207c22a8013001a 0x9541cb404f84de 0x4c0068017062e 0xc04089836484ab) (w 0x1fec12a8b4d97ba 0x99439586d9176a 0x207c13881ed03e2 0x956027882304de)))))))) (q (q (q (q (q (q (w 0x4c0f88be90601 0x31bc62f4bd383da 0x8e45da86cf11ba 0x25c25eec04f1046) (w 0x2f7437e89af14fa 0x12dc5da86d314e6 0x8e412a84550a0a 0x5c006804f1046)) (q (w 0x326c37b4a7d8026 0x1bfc18b880b176b 0x1fec5f48bd312e2 0x287c257855114fa) (w 0x13c411823904aa 0x207c0098017001a 0x183c54d404f84de 0x24545ed85d708d2))) (q (q (w 0x204c09a858d0f02 0x7c4137881f009e 0x175a027c26b03e6 0x7cc0f8808d0c1e) (w 0x2345ed8a9b08d2 0x204c2b0826b03e6 0x5c1ba86fe826b 0x9a12ac013001a)) (q (w 0x245209ac04f026a 0x9c40981350ac2 0x2ed437f4135809e 0x4c0068017062e) (w 0x7c413287fb169a 0x173c11c827103da 0x209c55488230aa2 0x13c1b480271b12)))) (q (q (q (w 0x9be13581350a5e 0x9c12a8abb104d 0x4d4297804f06d2 0xc5c5a6478184d6) (w 0x9c40f681f104ca 0x4d429783691552 0x209c3c087fb04d6 0x9e027802704aa)) (q (w 0x1cac3a78b150841 0x1e416a8b0f0dde 0x20141b980270dee 0x154411c84551032) (w 0x341378255026a 0x1bfc0278013002e 0x9e009800d002e 0x7cc0f682650361))) (q (q (w 0x1fec5f48302809f 0x6c61be8606826b 0x2e22132c58f180d 0xd2409a426f85aa) (w 0x392209ac3370686 0x5141e883fd160e 0x8e40a584df09b6 0x5164c68013002e)) (q (w 0x297c2a28cb51535 0x68428b42718ac2 0x7bc138437d901a 0x9c407826b03e6) (w 0x4c0f8813484d7 0x27fc31a413583da 0xe6437f86d3043a 0x8e4009800d002e))))) (q (q (q (q (w 0xb542a6826b0e22 0x4d402785670dee 0x4c00680171046 0x340417b8d5a809f) (w 0x18a415341358c52 0xc74013880f009e 0x309411c814b026a 0x13e013880f009e)) (q (w 0x203c4958355104d 0x153c05a86fd004e 0x5c006804f10fa 0x117428641358026) (w 0x313c4c68ec9028a 0x14bc09a82d90e76 0x2d437e8027101e 0x5c009804f10fa))) (q (q (w 0x6342de4135801a 0x1b3c369890b0eaa 0xb8441382550726 0x2d437e81ef1256) (w 0x5c006804f10fa 0xf1c2a341458026 0x313c4c68ae71d92 0x4d44098145066e)) (q (w 0x9c40781f303de 0x13c43e80b50dfa 0x4d60098017001a 0x4743208d850725) (w 0x1bfc021806f036e 0x1d7436c8a3102ae 0x20142ac8c85170e 0x21f405a86fd1032)))) (q (q (q (w 0x4c00b800d009e 0xc0c0728027101e 0x6c11c81ed03e2 0x6e00680170026) (w 0x3405a82e10df9 0x6c2f98013002e 0x4c027887d026a 0x21f4638800d002e)) (q (w 0x4c00b800d009e 0x9e16c83988037 0x21f463b8b2d0035 0x4c00b800d009e) (w 0x11602281528037 0x13c43e801b1951 0x3600b800d0026 0xd1c626401b93d2))) (q (q (w 0x34197404f9242 0x5161a18c74826b 0x151c2a182bb0b55 0x6de36f8718831b) (w 0x13e20f6c0970345 0xa3454e41ef862e 0x1a20f8cd290a56 0x76463641f3923a)) (q (w 0x136c578425589c6 0xaee26a8af084d7 0x1b8a170c5e515d1 0x61a1aac6d91462) (w 0x172c3d943fd8c4a 0x1fc04286fc8843 0x17ce3138cfc8b7b 0xc1436fc52108f1)))))) (q (q (q (q (q (w 0x117422f8b428e23 0x351c7088d568e33 0x4ac69784848e77 0x236a242c0f50c76) (w 0x1d5608c8e0b1846 0x1e0623e85210bb9 0x201642a89630632 0x474406c8990fb1)) (q (w 0x20661058854901f 0x1e0246dc52108f9 0xbee45c82fb05ea 0x9123c0c4bf0d8d) (w 0x12ac283491594da 0x2dd2226c44d1257 0x25c444949e980f2 0x163416a836294db))) (q (q (w 0x22a433c8c4b0e92 0x20fc03c8db902aa 0xbe44348a6d0256 0x29b642a88050f6a) (w 0xbfc2ee85c70e21 0x36e455688a894fb 0x3a1a54dc83f1172 0x1bec0728ceb096e)) (q (w 0x177423482110e22 0x21a254ec96b1126 0x20fc3da8a9d1536 0x201440c82fb14da) (w 0x2452536c8b910aa 0x15340958a9b80f2 0xd2436a89d0953b 0x44c12287d50d3a)))) (q (q (q (w 0x224c234871100f2 0x22ec16a8869153a 0x2a762a6883f184a 0x224c09582d51535) (w 0x15340fa86df08d2 0x7d454e82f910d2 0x1c642874a9b907e 0x6040e0828f119a)) (q (w 0x69c0d6847d01ae 0xd243f987d503aa 0xe5c4e883691102 0x1574122869d0daa) (w 0xbe451388bb05aa 0x227c54d80790bba 0x206441f82fb14da 0x209c42a88050f6a))) (q (q (w 0xf3a06bc8b903ea 0x17fc1e741819a02 0xdc109851f051a 0xbac2a085d70302) (w 0x69e072826e8303 0x1e40fa8a8704dd 0x20fc0c0889f0aba 0x69c4b841818f6a)) (q (w 0x1e42ae81811126 0x22e43da883f03ea 0x69e01d89a68303 0x70606584330181) (w 0x9be449875510d1 0x5b40328a6110d1 0x2ab445483bb04de 0x9be449883f034e))))) (q (q (q (q (w 0xbbc4c186d113a1 0x39408487d50682 0x9be0fa826f107e 0x11a42ee852108e9) (w 0xeec099426f84de 0xbbc067853716ce 0xd0c2ff88ba819f 0x16fc36f85d68267)) (q (w 0x3942e788bb0bf2 0xa3409981f505de 0x4ce17582130522 0x1a7417dc2d51a69) (w 0x22a410e81330d6e 0x4ce41f81f519a6 0x33e41f821d019d 0x1f5408481d10359))) (q (q (w 0x1fcc32180cf0682 0xc2c18784f5189a 0x1a5c4c188dd132a 0xb542a9823f0d32) (w 0x20fc10e814b1166 0x30407e86ca819f 0x215a27ac1d702d2 0x3b2469b851f89d2)) (q (w 0x59402a8e2b17de 0x38ac2d541658a32 0x1b543a483628a43 0x7443ea83410c7a) (w 0x13d43c982d30a42 0x16342ea883f02ca 0x157451041659896 0x148644084f585aa)))) (q (q (q (w 0x14843f98e0b02c9 0x22a46258c410b1a 0xa341478133019e 0x98c13b82870522) (w 0x20fc17581f50426 0x33e0d3826f10d2 0x227c31481a70265 0x60443483cf019e)) (q (w 0x130c17e40cf9172 0x22e468380ce8267 0x6060958b7882cb 0x69e2eb824f0bb5) (w 0x93e25f84450ca5 0x1ac1128e1f02a9 0x88c1b88312844b 0x1c540d3426f8256))) (q (q (w 0x5040a186fa84ef 0xec01b8478850f 0x15fc2db403b88d2 0x3174242853108a2) (w 0x23744698749061e 0x248416886cf0daa 0x22a470b8641189a 0x3bc07888bb00d2)) (w 0x22cc17785cf01d2 0x1ed448682eb1106 0x51f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,19949194611137382822494212),(6,163),(7,119860593524869),(10,119860593524871),(12,76473302829214214172934296),(13,118207298977924),(15,153933305790469),(17,12102523335812707876934),(19,21475328017),(22,846777897163235461),(25,98967322140813),(29,14429757573),(32,240186664193158335813529075737),(34,10330352335408188260359),(35,76473081297118850762317849),(39,14906410432164667056183),(42,1044962122310688903),(44,122607224676495),(45,126457663250575),(49,59847953106111429574983815),(52,1139537711398584407),(54,1261030437598470149),(57,2287612460463764455441),(69,578524555094182224912445523076310490021892),(70,9187550532977523703905),(88,6862963503626974257287),(90,16979533911),(92,6198822165229935296552),(103,9371702684900016455733),(107,1144005023518097460),(111,12081062043),(112,116010960257179),(122,1033125766064871882756),(131,55617266207344130883035289),(148,9371702650813008240680),(153,463924093771833366),(154,9798992004),(162,562984041973194774),(164,117658348609669),(167,140202430685341),(177,9372085527155850346583),(178,9371689167504064577589),(185,77682782190751096599945268),(188,4685936918815998140457),(192,463918594066161684),(195,1153060607929073883),(196,1657385142991847465),(198,9371990951566763475142),(207,62870636581021727692275848),(211,140754199847077),(216,1720444884026351671),(218,1396185709312139289),(219,3006815),(224,7637744768020833730696),(225,16913375373),(226,138551150149788),(243,421967749017621098016838501415330152333316),(244,15053034108739421585474),(245,99517144965267),(246,56825896815999337094086801),(247,136904701288617),(248,8338811121962176454804),(249,9335174024609922359383),(254,1315075283132653581),(255,1315079681179164676),(256,1315079681447600132),(260,176477455179807),(265,810742502202318980),(271,3657725124163509793078142807580692743651999752),(274,463900999866826759),(275,10846928735012546469894),(276,10847144907794660253702),(281,8781695141208057561256),(282,126455515512999),(283,126455112851590),(284,1335320),(286,572013783833567273),(288,732948758678933967724783665156),(293,9187550532977523703934),(295,436896997912920086),(298,8301967165713808564359),(301,3579060201953698324505),(302,111230362923486585471762501),(303,9334863232799689334808),(304,1806001728584532012),(306,572013784034836511),(308,1059708713483270558811305730077),(309,1013428127752904839),(311,3800421130838347210777),(312,9187519004481194148006),(313,13577272056596035665965),(314,102266259734690),(315,76775976785276715141955637),(316,1441321209106374676),(321,2576128490155799620174094440710188),(322,126034501461787381667758092),(323,9371914350785645805694),(327,419270082118700608030457161869159829897238),(329,8191075032089131950227),(336,10551960975468025602070),(338,8356615219942122087955563033051142),(339,17181909161),(341,9961593115210722435078),(342,1382790498151249048521751127997607798269591556),(344,105015844151461),(345,262463237855234218180017823750),(347,8781695141208057700527),(348,2150098843603716459575852614696964),(349,1013430327111729287),(350,101167217844371),(352,77682782190751096599945312),(355,175930383654953),(358,175924880678941),(359,23689920553),(363,911223011752837758627680165905),(368,140202900938930),(372,102266662445202),(374,140204712927385),(377,1657381843852976176),(381,1333122117302272036),(382,463924094242054166),(388,279253416688271382),(404,1076480171736342663),(405,633902378470203566485497168028),(407,89070240841860),(408,14899929286),(409,9445881521098660233422),(410,77075699505508196780597405),(421,11363433064927097757716),(423,307041168527758110209454997532),(426,8782545821618807166858455310057478),(432,1135011022027194523),(433,1657385142521823273),(435,210015244443679),(439,436896997979906079),(446,633901772974177020648606638229),(449,123323420585954960468361245),(452,12819210398),(453,1720444883556900943),(458,175926021685289),(461,1697914241036107814),(462,1687700),(463,262474421489161483201370275844),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(469,178125984538628),(476,24025817167),(480,33551491928950896100589612),(481,3837386685925652897799),(482,14462706768234515324934),(487,139654889193525),(488,126457663250566),(489,126458200121478),(495,1914090322020401200),(502,9445881507353287975057),(503,15053020595190753755202),(507,270242368672964628),(508,122060489285767),(509,202866808307799),(510,1148557008301703387),(512,139654620708927),(514,1143996227424518168),(519,131406002446487),(524,1794196),(528,138548666638360),(529,13209454081026391023695),(531,175926021627933),(533,1724939137671037008),(538,118211594543254),(542,188031454339142),(550,193522435891277),(562,15034097808),(563,140204713124028),(582,14966907031),(591,69825901232195),(592,138003609215111),(593,8120967260),(594,1445714860993806377),(614,1540281106178498585),(634,60479649595433),(635,9371954918370355814558),(636,136904701313193),(639,1585336894333091927),(645,210015244632119),(649,633900261816902501809832304760),(655,120410952949910),(666,1661888742619406374),(669,131407277514886),(670,216195324652494868),(671,2555846082063747991168796903096350),(693,14647106643980540108804),(694,37782953658532082238308398),(696,66527433310268),(697,139649251532840),(698,11437373169105750794247),(699,1657384043480219665),(704,1639378441399271468),(709,138554371571884),(715,14905541226990418763829),(716,6678405983749633261592),(719,13503584176538181550126),(724,131407076245678),(725,139654017433774),(727,1585326998728441905),(728,1761413),(730,55616233072508736563707913),(734,7895967656007152246870),(756,1144052860663316666),(761,1148554809277931677),(772,1720444883154100286),(774,9445881521098123239623),(775,9482775003198496850098),(776,69825498415135),(793,436899747228737567),(794,10920940892388331929625),(795,1769950938648330244),(796,1148548761762881695),(797,1787965337157812228),(798,175925887311889),(799,1751958533056086060),(800,1823994134176776196),(802,1012731970867714610003559235590),(803,7748447747163028619411),(804,127558516768901),(805,136904768397465),(806,53332488470545),(807,1333091880732508185),(808,1445714860993806384),(809,3579091736498750930966),(811,3318029),(813,3318031),(814,3350799),(816,3481873),(817,3514641),(818,3547409),(819,129757540163717),(820,3252501),(822,176473294159880),(823,37480722203628425615786028),(824,20871364656),(827,270242367599198216),(829,3514649),(830,62870046267194771252543621),(831,3318043),(832,270242368672964630),(833,3547421),(834,1139547061006106812),(835,3547423),(837,3252517),(840,3252519),(842,15089896044747857125382),(845,270242367599198228),(846,3481897),(848,3547433),(849,1769972931565568044),(850,14352044320389790793794),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,1842030525603495980),(855,307041169708493860410606764060),(857,1157565308677652533),(858,140202833797270),(861,3547445),(862,2548009),(863,3449143),(866,3547447),(867,14942340130748496445506),(868,67102393472023290447011975),(870,9408969982265559056532),(876,3547457),(877,3252549),(879,128107198849172),(880,3318085),(881,53174799168548895017744276937077080070),(882,933473892937211103989964414984),(884,1481744757793030224),(885,3481929),(886,1477237857079926792),(888,3318109),(889,3318111),(890,14610298737421724516418),(891,756685010740740136),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,80273342496822),(896,3837283093786361249800),(897,3449175),(899,3514711),(903,2515281262251981717995589676318748),(904,8597128597636841382036),(909,8376897640729629046573412863066116),(910,1008886589873487968),(915,62870636662092569238446216),(916,810728206269186100),(918,126458266828947),(919,3449191),(920,3481959),(925,465557787682868470582723969438175038078995),(926,59378191638545),(932,3481969),(933,8486502191235264528518),(936,4422080338314117699579800034803847),(939,4464580496829645774873),(943,3209981195945246973981),(944,138548934582325),(945,3416445),(946,1117012568181407864),(947,1720389),(948,170430141227039),(954,54500498020120385993879010974596907074),(955,16912310325),(956,815240603264663684),(957,463918594536169494),(960,1002763471934474052089535889474),(961,29058629673),(962,210560637919254),(966,10920940888539839766533),(972,1657385142991986736),(973,13208364209916567019527),(977,14429888665),(978,69824827285535),(983,1477237858758156356),(988,14942159953224739758086),(989,7674732831760427630725),(994,1148541615004549255),(998,207263780757535),(999,176480139984958),(1003,968389374981496855),(1004,14906410421715883900957),(1008,2695489),(1009,689133764974657566),(1013,10330604557878645956628),(1014,1387137825308483604),(1018,14631493838),(1020,140754468380829),(1022,83572547723273),(1023,14631452878),(1024,210021687222375),(1025,140754603188397),(1027,138554371571901),(1028,1148557009174143198),(1030,53174799168548895017744276937077047302),(1031,53174799168548895017744276937077088262),(1032,1265559328744988697),(1034,193520556802065),(1035,131406002446470),(1037,1540287703248216083),(1038,1396149423549374502),(1040,1612358492567167063),(1042,10330568524684251570196),(1047,1040455223410417811),(1052,262463237929012188374643032068),(1058,10330933333846187515924),(1063,725163659088871452),(1067,122060489285782),(1068,756688860038086696),(1073,11275468849),(1078,1035926876180766772),(1080,77078356174452272410304674),(1082,1035926878865449012),(1083,140754468806875),(1084,111230510583004267922563120),(1086,1116972980930379896),(1090,828761849185247365),(1094,9408979015306290380975),(1100,122414069709916001290829830),(1105,1477288986652958799),(1110,1396163717401862163),(1112,1286277),(1114,29058646057),(1118,175925887426591),(1119,188023401332823),(1120,139105000063037),(1121,194065480204308),(1122,1720444882952577055),(1123,6383316631413488566420),(1124,4685936913315822510097),(1125,1153060606855192724),(1126,108313439240333),(1127,130870057134768111030018056),(1128,1148536116574019782),(1129,3383639),(1130,170434436251703),(1131,31133308234813112372609032),(1132,31435871731111196889497625),(1133,15637717140),(1134,3383607),(1135,2287643984011888607240),(1136,154485544902678),(1137,279253415144636436),(1138,138549739823144),(1139,1720341),(1140,15101321431),(1141,210015244574782),(1142,1482899),(1143,98966516506685),(1144,1153061708313116883),(1145,539803820480350808250998997125),(1146,1540282755445891091),(1147,21542740060),(1148,53332488470588),(1149,188574767759422),(1150,1148541615004565708),(1151,16911876149),(1152,2056340),(1153,227057674805303),(1154,3209981193195327004680),(1155,140754603188460),(1156,140202162249881),(1157,3383679),(1159,4685968444013859700798),(1160,140204713124076),(1161,8707673920001390084148),(1162,31433842382078812268707848),(1163,14631420108),(1164,3416349),(1165,14094344345),(1166,136904701190297),(1167,76470978287233507569860753),(1168,1819630178432155703),(1169,86867257270295),(1170,194072325898302),(1171,572013784035213392),(1172,833250051756556328),(1173,1585335794821365837),(1174,140204713124072),(1175,6641503475754548494366),(1176,463924094107836438),(1177,436900847076171846),(1178,3514721),(1179,2892097),(1180,176478126587984),(1181,194070715285591),(1182,1724931989905834064),(1183,1013428127752511638),(1184,1153061709319864508),(1185,210015244501047),(1186,1445715960773869616),(1187,140204712927420),(1188,32989040074774),(1189,30239791300639),(1190,57429843203460139597349006),(1191,6825997952935096811548),(1192,84122639171612),(1193,38387453524886736060530736),(1194,999917328669024391),(1195,756688860037414952),(1196,176480139927614),(1197,6789108968389184987272),(1198,6490633543660572011995913402097710),(1199,1116976830227611700),(1200,1134991228737126452),(1201,1143998427991883828),(1202,17614238568165740544017971682778382365),(1203,262470492037476332793191841836),(1204,846777897163399315),(1205,103366442524819),(1206,896315842521899142),(1207,720662262310944904),(1208,1761428),(1209,1153060609606459549),(1210,9445872479810987868322),(1211,4685909895568966475798),(1212,6198831172421740118044),(1213,53332622688273),(1214,436900846270660656),(1215,7140200494150643926110192521371677),(1216,436900847076171798),(1217,3416373),(1218,1441203012210237461),(1219,1441291529339519036),(1220,1148557009912398008),(1221,725165861937872926),(1222,1153060607929049303),(1223,66527433293872),(1224,1153045214564442265),(1225,8301741982433502462088),(1226,3383655),(1227,1139532766213980314),(1228,9445881507353287975065),(1229,15237582615368918556697),(1230,6789217058628868120709),(1231,436900846740570134),(1232,136353803845685),(1233,117661570228358),(1234,980554901272097694702830632989),(1236,123708951290016),(1237,1212563),(1238,14094073989),(1239,14899929238),(1240,14430011540),(1241,1121498015665127448),(1242,1139514621251829917),(1243,138548666081304),(1244,210021687222327),(1245,69822679744550),(1246,1720525),(1247,170432825581606),(1248,175930383663135),(1249,69823015346214),(1250,127558516768877),(1251,207266465505335),(1252,3837202023496584298513),(1253,950367834143244420),(1254,154488296685655),(1255,62870046294216368882516103),(1256,21475328041),(1257,846764701547470995),(1258,1212549),(1259,968372886401384594),(1260,1761485),(1261,175930249445405),(1262,69825901346903),(1263,673467491848306707434458718216),(1264,10921215642752396894246),(1265,67707446749699107198189704),(1266,38387232159432809294143496),(1267,140204713124024),(1268,3579091732647842619414),(1269,3449161),(1270,3210012722240606617608),(1271,3837359667078345834504),(1272,3837359668177857462280),(1273,1153061709319880926),(1274,3137847),(1275,4685936918815998140441),(1276,194069641347094),(1277,1135034664614461636),(1278,1139514621721690274),(1279,3449129),(1280,572008833883758614),(1281,8080520668986331078804),(1282,53332622671913),(1283,9224371956382669463709),(1284,175930383720496),(1285,1139538264241840292),(1286,851279847053607069),(1287,64987511328579827870072894),(1288,572010484359217183),(1289,69825498578975),(1290,76774980683611986398986382),(1291,2810167),(1292,945865335302799494),(1293,23689936956),(1294,436900847075967036),(1295,23623114844),(1296,495453140125466672),(1297,1148555905367113890),(1298,3800421130838347161622),(1299,139104932921569),(1300,3514697),(1301,436875554885640197),(1302,31435023104310517017395208),(1303,436887649513685000),(1304,3547417),(1305,436899743067701256),(1306,153941761531912),(1307,23623114846),(1308,77077212197062438848536726),(1309,153941761531924),(1310,1540282755446136839),(1311,792313664997628419433094897693),(1312,9408956501156377116862),(1313,3837359667078345818120),(1314,127558515990565),(1315,1477237858892300356),(1316,99135754595085518851350553),(1317,227054990057503),(1318,4058770142156972343376),(1319,3984965147614998298672),(1320,1589827848435712068),(1321,8744644003431160627348),(1322,828761849185280148),(1323,9371909852130196578344),(1324,180871340654600),(1325,6567757048903082606739),(1326,6936696433977102311557),(1327,136904701427878),(1328,3800466166834620866568),(1329,92368640614409),(1330,436887649513578516),(1331,3579082725447514095624),(1332,1139538264241578148),(1333,1751936540138848260),(1335,1071983720074371111),(1336,1261038134985170951),(1337,3449113),(1338,572008835561480217),(1339,6936754982421794029713),(1340,279249566853939220),(1341,153941627314198),(1342,1121499673657778324),(1343,1134986279256465449),(1344,153945720954902),(1345,1396163716931960863),(1346,1153061709319880894),(1348,9445746393866841620625),(1349,153935184863237),(1350,631419243840446821342454792354),(1351,136904768299161),(1352,1013428127752904902),(1353,123709756727494),(1354,14430027926),(1355,8486502191234995634310),(1356,9445881521098324426911),(1359,1481743658012770352),(1360,6789217058628868055173),(1361,9150296695275450998807),(1362,194066553970710),(1363,828761849185206425),(1365,115458654150789),(1366,16711999672),(1367,846777897163571353),(1368,711622073814540342),(1369,111230510583013615382306833),(1370,1477237308465479748),(1371,13577299091390087168077),(1372,626450254497965287935378170004),(1374,9408884439714182652111),(1375,115461875736729),(1376,69823015346198),(1377,12101951378660031537177),(1378,136905171460294),(1379,1022418282630906004),(1380,118210654806169),(1381,1116971880478351369),(1382,126455917781094),(1383,3800421126440300650518),(1384,1135011021691650204),(1385,572017632124321840),(1386,4685936913316628004895),(1387,118211593429015),(1388,140204713017569),(1389,4685936917165053018153),(1390,1010196854899879905402200621122),(1391,1396149973036703791),(1392,572013781686124592),(1393,97318457376933),(1394,74962182484208473156288614),(1395,140754468806844),(1397,138548934582326),(1398,1135033560404377661),(1399,572010484828921878),(1400,122060220809351),(1401,1134993975838171159),(1402,138004548583588),(1403,9445872513896787853474),(1404,8191322731717166416004),(1405,1477237858892283912),(1406,1153060607929049247),(1407,6789217068524472606781),(1408,14647012062339038109700),(1409,1720444883154198590),(1410,15053020599039849799746),(1412,13154623641),(1413,1860056472072544343),(1414,1585320401323122719),(1416,175934544527408),(1417,626448742861052900785783971973),(1418,12987985065750416695304),(1419,1139531116677685405),(1420,7932901679850289528979),(1421,968373436358566035),(1422,1396149973036507155),(1423,4464580466589988847624),(1424,1585336894333083677),(1425,16845930644),(1426,77078171589914098054824056),(1427,572010482547023901),(1428,1121523315976470692),(1429,14094344349),(1430,14429888669),(1431,108313439338637),(1432,572014334193360934),(1433,210021687222334),(1434,33249260505569136455524390),(1435,14093884489946423025695),(1436,463924093772234783),(1437,9150589481488032718968),(1438,1396163716931960851),(1439,13503584176538181550119),(1440,711652309847171095),(1442,1657454962383061072),(1443,53199119357155448965939336),(1444,193520556802125),(1445,202317321011297),(1447,1396149973036556313),(1448,1153061709319487599),(1449,9445881522745309937823),(1450,176480139853886),(1451,968387732626989206),(1452,9150553421901131186296),(1453,210015244132399),(1454,1261126106317266952),(1455,61146678563865985865969347980081709100),(1456,14899929111),(1457,1139542110049312935),(1458,572010484828921881),(1460,9335115446478148223133),(1461,66523205148692),(1462,572013781686124585),(1463,3837283093786361233416),(1464,168797668150216573936684183442075429158916),(1465,9445872479811256221844),(1467,544992732268142614),(1468,463918592052871188),(1469,238052791263291),(1470,19949194611138482535448580),(1471,108312969494662),(1472,175930249535519),(1473,1585320401255981085),(1474,14429618245),(1475,544992731194376212),(1477,9297875169613139968124),(1478,118210654806173),(1479,140752589545632),(1480,188026622632023),(1481,1396146123605008409),(1482,3800421121490753363990),(1483,262470492037476332793191866409),(1484,981902380337037398),(1485,3837202016899514548232),(1486,31434100668027089981849608),(1487,1148548762098712766),(1488,25703202876),(1489,122060220711062),(1490,175930383761439),(1491,69825297104956),(1492,64983600163954495997550600),(1493,279256163923705876),(1494,227057674731575),(1495,12101532530699741241369),(1496,981897982156111924),(1497,227053312335894),(1499,3837283092686849622024),(1500,9445872496305608491160),(1501,1477290092405784584),(1502,1657384043480219689),(1503,170432825581590),(1504,3837386676580274069542),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,238048428613670),(1508,105785658223679725256687646),(1509,1761301),(1510,76775349875234927529214087),(1511,1148557009912430780),(1512,31433842382079911780335624),(1514,257520848090832956003411238920),(1515,123159329734855),(1516,1585335794821480477),(1519,1130504673687797908),(1520,463918594066292758),(1521,3579091732646768836616),(1522,70126220933327874010955926),(1523,1040449725516660871),(1524,99515802632220),(1525,176475777458198),(1526,227057674412054),(1527,8560329705973257404550),(1528,633901772974222058842762772532),(1529,3800308532600855928854),(1530,115461875736723),(1531,31435871618512959398289416),(1532,8523395679379461947524),(1533,69825901084720),(1534,716156463525953590),(1535,7564011834922329342097),(1536,9445881521099196719263),(1537,53198639737299335484866695),(1538,572017632124207135),(1540,7895918079571503816727),(1541,12987985065750416711748),(1542,153933305790471),(1543,170427993546777),(1544,9408843898519966613556),(1545,170431214968879),(1546,421967749342159459622661945971799740268548),(1547,1585320400517718047),(1548,140202431144134),(1549,9408961004756541432034),(1550,23690420328),(1551,77380661434362016549847199),(1552,1139528365549494324),(1554,139104932864184),(1555,140204444491960),(1556,846777897163423897),(1557,1035946125889290374),(1558,9408965504507206557855),(1559,828749752879423623),(1561,4058752123909836505136),(1562,828750302635262087),(1563,139104999669933),(1566,1585320400987488287),(1567,55616491367525793297211525),(1568,136905037242564),(1569,32987026718737),(1570,815243901531111464),(1571,262463237929061735117369688068),(1572,9408843898517549547550),(1573,136905171460193),(1574,1819512527802261548),(1575,1761476),(1576,1477237856945774609),(1577,227054990180374),(1578,4685968447862754230310),(1579,8227964015537009361036),(1580,563003285842878486),(1581,1261055727171264537),(1584,137454457340082),(1585,1477237858623922246),(1586,1720453),(1587,7268863942938726662278),(1588,10330568524685056909337),(1589,981897982155882520),(1590,67103020661321796974485639),(1591,1396163717401862169),(1593,126457864577158),(1594,34088887443478),(1596,8191322758109539254407),(1597,138553498476640),(1598,1148557009174143191),(1599,77380661294709194334920854),(1600,65894242622850078675615876),(1601,14094147737),(1602,3080313),(1604,9445746397715132317841),(1605,175926021529617),(1606,1612420065218322502),(1607,589328980125787105439928926342),(1608,119860593524790),(1610,846776247090618516),(1611,3468379737509561810964),(1612,1253509),(1614,5903647236803349586053),(1615,5903665252851260727429),(1616,14429692057),(1618,1697914238821498888),(1619,6198813155830516449320),(1621,16040902799),(1622,9445881514501254660255),(1623,139104999809212),(1624,140754468610253),(1625,8781690634858375987335),(1626,140204444549345),(1627,139100570427549),(1628,101167217803412),(1629,140754199847065),(1630,1148557009912447198),(1631,170978219360297),(1632,423386198426705951),(1633,237503035269182),(1634,7464233776522854857858349510787138),(1635,1148557009912316094),(1636,1720444883154165815),(1637,140754199945369),(1638,123323420671528301392281666),(1639,1040455772629491847),(1640,175930249289745),(1641,17181909223),(1642,1035886745147334704),(1644,118211594215559),(1645,16711614569),(1646,1396185707164459033),(1648,571990141716267030),(1649,140204444541153),(1651,69824827326495),(1652,175925551824927),(1653,14899929223),(1654,6641530511650326749316),(1655,15235317908),(1656,468427693735067656),(1657,8523395679382683246727),(1658,8560329705975069728903),(1659,8744680027829260558468),(1660,9408970018003512787175),(1661,1261055726500126728),(1664,140754468937876),(1665,153933305790481),(1666,16711614633),(1667,16711491737),(1668,193520556818509),(1669,252559716987521837668862312452),(1670,3210012722241009295368),(1671,24093073512),(1672,1134986279256858705),(1673,38387453524888386267496496),(1674,188031454339094),(1675,1008926177124515936),(1676,163286000001062),(1677,26296165957179614920155153),(1678,1139538264241643693),(1680,950360688592978068),(1681,28253823080),(1682,25233924137),(1683,140754468831411),(1684,1067448230181314708),(1685,103915929854108),(1686,8560329705974398263431),(1687,119687567288493311217205314),(1688,115461875736709),(1689,15089828501747556081668),(1692,1135026966690889852),(1693,1071984270166999175),(1694,175926021685293),(1695,1035947774888738918),(1696,11474343214599618478088),(1697,1396172513494884393),(1698,126458737123534),(1700,1819524075560099884),(1702,175930249560109),(1704,738671712145571973),(1705,6051239202691822452869),(1707,1540282755446136851),(1708,10920940892388331929617),(1709,1153060609539711164),(1710,27649646686),(1713,1657385142991847469),(1714,828750302635261975),(1715,1842030525804879918),(1717,3837202016899514548249),(1718,1396185710385881129),(1719,2535563670948496279326199804018734),(1720,309517049676330112222436499502),(1721,981897982156013608),(1722,1319612968828518444),(1724,10920940892388331913241),(1725,311994441502579288907440308268),(1726,631424380963437869832120541304),(1727,15436415081),(1728,8120967262),(1729,13577299091389214728261),(1731,69825901371486),(1732,69825901371479),(1733,4685968442362444570646),(1734,1148522919883980959),(1735,1819512527668027438),(1737,756690507694317608),(1738,188022327271431),(1740,42540468493656437207782447438632296568),(1741,633902377326244210292368334998),(1742,6789163015433339699345),(1744,68010121075103512023670824),(1745,53199193144132843315757192),(1746,284510456374389121731173684360022534103182),(1747,1148557008704381135),(1748,9445872513896116764834),(1750,13577290084191503253551),(1751,110628150043578852197384247),(1752,10847144917140509089798),(1753,436899747228540953),(1754,6641507992001781465140),(1756,463918594066292761),(1757,8523224517304988532871),(1758,8302039248048468779060),(1761,14906410421715883859997),(1763,76170886807767536089759877),(1764,4058752123909970722864),(1765,1139538264241578153),(1766,9150301217023463555192),(1767,9150598490336890331256),(1768,1261055728110739476),(1769,9150598493085333971064),(1771,9408956492908697215096),(1772,1153060604506030237),(1773,9297920205609078169724),(1774,9298203972521199763620),(1776,1044962122310926447),(1777,193520556679197),(1779,463924093772226582),(1780,1612345848115945519),(1782,1661885441667964945),(1784,153933305774097),(1785,34086538362897),(1786,21475344431),(1787,1148555357825917087),(1788,77078171661973341225738360),(1789,8120664105),(1792,9408956494009484279928),(1794,1261021641035644935),(1795,1657454961980350505),(1796,631424986385772032009985843350),(1799,436899746759016496),(1801,837766848812695697),(1802,21475328045),(1805,55616491349509745386070151),(1806,1720444883556876319),(1808,11363464594521126412293),(1809,12101532540045724098568),(1812,9445872513895646904477),(1813,8818584112557280452758),(1814,1153061709319626942),(1815,72241878051680067519840390),(1816,1914090321752105008),(1817,14906410455804167028776),(1818,8560329705973257265287),(1822,9371990951566763212966),(1824,810742502202318983),(1825,9445881522747927412910),(1826,262463237855265752722788368388),(1828,140754468946125),(1829,77077249176143169047486504),(1832,1121466133653495862),(1835,1261055727171215367),(1836,3579091732647842619412),(1837,1153045213624901785),(1838,860291444757594268),(1839,111225861345967199717154864),(1840,1819630178432172085),(1842,9335174021313266442393),(1843,436900846270644272),(1845,140204444541135),(1846,188570405363750),(1848,391847256133074969),(1850,127254679916888010556358663),(1851,11843201538727361036295),(1852,224857241894961),(1854,1153045214363123871),(1856,423386195406520339),(1857,1819630179841818684),(1858,1286291),(1859,436900843653111828),(1860,15571107973),(1862,139650057355385),(1864,1819630179841818677),(1866,846764701413154949),(1867,67103020796430335752716433),(1868,68009715161141307633746065),(1869,139103389196452),(1872,45199228305374108293393177623478206470),(1873,127558852354181),(1875,1819512527667970077),(1881,6641535013599545688116),(1886,12617964789824101752839),(1887,391846156621307929),(1888,136904701165639),(1889,139104932913377),(1892,14631420101),(1895,51682885181447),(1896,1139532766213562525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a42ba86411241 0x1b440a88155003e 0x1ae44c188dd0cf6 0x224c147c28f0d62) (w 0x220c4598119050e 0x4ac14742918f6a 0xa3e3da88831166 0xc4e27784e90ffd)) (q (w 0x224c228c469135e 0x9dc0fa8291051e 0x33c106886902ca 0x3b2213bc8b901ae) (w 0x26bc58b847509de 0x3912147c469050e 0x2de413780e901e2 0x22a409583bb044a))) (q (q (w 0x1f54147889300d2 0x9dc1a183411176 0x220c459820d10d2 0x5943da80cf05d6) (w 0x4cc454426f81ae 0x1ed4175812500d2 0xf6a13bc629113e 0x28c44f5815115ae)) (q (w 0x1154282872b0e46 0xe9c4b880e50aa2 0x297a147c46908ea 0x12dc14788a9079a) (w 0x3a1437d8ceb19b2 0x9dc44984690076 0x69c3da8629113e 0x1fcc0b280cf1172)))) (q (q (q (w 0x1b444c340cf879e 0x7d41a082ef1306 0x33c3ea87b501de 0x33e06b816504de) (w 0x394105883f16d6 0x35e06787b51d1a 0x33c06b85cd12c5 0x150c21d848e81af)) (q (w 0x69e2e588ba82cb 0x9be21b843b0929 0x55206bc0d712e1 0x1b9213bc06b0096) (w 0x38d45f7428f80f2 0x10ee1e38a908523 0x121606a80db0345 0x17ba290c46d17e9))) (q (q (w 0x69a1a6c34d0afa 0x33c06b8893016a 0x35e0e88292819f 0x6960d283610359) (w 0x2ca20d3c4d510ad 0x13a476442938a32 0x150608487d486c3 0x15d61a08c830fa9)) (q (w 0x84a125c5190495 0x309c44e457f918e 0x309445d45f993ce 0x122a321c5f9113e) (w 0x134441e821d1cda 0x229a34cc3bb025e 0x350c45346b9955a 0xe3c36788dd155a))))) (q (q (q (q (w 0xdd43b082d3071f 0x5bc08c89488d97 0x30bc0f1807b0fe2 0x341441e86cb0f22) (w 0x258408486f90ec2 0x190c61280fd021a 0xb541c746cb89f6 0x11dc01889ca871f)) (q (w 0x77c5848c3502e2 0x20f43b0838e8e2b 0x1b2c1ba8d050e2a 0x309441184fb0c86) (w 0x2a9a1c7cc2510ce 0x177423b85c711b6 0xe3c42989610c87 0x106c296438f984a))) (q (q (w 0x1f7220dc0a1165e 0x12dc26489af0282 0x21544208375121e 0x211c696892d0e52) (w 0x146475180690b1a 0x20a4428884b1896 0x11542ae85590aa2 0x1274764452d8a9a)) (q (w 0x35406c843518c2 0x1ca4627847708d2 0x3a8c28c84691a5a 0x12bc4a884768d97) (w 0x1d561d6847c8e33 0x1442402c37515c1 0xb54402885509ca 0x2066669884b03b2)))) (q (q (q (w 0x2062440cdbd0a21 0x24a42f588ef02e6 0x39f45f848198ba2 0x231e0ec86291cca) (w 0x206408487551101 0x214c0a589b303b2 0x35d41004819918e 0x8413f8c13067a)) (q (w 0x1d8c121823f0bde 0x1d3c3a286c50d42 0x154c10e82d5177a 0x1a246f4863e84ff) (w 0x90c11f80210402 0x1d3c3a186a1132a 0x1d162a9821d05aa 0x220622f845d1761))) (q (q (w 0x8fc34f8663017d 0x3a82047c201011e 0x23743318d4306e6 0x90c00086970d3e) (w 0x22043bf8077011e 0x18fc32c86550d12 0x16442c984990d46 0xcf43a281890782)) (q (w 0x87416a884d1086 0x18f2047c4430aa6 0x1dc121869d0daa 0x135c288465585aa) (w 0x215432a877f1102 0x15ec2be808f100a 0x63c426844304fe 0x212c2a9821d05aa)))))) (q (q (q (q (q (w 0x77c4208e5b19a6 0x17b46d6863e811f 0x23bc100808f0d12 0xe446a68021067a) (w 0x1d243678243047e 0x213436088dd0d3a 0x334c4258841043a 0x32ec41482d50a9a)) (q (w 0x14ec1e48332811f 0x124424a85bf11e2 0xc44423811909ba 0x8741b9808f1506) (w 0x212c4208cbb1052 0x20643ee408f99a6 0x2fea047cc27011e 0xb54047885506ea))) (q (q (w 0x212c4208cbb1052 0x2b5442a408f99a6 0x356c17687dd066e 0x334c4258847118e) (w 0x20a404782d510a6 0x31cc24a42019976 0x8fe26d89550a2a 0x17fc48983371009)) (q (w 0x9fe4298bb10b06 0x14340ae842d0929 0x2792176c4db171e 0x78c42a877f00ee) (w 0x212c137823f18fa 0x1dc6a0423f85aa 0x2a241b9877f0622 0x46409e815d0fba)))) (q (q (q (w 0x8044c6827f047e 0x23c42982d5071e 0x20a410e85d10a9a 0x334c42588411976) (w 0x24a4682408f8bae 0x1dc43628d6d1052 0x21542e8837511d6 0x806420808f0c4e)) (q (w 0x26436c8b110359 0x5a44a180890ee2 0x6c5fc80f9096e 0x7c40d2423f86ea) (w 0x41404dc09b0762 0x1fec0d38bb1047e 0x77c41482d50a32 0x7c61f988f2820b))) (q (q (w 0xd429388070359 0x6c0f889fb16fe 0x41409e813902b2 0x215467a8bef078e) (w 0x158428c891d0c4e 0x5cc0ef814b1366 0x18a4100884b155a 0x98c1194105811e)) (q (w 0x268c29384370b16 0xa4402f89fb16fe 0x146404d800b0a32 0x70c40384848017) (w 0x15fc1498527082e 0x17c005872901b6 0x146448e829102b2 0x2ab40b981df0ac2))))) (q (q (q (q (w 0x23c31482011096 0x26a44d1400b820a 0x24744b7805517de 0x5cc0ef85610a32) (w 0x18a4100884b155a 0x2e0058105011e 0x23e09f81390e51 0x158428c840f0521)) (q (w 0x2c424808f1896 0x36e4d6809b923a 0x11a414888170119 0x2c42480db0b86) (w 0x158404d8009123a 0x1f745a98a848137 0x115459a8b390b1a 0x24a4436821d05aa))) (q (q (w 0x174400585db1092 0x188c669884b0ff6 0xa9c41440db90a6 0x36c3cf884b1b72) (w 0x36e429862319a6 0x38b4082c4e70ffd 0x11a44298623198e 0xe5c2bc84a482b3)) (q (w 0x212419584551282 0xc7400589091942 0x20a40ac836905aa 0x175c2a685610ace) (w 0x56642986230bb6 0x21040ac80db108d 0x56609e87dc81b7 0x1b3a0b9c7cf072d)))) (q (q (q (w 0x319400d41f1975a 0x8fe63287288403 0x174449489f70f3d 0x2ab4425426f8476) (w 0x9fe06d88551b12 0x103e06d8d8910a9 0x1574242c2d51a25 0x52c2c689b306ea)) (q (w 0x103c42580691896 0x36c42a84c11052 0x212a207c27f10a6 0x103c0f9884104de) (w 0x36c42a885304fe 0x50463283a283e7 0x2bc44d7848f0fba 0x1fec48784b70992))) (q (q (w 0x211c23480db10aa 0x26ba137c45503e6 0x56625b84c902b2 0x36c42a887504dd) (w 0xdd4420427f8a5e 0x36c42a827f081f 0x1c94581897e84ff 0x1b9c37586d91216)) (q (w 0x283c1da83db0dde 0x9bc2ca8c4f074e 0x11a4296884106ea 0x215442688430296) (w 0x7cc423885301b6 0x24743cf87bf08aa 0xd3a137c27f1096 0xe4c40e82d10596))))))) (q (q (q (q (q (q (w 0x129636c86c5072e 0x7c08c86cb17f1 0x9dc1658d0b003a 0x28c42528397163a) (w 0x210c3fd86d90d8a 0x24743cf823b109a 0x7cc423826f031e 0x212c42083750aca)) (q (w 0x9fe06d885504fe 0x11a47428ceb0401 0x50c0a08af88403 0x12dc10044a597f2) (w 0x9bc13f872b0a0a 0x80622a81f3108e 0x1c02137cd0b1039 0x26bc2478119076a))) (q (q (w 0x2b5c4f8427f88d2 0x14b613f84b713d2 0x11a403c855d08aa 0x211c10088290a77) (w 0x2408b457f83e6 0x1956632808e8bff 0x15fc3cf865988d2 0x1212331c1f3108e)) (q (w 0x21543ee837b10ea 0x20a4425855701b6 0x8744e142018402 0xf341b08200890b) (w 0x11d463280fd0e52 0x26bc249843512e2 0x215423481590cc6 0x211c2bf879f01b6)))) (q (q (q (w 0x1d345a240db83e6 0x175c2b3831c82b3 0x214c3148c2503e7 0x36e06d88490016) (w 0x7ca100ccd31095 0x11645db41f38016 0x198e2e588528aff 0x1e44f484b704fd)) (q (w 0x13bc1b0427f8aba 0x9fe22a827e86c3 0x68a331cc210cc5 0x12742e441a382fe) (w 0x1a7e06a80d90922 0x1b2e28c846908ee 0x36d23a2c8c30a0d 0x69c15d847718ca))) (q (q (w 0x1d36234843b0ffe 0x17242d5826d05d1 0xf3424e8c110a96 0xfcc2348cd915e2) (w 0x146423486cb047e 0xf340478492847f 0x1ffa047c729022e 0x1e7a08bc469047e)) (q (w 0x115432a882913d2 0x123c0b284b70ac6 0x45c21a83c70232 0x1464234874d1092) (w 0x8fe7648478822f 0x12422a5c6cb1d91 0x4645d146559822 0x30641fc83d08e53))))) (q (q (q (q (w 0x1bc035863a87a3 0x1f3e60e850687f3 0x2ec240bc5671051 0x1412277c4e909de) (w 0xfc427b48198992 0x14642b18d2c89ef 0x231e1c0890e9187 0x206246dc63b1349)) (q (w 0x43455548f388aa 0x244e1d989b0921b 0x11a424884350209 0x360442441058cb2) (w 0x11d476484b709aa 0x21d4299491d88d2 0x343c08b884b0ab2 0x196448e8495076a))) (q (q (w 0x10d408288550ab2 0x264a082c65908d2 0x341c41441178212 0x5d41e08189123b) (w 0x1d240cc834d02ee 0x1c8439286830ec6 0x154422a85030e56 0x3f404783491096)) (q (w 0x39408689510212 0x24bc32a83ff08ee 0x12dc23f884310aa 0x11a438c8659135e) (w 0x214406d800b1092 0x8f4100408f820a 0x18b42ed88411252 0x19644d784b70bd6)))) (q (q (q (w 0x36c04786010016 0x176a047c10510a2 0x9fc40b410583e6 0x464047879f0bae) (w 0x5d60828849135e 0x5d425b8d870401 0x18b20bac1051092 0x18042f581750e9a)) (q (w 0x1e14285417781b6 0x26bc08c884106ea 0x1ffa0bbc17710ea 0x5dc0f9c4d509b6) (w 0x17ac30084690c5a 0x3aca0bac17501b6 0x3541d141778222 0x8061988ceb135e))) (q (q (w 0x2ec20c1c1831631 0x125425083c9140e 0x23cc3ee84ef0286 0x27644b8846902ee) (w 0x15642e9875b126a 0x17fa13fc17510a2 0x2d845c343a38022 0x214407285590f3e)) (q (w 0xf06047897102ea 0x1f7408d806f11b5 0x10c1e084b709de 0x9fc3df8b8702ae) (w 0x1d743ad8a31126a 0x1e7c42688430ba6 0x5d44288559011e 0x10e4ec897101ca)))))) (q (q (q (q (q (w 0xf0426a84db1761 0x10e4ec80431092 0x2692047c27b072d 0x17941994175978a) (w 0x11a44de8c1084ff 0x35ba1e0c04310aa 0x2e041cb839906ee 0x2bdc15f89f28793)) (q (w 0x25c215fc5df0c3a 0x12862348c650402 0x143a1e0c7fb0782 0x111460b44ef83c2) (w 0x19561fc86f48bff 0x28232cc3751915 0x28606280c903ba 0x1c6628c85631b95))) (q (q (w 0x1d3641e831b0f65 0x219a3c2c37310cd 0x1fee36788dd0ed2 0x205e08d81211071) (w 0x46e08d81210c75 0x4861bb836d0c7d 0x12c231fc75f1121 0xc0a1f4c4b507d2)) (q (w 0xa5418144b18206 0xe8225ac20f0a4e 0x4d241cc5290c92 0x349241cc8390422) (w 0x21d603c855f194a 0x20f2336c66d13a1 0xc0a46dc0b50b96 0x236c41846df8dbe)))) (q (q (q (w 0xdec2688ad291e7 0x1684170801489a3 0x24be2e788b685c3 0xa4a292cec90a49) (w 0x1464764852519ee 0x40c2cc49418ac2 0x3f4086887c8b33 0x1b472b863a92ab)) (q (w 0x92e2b0824a92c3 0x4d24b1c13b1c35 0xc1410882ff05ca 0x3dc022831092df) (w 0x1163348b010c76 0x19a61868db1061d 0x3a8a4c3c17f0395 0x135c1fe49938ac6))) (q (q (w 0x5de089817687fb 0x16620c1c2e70305 0x77452e4599821e 0x26a60ed8e98934f) (w 0x356a4d6c6291a01 0x11bc15d49bd8c52 0x11be0888d528577 0x29220b2c3c702c9)) (q (w 0x154441049c38aae 0x272e0068d9a9043 0x9c24fbc5511615 0x177c65742718a32) (w 0x93e1db824e940f 0x1c3a039c2d300e5 0xdfc56f470f8806 0x10ce2198da4941f))))) (q (q (q (q (w 0x892524c0750afd 0xcac0e24225824e 0xb5e11d82d6838b 0x6b2195c55b1079) (w 0xce01981a5051a 0x29760e18d290349 0x231a536c26315a1 0x173c45348c78992)) (q (w 0x2a26192830c950f 0x2a4618c810f0c85 0x142a54dc4dd15e1 0x2b3254ec3751742) (w 0x2aa605a8889165a 0x2292555c3f90d4d 0xcdc6734aa99552 0x13642fd88a90fd2))) (q (q (w 0x144469f85e107fa 0x2d44528629171e 0x6844de43fd9112 0x32c41fe89ad1577) (w 0x222405a88a50c52 0xff455d851687fb 0x222405a88a50c52 0x222405a88a5135a)) (q (w 0x34fc658837c87fb 0x313c250897109b6 0xff4314898d1026 0xdec5aa8ba486fb) (w 0xdf61be8aa887fb 0x17f2409ccef0a51 0x2a9450f4aa9936a 0x2aee05a883c954b)))) (q (q (q (w 0x2b3625c84bf0d5d 0x229a568cccb01b5 0x104c208823d1882 0x12dc2728d391176) (w 0x76473e8511171e 0xe3c0a5874d10ce 0x1f4c234863e847b 0x104453f8b0908ea)) (q (w 0x1d844a4463f88be 0x11dc448810915e6 0x2e3c69c846b09aa 0xe3c18c88530a22) (w 0x224256ac7f110ce 0x1f4c4d787911a36 0x77c0ae81e30a12 0x219c3f8863f15aa))) (q (q (w 0xc64429814b0e9a 0x137c3f84509871e 0x18fe0da8cdd1122 0x4ac36187071a29) (w 0x34e231fc7b30c7e 0x135626a84db13b2 0x137426dc8230941 0x24fe49f87f093b3)) (q (w 0x142a3bdc3750ef5 0x20f256ac7310eda 0x78c6ce4ad79a0a 0x135626a84da95bf) (w 0x2a0226dc2d91411 0x117c22e8d3908d6 0x31d43b081e10a1e 0x1d34095831710a6)))))))) (q (q (q (q (q (q (q (w 0x2b5c43384d51122 0x1b3c26d8791107a 0x6d4361867b11ba 0x1354448831b0c7e) (w 0x2b5c3a6886706ea 0x1d43c841b5907a 0x19ec2888cfb03c2 0x2d3c66086c3096e)) (q (w 0x1f4c2f987f106e6 0x159445383bb172a 0x6d445d86270bae 0x1d34095831710a6) (w 0x2b5c43384d51122 0x1e468641b5907a 0x29fc3af44d586e6 0x145c26dc7d303c6))) (q (q (w 0x1ecc56885091cb6 0x189c27287f109aa 0xed456244d5836a 0x1dc4305858d0916) (w 0xdd43b488fb0d8a 0x1fc45798699114e 0xdd425b81b50476 0x145a245c4d51176)) (q (w 0x2c24160863f847a 0x138c69c838f075a 0x13ec24581d909b2 0x4ac03c89ec8917) (w 0xdd424587b309b3 0x122e0da84d51176 0x6d426ac37509b1 0x338c45d44d98f66)))) (q (q (q (w 0x1ecc6dc88a709b2 0xc641c744d9836a 0x36e435c44d989b2 0x1a644c887f08d73) (w 0x13ec1608cd3114e 0xdd424581b50476 0x175452e85268d33 0x11dc01985110b86)) (q (w 0xc6434c81df0212 0x122e24581b50476 0x122c26cc4d90639 0x1eca245c1b50476) (w 0x6d4245838f0d72 0x8f611e89988917 0x1a6611e85090a2d 0x1fc434c81df09b5))) (q (q (w 0x2b440da823d10ce 0x219a11ec9d91122 0x76431f44db8916 0x22ec26d88908c7f) (w 0x58428b423d847a 0xe3c31f850912e2 0x874598423d847a 0x170c29344db8aa6)) (q (w 0x42423b8a5d0066 0xc6416085d503be 0x8ec27d823d071e 0x48c49f423d836a) (w 0x2fb411e87b30232 0x224423483970d9e 0xdd40da82d50916 0x17e426c8890871f))))) (q (q (q (q (w 0x13ec1c788bb13b2 0x6d611e81b50476 0x8f632786bd0621 0x376a0dac1b510cd) (w 0x7640b8438f857a 0x136610888528917 0x18f43c881d702e1 0x20f426c8305066e)) (q (w 0x42c175875d0db2 0x1e4419b863c8217 0x20f40858081005a 0x2fba016c75d0db2) (w 0x2e2c0b7410b9346 0x1dc3c881d7133a 0x136618c8a2f00ca 0x13ae2f284eb0c39))) (q (q (w 0x246a284cd89114d 0x1fc45c588850b8e 0x376c0b681190266 0x227427c88a7057a) (w 0x28fa31fc315036a 0x1d74327c4ad0db2 0x174c3e784bf0972 0xe5a34cc4551b02)) (q (w 0xb6443383730ff6 0x1e446ed848b0fe2 0x122e18a8adf057a 0x122c44e869910cd) (w 0x22dc43f88af0ab2 0x9d2245c63f0fa6 0x25ac52a832d14da 0xcb623682e50c8e)))) (q (q (q (w 0x5c461a8aa10ef1 0x277c3e7463f9046 0x1b6433282d30c7a 0x1ec3ae87911a22) (w 0x20f419586f90ba6 0x208c3e9848b065a 0x2c54566432d80ca 0x22bc68885050f9e)) (q (w 0x1d6c49a8a2910fe 0x15c234cc32b0ba6 0xcdc0be87f10f0a 0x1be423689690c8e) (w 0x194195869900f6 0x376a196c32d031e 0x1be2196c32d03d6 0x1be234cc08100f6))) (q (q (w 0x174a35cc13f0272 0xcdc53e88b70656 0x23743678753117a 0x63c24583730622) (w 0xcac3e685d28d7b 0x2ab43c2c8b70ec3 0x46435e821d114e 0x122c41e8b8b0fe2)) (q (w 0x219c0c786b91122 0x1af418c87848d7b 0x1fc435c88910916 0x1af60c788671716) (w 0x78c0b4807b0ef1 0xdcc3fd8c8b0f22 0x1e16433883d1046 0x73405184590179)))))) (q (q (q (q (q (w 0xda41ba88bb09ca 0x348c32f86d31916 0x7640b4806505aa 0xc6445b832b021e) (w 0x28e4338315107a 0x363419b820f0605 0x14541b4862b0722 0x3b2422e84e31352)) (q (w 0xb942908647030a 0x28c3c8869908da 0x208c16a8d230da6 0x5a418a832b107a) (w 0x43c18c88b703b2 0x14564ea8b8a8147 0x18aa051c10f0146 0x143c28b87790f8a))) (q (q (w 0x43c41183f113aa 0x11ac48d46478632 0x1f3608787548cbf 0x1fc43c883731391) (w 0x18fc12a81e310ce 0x2dfc19b883d0656 0x2a9c557848b03ea 0x6d445b88230e2a)) (q (w 0x23b432f87cd1a72 0x246c2e3810f08fa 0x1e120f1c7a31122 0x1e8c448810f0d7a) (w 0x78c05187f1062a 0x1e4422e86468c7f 0x1f4c0ef87fb1916 0x197c3e68d390c7e)))) (q (q (q (w 0xc5441e87a31122 0x219c05187f106e6 0x11f41d9889d03c6 0x8745e040a3821e) (w 0xc541c7817083c7 0xdcc2b8438f821e 0x2ab445b832b0c7f 0x130c1d388d7114e)) (q (w 0x2e2c44885210fe2 0xcdc35c86f910ce 0x30a408c80651542 0x43c0b58c3502e2) (w 0x191e1c7883d0146 0x1d8437cc7a31121 0x22dc1c788670f0b 0x14523e6c6470632))) (q (q (w 0x14563e687f1021e 0x109424d81950d5d 0xf8c28380bf162a 0x3444169863d0a0a) (w 0x1944d586990f22 0x28a449a851502d2 0x1d743ad86d90cca 0x43c43f88af1a4a)) (q (w 0x22dc19580a3107a 0x6561c786470632 0x1fc418c8785116d 0xcdc4b58698871f) (w 0x145664583930f22 0x14543678a4b0df1 0x5b441e87f106e6 0x5b21c7c10f071e))))) (q (q (q (q (w 0x43c18a82bd1bb6 0xaf41c78866857b 0x4fc19b8c66857b 0x2fac44883931592) (w 0xdcc08c810f0ec2 0x1e441698308871f 0x1f4c45381dd043a 0x1e8c0a486bd155a)) (q (w 0x43c1b9838f116e 0xaf40ae81190fe2 0x52641e8867032a 0xe3e56483b30d71) (w 0x292c38f8d110a09 0x2244261848b03ba 0x65415e810f071e 0x219c3f880a30292))) (q (q (w 0x2f432d82aa8293 0x1b643328c8b1b86 0x194c28283bd0e56 0xaae03b824f05a6) (w 0x624619864f0e9d 0x1b34310855d0b1a 0xaac26084b91176 0x21fc4578d11049e)) (q (w 0x28c3c882d30fa6 0x57408c81d7035e 0x20f443381bb037a 0x43c09e88910916) (w 0x5760ca814903a2 0x20f4692802d0659 0x6540a481d10916 0x28c0ae810f02da)))) (q (q (q (w 0x24340178d20805b 0xeec26c415d821e 0x22dc55688a7043a 0x122c41e80a3005a) (w 0x6540a481d1021e 0x126c2568780805b 0x1d6c49a87cf0a0a 0x2e0c4b341bb8ba6)) (q (w 0xdc40dd84530896 0x1b6449a8c8b1b86 0xd1419d875d0eb6 0x22dc195898f0ba6) (w 0x21fc457802d0632 0x20f416987d30146 0x1e440e8810f0916 0x219c0ca814903ae))) (q (q (w 0xb44b88890805b 0x75c4b1402d821e 0x1ee408e8b868147 0xfbc582892a8293) (w 0x65666684bf0972 0x2ab2021c04310a9 0x52c11d81bb863a 0x21046dc884b037b)) (q (w 0xaf610e8c548557 0x652195c33d18e9 0x884196c9350c8a 0xb2c1cb83090dae) (w 0xcb436b42218256 0x7c022432d8256 0x1cac3628a31115a 0x1a9c3568349032a))))))) (q (q (q (q (q (q (w 0x4ac1958d4d0726 0x210c06d88410442 0x39d41964045909a 0x213402286cf0da6) (w 0x210409580db1086 0x6560958e76808b 0xc09580f702a1 0x98433588e10002)) (q (w 0xe5c1c982cb0692 0x4ac19581951a9a 0x206c50b88ac8003 0x1a9c348863b0452) (w 0x2ecc36783970596 0x238400f832b1086 0x4ac155884d0002 0xe06d83471082))) (q (q (w 0x11dc287846b1101 0x78431d88f5096e 0x1b0c3bf86a70e0e 0xc2418882d90596) (w 0x210c47783470006 0x544072801f0656 0x2124426800111c2 0x210409580db008a)) (q (w 0x6420812b18ea 0x7d452f8bbb0525 0x27fc1218d79042a 0x1e7a001c07913d6) (w 0x2152000c00b0002 0x42b38cb5081e 0x3de22c87008003 0x20a400582ab0f3d)))) (q (q (q (w 0x189c02140018002 0x60008847020a 0x2e3b886d90cb1 0x17bc1ec838d149d) (w 0x1c84518876302aa 0x10e22a8a1f0e56 0x39416883470d35 0x10c255847d12ce)) (q (w 0x1141b583710ada 0x2104095824f18b2 0x212406d8843109a 0xe9c1e088470002) (w 0x1b1c1a3808a8087 0x1d8c02785ef0cae 0x1c8439286d906aa 0x15b422a8a1f0e56))) (q (q (w 0x7c681837106d6 0x1a045c15500d6 0x22c25584af0e76 0x5440aa801f00d6) (w 0x21343818a730d7e 0x4ac62c824f1086 0x22e000884901b6 0x13c50f84ab0d8d)) (q (w 0x22a027c6d30e46 0x316402789eb156a 0xaac022812b049e 0x210c42684551082) (w 0x211c000884901b6 0x1e7a021c0430782 0x256a022c043123a 0x141a027c7bf12a2))))) (q (q (q (q (w 0x13c1a484af059e 0x212422a806501b6 0x11403b877f0002 0x383a027c0430f3e) (w 0x212a045c349095e 0x5a408c809b17c2 0x22c3df895103ba 0xb543bf804f1366)) (q (w 0x19422a804500ee 0x211c000884901b6 0x116021879f0782 0x2124425886d14c1) (w 0x1141e088470002 0x26cc2e8879f1252 0x291457d404f8086 0x1d1c35089eb048a))) (q (q (w 0x312c2c683630e9e 0x157402785610a32 0xb5402280011092 0x10c3cf85d11252) (w 0x2e0058cc8809f 0x1f740e88b9102d5 0x1bac4698725187a 0x11542a883e30dce)) (q (w 0x442487bf008a 0x13c556886d1096 0x1e7c4a883c1108e 0x336c4f740438086) (w 0x36c02184af008a 0x2ab443680011092 0x211c000884908aa 0xdd41c940018782)))) (q (q (q (w 0x602780008087 0x16340c480030e8d 0x157416a84551896 0x11141db89f0808b) (w 0x26e25c8932809f 0x188206dca2b16f9 0x141a082c5bf087a 0x11142824195895e)) (q (w 0x98627e83da8453 0x442883c10cc5 0xa7415185388003 0x29406881b28547) (w 0x122400f839e814b 0x6ce0938e0481a3 0x16a13fc3f504fd 0x10bc636405b8872))) (q (q (w 0x324060841508c2 0x2155c0a900f6 0x13845cc42cf8b9e 0xdd415e431189ae) (w 0xcb608e8c14857b 0xd5615d826b0029 0x18721c7c4e31911 0x130c4f4439f8bca)) (q (w 0x2f341488496876f 0x342348839079a 0x13b459243bd8a32 0x16c407e81348783) (w 0x2f9a1ecc46908ee 0x56c550440f827e 0x10e6665800082b7 0x9fa21ec1370269)))))) (q (q (q (q (q (w 0x40409a444b89ce 0x173c0da41018222 0x122e273885688a7 0x1eca26cc5cd0001) (w 0x2d44444515805a 0x187605a88868adb 0x23fa323c8ff0001 0x42b085191b96)) (q (w 0xa4a327caad062e 0x194e2b085191bba 0x195e5568317059d 0x64292465990ce) (w 0x34b409a86cb1d0a 0x10dc32c806910b6 0x14641248a5f0a8a 0x2ab418b831b0ac2))) (q (q (w 0x3642e440199326 0x34b42348971026a 0x194c2f8806910b6 0x14644c980190a4e) (w 0xc5c18d8cd30ac2 0x194a00cc64f155a 0xcc29340d98426 0xb040ef810914ba)) (q (w 0x138c1488a148067 0x32441e58ccf0166 0x3a1423b86ff08d6 0x75408987551162) (w 0x27044ed87df0f82 0xc31386d310d2 0x158428c804510ba 0xb5417589b319a6)))) (q (q (q (w 0x64415855d155a 0x2f9a001c64710ce 0x2502059c3cd0522 0x1b2c6488ec90a42) (w 0x11a405981650dfe 0x84e28c85610032 0x1464109803b0c91 0x11546e4403b8ac2)) (q (w 0x20ac16a855d0427 0x216c2608e510032 0x334c314885d0076 0x1584001892d10d2) (w 0x664a283988007 0x11542ae825d15f5 0x158428c808d0b1a 0x115416a80188077))) (q (q (w 0x158428c8e88811b 0x97621884608493 0xee37587490075 0x3a271c6291319) (w 0x30143f343b18762 0x191e034862c8a43 0x193e0348629110d 0x17a663082670bd1)) (q (w 0x173c32cc1b51139 0x3a544e981348cc7 0x19ae5188a3a8ccb 0x97234cc2d90031) (w 0x23d44b0425d882a 0x1ae622f8516882b 0x1c5235ec14317cd 0xd1c35646bf8212))))) (q (q (q (q (w 0xfde16a83f68d5b 0x14b2365c579179d 0xeda296c45500f2 0x173c44843b7824a) (w 0xb5422a808a8d9b 0x1bfe2e787f08df3 0x227a38ac0550df5 0xb3c45d4045808a)) (q (w 0x12c23b0c0690e77 0x1541d244b185ca 0x114202477f8b86 0x15e4046478185d6) (w 0x158412585270b1a 0x6f43da85750a32 0x227c06787810002 0x363c6268df4811b))) (q (q (w 0x4740dec6411242 0x28c435d815104f2 0x1cac037806b0db2 0x128425b850517c6) (w 0x22ec02384551126 0x2a3c00087b50cae 0x23441f856503de 0xc00280e508e6)) (q (w 0x23644f88b3104e 0x224c0f786470bad 0x1594547808d12e2 0xc601887148aeb) (w 0xe922bac575107d 0x1ee0b48c9f00f6 0x1cf416f80a10f25 0xca42bc85a5087e)))) (q (q (q (w 0x29a476480311c5e 0x92c3248527075a 0x11b4235873b0ac2 0x33c3b084770b86) (w 0x2344b88893074e 0x32e2018c5750476 0x1143da40a18632 0x2342ba80310142)) (q (w 0xcdc33b4031819e 0x1ed418180790256 0x11dc05088930b8e 0xb54067800312e2) (w 0xf82022c1ef107e 0x19e410a86eb1d82 0x157400188250a7a 0x23641f807905aa))) (q (q (w 0x224c21d82bb1d91 0xe420286fb011a 0x23b402280e508e6 0xc41d382eb03de) (w 0x289c019831c8073 0x14642b08aad19a6 0xe401884fb0476 0x159451383ce8067)) (q (w 0x40188033107e 0x33c14940318072 0x1e433640318062 0x33e431040338692) (w 0x1e4422a86988073 0x161c0e181a503a6 0x14942c68d390af2 0x53c28c824b1cd6))))))))) (q (q (q (q (q (q (q (q (w 0x3942b28ebf0fe2 0xc01885cf0fa6 0x52c175804701de 0xc3c02480bc808b) (w 0x19e432088dd0cc2 0x37cc6818c4d0ce6 0x12622a800500ea 0x19040e9803f0cc9)) (q (w 0x141b98c4d0fe2 0x1243c8408d915e 0xe2024c8af011a 0x39c201cc5a109e6) (w 0x11c001812b0092 0x2ffa024c14b05d6 0x34e416c879103a6 0x6aa01cc14f0072))) (q (q (w 0x23604e81ad0372 0x1e440e980af168d 0x36340468d3905b2 0xb14006814f0072) (w 0x133420f870e8073 0x18cc2618cc1187a 0x55403280390fe2 0x1b0c33d8707126a)) (q (w 0xcfc024838d18de 0x15940028045066e 0x3c407480e50256 0xc42e787d3115e) (w 0xbac02380ef0006 0x3af433440398296 0x14bc45786a30d1e 0x52c17580470476)))) (q (q (q (w 0xdac1b8830f11a6 0x54433988dd18de 0x9e42e780030256 0x19d433d89830dae) (w 0xc095803902a2 0x17bc13e83988073 0x19d433d87630dae 0xdac1954045868e)) (q (w 0x12bc1a488f88093 0x27619b8920811b 0xe601c81ef0001 0x399a050c43d02d5) (w 0x4044b841ab85b2 0x242c4dc89ae8373 0xe4c63a86cf0232 0x92e00183750f4e))) (q (q (w 0xc342c689f5166d 0x1af408c85490f2e 0x6e45f38cd9079a 0xdd412583410f2a) (w 0x1e9c234892d0062 0x92e001800100d2 0x1d3213ec4f10949 0x159418d824b0b9e)) (q (w 0x92e11d83170002 0x1ea42eb86290cc5 0xc6c18b80010496 0xf12125c4f90aca) (w 0x4646c543298c6e 0xdd42478493096e 0x178c1738c608657 0x46410a8be485cf))))) (q (q (q (q (w 0x4d21c6cbbf137e 0x278432943c5827e 0x8cc2a28263042a 0x242c4ff86070b1a) (w 0x158428c86cf0da6 0xc41ba855d072e 0xb547618561196a 0x1ea4125879d0006)) (q (w 0xc1ba80308467 0x418c8aac880b 0x10fe66986b3083f 0x8ca202c233080a) (w 0x18b4669443f887e 0x5a2247c43f0bd6 0x274c641801d0efe 0xae408c87e70212))) (q (q (w 0x2efc4df87690f92 0x41a08339067e 0x225c00288ad0c96 0x1f2215cc3370006) (w 0x1dc2266c3411942 0x213a27cc833116a 0xd0400182b90ed2 0x1584338864b0002)) (q (w 0xb5433842b99066 0x2ccc4d745659066 0x221c2b2800311aa 0xb5401884f90572) (w 0x160c62042b99066 0x215c5fc83b11a2e 0xc1c688d5078e 0x3784305438d8ac2)))) (q (q (q (w 0x192c0b143b1842a 0xec44df44f98ac2 0x13e4443838d096e 0x237401885190ac2) (w 0xb541c886cf1216 0x196400188330572 0x8e4125843f091e 0x198a15cc4050466)) (q (w 0x2fe215cc2b91d86 0x2a44000438d878a 0x8ce11982b90723 0x319407e840f0741) (w 0xae62348971189e 0x39021d8c26705d1 0x27ec085864b0b0e 0x15847358c410526))) (q (q (w 0x4e45fc43c58a32 0x1854124838d871a 0x10fe09e8b56880b 0x123e17083f31281) (w 0x594764869f0741 0x313c4b88e890166 0x158428c824b08d2 0x92c17581ba8167)) (q (w 0x161c0a78c6a8377 0x168c19a820f0a4e 0x242c66480310b42 0xdbc3a187950f2e) (w 0x11542ae87990116 0xb543d380030472 0x158428c824b0f3a 0x41198c4b0b1a)))))) (q (q (q (q (q (w 0x173c20f41bb8376 0xb820ddc1bb0743 0x38bc60d43b18762 0x13e63258000883f) (w 0x75c617899d0141 0x43e08780008143 0x9f21b7c45506dd 0x92c2b083bd0492)) (q (w 0x1e0a13ec1bb0472 0x6243ca874f0692 0x312c13e858d1636 0x157411984550376) (w 0x92c1d0879d0f2e 0x163427a41bb859e 0xe8413ec79d1896 0x6ec00183730496))) (q (q (w 0x101466941bb8466 0xe8611c82331896 0x3641d680110761 0x24b412483c5083e) (w 0x158428c824b0c96 0xe861d082331896 0x26242d18da90639 0x158462585df0c46)) (q (w 0x8cc12583a10f66 0x14920ddc1bb0472 0xdd427a43a18b06 0x92c13e82328763) (w 0xc0dd803106ea 0xc41d8823284fb 0xec62c680030376 0x218c569843f14ad)))) (q (q (q (w 0xc41ba8e2b03ae 0x163413e82330376 0x10dc00185190522 0x1f6a148c24b0ac2) (w 0xec422a8291118e 0x6ec01880030496 0x8cc625858d0466 0x2ce11c80b28523)) (q (w 0x2400a864b1281 0x9f412580b30216 0x2ce2b085190522 0x11ac13682e918c1) (w 0x18b41fa85e10b56 0x6ec27d8cd30c96 0x441198c4b04fa 0xfd428c85610216))) (q (q (w 0xae2059c24b0166 0x2ce13e80b30472 0xafa085c2311519 0xe1c0e541bb8c46) (w 0x28340f641cb815a 0x3fc0be81cb066a 0x7b60958c0881ff 0x8ce1ba88630611)) (q (w 0x2a72125c3490729 0x3c640427d8692 0xae66c9883c8523 0x23b409a811513a9) (w 0xd5c1a8810a8613 0x18b2085c013141a 0x183c63085270be2 0x175c23b82f105f2))))) (q (q (q (q (w 0x294a1d8c5190bba 0xa4a1dec5c708e6 0x17f2149c47d05f2 0x9d43168353077a) (w 0x11cc1d684b505c2 0xec42df85c70526 0x14645628a5f0462 0x4c2b085dd0bae)) (q (w 0x3b2414940138612 0x4c1e5846b155a 0xec42a242318612 0x18411885190ac2) (w 0x194a009c3090026 0x11ac131847705f2 0xf2c0308ec904e2 0x3447685191072))) (q (q (w 0x15845138aad0526 0xbc42f4865280c3 0x8c6556847705f2 0x8ca138c27d0f8d) (w 0x9c63a882710256 0x7540f081ed0465 0x11cc25a82df04e2 0x85428782310b8e)) (q (w 0xfd466784310b1a 0x6345628a5f179a 0x32d432c803100c2 0xeb467a8055144e) (w 0x158441c8aad0526 0x23b405980030a32 0x4c00681ef09f6 0xc616a89da8027)))) (q (q (q (w 0x2030c2d519c1 0x170436f40138026 0x1ae20f7c61911e2 0x1654487423183c2) (w 0x4ac1a48c748467 0x19d460686e284e3 0x213ec0050da2 0x5414842938226)) (q (w 0x12e42548980802b 0x3a9c09388988523 0x12dc1b48cc685bf 0xafc2c1831085c3) (w 0xbc6314880b1222 0xbe623585e118c1 0xbe429285831731 0x11b417342f985d2))) (q (q (w 0xe04492881885cf 0x152c38e43098992 0xc744618993189e 0x14642b08aad02ca) (w 0x334c314864f08d2 0x4c17580b30296 0x9b400882f886a7 0x14640c685ab1346)) (q (w 0x8bc17386fc831b 0x6342d28e3d04ea 0x52c00982eb008e 0x158428c800d0166) (w 0x313a0c6c9930e32 0x59446181350a96 0xc744c9818d08d2 0x14642b08aad1896))))))) (q (q (q (q (q (q (w 0x52c1a98cd30c46 0x59600982eb0166 0x6360b286630025 0x6a173c5cf0025) (w 0x185467589af01ba 0x9246258cd30c1e 0x334c31684690a32 0x1b340c684fb02ca)) (q (w 0x123a00dc01302ca 0x98c52f8e3d086e 0x2406c826705d2 0x4400982eb02ca) (w 0x6c23f85611c5e 0x2e3c47e40138a32 0x1b0206cc2310a22 0x4c10a830f0076))) (q (q (w 0xc095823b00f2 0x1964625801b0166 0xe2009c16505ce 0x4ac009883d15de) (w 0x1964059801b0006 0xcca001c16505ce 0xc5c00040138c1a 0xe631481868037)) (q (w 0xee23881410921 0xbea059c3750289 0x32d441f40dd843a 0x173c4ab41459066) (w 0x12dc272812882cb 0x1df45318e22830f 0x8c602e8236831b 0x8de00184d704fd)))) (q (q (q (w 0x27ca124cd89107d 0x99e27688d1086e 0x3944ab8dd10f39 0x4441d789b084ff) (w 0xba62798e4a85cf 0x136217cc4f31d2d 0xa8c75342fb8f46 0x292151c393072e)) (q (w 0xfe408d81510542 0x8a052c06f00d6 0x1d6c5148c6309fa 0x554014811a8543) (w 0xa8405283e102ae 0x1bd41e4865d0dba 0x1b6435783ef0d4a 0x318c3ae86871462))) (q (q (w 0x2960c7875b1452 0x1fdc23b896d09b1 0x11a41e680031076 0xe9c13084828543) (w 0x1734000811308fa 0x20c455d84af0f7a 0x28a43a988d30542 0xc41d85d30eb6)) (q (w 0x4446534261876a 0x20ec13084a28543 0x29425142618006 0x17fc514818d0176) (w 0x20b441b875b126a 0x1aa2052c5d3076a 0x89c3de868f1bc6 0x14cc13b82a9014a))))) (q (q (q (q (w 0x360425e8c0f0a6e 0xed441b882d0bfe 0x28c43628261106a 0x24d43a989950eba) (w 0xa8a052c5d30eb6 0x378c363853f0c06 0x2ec59587bc8177 0x455d883108d2)) (q (w 0x20b42e685330846 0x1d7436c83b5106e 0x1d6c49a8753132a 0xf5c283849b0ba6) (w 0x24d40528261106a 0xe9c5ae85d30eb6 0x1d745188abb1062 0x1d6c5148a470ba6))) (q (q (w 0x172c6c083b50ba6 0x2ee20c8da0814b 0x20c6c1650f39 0xd0c1494227965a) (w 0x2eaa130c5eb0572 0x9841b980e50246 0xc41a418d831a 0x9de41f862b0b1e)) (q (w 0x20ac2b988bd1891 0x1ef425788f70726 0x408a81130402 0x11a423b82610b9e) (w 0x2112151c83d0fee 0xaa641886d314e6 0x259c39584bf17b1 0x9fc1488a31008a)))) (q (q (q (w 0xa7c415812b06d6 0x12bc15483930732 0x255c089879d0f7a 0x20dc41680e504c2) (w 0x20aa022c0011062 0x23d4068427f8256 0x1cac38f8a3111a6 0x9fc62c8837146e)) (q (w 0x20c4001883507fe 0xc1dd883481a3 0x20dc15c8e328553 0x6b404e882a862f) (w 0x1c04531809903a6 0x20d441b84550aa2 0x12fc36383170006 0x9fc62c8837105a))) (q (q (w 0x34415484c30fb6 0x20c441e83ff008a 0x24a4321409d8546 0x274154c79d01a3) (w 0xa8c02280010ba2 0xaa204ec83d07fe 0xa8c02280010ba2 0x1952154c83d07fe)) (q (w 0x31640aa824f1036 0x234c53982a904fe 0x20b404e86cf0da6 0x20c41ff883d106e) (w 0x27600188350546 0x272154c4bf0451 0x20f204ec83d0b9e 0xff43ed416582ca)))))) (q (q (q (q (q (w 0x10d425b8d7309d2 0x218bc469135e 0x50c622882b0166 0xc5c08c86110fb6) (w 0x311416740b384c2 0x20aa167c4f119d6 0xb3c3ed818d831a 0x20f404e80b3107e)) (q (w 0x73c0ce81cc8167 0x141c2038044833b 0x98425785cf0336 0x1cac33a891901ca) (w 0x408987bd1462 0x39441888450b9e 0x20f40b2879d0166 0x2ce0eb8c9c808b))) (q (q (w 0x44e1fa84e707a1 0x20b2c45514a1 0x174406841cf85ca 0x10441540d18002) (w 0x3443ce8db3095e 0x1063ed85cf105a 0x20fc52b8a751055 0x10ca167c79d1062)) (q (w 0x30406480970462 0xe641b482c505f2 0x206c38486d90726 0x1fdc416806507f2) (w 0x8c60578003106a 0x8c4172cd7f0e01 0x8c600188350776 0x20d41dd8a6305c9)))) (q (q (q (w 0xb9615188310006 0x13f417281d30461 0xb3c0a78d7305fa 0x1e7413f824f0dea) (w 0x20dc41685cf01a2 0x10404e8003106a 0x129c02282a31062 0x20f425787bd0956)) (q (w 0x259c62682208463 0x35cc20e882b0d8e 0x129c41b882d0832 0x1e7419e83470956) (w 0x274118834301a2 0x20f402282a31062 0x5ac0ae80b8813b 0x173c000892902e2))) (q (q (w 0x63c2e881af12f2 0xc49888348173 0x27405c879d04fe 0x20c4022883d0082) (w 0x116c04540b98546 0x24a4050877d10c6 0x17ba110c0010ba2 0x28c43b1872b0b5e)) (q (w 0x8c634d81510cea 0x1d8c2f7857b0e35 0x39c50f87210e3e 0x9fc62c823101da) (w 0xae447282210f3a 0x10404e80b90f7a 0x20dc02282a31062 0x1060018835107a))))) (q (q (q (q (w 0x1d7436c8e5f072d 0x22ba022c7590e92 0x3bc13c409d816a 0x233414b85fc8173) (w 0x2c240d685bf00f6 0x76408480d71906 0x8c61ab80008443 0x2101c2030001)) (q (w 0xc04000427f8632 0xae617f8000852f 0x2167c3030001 0x3ec00042e5860a) (w 0x40e081800081f7 0x217bc2f70001 0xc540004115822a 0xc06175835e85ff))) (q (q (w 0x2171c2e30001 0x82c000430386a2 0x83e10780008417 0xc72108c2110001) (w 0xbac190430585d6 0xc5e175831e862b 0x217ac2f50001 0xd64000431986b6)) (q (w 0xc7e48d8000863b 0x37a190ca0d0001 0x2afc00040df85d6 0xd464fe80008667) (w 0x21a9cac70001 0x2c6c00043579656 0xd6e3bc800086b3 0x21afcb8d0001)))) (q (q (q (w 0x2d8c000438196e6 0xf1662280008763 0x21e5cbe90001 0x325400043d192e6) (w 0xff63d1800087af 0x2202caa70001 0x286400041eb83d6 0x107e3fc8000880f)) (q (w 0x221fc96d0001 0xbac69544719a62 0xcd619a800088e7 0x2083c1070001) (w 0x21c40004483996e 0x12d668e8000891f 0x71226ccd990001 0xbac02341c585d6))) (q (q (w 0x13a61758e5c808f 0x97a0b1c2eb02c5 0xbac5dc425f85d6 0x151633380008a4b) (w 0x1a22a5caff0001 0xbac676406985d6 0x159617589d68ac3 0x20d2c2eb0349)) (q (w 0x25ac00045738e22 0x161e41c80008aeb 0xe8a2ccc5990001 0x25bc00042eb85d6) (w 0x169632f80008747 0x2016c02d0001 0x348400045ab97be 0x5760ae80008b5f)))))))) (q (q (q (q (q (q (w 0x228ac5150001 0x56c00044b18962 0x286050800082b7 0x207fc0ff0001) (w 0xef4000410b8216 0x60f78000877b 0x7be1218a6f07c5 0x2bea2f0c0791465)) (q (w 0xb2c4dd45e394b2 0x11644a945e98446 0xa9c18245ef85b2 0x173c448814b184a) (w 0x268431488871342 0xa9e2e78891110e 0x3c403783a90bc5 0x2c740d88c1512ce))) (q (q (w 0x13142a888dd1216 0x163c22a890f0976 0x16cc6b381e88363 0x1c7c3a18393143e) (w 0xb4426281b10d9e 0x15442f48a21121e 0x6c622a83750b1e 0x7a62f382e30b91)) (q (w 0xea61908a770669 0xc0e1718303059d 0x11dc06a8af115f1 0x1ad426e84690b62) (w 0x172619e86ac81ab 0x1b4c4698a730829 0x39c74044158d9e 0x112451f88648bc7)))) (q (q (q (w 0x14042828d090952 0x10544b08a310e56 0x10562f1887b1156 0x313c21a81a71d91) (w 0x171c1ab41a788d2 0xd0463a4357859e 0x157459888928893 0x222442d821d184e)) (q (w 0xbc444945018006 0x20c410e85531662 0x1b34178c0031112 0x20c442d850104fe) (w 0x14064478d07111e 0x28822f3cd07111d 0x8744a545e985b2 0x163c0c445f185aa))) (q (q (w 0x221c29a83628c07 0xc444821d0a02 0x20c416a888f10b6 0x1b2c2dd45358bce) (w 0x1b3c1ca8455066e 0x350c36088dd0e92 0x14d42c68a8506d2 0x221c001888905aa)) (q (w 0x216c2f388310a02 0x2cc444788930c46 0xc444885b043a 0x1b342f38831111e) (w 0x223c00188890aa6 0xa0a280c5e71062 0xa0e1c982c7059a 0xe4644785010721))))) (q (q (q (q (w 0xecc23845018b96 0x179e0e78a5a8a6b 0x18361c8863f10b5 0x157c1698077163d) (w 0x84437e80a30f0e 0x43c172857503ea 0x157c12245758722 0x18f416986d313fe)) (q (w 0x5b40eb80650f0e 0xcdc1c8810f02d6 0x7d410887e30aea 0x16bc23b45758fca) (w 0x14d22bac10f0aea 0x5b229ac20b0b5e 0x7ac2de85350fc6 0x15d608785751062))) (q (q (w 0x36ec44485550ae1 0x14d42de83730dfa 0xf5c0f5885b066e 0x15d41c8810f0416) (w 0xe442af860c83d7 0xcdc0f588310aea 0xae42e3831e83d7 0x25920f5c10f03d6)) (q (w 0x7b442d43d78952 0x13045f141ed9246 0x11b423580148a6b 0x155630e8c7a802b) (w 0x1fba2bac5cb114d 0x9417745bd8f4a 0x65e48c8983032e 0x20aa306c1db0a1d)))) (q (q (q (w 0x174c3a9890b118a 0x2d840a8460f8ab2 0x1d74518860f096e 0xbec3ce85590ba6) (w 0x110c306460f81ca 0xe9c62883db0efa 0x46424a83b508ea 0xf6e23484df14f6)) (q (w 0x183c41f8a3b0d69 0x28c407283db0fb6 0x174c3ad8a290eba 0x11dc17d879d0ab2) (w 0xb3a1edc8f308d2 0x89c418420f841e 0x11ea306c5cd11b6 0x5440728b711146))) (q (q (w 0x1b9408c806f00d6 0x12dc5188a291746 0x1d743ad84ad0952 0x32142518d81014a) (w 0x20b441b855908aa 0x172c46d883108d2 0xf6c419860d0f7a 0x2941fe879c814b)) (q (w 0x2962e688db1062 0x1fdc25084690625 0xf6e49e8e1c8627 0x216437b85610e59) (w 0x11dc2d882a1078a 0x29441d84690006 0x99e13387f48543 0xdec1e2c455121d)))))) (q (q (q (q (q (w 0x12dc00188350b1e 0x20ec23482a115e2 0xc4e18987db014a 0x20cc271826b0ffd) (w 0x29441d84690626 0x13b43fa426b8542 0x2bc4135883f0226 0x20ec23480030542)) (q (w 0x1fdc250426b814a 0xa8c419846903e6 0x43c06841f384d6 0x1dac397882081a3) (w 0x7cc418882b0a16 0x20ec00188350b1e 0x1f841f1426b814a 0x1df466883bb00ea))) (q (q (w 0x7640ed84430f3a 0xc41a85110a1a 0x153431381f31062 0x17cc3de84fb028a) (w 0x29441d826b107e 0x10c465e883e828b 0x1e743be8d731192 0x7640ed8cb110c6)) (q (w 0x18a401c85110a1a 0xc41a8145036a 0x29441d81f31062 0xeec5318700828b) (w 0x32c46b98d7f08ba 0x18a401c850d0886 0x29441d8003106a 0x1f6c0f98831024a)))) (q (q (q (w 0x298c07b4039828a 0xdcc13840f78efa 0x3dc0f087bd1056 0xc41a8d7f0776) (w 0x20c409280a51076 0x1f6c01c883d03e6 0x4bc2244039828a 0x1ef441580f786e6)) (q (w 0xe43ce80d103be 0x29441d81f31062 0x2ea01cc1450fb6 0xe4c431826108be) (w 0x1dc436c837b09a2 0x20f40f9883106ce 0x18a43138277107e 0x20ec01c850f0a22))) (q (q (w 0xe60a287db014a 0x20cc02081bb0491 0xc41a87f70072 0x7cc41880a51076) (w 0x20cc07289ac8073 0x1f6c09282fd192e 0x20d41dd8039096e 0x20c4052883b0006)) (q (w 0x12dc09440bb83e6 0x20d40f988310072 0x496052883b0006 0x26f427281090389) (w 0x4a63118003135a 0x1f6c488858305d1 0x10e4094883306de 0x29441d81250c46))))) (q (w 0x20ac0f988310072 0x61c17e88328253 0x4a43ce812b0176 0x20ec00188351056) (w 0x12dc0f98831014a 0xbb8072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,633902377916814773215571378228),(1,2040039),(2,67),(3,19949194611137382822494212),(5,4685909891718528180241),(6,163),(7,119860593524869),(9,9445881521098660233415),(10,14161658060),(12,495455338007855152),(13,136901614182452),(15,153933305790469),(17,12102523335812707876934),(19,21475328017),(22,138548733771828),(24,175930249388061),(25,562972495356043286),(28,14899544104),(29,122060220391571),(32,1135044006570106920),(33,175930383761463),(34,13909417045910658613296),(35,9335092916379678318617),(36,68723436609558),(39,3837359668178327298056),(42,1044962122310688903),(44,122607224676495),(45,15436669071),(48,571990141716209686),(49,59847953106111429574983815),(52,1139537709519003701),(54,1261030437598470149),(57,279245718563242001),(61,4279989567306056674019465418129553),(69,563003285104361501),(70,68725986803741),(71,175926021693485),(77,436899747497435206),(78,68177841971287),(80,6789117975588439728180),(81,6789117975588439728263),(82,11275280424),(88,6862963503626974257287),(89,5866753748655930482821),(90,16979533911),(92,11807303344999421419545),(93,16979918888),(103,17047003262),(104,136899465740328),(106,140202833797282),(107,999886538988003475),(108,9445881507350066733201),(109,1967557155357204428403404875931654),(110,1333122118241820708),(111,12013756469),(112,116010960257179),(122,1033125766064871882756),(123,391843407708020765),(125,84122639949876),(127,5172564143276018035603335202086964),(128,10537312390),(129,10000425012),(130,103372566488501108851007558),(131,55617007907890002828402740),(133,631419243840446822990715346996),(135,10268876852),(137,140203169374423),(138,10000310324),(139,1013396238090027144),(141,14647012049144898576388),(144,1751958533391613983),(146,17047027752),(153,463924093771833366),(154,9798992004),(164,8214675502402940111637174663929862),(167,140202430685341),(172,1927670940025290832),(173,6789090952890425581620),(174,828746453270700084),(177,9372085527150213128245),(178,1589827849576562756),(185,69826370846768),(186,980554901272097694701622673437),(187,86321663098932),(188,4685936918815998140457),(192,463918594066161684),(193,968376734893375635),(196,1657385142991847465),(198,756686659403448351),(202,1585335794821365789),(203,126032730542820661523546117),(206,67102393467518591308046478),(207,62870636581021727692275848),(209,56826413324834500674486412),(210,76168673036345256067563573),(211,15101255830),(213,436900846270644241),(216,314468810313172542133104975897),(217,1261038133911388167),(218,138555177050236),(219,3006815),(220,14429692038),(221,1148557009912316066),(222,6490633536406168440485859173646340),(224,7637744768020833730696),(225,16913375373),(229,77077212143019243320066193),(231,12013690932),(241,3837386676580274069545),(243,421967749017621098016838501415330152333316),(244,1148542163887808564),(245,963871485595402292),(246,117658347577367),(247,54504352009753514187822073206347735048),(248,176480139853879),(254,1315075283132653581),(255,1315079681179164676),(256,999917325649092740),(257,95119098552372),(260,176477455179807),(261,11342749748),(263,846774598091571252),(264,11074052148),(265,495453140125728816),(271,3657725124163509793078142807580692743651999752),(272,5132006769843870732436554514636950),(274,56628540022791),(275,14429691956),(276,193520556818511),(280,103915459944500),(281,4685909895568496910398),(282,126455515512999),(283,1153061709051338971),(284,1335320),(286,18740379562070184911118358),(287,119860861976724),(288,732948758678933967724783665156),(293,1441220604396380189),(295,53332153065494),(298,8301967165713808564359),(301,3579060201953698324505),(302,131406673617037),(303,9334737104521325355032),(306,572013784034836511),(307,9445881522747122311378),(308,1059708713483270558811305730077),(311,421967083977700032731452289480930111832068),(313,13577272056596035665965),(314,102266259734690),(316,1441321209106374676),(318,125732196197388330813562902),(319,136901614051380),(321,53171695959886790715772456505453125661),(322,126034501461787381667758092),(323,9371914350785645805694),(327,933473892937211103989964546073),(328,436899197472710678),(329,10537312308),(331,828760198978109492),(338,8356615219942122087955563033051142),(339,963823102587215897),(340,193520556761167),(341,554650336239587668538478960775),(342,1382790498151249048521751127997607798269591556),(344,105015844151461),(345,262463237855234218180017823750),(347,8781695141208057700527),(348,846777896961998900),(349,123709756727431),(350,4685968447862754172969),(351,1153061709319749794),(352,77682782190751096599945312),(355,175930383654953),(358,175924880678941),(359,846774597487591476),(363,111233277801860073661997073),(367,46525129951316565962466534535553277970),(368,1148557009911275583),(369,12550823988),(370,846777896022474804),(371,118211258589317),(373,702645114753835061),(374,9445746393866841825433),(376,76473745582601577834397751),(377,1657381843852976176),(378,103916265316404),(379,103916265185332),(380,77076658808251026444042385),(381,14429659257),(382,463924094242054166),(383,101716168220724),(384,851282595698409525),(385,842263300809064500),(386,101716101103669),(388,572010484359159839),(392,9408852910117939150934),(394,136351858229301),(395,136351858360373),(396,139100905775156),(398,139100905906228),(399,14094114868),(400,851275997957562420),(404,252565762797351157964002607108),(405,7933045816477029875767),(406,421967749342159459622661945971799740309508),(407,89070240841860),(408,14899929286),(409,115461875507252),(410,77075441242078467832651828),(421,11363433064927097757716),(422,1711436584051908637),(423,307041168527758110209454997532),(424,1139514621251829812),(425,1022418281489924148),(426,1013428127752880263),(427,846766900436434996),(428,968361341596360756),(429,729667261267214388),(431,118210654609460),(432,122609976516767),(433,1657385142521823273),(439,53332152868895),(446,1139537164662710374),(448,9445872479810115239988),(449,123323420585954960468361245),(452,12819210398),(453,1720444883556900943),(454,8523395679379461972100),(455,9445746389465640984721),(456,117658012811350),(458,175926021685289),(461,1697914241036107814),(462,1687700),(463,1153061707239350462),(464,9335097460670028431565),(465,846777894948618292),(466,950348591616016516),(468,5172445301032246639096944953270324),(469,178125984538628),(472,1139542110049198132),(475,3579060207450451075097),(476,24025817167),(478,1067469123385524276),(480,9408956492909435781240),(481,3837386685925652897799),(482,572017632325910590),(484,6490680590218210865775342847918111),(485,81922609283100),(487,139654889193525),(488,1153060609606262836),(489,126458200121478),(491,2150175606465101724096830399414301),(492,14429659270),(493,38387195238944507540668447),(495,1914090322020401200),(500,1567320846489067548),(502,9445881507353287975057),(503,15053020595190753755202),(507,32988100501524),(508,1787965337627672585),(509,202866808307799),(510,14429659188),(512,139654620708927),(514,828760198978150452),(515,945865334027501620),(519,1040449725516685447),(522,8052730667180552387098780100698137),(524,1794196),(525,8560063959507563290756),(527,140754468184116),(528,138548666638360),(529,13209454081026391023695),(531,175926021627933),(533,1724939137671037008),(537,34730280319139297086324912641604313245),(538,118211594543254),(540,140754199715892),(541,1040455223410835663),(542,716156463525970052),(543,896305396288897076),(548,279253417023741974),(549,1153061707776221399),(550,193522435891277),(552,14429708438),(553,138555177050165),(562,15034097808),(563,140204713124028),(567,738676660283441285),(568,115461875343412),(569,103915594154037),(577,139100570230836),(578,572013781551865897),(581,140202431144086),(582,14966907031),(583,77078356174452272410148916),(591,69825901232195),(592,14899929250),(593,8120967260),(594,8523395679379462021252),(600,103365100068916),(602,1139538264241578036),(614,8265109703060846256181),(618,572004985123184665),(620,42540468493656437207741907895025860660),(621,69825901027369),(625,1139547610023682263),(628,860291444220592181),(629,1153061707037786271),(631,1013431975908974737),(634,60479649595433),(635,1144037465621373086),(636,136904768167988),(639,1585336894333091927),(640,117658012852310),(644,9298194910891219886167),(645,210015244632119),(649,633900261816902501809832304760),(650,138546787024920),(655,120410952949910),(656,67705675641564158260658224),(658,9445872496305608261685),(662,7933045764797969539097),(666,38386973832971925674164232),(669,118204009881625),(670,216195324652494868),(671,2555846082063747991168796903096350),(672,1143998427991883804),(674,129757539770420),(677,6789203543979815575604),(682,123159664599136),(688,5756068781163868618805),(690,968359691993366581),(693,14647106643980540108804),(694,1139537163924217958),(696,66527433310268),(697,8597128597636841111604),(698,138553901129830),(699,1657384043480219665),(703,3837229025851619811336),(704,1639378441399271468),(707,8560307152787258523700),(709,138554371571884),(715,14905541226990418763829),(716,81922609283096),(719,13503584176538181550126),(722,14698094644),(724,131407076245678),(725,1130504672546816052),(727,950360687451996212),(728,1761413),(730,55616233072508736563707913),(734,9150296699128104280119),(740,1842040974185308206),(752,436899744141484052),(753,423386195674996755),(755,5866771763054439981108),(756,495453140125466641),(759,4685968447862150250513),(760,56628540153887),(761,1148554809277931677),(764,1148554806526181472),(767,193520556695583),(769,13577375652584423555113),(772,1720444883154100286),(794,10920940892388331929625),(796,1148548761762881695),(797,1787965337157812228),(798,175925887311889),(799,544992733543456799),(800,1823994134176776196),(802,1012731970867714610003559235590),(804,127558516768901),(806,53332488470545),(808,1445714860993806384),(812,138555176222816),(813,3318031),(816,3481873),(817,138555175993397),(818,6936696435076882374790),(820,93702598165046503502168070),(821,238054401056788),(823,37480722203628425615786028),(827,270242367599198216),(829,3514649),(830,62870046267194771252543621),(831,3318043),(832,270242368672964630),(833,3547421),(834,1139547061006106812),(837,3252517),(840,3252519),(842,15089896044747857125382),(846,3481897),(848,3547433),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(855,307041169708493860410606764060),(858,140202833797270),(861,3547445),(862,1040449725516734599),(863,1013411082101039257),(866,3547447),(867,14942340130748496445506),(868,67102393472023290447011975),(870,138552827101237),(876,3547457),(877,3252549),(880,3318085),(881,53174799168548895017744276937077080070),(882,933473892937211103989964414984),(884,1481744757793030224),(885,3481929),(886,1477237857079926792),(888,3318109),(889,3318111),(890,14610298737421724516418),(892,68725986631709),(895,138549068734494),(896,3837283093786361249800),(897,3449175),(915,62870636662092569238446216),(916,122060220710935),(918,126458266828947),(920,3481959),(926,59378191638545),(930,3579082725447514112020),(932,3481969),(933,8486502191235264528518),(934,9298280511169976664088),(938,1679508),(939,4464580496829645774873),(943,3209981195945246973981),(945,3416445),(946,1117012568181407864),(947,1720389),(954,54500498020120385993879010974596907074),(955,16912310325),(957,572013783363805206),(966,10920940888539839766533),(973,13208364209916567019527),(978,69824827285535),(983,1477237858758156356),(988,14942159953224739758086),(989,7674732831760427630725),(994,1148541615004549255),(999,544992736026787920),(1003,968389374981496855),(1004,14906410421715883900957),(1008,2695489),(1013,10330604557878645956628),(1014,1387137825308483604),(1018,14631493838),(1022,83572547723273),(1023,14631452878),(1024,210021687222375),(1025,140754603188397),(1026,572013781551865904),(1027,138554371571901),(1028,1148557009174143198),(1030,53174799168548895017744276937077047302),(1031,53174799168548895017744276937077088262),(1032,1265559328744988697),(1033,127556503502996),(1034,193520556802065),(1035,262463237929012188375112933380),(1037,1540287703248216083),(1038,1396149423549374502),(1040,196821105041495),(1047,1040455223410417811),(1082,544974042382540825),(1083,140754468806875),(1084,111230510583004267922563120),(1086,1116972980930379896),(1094,9408979015306290380975),(1100,122414069709916001290829830),(1112,1286277),(1118,175925887426591),(1119,188023401332823),(1120,139105000063037),(1125,1153060606855192724),(1127,130870057134768111030018056),(1128,1148536116574019782),(1129,3383639),(1132,31435871731111196889497625),(1134,3383607),(1135,2287643984011888607240),(1136,154485544902678),(1137,279253415144636436),(1139,1720341),(1140,15101321431),(1141,210015244574782),(1146,1540282755445891091),(1148,53332488470588),(1151,16911876149),(1152,2056340),(1153,227057674805303),(1154,3209981193195327004680),(1155,140754603188460),(1156,140202162249881),(1157,3383679),(1160,140204713124076),(1161,14429618309),(1162,31433842382078812268707848),(1163,14631420108),(1164,3416349),(1167,76470978287233507569860753),(1168,1819630178432155703),(1171,572013784035213392),(1174,140204713124072),(1175,138555109081141),(1178,3514721),(1179,2892097),(1180,176478126587984),(1181,194070715285591),(1185,210015244501047),(1187,140204712927420),(1188,32989040074774),(1190,57429843203460139597349006),(1191,6825997952935096811548),(1193,38387453524886736060530736),(1194,1116976830227726456),(1196,176480139927614),(1198,6490633543660572011995913402097710),(1199,1116976830227611700),(1203,262470492037476332793191841836),(1208,1761428),(1210,9445872479810987868322),(1211,4685909895568966475798),(1213,53332622688273),(1214,436900846270660656),(1215,7140200494150643926110192521371677),(1217,3416373),(1218,1441203012210237461),(1219,67102393593621030745907342),(1220,1148557009912398008),(1221,725165861937872926),(1223,66527433293872),(1226,3383655),(1227,1139532766213980314),(1228,9445881507353287975065),(1229,15237582615368918556697),(1231,436900846740570134),(1233,117661570228358),(1234,980554901272097694702830632989),(1235,846763051877277829),(1236,8301967182756440096913),(1238,139104932864148),(1239,14899929238),(1240,14430011540),(1241,1121498015665127448),(1242,1139514621251829917),(1243,138548666081304),(1246,139104932864188),(1249,12101528030948404568089),(1250,127558516768877),(1251,207266465505335),(1253,77380661294707545067479190),(1254,154488296685655),(1255,62870046294216368882516103),(1256,21475328041),(1262,69825901346903),(1265,67707446749699107198189704),(1266,38387232159432809294143496),(1267,140204713124024),(1268,3579091732647842619414),(1269,3449161),(1271,3837359667078345834504),(1272,3837359668177857462280),(1275,227057674805335),(1276,194069641347094),(1279,3449129),(1280,572008833883758614),(1281,8080520668986331078804),(1282,53332622671913),(1283,140204712763580),(1284,175930383720496),(1285,1139538264241840292),(1287,1396185707164606511),(1288,572010484359217183),(1289,69825498578975),(1290,76774980683611986398986382),(1291,2810167),(1293,23689936956),(1294,436900847075967036),(1295,23623114844),(1296,495453140125466672),(1297,1148555905367113890),(1298,3800421130838347161622),(1299,139104932921569),(1300,3514697),(1301,436875554885640197),(1302,31435023104310517017395208),(1303,436887649513685000),(1304,3547417),(1305,436899743067701256),(1306,153941761531912),(1307,23623114846),(1308,77077212197062438848536726),(1310,1540282755446136839),(1311,792313664997628419433094897693),(1312,9408956501156377116862),(1313,3837359667078345818120),(1315,1477237858892300356),(1316,468411746319777809),(1317,227054990057503),(1318,4058770142156972343376),(1319,3984965147614998298672),(1330,436887649513578516),(1331,3579082725447514095624),(1332,1139538264241578148),(1333,1751936540138848260),(1334,138551150108828),(1336,1261038134985170951),(1340,279249566853939220),(1344,153945720954902),(1345,1396163716931960863),(1346,1153061709319880894),(1347,138553900974133),(1348,1396149423549374486),(1349,153935184863237),(1353,123709756727494),(1354,14430027926),(1355,8486502191234995634310),(1356,9445881521098324426911),(1357,1148541614467727495),(1358,69826370830391),(1359,1481743658012770352),(1361,9150296695275450998807),(1362,436899744141484054),(1364,9335178530957926088861),(1365,262463237744553761984097697801),(1368,711622073814540342),(1369,111230510583013615382306833),(1370,1477237308465479748),(1371,13577299091390087168077),(1372,626450254497965287935378170004),(1374,9408884439714182652111),(1376,69823015346198),(1377,12101951378660031537177),(1381,1116971880478351369),(1383,3800421126440300650518),(1385,572017632124321840),(1386,197370860912695),(1388,140204713017569),(1389,4685936917165053018153),(1390,1010196854899879905402200621122),(1393,97318457376933),(1394,74962182484208473156288614),(1395,140754468806844),(1397,138548934582326),(1398,1135033560404377661),(1399,572010484828921878),(1400,122060220809351),(1402,138004548583588),(1406,1153060607929049247),(1408,14647012062339038109700),(1409,1720444883154198590),(1412,13154623641),(1414,1585320401323122719),(1417,626448742861052900785783971973),(1419,1139531116677685405),(1422,1396149973036507155),(1424,1585336894333083677),(1425,16845930644),(1427,572010482547023901),(1431,108313439338637),(1434,33249260505569136455524390),(1437,9150589481488032718968),(1438,1396163716931960851),(1439,13503584176538181550119),(1440,711652309847171095),(1444,193520556802125),(1445,202317321011297),(1447,1396149973036556313),(1448,1153061709319487599),(1452,9150553421901131186296),(1453,210015244132399),(1455,61146678563865985865969347980081709100),(1458,572010484828921881),(1460,9335115446478148223133),(1462,572013781686124585),(1463,3837283093786361233416),(1464,168797668150216573936684183442075429158916),(1467,544992732268142614),(1468,463918592052871188),(1469,238052791263291),(1470,19949194611138482535448580),(1472,175930249535519),(1474,14429618245),(1479,140752589545632),(1481,1396146123605008409),(1482,3800421121490753363990),(1483,262470492037476332793191866409),(1485,3837202016899514548232),(1486,31434100668027089981849608),(1487,1148548762098712766),(1489,122060220711062),(1491,69825297104956),(1492,64983600163954495997550600),(1495,12101532530699741241369),(1497,227053312335894),(1499,3837283092686849622024),(1502,1657384043480219689),(1503,170432825581590),(1505,122408425186410819356295234),(1506,119688342092277903713206338),(1507,238048428613670),(1508,105785658223679725256687646),(1509,1761301),(1512,31433842382079911780335624),(1514,257520848090832956003411238920),(1515,123159329734855),(1520,463918594066292758),(1521,3579091732646768836616),(1523,1040449725516660871),(1529,3800308532600855928854),(1531,31435871618512959398289416),(1533,69825901084720),(1534,716156463525953590),(1535,7564011834922329342097),(1536,9445881521099196719263),(1537,53198639737299335484866695),(1541,12987985065750416711748),(1543,170427993546777),(1545,170431214968879),(1551,77380661434362016549847199),(1554,139104932864184),(1555,140204444491960),(1557,1035946125889290374),(1558,9408965504507206557855),(1561,4058752123909836505136),(1562,828750302635262087),(1563,139104999669933),(1567,55616491367525793297211525),(1569,32987026718737),(1571,262463237929061735117369688068),(1574,1819512527802261548),(1575,1761476),(1577,227054990180374),(1579,8227964015537009361036),(1580,563003285842878486),(1581,1261055727171264537),(1584,137454457340082),(1585,1477237858623922246),(1586,1720453),(1588,10330568524685056909337),(1591,1396163717401862169),(1594,34088887443478),(1596,8191322758109539254407),(1597,138553498476640),(1599,77380661294709194334920854),(1601,14094147737),(1602,3080313),(1605,175926021529617),(1606,1612420065218322502),(1607,589328980125787105439928926342),(1612,1253509),(1616,14429692057),(1621,16040902799),(1622,9445881514501254660255),(1624,140754468610253),(1625,8781690634858375987335),(1630,1148557009912447198),(1631,170978219360297),(1633,237503035269182),(1634,7464233776522854857858349510787138),(1635,1148557009912316094),(1636,1720444883154165815),(1640,175930249289745),(1642,1035886745147334704),(1644,118211594215559),(1651,69824827326495),(1652,175925551824927),(1653,14899929223),(1655,15235317908),(1656,468427693735067656),(1657,8523395679382683246727),(1664,140754468937876),(1665,153933305790481),(1666,16711614633),(1668,193520556818509),(1676,163286000001062),(1682,25233924137),(1683,140754468831411),(1684,1067448230181314708),(1686,8560329705974398263431),(1687,119687567288493311217205314),(1689,15089828501747556081668),(1693,1071984270166999175),(1694,175926021685293),(1697,1396172513494884393),(1698,126458737123534),(1700,1819524075560099884),(1704,738671712145571973),(1707,1540282755446136851),(1708,10920940892388331929617),(1710,27649646686),(1713,1657385142991847469),(1714,828750302635261975),(1715,1842030525804879918),(1717,3837202016899514548249),(1719,2535563670948496279326199804018734),(1720,309517049676330112222436499502),(1725,311994441502579288907440308268),(1726,631424380963437869832120541304),(1728,8120967262),(1729,13577299091389214728261),(1732,69825901371479),(1734,1148522919883980959),(1738,188022327271431),(1745,53199193144132843315757192),(1747,1148557008704381135),(1751,110628150043578852197384247),(1752,10847144917140509089798),(1756,463918594066292761),(1761,14906410421715883859997),(1763,76170886807767536089759877),(1766,9150301217023463555192),(1767,9150598490336890331256),(1768,1261055728110739476),(1769,9150598493085333971064),(1771,9408956492908697215096),(1772,1153060604506030237),(1777,193520556679197),(1779,463924093772226582),(1782,1661885441667964945),(1784,153933305774097),(1785,34086538362897),(1787,1148555357825917087),(1788,77078171661973341225738360),(1789,8120664105),(1792,9408956494009484279928),(1795,1657454961980350505),(1796,631424986385772032009985843350),(1801,837766848812695697),(1802,21475328045),(1808,11363464594521126412293),(1812,9445872513895646904477),(1814,1153061709319626942),(1816,1914090321752105008),(1825,9445881522747927412910),(1828,140754468946125),(1836,3579091732647842619412),(1840,1819630178432172085),(1852,224857241894961),(1854,1153045214363123871),(1857,1819630179841818684),(1858,1286291),(1859,436900843653111828),(1864,1819630179841818677),(1867,67103020796430335752716433),(1869,139103389196452),(1875,1819512527667970077),(1887,391846156621307929),(1892,14631420101),(1895,51682885181447),(1896,1139532766213562525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c764818d08f9 0x49427284e109ae 0x104419883d0072 0xe6052883b0176) (w 0x15c2020c4470b65 0xa6c50a408f811e 0x2ee095877a814b 0x2b642c18e01057d)) (q (w 0x163c2f741258c4a 0x58c4fb88a48253 0x1b3c48589430982 0xd0445c83750726) (w 0x5164af81090fa2 0xf720c3c81f0249 0x94010819b09fa 0x378c697856b0056))) (q (q (w 0x27ac49a88bf05de 0x1b5c46989191306 0xe4c36786d10da6 0x861dd834118ea) (w 0x34bc4b381fb0ad5 0xaa424388bf0972 0x260c49a82ef1bc6 0x1b3c36886d711a6)) (q (w 0xdac1b883bb0682 0x154429b40258042 0x234c1dd8487060e 0x21ec4558021132a) (w 0x259c254809a831b 0x1c7c13c8de30552 0xdac012818d0d62 0x21ec1dd802106e2)))) (q (q (q (w 0x12e428240219156 0x1b3c38f82a912fe 0x75c155402588aa 0xb1416c878f0137) (w 0x641408580831b 0x1b1c39b873f1b5e 0x378c15485070952 0x1b5c4c1893505de)) (q (w 0x23740c683990da2 0x17ac0108455004a 0xd0407288ab10f6 0x1fbc08680fd10fa) (w 0x4243e8895f01ee 0x5140c3889b0c02 0xc5c18c401990ca 0x9540b4822100fe))) (q (q (w 0x1e943f78dcd1ba6 0x1d5476483a5186a 0x207c45c88651932 0x11dc235846d08fa) (w 0x8640f81250032 0x22e42df8c2d1149 0xe4577847b17c2 0x2445898c570766)) (q (w 0x46400c881f123e 0x8444d88651b9a 0x11843dd412583ae 0x62c23d83f507e6) (w 0x22e20a2c26d01c2 0x4640e5816995de 0x2b920c3c1d710ca 0x30417e82b5055e))))) (q (q (q (q (w 0x375c1d7809519de 0x12dc24689771172 0x46400c8145030e 0x37340408865026e) (w 0x4940eb80211136 0x2cbc23e4095815a 0x5a20a2cdcd0126 0x207c5718e130c72)) (q (w 0x10c444d8d5102d3 0x2bc33e80c1085e 0x265a0c3c08103ae 0x118433e81bf00b2) (w 0x75c23d83af001e 0x91c2a385a8801f 0x1665718169049a 0x36543a483631b61))) (q (q (w 0x234c36a82d1061e 0x28fc626852f11ba 0x11242c685a9004a 0xd4414683010c72) (w 0x104c46585fd0c5e 0xf440f80590196 0xffc3638693075e 0x1f4414888ab10f6)) (q (w 0x267a012c89b049e 0x170c00a8025096e 0x61c4d1800f0b7e 0x49404a8455028a) (w 0x75c04080211136 0x4ec6e681190032 0x17ea007c86508fe 0x662ef8e4308e6)))) (q (q (q (w 0x21f2010cd2d0071 0x30401c808300fa 0x244a012c2c505aa 0x3c44740598222) (w 0x172c3d8400f827a 0x4740938a6a8103 0x22e44ee88a4812b 0x136c44440c1911e)) (q (w 0x2c040ba41258006 0x55c0a88de300de 0x84a0a2c67b126a 0x5a62c782d50aa6) (w 0x55c2988e310cf1 0x154c03c8a650a7a 0xbc442d417585aa 0x35ac1708bd4830f))) (q (q (w 0xe443d3845500f2 0x224c16a85530ba2 0xc444821d024a 0x61c443885b0072) (w 0x13ac7248916830f 0x62e31185df1c5a 0x11545268579120d 0x22242a88a99110e)) (q (w 0xc2ef861b0b1a 0x6363118cc7096e 0x6343f2837310b5 0x7b463a41bf86d2) (w 0x6fc233833710b6 0x6fe2e883910f4e 0x202c0df8c1f0319 0x29320c6c6230bbe)))))) (q (q (q (q (q (w 0x10ac30341bf8af2 0x61c00d8d04838b 0x1e9c0d8885a830f 0xc44485d10722) (w 0x224c0c3888b10d6 0x1e9c0c382a7031a 0x15da0c3c5d10722 0x75c74b418d88b2)) (q (w 0x7ce02b8a948397 0xa5a0fdc20b0071 0x21f207dc0fb039e 0x1b22105c139027e) (w 0xae2109c87d1b9a 0x341401c42218b82 0x5c40178134848f 0x1fc01c402f986a))) (q (q (w 0x92610e8a2c80ff 0x4e600181390e59 0xe2126cd8910bd 0xf1445c425984b2) (w 0x15442ac88a484c3 0x9b62e5851484d7 0x216a138c0b50f8d 0x13b448b4277816a)) (q (w 0x2bd42fe428189ce 0x11e0a58046851b 0x8da150c4dd0621 0xc6a242378c4e) (w 0xa9e0ee8c3e8547 0xe3a0adc15f02b5 0x341c642ab83b6 0xb862b78d7a8573)))) (q (q (q (w 0x152a174c0030801 0x342c342f18686 0xc460e986648603 0x362027c4bf009d) (w 0x5c07f40d983c2 0x3fe0018a40802f 0x1ea0cbc0f3032d 0x116c0d5407b83ba)) (q (w 0x7860e983a88357 0xe20f3c1f903cd 0xb7401c41f98636 0x816102803885bb) (w 0xe2101c2030071 0x158c01c43138ace 0xb6e16d80388637 0xe2128c2510071))) (q (q (w 0x21401c4087810e 0x20e0418038810b 0xe203ec07d0071 0x8b401c422b8456) (w 0x8be1178038845b 0xe2103c2070071 0xbfc01c420d841a 0x6e00d803885ff)) (q (w 0xe2129c2530071 0x8ec11a403984ae 0x95e11d8322846b 0x222191c23b0ad1) (w 0x8ec18240898476 0x8ee11d8316860b 0x2e8a18bc4a71619 0x7ec294434389e2))))) (q (q (q (q (w 0xe360fc85dc86cf 0x8e60a58239065d 0x32a197c3a706bd 0xe3e04982dd0106) (w 0xe961c385a301fd 0xea645580031141 0xf1644d8e070d09 0xc3c185804d188d)) (q (w 0x1e3c56586ec809b 0x27fc40d821e861f 0x270c03c83bb0e06 0x1f84013421f93d6) (w 0x102187c78f061e 0x11c49740418b22 0x14406340478f62 0xcfc69e40518196))) (q (q (w 0x282c1038b68818f 0x4ec21e42078b06 0xe36189838c8277 0x2fda088c1110401) (w 0xf8e2a8807905aa 0x11f2123c01b048d 0x196449689110a3a 0xdac0f343f58212)) (q (w 0x5c40ae808883cf 0x1f9c4c580a1186a 0x32fc54140898212 0x15ca0aec21d06e6) (w 0x57419b82f10b8e 0x175c16085dc85e3 0x79c06e42c1925a 0x1a741858b3d1826)))) (q (q (q (w 0x87435886b711ba 0xda465f8d4283cf 0x221c3af87e70316 0xc44a834105aa) (w 0x99e23482668803 0x334436989ff1ab1 0x1f9c05087890857 0xd24087821d02ba)) (q (w 0x25c4443885d05aa 0x9fc44a854d0bf2 0x43c3e480030582 0x146410686488583) (w 0xb545f944318636 0x67e0cf8970887b 0x7ca223c4691855 0x163c56a405380a6))) (q (q (w 0x173c2fc889f1042 0x21740fc8003112a 0x2c409a40d181a2 0x7240e6817d02fe) (w 0x17e417880888163 0x9fc08782c109f2 0x2260688003112a 0x22741fa84010f91)) (q (w 0x34423f80890b9e 0xdd40f1408990ba 0xc44a83bb0aae 0x344044889f10ba) (w 0x226c23f855481a3 0x1f4601417f81a2 0xb0616e809703e7 0xbc61bc859b0c0d))))))) (q (q (q (q (q (q (w 0x26c21bcc81b07f1 0x2a6c3a543f59d92 0x36e4433440189ba 0x10dc2004449914e) (w 0x137423483310c3e 0x1fc042813488b7 0x11ce3208e60810b 0x221a243c3b518c5)) (q (w 0x39e41f7448d82fe 0x9ca1e4c3c907df 0x2c74239427384f6 0x1094299427b800a) (w 0x16cc6b1840d12ce 0xdac1b886210b1a 0x126c25b800506d2 0xcb613c832c89a3))) (q (q (w 0x245a0f5c2ff03d5 0x14406480990156 0x12ac2f68b5e80a3 0x85412940ab894e) (w 0xda46c6830b05ba 0x177c1e844d7801a 0xa64209846087a3 0x32e04b80cb0382)) (q (w 0x32a14cc48d0f51 0x4dc042441385ba 0x168c69d44e182e2 0x131c25583ee89d7) (w 0x1f3c4c7836d0936 0x11542ac85711b02 0x167c0db8bc886db 0x5dc48f41b78852)))) (q (q (q (w 0x2b416d82c282ef 0x10a62d1822d070e 0x13e63538b010dc5 0x2ffa286c417100d) (w 0x160c56c453783ba 0x83e118820e8a8f 0x83a118c62507a1 0x9021e8c6190b82)) (q (w 0x1e3404a814d0d12 0x5366c687de812b 0xcb6609832d02a1 0xc442a5c14318f1) (w 0x177c2348df7136a 0x2dc42c68ab68623 0x17ac1b487eb0c42 0x155625b849b0bbe))) (q (q (w 0x46c24b84870de9 0x1745d1411b8232 0xed428d83010072 0x318c28e8523019a) (w 0x26145b889b1000e 0x1a1408d815101ca 0x15c41cb8337058a 0x17443ef85ff0aaa)) (q (w 0x126c43085eb000a 0x28a43ae8a310db2 0x1d643a4875b126a 0x1b94037806b00ca) (w 0x32142348d81096e 0x14fa08dc85d08aa 0x16342d9840d0772 0x11542ac80050773))))) (q (q (q (q (w 0xc7461b44878936 0x6bc2438621029a 0x12dc4ca87490236 0x128c6c087530eb2) (w 0x218442f87a1190a 0x3423f860110ba 0x17342ef855905f6 0x318c298881c829b)) (q (w 0x16cc4bf86af069e 0xb2c34285790082 0x15c40478397066e 0x36043e7849b09a2) (w 0x1b642ef85eb0ba2 0x1d4c4ca875d0d8a 0x1d243ad89351452 0x10622a85d30eb2))) (q (q (w 0xd7c0a783111d91 0x121e02087aa869f 0x1a9c3488b010cd1 0xdc4310858d1ac6) (w 0x1aaa268c36906d6 0x23c32082cb04de 0x134458e8571072e 0x104372806b00de)) (q (w 0x1b642ef846908aa 0x1d643a4875d0d8a 0x169c48b426f8ba6 0x7840a785fd082e) (w 0x341af82930632 0x28d45d144d18bbe 0x121a1eac3b507aa 0x5342e6800504de)))) (q (q (q (w 0x1d245a585d10c62 0x156417d85d30eb2 0x146e2d68532890f 0x24d424384b7146d) (w 0x121e2ac85d30eb6 0x13446b184f90f91 0xdac1b886210b1a 0x13c444b85df06d2)) (q (w 0x1f641a787c88a47 0x2c741cb86410596 0x1ac03787890a46 0x3423486e500ea) (w 0x1d7451886c50db2 0x13c444b87590e92 0x1f2418386e2869f 0x1634268879b0a72))) (q (q (w 0x177c1b483710c42 0xe5a268c4f1112e 0xf543c484d10a36 0x2654518834f08b2) (w 0x303c3f384f10ea6 0x174c3ae86d90d8a 0x121c44a87a9069f 0x17342ac82fb000a)) (q (w 0xf562e88631029a 0x2d2c00285cd0081 0x15642e987590e92 0x10617d87a10f56) (w 0x4d2197c32f1815 0x1082041c07d0106 0x2aa020c2fb0082 0x14fc1b68b8104e6)))))) (q (q (q (q (q (w 0x17341af83a71816 0x219c22684af0f82 0x11fc300885f029a 0x28a43ae86d9000a) (w 0x1d245a5875b126a 0x3604251849b0eb2 0x5362ac85d308aa 0x12bc29f832f0f6d)) (q (w 0x28a423f87f1089a 0x187a197c49b126a 0x126c30083690772 0xf9c259436d896e) (w 0x1a9c3ec8bc9067a 0x1904165870d0e2e 0x15c41cb808f07f2 0x360424d8601163a))) (q (q (w 0x1b64607806f00d6 0x23e2e9875d0d8a 0x9bc047836d0ae9 0x1b940a68c0f0b9a) (w 0x128c22a8d81096e 0xf54002846908fe 0x1d4c4ca875d0d8a 0x174c3ac87491696)) (q (w 0x31ea020c0410ab2 0x225400285cd069e 0x156417d87a910ba 0x80c20940418082) (w 0x341c38d8d0642 0x5365c083c8811f 0x245c09a809903e5 0x9b217dc1d300b2)))) (q (q (q (w 0xcc421b88090b9a 0xcf623480410802 0x1f4c1cd82230dc5 0x1443388a7115e) (w 0x172c3ae8a310db2 0x89c08c83e100d6 0x1d6c51489b1074e 0x173421f85590ba6)) (q (w 0xcc41da84371012 0x10435a84011536 0x106006833d08d2 0x291a106c20d08dd) (w 0x341da843f170a 0x11a463282b8867b 0xd3e1d089168573 0x177c63080df132e))) (q (q (w 0x12c34a40df8a32 0x167c544881d0e82 0x1a142bc85b305c2 0x17fc19b82730596) (w 0x17443cb863f19d2 0x1b1436c87a908aa 0x1d243ad89350eba 0x14fa139cc850eb2)) (q (w 0x378c1d3849b0f5e 0x1e544d88d810f9e 0xe9467981770b32 0x2acc3b98273035e) (w 0x1d6451489350e92 0x1e8422a8c850eb6 0x177c15c87a90f5a 0x14bc234860108fe))))) (q (q (q (q (w 0x3400285cd0082 0x46a0bbc5cd04da 0x173450f8b4b04de 0x1d243ad8935000a) (w 0x46e0bb85d30eb2 0x1b1442e8c0f0fcd 0x174c3ae811b04db 0xb2c0db411b82ee)) (q (w 0x360422a85bb0b66 0x80c13a41b7943e 0x3408181830962 0x80e21881348307) (w 0xe9467983510306 0x173402084690236 0x11340a6411b801a 0xcbc60785ff10ce))) (q (q (w 0x180450f8d810936 0x1d7436286d9000a 0x2d2c2e9875b126a 0x1d643a4875d04da) (w 0x11c409a414d8ba6 0x125c3d78141074e 0x126c206833d0a7e 0x11fc50f8d81036e)) (q (w 0x28a42e6852f0c02 0x33cc0d7875b126a 0x1d643a48b4b08d2 0x1b8a0a0c0410ba6) (w 0x50463d4183901e 0x5dc2e6814d000a 0x101c198411b8236 0x50600684691536)))) (q (q (q (w 0x31840e780210269 0x2af42948ec90bca 0x153421881fb0a32 0x1042e681410236) (w 0x52444c402188d2 0x46e22a828e8083 0x1d646fd874910f1 0x177c692845505aa)) (q (w 0x34920a0c55f0a2a 0x157c23481410236 0x46e2e585cd0042 0x86c3e480411b85) (w 0xb5412b86350906 0x1b6443788970ba2 0x32143ae86a11462 0x156c1fe87a910ba))) (q (q (w 0x8608d85cd0042 0x31ea0a0c12302a9 0x1f4a010c11b0042 0x10fc4b8411b8b9e) (w 0x11a41988a9b0b9a 0x352010c00d0042 0x360442e40d5801a 0x52601084dd096e)) (q (w 0x8e20a6c1090a6d 0x36043d4410d821a 0x54407283f482ef 0x139c091837311c2) (w 0x1f9a0dbc02109da 0x137425b81b71b02 0x5240bb802109e2 0x8426e84b707fa)))))))) (q (q (q (q (q (q (q (w 0x142c43040218b9a 0x115430141498ade 0x6de262823282ef 0x2c2119c1f90bb5) (w 0x3404880971b1a 0x1b6435d82788163 0x1dc414e8bc68473 0x13142ce860b15a6)) (q (w 0x1cd4211426d86ea 0x81c3b2426f8e56 0x177c2788b17185a 0x81e0068519157a) (w 0x1c4c2828d671435 0x12cc262844504da 0x2ea2136c3750d5e 0x9ce3c78acb08ae))) (q (q (w 0x141438f890b0715 0x398213cc445098a 0x1c4c09183730c8a 0xb1417d428f8de2) (w 0xa762f48a210f1e 0xa741b4819d07e9 0x2e8c54b805b0022 0x53c48b82e716b2)) (q (w 0x89414787ef09e2 0x21ec45588a50b22 0x4620e8ca10f62 0xdcc2ff89371cc1) (w 0x245c2c18aa8851f 0x1fbc278814f074a 0x22ac27d8011051e 0x34378841d0bbe)))) (q (q (q (w 0x4846b38e148023 0x1cac36c8e6106ee 0x4443241218bfe 0x1534103826a8023) (w 0x1bc409087ef0022 0x1abc259870b0e26 0x21ec455818f0bd6 0x3a436784728023)) (q (w 0x48c5a788e311ba 0x2af406f412186e6 0x1bc09040df8a32 0x22ac0918bb700d6) (w 0x37b40c6412190f6 0x53c48b83110f1e 0x32843d881210fde 0x9aa090c00d0782))) (q (q (w 0x11a4090854d01be 0x102420688650782 0x22e422a801107fe 0x7cc15884d68023) (w 0x2a5c7048a3900fa 0x16448b8b590132 0x1fbc278831103a6 0x1ec44328315181e)) (q (w 0x37e00685df1942 0x1154282872b0d8a 0x48665087b104e6 0x230416582e1037d) (w 0xe4c1cb80c70672 0x1cac36c88b90bbe 0x40448f40c78a0a 0x11a4278842919e6))))) (q (q (q (q (w 0x168407f418d801a 0x1fbc1b98864837f 0x48429780c7031a 0x115465087b104e6) (w 0x2af41a740c79172 0x31c2a6826b0a32 0x441f584990936 0x1b6474840119172)) (q (w 0x22940d88864818f 0x2d62090c87b1156 0x245c1e384970862 0xffc3f78b3b162e) (w 0x17ac1ba826d1422 0x11a443d88ab031e 0x48443284550022 0x4860088ca10f62))) (q (q (w 0x1c7c485894310c9 0x115409084bb0a0a 0x392414040118022 0xed44f58a468243) (w 0x50c28284930e46 0x105c48884f708aa 0x50e1d384b709f6 0x1aec1cb836b0659)) (q (w 0x21a436c86c51462 0x2f8c162872b00de 0xc4c22a80390a0a 0x22a445980cf0f6a) (w 0xc0a182811106 0x39425084b7189e 0x14c2348cd912e2 0xb140cf4143801a)))) (q (q (q (w 0x254c02d8bd70ee6 0x1e841ba832b0252 0x1eac2c78455075a 0x12dc234800309f6) (w 0x594282405380a6 0x19ac54a412988aa 0x4a428283b50e56 0xe9c25b812988aa)) (q (w 0x3940a18ca100a6 0x128462789710372 0x50e00680111942 0x1eaa0b2c5511151) (w 0x1b1413d419f8aa2 0x1cac03783750db2 0x14145f188a110be 0x32840cf84550aa2))) (q (q (w 0x39401f8165096e 0x12844b8892d0372 0x4400181430a9a 0x51436b4011801a) (w 0x10d4764403f8086 0x11d45ac851f0287 0x5963f7846918ca 0x8e4213881702a1)) (q (w 0x1cac03786d91462 0x13c42828be30fde 0x3bc43d88ab096e 0x81e09189488363) (w 0x122c0a1426d8682 0x11a423a8c650416 0x15840d884908287 0x319423b81430f62)))))) (q (q (q (q (q (w 0x11a43e888b908aa 0x10c1ba89588287 0x22941a088650363 0x3f409a840f04e7) (w 0xfc432428f88d2 0x1ec41a0887b1156 0x319423b80e5051e 0x50e23487d10286)) (q (w 0x11a407e840f0269 0xa760088142851f 0xa0400c858909d1 0x24440dd84670c46) (w 0x111a00cc00d0006 0x10a158c56105d6 0xae61a081f183e2 0x25c4632838d0561))) (q (q (w 0x4414e800308d2 0xa7618d85268023 0x1eca162c011125d 0x229c2a88129071a) (w 0x12dc1d380e50b9e 0xc2508c4f12e2 0xc4c2ec4129801a 0xb14008812885c3)) (q (w 0x4a648981348023 0xb163e581090f55 0x1caa173c5410f69 0x3a1c28282eb919e) (w 0x157416a845500f2 0xc4600884b705f7 0x10242068a9f175d 0x131c2ae82d50d5e)))) (q (q (q (w 0x4417d84fd097a 0xc562e7887b1156 0x1fbc00680590949 0x1f444528311062a) (w 0x26c43778ac280b3 0xb540ba80e5119e 0x155c03c82fb09fa 0xfda02cc0590022)) (q (w 0x4402c80ef0682 0x6242c8866e80b3 0x260c3a4834b0b76 0x11544e886d10daa) (w 0xbee2ab834105aa 0x229465087d110f6 0x39414784ad0952 0x328423b8c650fa2))) (q (q (w 0x1ec42e7801108d2 0x13c41d2405980b2 0x1c943a483c4851f 0x13ec5028505066e) (w 0x1fa2188c4550aba 0x644548b2706c2 0x39643d582c51942 0x313c4b884b701ca)) (q (w 0x3422a80030942 0x6ec3118120862b 0x42090c00d0bbe 0xc2e788a7062a) (w 0x5d43d9432b80b2 0xb9a196c9710212 0x63c4b8812102ea 0xd840ba8796865f))))) (q (q (q (q (w 0x313c65082d504ca 0x34196832f0942 0x12b425482fa865b 0xcb443f87d3065f) (w 0x1f54441832e8673 0x126425682fa865f 0x9941b08ec90f6e 0x1462784a105aa)) (q (w 0x3f409a813f086a 0x342348c6512e2 0x11a44b88c650562 0xce400c832f0006) (w 0x173c0088bcb065a 0x8d2008c32b00b2 0x31941584019855e 0x166001846912e2))) (q (q (w 0x176a09fc37d1129 0x163c2904265860a 0x12dc314836105aa 0x4841328629113e) (w 0xc09f84a1189e 0x217209fcca1001a 0x225c3d48597040e 0xd8451387e7113e)) (q (w 0x313c09084b70626 0x4fc650800d0942 0x442f583e90de2 0x4fe0088663031e) (w 0x20c09a80370195 0x247c0d481f302fa 0xb741ae826303a6 0x217201bc00d012e)))) (q (q (q (w 0x2b40ce409789b6 0x28e40d282751b1a 0x245a0cec00d03a6 0x1f7a0d2c45d08be) (w 0xb545b6880506f6 0x4fe09f80588353 0x1f9c44f837b15b5 0x22541d683610502)) (q (w 0xe3425b84cd0006 0x7ce00684a1189e 0x1fd2131c4db0f81 0x309431482ed09c6) (w 0x4fc0f9866304cb 0x165c63a413f8022 0x219408c84b706ea 0x4d43788be715e2))) (q (q (w 0x17ac2d88e8507d2 0x4fc234818f1156 0x1b3c73041f38022 0x2294432890306ea) (w 0xfa445c86f103e6 0x63c45585eb01aa 0x24bc09f80111136 0x9b443241f3827e)) (q (w 0x20bc139426d8fde 0x1ec413687d10aca 0x4444d81f30fa2 0x35445c426d827e) (w 0x4fc008889b04da 0x21940d888a481ab 0xd0423483d9081e 0x3540f981b18fa2))))))) (q (q (q (q (q (q (w 0x326410541f3827e 0x3540f988b90d6a 0x46008813f1136 0x71206ac2db1b45) (w 0x152c09a413f8b1e 0x4a60808128838b 0x80a015c02b0755 0x7ba0f9c46919e6)) (q (w 0x19e40f7c69d0dd6 0x82e1898a268407 0x9b6474800d0941 0x47436c8a311019) (w 0x1d143958371024e 0x3bc22a8a1f11f2 0x21ec45580110682 0x1bc0de42738f62))) (q (q (w 0x8e40ab81b3023a 0x28c436c84550e8a 0x9ea08eca1f0e56 0x6f61ba8bbf024e) (w 0xf74183833f0099 0x2b2c3268d03004e 0x1b1436c84550f1e 0x1c8c4f5872b1462)) (q (w 0x47407480f1143e 0x37a026c8ab10f6 0x13206fcb17031a 0x22e407280df170a) (w 0x3c460787ef037a 0x287c39586d90d8a 0x22ac43d889b023a 0x9cc3e8892f0022)))) (q (q (q (w 0x2aaa026c89b0f62 0x55c14f832701a6 0x2e40cc83990e8a 0x2e61a080ef0726) (w 0x2d22026c04d10c9 0x2c0436b8bc5126a 0xdd463a8393143a 0x287c2ae82ea81a7)) (q (w 0x13416a85e100f2 0x13600887b11136 0x288a06fc00d04e9 0x344da40e9801a) (w 0x636006832081e3 0x25d20ccc00d06a1 0x3420341bd801a 0x9ce006843e8473))) (q (q (w 0x41a13ac00d0669 0x342474107801a 0xa7e0068dd884f7 0x38a2157c00d1571) (w 0x3448f42b1801a 0xbb6006843285d7 0x3632100c00d0401 0x3415f42fb801a)) (q (w 0xc1e0068aa8857f 0xd6a03dc00d00f5 0x3435f4321801a 0x78600681e0864f) (w 0x4420ddc00d0375 0x15840d3400d801a 0x44602689710b62 0x25c44748af10201))))) (q (q (q (q (w 0x136088804d08d2 0x226a088c13d08a1 0x6c402641438286 0xcae4a487ee8363) (w 0x13435a89090232 0x50c0d888b90682 0x13465088650fa2 0x50e26483da809b)) (q (w 0x5bc0b580f90109 0x28c153887c81f3 0x3c40d180de8147 0x814065416f81aa) (w 0x3540b780f105ba 0x1d2416b40918122 0x68e2c681ee8197 0x1dc40a8c330e4a))) (q (q (w 0x6c616a855d08aa 0x2e635d86830171 0x7be10c8b5b0485 0x217a10cc003150d) (w 0x11a423b80e5023a 0x90e00188a110e6 0x291a153c3130bad 0x27ac54a83b50ece)) (q (w 0x287c3a287230232 0x1544008846908aa 0x4402682431796 0x3402984748487) (w 0xc0cf89710372 0x13402c8469009a 0xa9a006c2430f6a 0x14e006804d0c46)))) (q (q (q (w 0x166002811d11fd 0x3b2452383b511a1 0x1640728479074e 0x287c39189eb0eee) (w 0xc543855108d2 0xc00681130022 0x26da006c053009a 0x99a006c00d00a6)) (q (w 0x14b2029c1130c46 0x136c3d0405988d2 0x1ed2089c0030f56 0x44e001811300a6) (w 0x3429d89b70a76 0x11443f3400d809a 0x1b145df8c0f0232 0x225444f83751986))) (q (q (w 0xc1898a2710ba 0xc029820b0f52 0x132029c00d009a 0x14c331411d8cc6) (w 0x227a029c04d001a 0xc04bc895012e 0x16c44748200833f 0x34234819f08ee)) (q (w 0x472029c053009a 0x13400680530242 0x341c6804c801b 0xc18a8a8680a7) (w 0x17c408887f2823b 0x26ba088c11d09b6 0x1d0c09e890b1002 0x217c0a181770fbe)))))) (q (q (q (q (q (w 0x44422a800310d2 0x25e00180970aba 0x14c04b826508a5 0x46008804d001a) (w 0x1bfa04bc3410085 0x48410c89090be2 0x44409088fe8223 0x14c026800d0022)) (q (w 0x100c3748c62801b 0x31c39a4011881a 0x3444788ab1042 0x22944ee84cf0d8e) (w 0x3444788b700d2 0x13643d88ab1172 0x28a43a18d831569 0x14e2278733132a))) (q (q (w 0xb540c4821f0e8d 0x1340298532818f 0x229413583bb0b1e 0x223c45c88b700d2) (w 0x132c4ee404d801a 0x22dc03488a5009a 0x136006888f1172 0x4ac1bf82170479)) (q (w 0xac1f240538592 0x1d1c35089eb048a 0x132034c5b90e9e 0x11c447404d8b9e) (w 0x4464528047801a 0x28c446981051501 0x4437786e70b1a 0x4609586af18c6)))) (q (q (q (w 0xbec00889f9143d 0x1fbc3e88acb006e 0xeec5ca87010972 0x115417e8be10266) (w 0x13ec02688ab10f6 0x219409588a51bce 0x22dc135888f0f62 0x462e78047001a)) (q (w 0xe0a023c5190539 0xfe46998d2f1276 0x12b408f8b6f00de 0xeec22a80ef172a) (w 0x41649d850480df 0xa7c2a3814f1bf1 0x223c0958b950fa2 0x200c17d8cad001a))) (q (q (w 0xcdc75f87ef0c4a 0x24bc006888f128e 0x13443287b10222 0xe62008c0111136) (w 0x24ec4d2404d8ca2 0x13044e6815707f2 0x4465ca811f01de 0x21c04d895502cd)) (q (w 0x160c2c2809e823b 0xeec2ab89f0813f 0x35c4d38212823f 0x25e49c8096827b) (w 0x10bc03180d70269 0x8b406489e3085a 0x75c043809105b6 0xada048c2eb015a))))) (q (q (q (q (w 0x25342e28d270a3a 0x11b40be80e308f6 0x8ec4a980a30b1a 0x2b404882d50aba) (w 0x25c3e8810905d6 0x22943f781190f1e 0x11541b78aef12f6 0xdd426080111b12)) (q (w 0x3444788b71172 0xae2048c4fb0c5e 0x173c04840c98982 0x3f4086409190ca) (w 0x14644e285b681c7 0x2ad44528daf0636 0x1aa436d87390056 0xbbc6f181f51a5e))) (q (q (w 0x260c4f58749126a 0x1b4c36a86d711ba 0xb641cc86cf0da2 0x24430088ab10f6) (w 0x12fc25c88650682 0xae22b800d111e 0x34bc05f80670c75 0x24d440a8de30322)) (q (w 0x3cc36a86d70cc2 0xb64015839901d6 0x3444788ab10f6 0xbea015c4570682) (w 0x2a404d81cd05ba 0x10c4452406783ae 0x2fe0eb8e088137 0x70401e83af08c1)))) (q (q (q (w 0xb741c78093040a 0xf417d80be807b 0x21c0eb809b0a5e 0x3c03380e30bbe) (w 0x63c25b802b0f1e 0x24e00884fb0122 0x72c0e48185047d 0xf7204dc46d03ae)) (q (w 0x18ec1d380f31c42 0x24d46f18d2f08f6 0x1b4c36b898313d6 0xe4c09884810da2) (w 0x11b404d836918ea 0x38c049887d019a 0x22ac43d845500ce 0xd040c784fb0122))) (q (q (w 0x1e3c008800f096e 0x3444788650056 0x12a40cd402b925e 0x1a2c17781fd02f6) (w 0x190435380f3032e 0x19fc1b8836b05a2 0xe4c1cc8d57147a 0x1aec34188d31242)) (q (w 0x1cac390871f0db2 0x19e1a084550a0a 0x6bc455887b0056 0xae006888f10ca) (w 0x1ce40fb80dd1b5d 0xd8c6f186a90cde 0x23744ff8749126a 0x1b5436b808b009a))))))))) (q (q (q (q (q (q (q (q (w 0xb542ae86cf0da6 0x24e1a0845513a2 0x21ec04dc4b9097e 0x219404886011156) (w 0x2814015800d111e 0x2812015c3410056 0x3dc43240bf896e 0x34447802b0fde)) (q (w 0x1d9400782f88057 0x1b1c16c83ff0f1e 0x22ac43d89210732 0x6fc45240dd83a2) (w 0xffc2048765156a 0x27ac49a85070d5e 0x22ac43d86d30dae 0x12e425b845509f6))) (q (q (w 0x169c64740eb897e 0xabc0048431016e 0x34a404f876508ca 0x23040d68a07027a) (w 0x13ec07580dd066e 0x17ac25f84b903a2 0xdbc3f784b71da2 0x42404885df111e)) (q (w 0x4401587d1001a 0xe1c69483068013 0x177c084800905f6 0xdbc3f781d10122) (w 0xac3e8800d111e 0x26432892f0022 0xdc08480b102dd 0x2de04381d1001e)))) (q (q (q (w 0x6b4320801d013d 0xcdc19f88c1189a 0x21ec3c781ab12f6 0xdbc3f781d11156) (w 0x177c4478a3d1aae 0x1f4400681090122 0x5ba00ec0110056 0x2dc01b8dd70132)) (q (w 0x13ec084801d010e 0xdbc3f781d10122 0x1f44006888f10ca 0x24bc00480110056) (w 0x1154282871f11a6 0x102439e40098012 0xdc42bc895d149e 0x21ec31e8c8b1182))) (q (q (w 0x157416a84551156 0x12fc25c80910bbe 0x3444780090622 0x27ac4ff80ca803b) (w 0x157400e86d30daa 0x3c051401d8012 0x12dc06b801d0f1e 0xac3e881090622)) (q (w 0xdbc3f7823b0022 0x34447800910ca 0x373c2314009925e 0x24bc28b8b8f1962) (w 0x3dc3f781d91cfa 0x3444787d1003b 0xae00880091136 0x2ad42d9840b1989))))) (q (q (q (q (w 0x1b9c3a1850f0886 0x27dc25b84cb099e 0x2294060826b0b1e 0xac31585eb02c6) (w 0x3dc3f781d910f6 0x44006888f0fa2 0xae45c80091136 0x74447408790ca)) (q (w 0x44004889b001a 0x246312892e803b 0x21943e8801d803a 0x21e004889b010e) (w 0x22c40428dcd022d 0x2444d80871d0a 0x223c45c85bd0022 0x380204cc00d10ca))) (q (q (w 0x24428885170822 0x21c0ef8b090132 0x21e00880091136 0xaa048c3bb0491) (w 0x2444d8011064e 0xae043823b10ca 0x226c015801d10c9 0xc9c3e8401d8012)) (q (w 0x2444d8011003a 0x242004c0870476 0x36243ea40118aae 0x36243c4401d8f96) (w 0xae3c3878b0f26 0xae4430811110bd 0x1e82043c4c1000a 0x2e52043c0870192)))) (q (q (q (w 0x22a443480918256 0x21e00e80870f6a 0x225404cc0bb10b9 0x21c14c889f013f) (w 0x24001800d030e 0x28e6c487aa810f 0x1cac36c8a310171 0x1be2a8806f0a0e)) (q (w 0x2400185cf0a11 0x198c1e7800d0d9a 0xe32043c009010e 0x24e25c84bf0126) (w 0x217a05bc81118d1 0xc6c48455012e 0x341c884c10012 0x22cc0028092812f))) (q (q (w 0x24c50280668127 0xd04459800501ee 0xc00e809710d2 0x5fc00683910012) (w 0x7600680870722 0x3dc1b4818b0fd1 0x97c077812b11c6 0x12dc08240678006)) (q (w 0x19e22a80670376 0x21843d0806f10bd 0x14001845500ce 0x19e0068009030e) (w 0x72037c4b70375 0x1bc17e406780ce 0x1bc09587c080df 0x61c00187cb0f2a)))))) (q (q (q (q (q (w 0x740338009001a 0x21e40182fa80cf 0x13d411940938316 0x331c65e83690b1a) (w 0x281411940978c46 0x188c1a08097096e 0x19e0048067003a 0x1f041b780930f6d)) (q (w 0x61c00e862300ce 0x2252033c009001a 0x1f2442e80030122 0x340c380670532) (w 0x3436640678012 0xeec05b89b68123 0x22049c003150e 0x335404d4097871a))) (q (q (w 0xd0404b82d5140a 0xc04982190aa2 0x1400e86010012 0x19c47f80670122) (w 0x198a00ec0670236 0x7600e800900ce 0x1e9a033c1a507d9 0x15e402640918722)) (q (w 0x32c448b849d0bee 0x145c2888b8f0886 0x30944d6830502c2 0x157416a86290682) (w 0x13ec00486590416 0x1f52049c01d0b9e 0x1f1c05d8313125a 0x1e543e080030f96)))) (q (q (q (w 0x13ec32c8c25129e 0x87c36989d0812f 0x1f0c5138ae7066e 0x1f2c2a982d50c52) (w 0x32c43e2409b8006 0x98c28b85110faa 0xc3e5816101c6 0x2de4d68c250c52)) (q (w 0x25c05b809b0f29 0x343e384fb0cb2 0x173c049801d0012 0x24e0c38890803b) (w 0x3a4447a8a8b0c81 0x1c7c36c8a3111a6 0x130476785050e56 0x3afc42f409788aa))) (q (q (w 0xe4c1b4818b0fd2 0x12dc282872b0db2 0x22a423381bb066e 0x22844398455012e) (w 0x284c3f4409b8006 0x22a40b881d108aa 0x7e474289e7010a 0x229c04d87ab058a)) (q (w 0x26e0c78003112a 0x26604d8d890131 0x278a05bc2db0071 0x144054836905da) (w 0x3404072810111c6 0xde01b81d304a2 0x2e616d80f10379 0x2e412980370071))))) (q (q (q (q (w 0xbac0728b78806f 0xe205cc12b05b6 0xdc05c82530baa 0x19403a8ed10056) (w 0x1fcc10a84b7019e 0x236417e806f0e02 0x264001812b06de 0x24c04d85510776)) (q (w 0x1154004801d001a 0xe1c5a88a4c806f 0xac425b857903da 0x188c0dd891100de) (w 0x115401b88690bbe 0x7404c809b0aa2 0xde00680090126 0xbec3988c8d1509))) (q (q (w 0x3afc24487e70e0a 0x217419b84b70256 0x188c23381bb1006 0xdc44f83bb0aa2) (w 0x24c00e809b0132 0xb0a01bc00d0012 0xb6c06a805104ba 0x74c17d898701be)) (q (w 0x1460e982c10152 0x11f401a803d0339 0x74c7428135028e 0x53c3c880510202) (w 0x85425b806500ea 0x236417e87010fe2 0x52c433812b06de 0x22ec22a85510776)))) (q (q (q (w 0x34049809b1b12 0x2401b8659003a 0x7440428170806b 0xb9c3f981f901ae) (w 0x130c0c781bb0f6a 0x11540824037896e 0x26c6c48037007b 0xa64004801d0126)) (q (w 0x3e201bc00d006a 0xf2028c1d109c2 0x42402887f10986 0xa6401b87b30e9a) (w 0x24c00e809b006a 0x2fa01ac00d0012 0x22a423381bb066e 0xc4508873012e))) (q (q (w 0x1461dd825a806f 0x240068093006e 0x1444534037806a 0x2400680930006) (w 0x217201bc035006e 0x24c00188951b72 0xd401b8009001a 0xc577885e806f)) (q (w 0x217c1ba897a80a3 0x14408c807b0056 0x3a1431188a90982 0x1eac1628c831a02) (w 0xa640c780090006 0x16ea015c01d001a 0x244462985790e86 0x362422a8a2510d2))))))) (q (q (q (q (q (q (w 0x154c16a80090776 0x1fb462681e280a3 0x79c03880f50c82 0xb540988011025a) (w 0x11541dd8553000a 0x15e41fd85ba80df 0x21a40dd8911096e 0x115466a805100de)) (q (w 0xc01585531b12 0x24049801d031e 0xdc14c803505aa 0x2894433402b801a) (w 0x14600188a70776 0x63c028806f10cd 0xac4578003114e 0x7401a80370532))) (q (q (w 0x3600680090126 0x21dc0d08b8f0a49 0x4245138629137a 0x2400681b5135a) (w 0x140a004c5cf003a 0x127c063400d926e 0x277425b850f0886 0x1314302401d8b1e)) (q (w 0x15b4453402b8b2a 0x4641da8a94806b 0x3941d3815310ea 0xde03c8971189e) (w 0x21a2028ccf30269 0x7ca037c85b0042 0x2242038c4df105e 0x1fca03ac8bb0042)))) (q (q (q (w 0x22ca03dc7e50042 0x219a042c88b0042 0x8a4363409784ee 0x2666f18b211786) (w 0x71204dc3550269 0x11a4764891306c2 0x27604e888a8173 0x1f1a05fc2db0e4d)) (q (w 0x2b72060c7d50042 0x173400440c78956 0x280c5ff89168013 0x26475382828193) (w 0x35600483fc8197 0x35e00483190bf9 0x1bcc24d82f309a5 0x1f1c6e18d810f9e))) (q (q (w 0x282444985df01ae 0x1d246748bbd0af2 0x174c3ae87590db2 0x2d416a855f08aa) (w 0x35c18c83bc81bb 0x85465940e38012 0x16342c7830b006a 0xe5c367817311ba)) (q (w 0xa8415f40eb86ea 0x1d5407588930c4a 0x326419085c3073a 0xb5406e848d063e) (w 0x2d404e81eb012e 0x2406a802d021e 0x3ae2d7831e81bb 0x2408781fb05fe))))) (q (q (q (q (w 0x2294174897c81df 0x3bc16a84551b12 0x1e2a078c4c10c02 0x1e943f4897b0142) (w 0x24260837502f2 0x3c4001827f049a 0x3c600480ef021e 0x6b40078dd70161)) (q (w 0x75c087831917fe 0xcec1eb400f8012 0x3ce0268a4f068a 0x2e7c0e685451b99) (w 0xc740cc82fb015a 0x13ec18884b70d0a 0x3cc2bc800903ae 0x164c3c7800f0fa2))) (q (q (w 0x2cd403b858d0b22 0x141dd821d0022 0x115416a855d1156 0x2194077836f0fde) (w 0x52007c0f11172 0x37c07f81e90b42 0x1a1461b858305f6 0xc4425b83a50332)) (q (w 0x2428c85df09f6 0x1fbc0078015914a 0x3bc45c886506de 0x3aa007c39101e2) (w 0x3c13f89e7019e 0x241c8810f01e2 0x2b3c6d388a4801f 0x1e9409783731172)))) (q (q (q (w 0x38c43282550fde 0x11dc4808c990642 0x12344d6839d08fa 0xe4408780ef001e) (w 0xb406a80dd0012 0x153c3ab400f8012 0xc3458e82de805b 0x1b145188a09141e)) (q (w 0x174c2b8875d0db2 0x156443380cf86ea 0x224403a82270fa6 0x3c457887f0f66) (w 0x15401c40758012 0x12c41808055845e 0x105c2c588070516 0x146418d804706ce))) (q (q (w 0x1ecc0fd802d006a 0x2403a847f001e 0xb42ad8b76805b 0x3c3d980750256) (w 0xb603a847f012e 0x171c6fb820f04e9 0x107c4bf8794806b 0x1ea431786091606)) (q (w 0xdd43d680050ba2 0x2d43d380210f6a 0x23a457840758012 0x11a403a89710b32) (w 0x1d7436c80b50f4e 0x1d6c49a87531216 0x3c0168009190a 0x318203ac00f0f42)))))) (q (q (q (q (q (w 0x3760e784b10bea 0x11c294836103e6 0x1af44e387ca81c7 0x25c411383cb0f6e) (w 0x242c0a480cf181e 0x174c3ae87530d8a 0x3ae004800508d2 0x1f6206ec00901b9)) (q (w 0x109416580230dc2 0x8e6f18a3f05e6 0x18bc24d841f0182 0x13ec25184551b02) (w 0x1d7436c80050ba2 0x1d243ad89351452 0x2d404285d30eb2 0x76c05240ef8012))) (q (q (w 0x1043c9805b0fb2 0x3040d98df1092a 0x1c426f80e5050e 0x227c4b885b1044e) (w 0x214607807b01de 0x1401080b501d6 0x1d7451886c50db2 0x1d401685590ba6)) (q (w 0x3a9c74140418012 0x1143e082cb0132 0x11543178505083e 0x1d7436c800509f6) (w 0x116004875b126a 0x313c08183ad0135 0x11442e89710b62 0x1bc01084690ba2)))) (q (q (q (w 0x15640048c85016a 0x86016804110c2 0x24149831906ad 0x10401187c68083) (w 0x115425185050936 0x1b642ac80b510d6 0x1d6c49a8a290eba 0x8e64287590e92)) (q (w 0x21ac067804104e1 0x1e1a022c0b50ab2 0x2bf401389170556 0x251c3128547066e) (w 0x8c44380451126 0x1b640fd8c0f0fca 0x2d4642875d0d8a 0x27403a802d0012))) (q (q (w 0x8601080970042 0x2c5c14980b906bd 0x142011c0090962 0x9e23483b306c2) (w 0x2bc2022c0c503c9 0x45409a846906c2 0xda028c0090206 0x157c2e9875d1462)) (q (w 0x16e0048226806f 0xde010803700e9 0xd141b8806d09f1 0x29c41cb87c7064a) (w 0x95c16a84831bf6 0x28c436c886b0ba2 0x1e9c2ad85d30eba 0x8404e8009016a))))) (q (q (q (q (w 0x25c01b802d001e 0x241234021806e 0x3c02c87b2805b 0xc45385570cb2) (w 0xde01088b7005a 0x84007802d0f61 0x12b40938b7080b3 0xfc47c8ac101da)) (q (w 0x241c0406d866e 0x5140ac828c80df 0x115403780e500a2 0x163c13084bb00da) (w 0x6dc45588a504d6 0x11541ba8a110fde 0x1804317841f0fa2 0x164016886509f6))) (q (q (w 0x8401b81fb000a 0xc6c07140518012 0x28443f780510a32 0x21940fd846906ea) (w 0x84016803708aa 0x19405b40518012 0x29241158bb70f1e 0x14743f780df0246)) (q (w 0x35c0948c37074e 0xa4c1af80230606 0x7ec258802d10ca 0x261450f40238012) (w 0x19ec49a86cf02a2 0xdcc60786c311ba 0x21940b2806d8246 0x177c13580230fa2)))) (q (q (q (w 0x14445c802d08aa 0x84016803700b2 0x2a5c02b80448047 0x2d6423083431c12) (w 0x26c448983f3165e 0xb4010800f07ea 0x13c417d86211956 0x94c03e878e808b)) (q (w 0x45417b8c4310fa 0xad402280e50206 0xbec6fb86210762 0x1f4403687ef09e2) (w 0xcdc18c831d0332 0x13ec43281fb0046 0x14445c85df00b2 0x2401b802d0042))) (q (q (w 0x37c275887c8047 0x10c40f48a6901ba 0x8c28c831b008e 0x11a401080511172) (w 0x2401681fb006e 0x21f41d683548047 0x25c42d88c4f0206 0xb401180459136)) (q (w 0x8e00484690042 0x8400781130f61 0x32a028c023006e 0x9bc0f78b211bc6) (w 0x242c34e86d70e56 0x19cc33c867b1462 0x1b6414140598aae 0x30cc3a784ad0326)))))))) (q (q (q (q (q (w 0x163c0bb84c50976 0x157416a817502d2 0x68c36a406d88aa 0x21941ba8a0909ea) (w 0x1f4403688a50a32 0x22ac300862f083e 0xb5427d807910f6 0x1b600484550aba)) (q (w 0x1be00482570905 0x2f5451787d717a1 0x157416a8079043a 0x11a4452886508aa) (w 0xf34394891480e3 0x2417283a303ea 0x109410b83d680eb 0x14f4533833b068a))) (q (q (w 0x2f5416a83f714ca 0x1ee2ae845500f2 0x664340828f1545 0x1ec0728075066e) (w 0x219412b8bd5096e 0x22e403787d100e2 0xb542ae845500da 0x22ac01b800f09f6)) (q (w 0x8c010807910f6 0x84022800900a2 0x2172022c00908d2 0x225403c82d513ca) (w 0x157429d826d113e 0x14402280030242 0x3572011c023006e 0x130443280379336)))) (q (q (q (w 0x229405d8864808b 0x241de847680a3 0x1b419b8ac080db 0xd9c43281fb008e) (w 0x1b600485190636 0x106c43e80a90049 0x394149810314f2 0x12d421881fb00da)) (q (w 0x1e3c0ed85190636 0x2443283751be6 0x219409587a50fde 0x1ec4022889b00a2) (w 0x22dc011888f001e 0x37dc0cc40258042 0x11ac1678e9b0eca 0x177c23b85c70b86))) (q (q (w 0x12b413440458012 0x4ac6e887450cf6 0x114072886500a3 0x12fc25c84c30fde) (w 0x1f4443d88ab007a 0x2422a81fb0082 0x37c17182ce807b 0x375c07283a50332)) (q (w 0x93c14887ef00a2 0x219425a812b06de 0x229428c831b1d36 0x1043e88455007a) (w 0x1ec443d88ab09f6 0x22dc011888f001e 0x8401288b903f6 0x314c152403d8012))))) (q (q (q (q (w 0x229413583bb0786 0xa6c432888d0256 0x151c0cc87d11c02 0xf444d89470462) (w 0x21ec45580251172 0x8c447800f0f62 0x960048021116e 0x22641598d49174d)) (q (w 0x28c416682c702ae 0x178c4d2872b0db2 0x22ac2608ecf082a 0x27a201ec07910f6) (w 0xf429a8ecf01b6 0xb5403c887b0982 0x11f201ec00908aa 0xc6423b80d7077a))) (q (q (w 0xab2020c0090526 0x1c0425c80ed0096 0x47c0ba8a2f19e2 0x157402784550776) (w 0x1f4400a804580f2 0xf445c85df0082 0x22ac22a83b70fde 0x223c00787b110f6)) (q (w 0x9401088b70046 0x29e41598676802b 0x120c11e87d10436 0x95c095837500a6) (w 0x223c43d88ab10ca 0x1ec403c88b70046 0x8401282d5001e 0x87c452403d8012)))) (q (w 0x38044e8888d0da6 0x251c2a383370332 0xb542ae803d1172 0x21ec01280151136) (w 0x8c447800f0f62 0x560048021116e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,633902377916814773215571378228),(1,2040039),(2,67),(3,19949194611137382822494212),(4,53),(5,4685909891718528180241),(6,1445708813008863312),(7,1253500),(8,31133049948863736691630088),(9,9445881521098660233415),(10,2031740),(11,631416521322206814367086944308),(12,126455716831273),(13,136901613223976),(14,557121379397147134585754427417),(15,153933305790469),(17,1761404),(19,1040449724644319378),(21,210015244525647),(22,2039848),(23,6789145001034830217362),(24,175930249388061),(25,562972495356043286),(26,631424985684728186171980677172),(27,4685909895568966475801),(28,8560081975006121230376),(29,122060220391571),(31,2576128492270977010578282833453076),(33,175930383761463),(34,2515281265274554548464192892149785),(35,129757875568680),(36,68723436609558),(38,486445939729858608),(39,468427693399597064),(42,70126220951320829761740840),(44,5699671567436432561671309776625672),(45,1761437),(48,571990141716209686),(49,59847953106111429574983815),(51,9445881507353959063697),(52,802218394754248917523376709640),(57,279245718563242001),(63,84121834545192),(64,136349643415576),(65,80274080735272),(67,1153061709319495839),(68,9408960997054657331287),(69,563003285104361501),(70,68725986803741),(71,42373686098336869329555424714032578600),(72,117655797940248),(73,136903559970902),(74,49183545378065376905500901325257498645),(79,8486511150048356261913),(80,6789117975588439728180),(81,8486186890875252695064),(85,500916415404681201276350636928748671680556),(88,631416521322206814367288270989),(89,5866753748655930482821),(92,8043748798369816019090),(93,572013783363805209),(95,62870599701049876713373736),(99,123315045764145496264917058),(100,62266616406588479379767441),(104,1121519462786007127),(105,2576128492271936268294464018259972),(106,1761433),(108,1153061707440169105),(112,116010960257179),(116,140204578291884),(125,828752501658509364),(131,6789185535630768283700),(133,631419243840446822990715346996),(135,10268876852),(142,2765597328194372433745873148963486484619264040),(143,31133418946813199999377416),(146,9187442388852374167593),(153,463924093771833366),(154,9798992004),(156,136903627317395),(157,87421443301508),(159,4685959440663499636798),(160,1261038134314082312),(166,923341288241307793),(167,140202430685341),(173,689133765310586932),(174,3800421125340789022751),(186,463924090684776468),(188,4685936918815998140457),(191,123155570753623),(192,463918594066161684),(193,6491064351629503786345736930795526),(196,1657385142991847465),(198,103915527053364),(202,1585335794821365789),(211,15101255830),(212,711638567025606697),(216,8523413628902086877201),(219,572010484359356478),(224,7637744768020833730696),(225,16913375373),(231,12013690932),(240,77075441183528923159470132),(245,963854438668599336),(248,69825297088567),(253,11073388584),(255,1315079681179164676),(256,122060220309636),(257,5699946427908623709624526084317192),(259,32989040074777),(260,176477455179807),(262,707144865218076712),(263,801735851965055028),(264,11074052148),(271,1042376948950021300462459101209),(272,1130506872912248884),(274,56628540022791),(275,14429691956),(279,127004801294376),(282,126455515504681),(283,140204444491995),(284,115462076678196),(288,732948758678933967724783665156),(293,1441220604396380189),(295,53332153065494),(297,6789194543930004275240),(298,8301967165713808564359),(299,136351858229289),(300,8560118003803140194344),(309,16644882537),(313,109411407282228),(316,69825901371471),(317,9408979025201693409332),(318,125732196197388330813562902),(319,136901614051380),(320,140202699579596),(322,126034501461787381667758092),(329,10537312308),(331,828760198978109492),(332,123159664394264),(337,136904097587406),(339,17181909032),(340,193520556761167),(349,123709756727431),(350,4685968447862754172969),(359,846774597487591476),(368,140754199969832),(369,12550823988),(370,846777896022474804),(376,210015244574767),(378,103916265316404),(379,103916265185332),(380,77076658808251026444042385),(382,463924094242054166),(383,101715093651496),(384,1044959368162885684),(388,572010484359159839),(391,74958714018889371769864217),(393,16712015912),(395,1585335794821455903),(397,15638257704),(399,14094114868),(401,136355080093737),(403,123707407442073),(404,252565762797351157964002607108),(405,9150296695275786788886),(408,14899929286),(409,115461875507252),(417,1148536115768320150),(422,1711436584051908637),(425,1022418281489924148),(428,968361341596360756),(431,118210654609460),(435,1044959371517657128),(439,53332152868895),(444,119998505633616957727252489),(452,12819210398),(458,175926021685289),(463,1153061707239350462),(466,9408879932265995821215),(468,8053940326),(475,3579060207450451075097),(481,3837386685925652897799),(488,633902377916765206679555047476),(489,126458200121478),(495,1914090322020401200),(497,463904850170945561),(503,32039854985043497655418929),(510,14429659188),(514,828760198978150452),(524,1794196),(527,140754468184116),(533,37782769001919817948831761),(536,15503237160),(540,140754199715892),(541,1040455223410835663),(542,463904850170945558),(548,9298194909239468957721),(549,1153061707776221399),(550,193522435891277),(557,9445881510103208353982),(567,738676660283441285),(578,572013781551865897),(582,123159664861280),(600,103365100068916),(618,572004985123184665),(620,42540468493656437207741907895025860660),(621,69825901027369),(631,1013431975908974737),(639,1585336894333091927),(640,117658012852310),(646,138554371514557),(649,633900261816902501809832304760),(662,7933045764797969539097),(670,216195324652494868),(674,129757539770420),(703,3837229025851619811336),(709,138554371571884),(719,13503584176538181550126),(722,14698094644),(725,1130504672546816052),(727,950360687451996212),(728,1761413),(730,55616233072508736563707913),(740,1842040974185308206),(755,5866771763054439981108),(761,1148554809277931677),(767,193520556695583),(794,10920940892388331929625),(796,1148548761762881695),(813,3318031),(816,3481873),(829,3514649),(830,62870046267194771252543621),(832,270242368672964630),(846,3481897),(848,3547433),(851,1783483730447679532),(853,1819512527466643500),(858,140202833797270),(867,14942340130748496445506),(876,3547457),(877,3252549),(890,14610298737421724516418),(892,68725986631709),(896,3837283093786361249800),(932,3481969),(938,1679508),(945,3416445),(946,1117012568181407864),(954,54500498020120385993879010974596907074),(988,14942159953224739758086),(1022,83572547723273),(1023,14631452878),(1033,127556503502996),(1086,1116972980930379896),(1118,175925887426591),(1132,31435871731111196889497625),(1134,3383607),(1135,2287643984011888607240),(1139,1720341),(1140,15101321431),(1141,210015244574782),(1152,2056340),(1154,3209981193195327004680),(1157,3383679),(1163,14631420108),(1171,572013784035213392),(1178,3514721),(1220,1148557009912398008),(1228,9445881507353287975065),(1236,8301967182756440096913),(1238,139104932864148),(1241,1121498015665127448),(1246,139104932864188),(1249,12101528030948404568089),(1253,77380661294707545067479190),(1255,62870046294216368882516103),(1256,21475328041),(1268,3579091732647842619414),(1271,3837359667078345834504),(1280,572008833883758614),(1281,8080520668986331078804),(1291,2810167),(1295,23623114844),(1301,436875554885640197),(1303,436887649513685000),(1304,3547417),(1305,436899743067701256),(1313,3837359667078345818120),(1317,227054990057503),(1331,3579082725447514095624),(1334,138551150108828),(1336,1261038134985170951),(1353,123709756727494),(1358,69826370830391),(1362,436899744141484054),(1368,711622073814540342),(1374,9408884439714182652111),(1376,69823015346198),(1381,1116971880478351369),(1397,138548934582326),(1398,1135033560404377661),(1409,1720444883154198590),(1425,16845930644),(1434,33249260505569136455524390),(1439,13503584176538181550119),(1440,711652309847171095),(1452,9150553421901131186296),(1458,572010484828921881),(1469,238052791263291),(1470,19949194611138482535448580),(1472,175930249535519),(1479,140752589545632),(1481,1396146123605008409),(1483,262470492037476332793191866409),(1485,3837202016899514548232),(1486,31434100668027089981849608),(1497,227053312335894),(1502,1657384043480219689),(1512,31433842382079911780335624),(1514,257520848090832956003411238920),(1515,123159329734855),(1520,463918594066292758),(1533,69825901084720),(1534,716156463525953590),(1535,7564011834922329342097),(1536,9445881521099196719263),(1543,170427993546777),(1554,139104932864184),(1555,140204444491960),(1558,9408965504507206557855),(1577,227054990180374),(1580,563003285842878486),(1581,1261055727171264537),(1584,137454457340082),(1591,1396163717401862169),(1594,34088887443478),(1599,77380661294709194334920854),(1605,175926021529617),(1635,1148557009912316094),(1636,1720444883154165815),(1640,175930249289745),(1651,69824827326495),(1653,14899929223),(1656,468427693735067656),(1665,153933305790481),(1668,193520556818509),(1676,163286000001062),(1689,15089828501747556081668),(1693,1071984270166999175),(1714,828750302635261975),(1719,2535563670948496279326199804018734),(1720,309517049676330112222436499502),(1726,631424380963437869832120541304),(1732,69825901371479),(1756,463918594066292761),(1763,76170886807767536089759877),(1766,9150301217023463555192),(1767,9150598490336890331256),(1769,9150598493085333971064),(1771,9408956492908697215096),(1787,1148555357825917087),(1792,9408956494009484279928),(1892,14631420101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2542541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c0410a806504b1 0xb400a402191b2 0x8c2248092804b 0x54001800f0f66) (w 0x36243da4025804a 0xc4c61289890532 0x2400187ab0036 0x10600180a2807b)) (q (w 0x26b461282f71379 0x104049404b8012 0x540258299001e 0x186a020c023004a) (w 0x2cd43cb858d010e 0x87416a83bb06de 0x1ed431185df0f42 0x1eac01e82990082))) (q (q (w 0x8c0498003001e 0x3e01280150096 0x13046c4803710bd 0x24c0078003013e) (w 0x9400a804b0046 0x154422a8020806f 0x36e40fd801b0626 0x8600483bb0256)) (q (w 0x6c189898910d1 0x1143e0403d8012 0x188c20f800510c2 0xdc010803d10d2) (w 0x8c0498025001e 0xb82010c009002a 0x188c42e8db90036 0xdc0258021113e)))) (q (q (q (w 0x8c0498025001e 0x9ea00dc009002a 0x1fa425b8cc7070a 0x4ac15383b713d2) (w 0x2254311845510be 0x3c01b801b1152 0xc04980250096 0x3e0048023002a)) (q (w 0x5600481eb0f4d 0x3c00a80d50101 0xcdc26081f0802b 0x7ec08782ff05ca) (w 0x5400780810012 0x94c02e816c8037 0xecc144813500fe 0x3ec19982e306ca))) (q (q (w 0xb942d78297064e 0x3c2f5810f05fe 0x204010c00903f6 0x11fc007801b0532) (w 0xd242424015802a 0x8e2e5800e8037 0x9600780d50a01 0x11ba01bc0090bcd)) (q (w 0x2ef201ec0090422 0x115427f83950bda 0x1b643a489350aba 0x33243b8876d0ede) (w 0x2e3a020c00f06ea 0x7645c7404583be 0x1f441a48ce70fde 0x17ac011862b008a))))) (q (q (q (q (w 0x169448b800f0c02 0x1040bf810f0eaa 0x20400a80250012 0x14342944015801e) (w 0x3c2f5831b008e 0xcca012c00903f6 0x53c0838df71d92 0x2408785ab0b5e)) (q (w 0x37340eb811c8083 0xa5416c85450f1e 0x1f441b2808b0512 0xdbc22a87ef0082) (w 0x123417180231172 0x10141a982e503d6 0x7ec06a802105fe 0x43c00a800f0bd6))) (q (q (w 0x168c60040218012 0x324764818d1646 0x371a022c009029e 0x73c630404b8766) (w 0x71c09a861301c2 0x2bc08780b305f2 0x14600485a10c72 0x14e00483fd0121)) (q (w 0x2e041548b97072d 0x3164367871f1a12 0x142468a4b0986 0x1761b9812f08fe) (w 0x373c277824b0fa1 0x242d28c8b0f1e 0x22e470083730412 0x3c455805d0eaa)))) (q (q (q (w 0x4202ec009021e 0x1b622b807705a6 0x2ffc031cbd700c5 0x2c40c68235139e) (w 0x204a037c00918fe 0x375c0a683ad05ea 0xdc0b3813500de 0x1e3c032803d1b9a)) (q (w 0x14bc03680110646 0x7442f58631021e 0x123422a808b0fa2 0x2416a800f08fe) (w 0x2cfc5ce859e8023 0x1b1c36d873f00d2 0x13c25584a70dea 0x157400280770362))) (q (q (w 0x1362034c45505aa 0xfc427985a107a2 0x1464034878f008a 0x1f440e88011114a) (w 0x18c416a84550116 0x43c00785eb091a 0x1fbc23f88b91156 0xd2008c00900ba)) (q (w 0x24087831f1202 0xb542ae842a806b 0x57c108804a808b 0x110430b89a91b9a) (w 0x373c05080af1332 0xc8c1e980450f1e 0x3c2f5852f043a 0xd412a87d11ba6)))))) (q (q (q (q (q (w 0x169408787550eca 0x196c39f404b8012 0x2f40c480a7167e 0x86c10b86610e92) (w 0x116403b80450daa 0x1be16a855d19a2 0x37342a281c30cf9 0x373c057899900a2)) (q (w 0x229428c806f0f1e 0xd43e882550096 0x7646e98765083a 0x1fbc00885a50eaa) (w 0x22e4029847f00ba 0x17ac08780210046 0x460048015001e 0x5c0f08083017d))) (q (q (w 0x240ed84e50526 0x51c02f810a802b 0x2b461681cd0442 0xa4c00b81e1070e) (w 0x5e00481db09ca 0x4600780110101 0x2c0c1c9844d1ae1 0x242c36b872b05e2)) (q (w 0x9e4339867b1462 0xd607680d28043 0xc5c2ff82231add 0x11340028b93117a) (w 0x1dc45bd83ee8097 0x249c475857b0976 0x9ac452813f17f6 0x14622a81b71156)))) (q (q (q (w 0x146418d802706cd 0x2343e8835900a2 0x1418483750fde 0x8c44d8455001e) (w 0x74c18740518012 0xb3c10783371396 0xd0c1da80130b82 0x46409187ef09e2)) (q (w 0x17ac318801103f6 0xa4c02888b9001e 0x14e004802304d6 0x1d2449a80ab143d) (w 0x81c36086c3068e 0x17622a8005181e 0x2d64054808f0399 0x1743f784f103a6))) (q (q (w 0x1c10680cd10fa 0x7c032806b1596 0x22e4002815502a2 0x14c024826b00a2) (w 0x3c44d80110fa2 0x1e0048023114a 0x1fbc1af83590171 0x237436b872b0096)) (q (w 0x1c339867b1462 0x229422580530092 0x18c4008889b1156 0x14445c800f0bd6) (w 0x2401187d10526 0x9c1c4839e800f 0x12c476482810b16 0x2af40128367082e))))) (q (q (q (q (w 0x17ac28c831b008e 0x7e00481fb001e 0x1b6451882250305 0x2340ca83710e56) (w 0x22e400f88a5000e 0x142f5863100a2 0x115400780111156 0x150a003c0231136)) (q (w 0x146418d8d3b0472 0x2a742c6858f114a 0x1f44007834908d2 0xcaa00fc009044e) (w 0x22e435a811916b2 0x16c40078349003e 0x223c00382270fa2 0x1dd2003c0090046))) (q (q (w 0x314c373871f089a 0x9ac45283bb05fa 0x7e22a88ab000a 0x12c4145805510f9) (w 0x941b384170b16 0x146418d80470862 0x7ec00785eb003e 0x226c00880070256)) (q (w 0xde200fc0090046 0x5543538c6f142e 0x2ecc63a8673068e 0x9e0958049000a) (w 0xe9c3c78acb0afd 0x17146be852b03c2 0x17ac0d682cf0386 0x12e0048293001e)))) (q (q (q (w 0xcdc1878dcf0029 0x1fbc0a781d50096 0xa4c3aa802706e6 0x22ac0fd800f0fa2) (w 0x2ec45c801f0256 0x441dd88d90446 0x8c452826b000e 0x64414240158012)) (q (w 0x7fc168834d0afa 0x3b43dc868d0d56 0xd2413e87630302 0xeec46c8223002a) (w 0x1413588a50786 0x3c01180491156 0x2400880070256 0xb642c683de802b))) (q (q (w 0x1e3c2a4867908b2 0x194041805702aa 0xa2c180822f0072 0x15e420b858b0962) (w 0xc6c023802506ce 0x3c2f580150a32 0x1c008812b03f6 0x252003c0090046)) (q (w 0x8446f81571a32 0x1e4002821d0aae 0x1f4200ac00906ea 0x7e0118009044e) (w 0x1ee4350868d0481 0x290c39583bf0052 0x115450f8cf114ce 0x1e4002821d0aae))))))) (q (q (q (q (q (q (w 0x3c2578011000e 0xca2010c009003e 0x28c44858a710056 0x1cac38f80e701da) (w 0x157450f8cf11466 0x440038079000a 0x8400f800f095e 0x1fba010c023111e)) (q (w 0x5540a081190686 0x33c439583b51462 0x8445c855d143e 0x1c03c800f095e) (w 0x8c447801f0022 0x961b983e28043 0x22e435a8b590fde 0x1c008800f0036))) (q (q (w 0x8444d85b1003e 0x2a4a00fc023111e 0x1ffc23b82bb04e6 0x226c00f88a50876) (w 0x8c44784690042 0x2d94008401f8012 0x7843c74021803e 0x13ec4558069074a)) (q (w 0x22e422a83b70fde 0x375c0048db9114a 0xedc3f780211172 0x1464007875508aa) (w 0x4400f8db9114a 0x241498023000e 0x373c19b8a028043 0x1cc289878f00c2)))) (q (q (q (w 0x17ac30083750c56 0x1fbc0ea82930256 0x2403c82d5120a 0x340c2d08202804f) (w 0x53c3c7891708b2 0x1fbc01388b9002e 0x52c16a8257120a 0x2294095847f00f2)) (q (w 0x226c3aa855d1b72 0x146400782930042 0x4400f8db9114a 0x5e0048023000e) (w 0x4ac00b80330fa1 0x3c0038023003e 0x1e01188650022 0x12bc25b800d13a1))) (q (q (w 0x11dc3ca82010692 0x1ea422a805b08d2 0xb42d8800f01aa 0xdcc21e400d800e) (w 0xec3d087ab0f2e 0x46467581350272 0xb400681a711d2 0x174400180910b62)) (q (w 0x15bc15e400d800e 0xd2008c557002a 0x1f2c576803f095e 0x17ac00883a900b6) (w 0x6c02d87c88023 0x55a008c011112a 0x16c3e0805911ce 0x218442f885d00f2))))) (q (q (q (q (w 0x142e880030022 0x3c003802d08d2 0x2b041f18aec8023 0x6a200ac5eb06ea) (w 0xec00a885f15d6 0x23a408c8ceb026a 0x17ac0088227034e 0x16c40168003001e)) (q (w 0x14f2008c009000e 0x87416a847701ca 0x14b444a401588d2 0x14b442e40178aba) (w 0x15742348017002a 0x189c22d40158006 0x10f401283690fe6 0x29b407440178006))) (q (q (w 0x175c00983890002 0xc113862708b6 0x241518331086e 0x21a400b88a88003) (w 0x80409a803b0002 0x69c474811919d6 0xb42d88011002a 0x1c001800f0bd6)) (q (w 0x4601680068003 0x2f4451583bf16f9 0x11540ba8a2f0116 0x154c16a800f00f2) (w 0x2400380031112 0x1f942f987c68027 0x237436a8b930062 0x221c31a86970d3a)))) (q (q (q (w 0xb542a988930026 0x3c008821d024a 0x4444885b000a 0x60038003001a) (w 0x9fc0ee8d651401 0xa4c0bc87ab0f16 0x130400583750006 0x2bb4021400b8012)) (q (w 0x1dc436c800b02f2 0x2e00185eb1992 0x4ea006c4db0021 0x7640b5817102b6) (w 0xc9c5768ce70fd2 0x2c08780d104fe 0x3c2f5800d0f56 0x4400080070006))) (q (q (w 0x4400084d50012 0xdbc2da8a2e8017 0x1b41dd821d04fe 0x64031400d8012) (w 0xc05881c10186 0x4d405781d309e6 0x28bc01b8065007a 0x245c3da87731682)) (q (w 0xa4c3aa8419001a 0xeec27d821d031e 0x2c5f0811900da 0x2400080070022) (w 0x5b40328a2e801b 0xeec10e810f04fe 0x1be43ca40138012 0x2f8408c800d0026)))))) (q (q (q (q (w 0x440038001001e 0x1e4c05087f2801b 0x1f541a4804502ba 0x43c13f8c27064e) (w 0x2410e8007001e 0x1ff41b98b9a8027 0x15742f980d90f2e 0x56003862705aa)) (q (w 0x5743b980670f2d 0x543ca8349008a 0x4c3da8627046e 0x3c10e800d0532) (w 0x44000847f000e 0x4dc017400d8016 0x1f2c0e8804102d6 0xdbc22a87e90116))) (q (q (w 0x9fc16a8c270112 0x343d588a9021e 0x40038003001e 0x36004800b0022) (w 0x13f406385c90099 0x46dc800c8027 0x85c00940158022 0x93c5e88bd50bda)) (q (w 0x1e455284550d02 0x3409580050aba 0xb542e883a90002 0x3c00380150022) (w 0x1f2c2f987e88027 0x225403c8033120a 0x4006812b0026 0x4416a800b1152)))) (q (q (q (w 0x3c0038003002a 0x744558811e8017 0x360b6816b00ca 0x1f7c5fe82110081) (w 0x1f0400681190266 0x13ec22a862d0116 0xc42f800f0bd6 0x1e8421c810f1366)) (q (w 0x2c00082d5000e 0x2ff2006c0090022 0x7640b5817102b6 0xc9c4348aeb0352) (w 0x43c0068299184e 0x3c2f587a11366 0x217c008800108fe 0x2400380030016))) (q (q (w 0x1c0469980c6801b 0x115402789ef1456 0xb5403c83bb02ea 0x4002800f0aa6) (w 0xc42f88610022 0x4e005800d000e 0x17cc0ea801d10d1 0x1bbc5188c5b0fbe)) (q (w 0xa4c23e83a71386 0x87c36980310f82 0xb542a9801310ba 0x44005885f001a) (w 0x140038003001e 0x90002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h56 h58 h59 h64 h91 h96 h106 h108 h110 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2542541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z908 u50 50),(R u37 Z1906 37),Z3211⟩,⟨⟨Z178,Z4100,Z178,Z178⟩,(R u21 Z1083 21),Z2188,Z3452⟩,⟨(R u106 Z492 106),(R Z1338 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716⟩,⟨Z648,Z1572,(R Z2778 u50 50),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z953,(R u37 Z1960 37),(R Z3263 u123 123)⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1132 21),(R u101 Z2320 101),Z3515⟩,⟨Z517,(R (R Z1443 u91 91) u96 96),(R u114 Z2583 114),Z3759⟩,⟨Z709,(R u101 (R u65 Z1692 65) 101),Z2849,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4034 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1013 u28 28),Z2009,Z3325⟩,⟨Z400,(R u85 Z1171 85),Z2388,Z3577⟩,⟨Z551,(R u32 Z1512 32),Z2639,Z3825⟩,⟨Z763,Z1782,(R u121 Z2941 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4059 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2058 u100 100) u120 120),Z3395⟩,⟨(R u65 Z450 65),(R (R Z1232 u96 96) u120 120),Z2416,Z3639⟩,⟨Z603,(R Z1548 u96 96),(R u114 Z2675 114),Z3868⟩,⟨Z818,(R (R u36 Z1842 36) u44 44),(R u121 Z3137 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,(R u37 Z1910 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z190 u100 100),Z4126,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨(R u106 Z498 106),(R (R Z1362 u25 25) u28 28),Z2470,Z3724⟩,⟨(R Z666 u69 69),(R (R Z1600 u91 91) u96 96),Z2799,Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,(R u37 Z1972 37),Z3302⟩,⟨⟨Z331,Z4153,Z331,Z331⟩,(R u21 Z1142 21),Z2333,Z3522⟩,⟨Z521,(R (R Z1470 u25 25) u61 61),(R (R u114 Z2591 114) u122 122),Z3763⟩,⟨(R Z721 u110 110),(R u36 Z1725 36),(R Z2855 u120 120),Z3931⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1017,(R u56 Z2019 56),Z3331⟩,⟨Z404,(R u56 Z1189 56),Z2392,Z3602⟩,⟨(R Z564 u91 91),(R u32 Z1516 32),(R Z2645 u123 123),Z3829⟩,⟨Z773,Z1809,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨Z149,(R Z4064 u91 91),Z149,Z149⟩,(R u85 Z1064 85),(R u121 (R u106 Z2093 106) 121),Z3415⟩,⟨Z462,(R Z1282 u91 91),Z2421,Z3654⟩,⟨(R Z613 u108 108),Z1553,(R (R Z2698 u100 100) u120 120),Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),Z3155,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z929 114),(R u101 Z1932 101),Z3240⟩,⟨⟨Z284,Z4131,Z284,Z284⟩,(R u85 Z1109 85),(R (R Z2219 u108 108) u123 123),Z3501⟩,⟨(R u106 Z503 106),(R (R Z1366 u28 28) u59 59),(R (R Z2484 u108 108) u110 110),Z3747⟩,⟨Z689,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2812 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u101 Z1987 101),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z343,Z4159,Z343,Z343⟩,(R u85 Z1157 85),(R Z2352 u42 42),Z3563⟩,⟨Z532,(R u85 Z1490 85),Z2613,Z3789⟩,⟨Z743,(R u114 Z1757 114),(R u56 Z2878 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1033,(R u56 Z2025 56),Z3339⟩,⟨(R u1 Z411 1),(R u56 (R u32 Z1197 32) 56),Z2401,Z3615⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,(R u56 (R u36 Z2653 36) 56),Z3854⟩,⟨Z804,(R Z1814 u100 100),Z3052,Z3958⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4086,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1069 85),(R u121 Z2106 121),Z3428⟩,⟨Z473,Z1317,Z2427,Z3661⟩,⟨(R Z617 u108 108),(R u32 Z1558 32),(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z3186,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R u101 Z1938 101),(R Z3258 u123 123)⟩,⟨⟨Z288,Z4136,Z288,Z288⟩,Z1128,Z2276,Z3509⟩,⟨Z512,Z1436,(R u121 (R u114 Z2516 114) 121),Z3754⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2823,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u91 91),(R u101 Z1997 101),Z3320⟩,⟨⟨(R Z352 u69 69),Z4166,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),Z2383,Z3569⟩,⟨Z542,(R u32 Z1501 32),(R Z2619 u59 59),Z3820⟩,⟨Z753,(R u36 Z1771 36),(R (R u56 Z2884 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4052 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R u56 (R u36 Z2030 36) 56),Z3384⟩,⟨(R u65 Z440 65),(R u56 (R u32 Z1202 32) 56),Z2412,Z3619⟩,⟨Z594,Z1544,(R u56 (R u36 Z2664 36) 56),Z3862⟩,⟨Z810,(R u36 Z1834 36),(R (R Z3100 u122 122) u123 123),Z3962⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4092,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3436⟩,⟨Z486,Z1328,Z2434,Z3668⟩,⟨(R Z643 u5 5),(R u32 Z1562 32),Z2753,Z3898⟩,⟨Z897,(R u101 Z1898 101),(R Z3206 u122 122),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z920,(R u37 Z1907 37),Z3231⟩,⟨⟨Z179,Z4101,Z179,Z179⟩,(R u21 Z1085 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3458⟩,⟨(R u106 Z495 106),(R Z1339 u122 122),(R (R Z2459 u16 16) u64 64),Z3719⟩,⟨Z656,Z1579,(R u114 Z2796 114),Z3904⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1961 37),Z3291⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,(R u21 Z1133 21),(R u101 Z2322 101),Z3517⟩,⟨Z518,(R (R Z1445 u91 91) u96 96),(R u114 Z2586 114),Z3760⟩,⟨Z718,(R u101 (R u65 Z1698 65) 101),Z2850,Z3926⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),Z2011,Z3326⟩,⟨Z401,Z1180,Z2389,Z3578⟩,⟨Z556,(R u32 Z1513 32),(R Z2641 u123 123),Z3826⟩,⟨Z768,Z1785,(R u121 Z2942 121),Z3947⟩⟩,⟨⟨⟨Z139,(R Z4060 u91 91),Z139,Z139⟩,(R u85 Z1060 85),(R (R Z2060 u100 100) u120 120),Z3397⟩,⟨Z455,(R u121 Z1268 121),Z2417,Z3641⟩,⟨Z605,(R Z1549 u96 96),(R u114 Z2677 114),Z3874⟩,⟨Z821,(R (R u36 Z1843 36) u44 44),(R u121 Z3138 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z924 114),(R u37 Z1911 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z268 u5 5),Z4127,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1106 85),(R (R Z2196 u41 41) u59 59),Z3491⟩,⟨Z499,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2481,Z3742⟩,⟨(R Z669 u69 69),(R (R Z1601 u91 91) u96 96),(R Z2803 u120 120),Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4018 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,Z1983,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,(R u21 Z1143 21),Z2343,Z3524⟩,⟨Z522,(R u85 Z1475 85),(R (R u114 Z2592 114) u122 122),Z3764⟩,⟨(R Z722 u110 110),(R (R Z1737 u42 42) u50 50),(R Z2856 u120 120),Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,Z2020,Z3333⟩,⟨Z405,(R u56 (R u32 Z1191 32) 56),Z2394,Z3612⟩,⟨Z565,Z1517,(R Z2646 u123 123),Z3830⟩,⟨Z774,Z1810,(R u58 (R u57 Z2947 57) 58),Z3954⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4083,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1065 85),(R u121 (R u106 Z2096 106) 121),Z3417⟩,⟨Z465,Z1288,Z2424,Z3656⟩,⟨(R Z614 u108 108),(R u32 Z1554 32),Z2700,Z3883⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),Z3158,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,(R u101 Z1934 101),Z3241⟩,⟨⟨Z285,Z4132,Z285,Z285⟩,(R u85 Z1110 85),(R (R Z2220 u108 108) u123 123),Z3505⟩,⟨(R u106 Z504 106),(R (R Z1367 u25 25) u59 59),(R Z2485 u110 110),Z3749⟩,⟨Z690,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2813 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u91 91),(R u101 Z1988 101),Z3317⟩,⟨⟨Z344,Z4160,Z344,Z344⟩,(R u85 Z1158 85),(R Z2354 u42 42),Z3564⟩,⟨Z534,(R u85 Z1493 85),(R (R Z2615 u49 49) u59 59),Z3791⟩,⟨(R Z746 u16 16),(R u114 (R u106 Z1758 106) 114),(R (R u56 Z2880 56) u64 64),Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,Z2026,Z3341⟩,⟨(R u1 Z417 1),(R u32 Z1199 32),Z2408,Z3616⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,(R u56 Z2654 56),Z3858⟩,⟨Z805,(R Z1815 u100 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R u85 Z1073 85),(R u106 Z2152 106),Z3432⟩,⟨Z476,Z1320,Z2428,Z3663⟩,⟨Z618,(R u32 Z1559 32),(R u101 (R u85 Z2742 85) 101),Z3895⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z3188,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u101 Z1941 101),(R Z3259 u123 123)⟩,⟨⟨Z291,Z4138,Z291,Z291⟩,Z1129,(R u37 Z2278 37),Z3510⟩,⟨Z513,Z1440,(R u114 Z2573 114),Z3755⟩,⟨(R Z697 u16 16),Z1659,Z2824,Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u101 Z1998 101),Z3321⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,(R u85 Z1168 85),Z2385,Z3570⟩,⟨Z543,(R u32 Z1503 32),Z2626,Z3822⟩,⟨Z756,(R u36 Z1773 36),(R (R u56 Z2885 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4055 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1040,(R u56 Z2031 56),Z3388⟩,⟨(R u65 Z443 65),Z1214,Z2413,Z3620⟩,⟨Z596,Z1545,(R u56 Z2665 56),Z3863⟩,⟨Z812,(R (R u36 Z1839 36) u44 44),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,(R u21 Z1078 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3437⟩,⟨Z488,Z1331,Z2435,Z3670⟩,⟨(R Z644 u5 5),(R u32 Z1563 32),(R u56 Z2767 56),Z3899⟩,⟨Z900,(R u101 Z1901 101),(R (R Z3207 u110 110) u122 122),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,(R u37 Z1908 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z181,Z4102,Z181,Z181⟩,Z1102,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3465⟩,⟨Z496,(R Z1340 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3721⟩,⟨Z657,Z1595,(R u114 Z2797 114),Z3905⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z956,(R u37 Z1969 37),Z3293⟩,⟨⟨(R Z323 u5 5),Z4151,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1140 21),(R Z2325 u110 110),Z3519⟩,⟨Z519,(R u21 Z1449 21),(R (R u114 Z2588 114) u122 122),Z3761⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1703 65) 101),Z2851,Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u36 Z2016 36),Z3327⟩,⟨Z402,Z1182,Z2390,Z3579⟩,⟨(R Z559 u91 91),(R u32 Z1514 32),(R Z2642 u123 123),Z3827⟩,⟨Z771,Z1791,(R u121 Z2943 121),Z3948⟩⟩,⟨⟨⟨Z141,(R Z4062 u91 91),Z141,Z141⟩,(R u85 Z1061 85),(R (R Z2062 u100 100) u120 120),Z3399⟩,⟨Z459,(R u121 Z1271 121),Z2418,Z3644⟩,⟨Z608,(R Z1550 u96 96),Z2682,Z3875⟩,⟨(R Z829 u96 96),(R (R u36 Z1844 36) u44 44),(R u121 Z3143 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z925 114),(R u37 Z1913 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z2214,Z3495⟩,⟨(R u106 Z500 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2482 u108 108) u110 110),Z3745⟩,⟨(R Z670 u69 69),(R u32 Z1608 32),Z2806,Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1985 101),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,(R u21 Z1144 21),Z2344,Z3525⟩,⟨Z528,(R u85 Z1481 85),(R (R u114 Z2593 114) u122 122),Z3784⟩,⟨(R Z723 u110 110),(R u114 (R u106 Z1755 106) 114),(R u56 Z2869 56),Z3934⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1028,(R u36 Z2022 36),Z3335⟩,⟨Z406,(R u32 Z1193 32),Z2395,Z3613⟩,⟨Z567,Z1520,Z2647,Z3831⟩,⟨Z775,Z1811,(R u58 (R u57 Z2950 57) 58),Z3955⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u85 Z1066 85),(R u121 (R u106 Z2100 106) 121),Z3424⟩,⟨Z470,Z1305,Z2425,Z3658⟩,⟨(R Z615 u108 108),(R u32 Z1556 32),(R u37 (R u21 Z2710 21) 37),Z3884⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1882 37),Z3178,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R u101 Z1935 101),Z3245⟩,⟨⟨Z286,Z4134,Z286,Z286⟩,(R u85 Z1111 85),(R (R Z2221 u108 108) u123 123),Z3506⟩,⟨(R u106 Z505 106),Z1434,(R Z2486 u108 108),Z3752⟩,⟨Z691,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u56 Z2814 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z984 u91 91),(R u101 Z1995 101),Z3318⟩,⟨⟨Z345,Z4161,Z345,Z345⟩,(R u85 Z1159 85),(R Z2355 u42 42),Z3566⟩,⟨Z538,Z1496,(R (R Z2616 u49 49) u59 59),Z3792⟩,⟨(R Z747 u16 16),Z1765,(R (R u56 Z2881 56) u64 64),Z3939⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u56 (R u36 Z2028 36) 56),Z3372⟩,⟨(R u65 Z434 65),(R u56 (R u32 Z1200 32) 56),Z2409,Z3617⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,(R u36 Z2655 36),Z3860⟩,⟨Z807,(R u36 Z1825 36),Z3096,Z3960⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4090,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3433⟩,⟨(R Z481 u42 42),Z1325,Z2429,Z3665⟩,⟨Z621,(R u32 Z1560 32),(R u101 (R u85 Z2745 85) 101),Z3896⟩,⟨Z883,(R u101 Z1895 101),Z3193,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,Z945,Z1958,(R Z3260 u123 123)⟩,⟨⟨Z293,Z4139,Z293,Z293⟩,(R u21 Z1130 21),(R u101 Z2316 101),Z3512⟩,⟨Z515,(R (R Z1441 u91 91) u96 96),(R u114 Z2579 114),Z3756⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),Z2826,Z3922⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,(R Z1010 u28 28),(R u101 Z1999 101),Z3322⟩,⟨(R Z378 u16 16),(R u85 Z1169 85),Z2386,Z3572⟩,⟨Z545,(R u32 Z1504 32),Z2630,Z3823⟩,⟨Z757,(R u36 Z1774 36),(R u121 Z2939 121),Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,Z2046,Z3390⟩,⟨(R u65 Z446 65),Z1220,Z2414,Z3632⟩,⟨Z597,Z1546,(R u56 (R u36 Z2666 36) 56),Z3864⟩,⟨Z814,(R (R u36 Z1840 36) u44 44),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,(R u21 Z1080 21),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3439⟩,⟨(R u106 Z489 106),(R Z1336 u122 122),Z2437,Z3675⟩,⟨Z645,Z1566,(R u56 Z2768 56),Z3900⟩,⟨(R Z906 u50 50),(R u101 (R Z1904 u69 69) 101),(R (R Z3209 u110 110) u122 122),(R Z3985 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z922 114),(R u37 Z1909 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z184,Z4124,Z184,Z184⟩,(R u85 Z1103 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3467⟩,⟨Z497,Z1358,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3722⟩,⟨(R Z665 u69 69),Z1599,(R u114 Z2798 114),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,(R u37 Z1971 37),Z3296⟩,⟨⟨(R Z326 u5 5),Z4152,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1141 21),Z2332,Z3521⟩,⟨Z520,(R u21 Z1461 21),(R (R u114 Z2589 114) u122 122),Z3762⟩,⟨(R Z720 u110 110),Z1712,Z2852,Z3930⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u56 (R u36 Z2017 36) 56),Z3328⟩,⟨Z403,(R u32 Z1187 32),Z2391,Z3593⟩,⟨(R Z562 u91 91),(R u32 Z1515 32),(R Z2644 u123 123),Z3828⟩,⟨Z772,Z1808,(R u121 Z2944 121),Z3951⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4063 u91 91),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1062 85),(R (R Z2063 u100 100) u120 120),Z3412⟩,⟨Z460,(R u121 Z1280 121),Z2420,Z3652⟩,⟨Z612,(R Z1552 u96 96),(R u114 Z2688 114),Z3880⟩,⟨Z830,(R u37 Z1873 37),(R u121 Z3144 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z927 114),Z1931,Z3239⟩,⟨⟨(R Z272 u5 5),Z4130,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),(R (R Z2217 u108 108) u123 123),Z3500⟩,⟨(R u106 Z501 106),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2483 u108 108) u110 110),Z3746⟩,⟨Z671,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2811 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,(R u101 Z1986 101),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z335,Z4158,Z335,Z335⟩,(R u85 Z1156 85),Z2345,Z3528⟩,⟨Z531,(R u85 Z1487 85),Z2594,Z3787⟩,⟨Z724,(R u106 Z1756 106),(R u56 Z2875 56),Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1030,(R u56 (R u36 Z2023 36) 56),Z3337⟩,⟨(R u1 Z408 1),(R u56 Z1195 56),Z2399,Z3614⟩,⟨(R (R Z586 u16 16) u28 28),Z1525,(R u56 Z2652 56),Z3832⟩,⟨Z776,(R Z1813 u100 100),(R u58 (R u57 Z2953 57) 58),Z3956⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4085,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1068 85),(R u121 Z2102 121),Z3427⟩,⟨Z471,(R (R Z1309 u25 25) u28 28),Z2426,Z3660⟩,⟨(R Z616 u108 108),(R u32 Z1557 32),(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3182 u61 61) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z941,(R u101 Z1937 101),Z3246⟩,⟨⟨Z287,Z4135,Z287,Z287⟩,(R u85 Z1112 85),(R Z2222 u123 123),Z3508⟩,⟨Z506,Z1435,(R (R Z2487 u108 108) u110 110),Z3753⟩,⟨(R Z692 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2815 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z986 u91 91),(R u101 Z1996 101),Z3319⟩,⟨⟨Z346,Z4165,Z346,Z346⟩,(R u85 Z1166 85),Z2382,Z3568⟩,⟨Z539,Z1500,(R (R Z2618 u49 49) u59 59),Z3816⟩,⟨(R Z749 u16 16),(R u36 Z1770 36),(R (R u56 Z2883 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4051 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u36 Z2029 36),Z3378⟩,⟨(R u65 Z437 65),(R u56 Z1201 56),Z2411,Z3618⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,(R u36 Z2657 36),Z3861⟩,⟨Z808,(R u36 Z1831 36),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4091,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3434⟩,⟨(R Z484 u42 42),Z1326,Z2432,Z3666⟩,⟨Z622,(R u32 Z1561 32),(R u101 (R u85 Z2746 85) 101),Z3897⟩,⟨Z894,(R u101 Z1896 101),(R (R Z3205 u110 110) u122 122),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u37 Z1959 37),(R Z3262 u123 123)⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u101 Z2317 101),Z3514⟩,⟨Z516,(R (R Z1442 u91 91) u96 96),(R u114 Z2580 114),Z3758⟩,⟨Z708,(R u37 (R u1 Z1672 1) 37),Z2832,Z3923⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R Z1011 u28 28),(R u101 Z2000 101),Z3323⟩,⟨(R Z379 u16 16),(R u85 Z1170 85),Z2387,Z3575⟩,⟨Z547,(R u32 Z1511 32),Z2636,Z3824⟩,⟨Z761,(R u36 Z1775 36),(R u121 Z2940 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),Z2052,Z3394⟩,⟨(R u65 Z449 65),(R (R Z1230 u96 96) u120 120),Z2415,Z3635⟩,⟨Z599,(R Z1547 u96 96),(R u36 Z2667 36),Z3866⟩,⟨Z816,(R u36 Z1841 36),(R u121 Z3132 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,(R u21 Z1081 21),Z2170,Z3447⟩,⟨Z491,(R Z1337 u122 122),(R (R Z2456 u44 44) u64 64),Z3680⟩,⟨Z647,Z1571,(R u56 Z2769 56),Z3901⟩,⟨(R Z907 u50 50),Z1905,(R (R Z3210 u110 110) u122 122),(R Z3986 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
