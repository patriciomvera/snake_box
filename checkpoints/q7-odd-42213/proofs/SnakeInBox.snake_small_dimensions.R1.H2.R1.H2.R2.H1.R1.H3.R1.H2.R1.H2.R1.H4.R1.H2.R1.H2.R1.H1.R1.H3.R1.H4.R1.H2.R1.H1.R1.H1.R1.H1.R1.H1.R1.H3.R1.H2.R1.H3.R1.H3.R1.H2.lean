import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2654621 : Store4 := (node (node (node (node (node (lf 57349) (lf 127005875364007) (lf 6375989319) (lf 3178813)) (node (lf 112711552868493) (lf 11879702697) (lf 6241869907) (lf 10469269532)) (node (lf 47832447000599) (lf 16845856923) (lf 1153045214430691536) (lf 1376363)) (node (lf 1302559) (lf 106115691421873) (lf 1126035161941164210) (lf 16912449643))) (node (node (lf 873787397950718084) (lf 385059) (lf 5436448785) (lf 3293533)) (node (lf 792713258540826760) (lf 3959857203) (lf 68725987057693) (lf 10940039198)) (node (lf 100615985488019) (lf 95509714830349899919622172) (lf 1925227) (lf 13087719478)) (node (lf 6509813785) (lf 1728707) (lf 68727664902236) (lf 6509813785))) (node (node (lf 13221798021) (lf 7315365933) (lf 1728659) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 16980353181) (lf 12080021539)) (node (lf 84122707067016) (lf 139100905906333) (lf 139104127590573) (lf 138551351017536)) (node (lf 1335331) (lf 1035945575395639430) (lf 17249050817) (lf 1335331))) (node (node (lf 1677795335) (lf 7449468967) (lf 51682885648406) (lf 10200834072)) (node (lf 10537345173) (lf 1107989974220161174) (lf 123710025162959) (lf 1884195)) (node (lf 981871590655615122) (lf 4228309023) (lf 140753461969072) (lf 15436791894)) (node (lf 125905424130181) (lf 7315529805) (lf 3195163) (lf 125905424130181)))) (node (node (node (lf 286727) (lf 97318121824421) (lf 14966989007) (lf 3211583)) (node (lf 918828892453707908) (lf 106114751766697) (lf 14967087323) (lf 100066027552796)) (node (lf 47832446984199) (lf 33539064504349) (lf 129757741859012) (lf 105565196386356)) (node (lf 122606218043535) (lf 1153027620231151792) (lf 2056315) (lf 122606218043535))) (node (node (lf 2483200005) (lf 1433773) (lf 14027448465) (lf 3178861)) (node (lf 936845489248239752) (lf 12282405043) (lf 139103322218715) (lf 105563719991326)) (node (lf 118208171532423) (lf 103916399665309) (lf 1007723) (lf 15436529718)) (node (lf 1946361873) (lf 13758931077) (lf 68726725247036) (lf 1946361873))) (node (node (lf 4765048839) (lf 15906250925) (lf 14832836805) (lf 98965710602256)) (node (lf 29139004497941) (lf 103366241173652) (lf 6510338139) (lf 12885426211)) (node (lf 118757524684936) (lf 9298010295745849426076) (lf 16040911055) (lf 15033983072)) (node (lf 811043) (lf 12175328519692063703106) (lf 3162371) (lf 811043))) (node (node (lf 84122371432583) (lf 12819243183) (lf 9076798002144061571270) (lf 100065759117336)) (node (lf 99516339626117) (lf 1531963) (lf 122609976598687) (lf 1925283)) (node (lf 1286173) (lf 106115691405471) (lf 679987) (lf 15302656096)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 3227941) (lf 6641602578041397330052)))) (node (node (node (lf 1204357) (lf 96768366002340) (lf 16040714439) (lf 3162443)) (node (lf 113810124972175) (lf 12953460909) (lf 16846151899) (lf 117658213859356)) (node (lf 100615582834835) (lf 68723839311925) (lf 129757741613220) (lf 123157382692916)) (node (lf 999903581552459926) (lf 140750441906352) (lf 1007707) (lf 999903581552459926))) (node (node (lf 10000343173) (lf 1532067) (lf 15101206673) (lf 3285391)) (node (lf 10134659219) (lf 12282388627) (lf 15101305037) (lf 123155906297886)) (node (lf 7895918115861830975622) (lf 106115557138589) (lf 2056427) (lf 12885450816)) (node (lf 6509797393) (lf 5839118407) (lf 1153060609606779068) (lf 6509797393))) (node (node (lf 11208302727) (lf 12684992653) (lf 120960776290452) (lf 13087408144)) (node (lf 86321931657363) (lf 1499191) (lf 6510338079) (lf 1335363)) (node (lf 102815008792731) (lf 35738356211759) (lf 16040960209) (lf 1884355)) (node (lf 1859747) (lf 1925325) (lf 3252619) (lf 1859747))) (node (node (lf 92918464454789) (lf 12819226767) (lf 9076798002144061472918) (lf 117657945423896)) (node (lf 6641530511650192507012) (lf 4228341811) (lf 6510321745) (lf 12215189558)) (node (lf 6241624093) (lf 105015911309471) (lf 2023635) (lf 138553498501216)) (node (lf 1324083581831888902) (lf 15906480325) (lf 3309863) (lf 1324083581831888902)))) (node (node (node (lf 1335431) (lf 96768365985928) (lf 8781650092566125265038) (lf 3162451)) (node (lf 927837190414786694) (lf 11879653521) (lf 9224371956933029675162) (lf 10469859356)) (node (lf 118208171548823) (lf 68723570810925) (lf 1071983720075411622) (lf 15772057652)) (node (lf 4362330141) (lf 680003) (lf 16846119099) (lf 4362330141))) (node (node (lf 11074117765) (lf 3288703013) (lf 5839151123) (lf 3187075)) (node (lf 10403111059) (lf 32988906012708) (lf 123709890863261) (lf 15771877406)) (node (lf 1677910037) (lf 139101174472861) (lf 15906676941) (lf 15302393920)) (node (lf 6510092313) (lf 127007486173319) (lf 8188182590) (lf 6510092313))) (node (node (lf 13355901063) (lf 3288719399) (lf 1761367) (lf 15771762704)) (node (lf 10537312403) (lf 34088551759894) (lf 6376054815) (lf 15033172003)) (node (lf 102815008776339) (lf 4362592287) (lf 15906513073) (lf 16912449603)) (node (lf 99517413531813) (lf 1794243) (lf 3178773) (lf 99517413531813))) (node (node (lf 86321394720901) (lf 1450033) (lf 123709622509721) (lf 10201423896)) (node (lf 30238650343447) (lf 16845873339) (lf 1013431976714764496) (lf 14362673238)) (node (lf 990878240020267148) (lf 860289795624386718) (lf 2056371) (lf 16913301628)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 3260715) (lf 100616656707719))))) (node (node (node (node (lf 155653) (lf 127005338427527) (lf 7449731143) (lf 3244349)) (node (lf 95118293049477) (lf 106114751783057) (lf 6376087635) (lf 10940022812)) (node (lf 47832446984211) (lf 1548349) (lf 1594332548849745954) (lf 1925288)) (node (lf 4228112411) (lf 141300197744829) (lf 16577781975) (lf 16913358972))) (node (node (lf 1089541) (lf 483375) (lf 6510223377) (lf 3318163)) (node (lf 936828446616682632) (lf 3557187603) (lf 68725718491165) (lf 11275583518)) (node (lf 118208171532435) (lf 106115557187765) (lf 893035) (lf 117659958689846)) (node (lf 4362330129) (lf 1859779) (lf 68727664902204) (lf 4362330129))) (node (node (lf 2617319431) (lf 11879686309) (lf 14698602707) (lf 9663963152)) (node (lf 1220629) (lf 103915996995749) (lf 139103053652125) (lf 12080930868)) (node (lf 972861642219094152) (lf 7084401006900703232156) (lf 9298226494919463764140) (lf 14362001475)) (node (lf 303139) (lf 581641) (lf 141304224555201) (lf 303139))) (node (node (lf 1140924421) (lf 4228243471) (lf 47834259308566) (lf 10939990040)) (node (lf 99516071190661) (lf 1107986125593821334) (lf 123710025162911) (lf 1884323)) (node (lf 981886983952629915) (lf 4228243487) (lf 140753327751344) (lf 14362173526)) (node (lf 99517413499013) (lf 6241755205) (lf 3293473) (lf 99517413499013)))) (node (node (node (lf 286739) (lf 92919941079177) (lf 16040730831) (lf 3309887)) (node (lf 87420906365063) (lf 97318390276241) (lf 16846135515) (lf 105563585773596)) (node (lf 84022336846697872777953286) (lf 68723570860085) (lf 129757741858980) (lf 12080144436)) (node (lf 122608365592727) (lf 140750441922748) (lf 1024123) (lf 122608365592727))) (node (node (lf 4630683653) (lf 1433763) (lf 15101206733) (lf 3309933)) (node (lf 1543675923) (lf 12550840499) (lf 16980353243) (lf 10603749406)) (node (lf 118209782210711) (lf 139100906021045) (lf 1941739) (lf 12214689846)) (node (lf 4362313753) (lf 15369543813) (lf 141304224653501) (lf 4362313753))) (node (node (lf 2582715319200744800263) (lf 12684992677) (lf 14564237461) (lf 100065222246416)) (node (lf 29138736029701) (lf 99517749035156) (lf 6510338135) (lf 12886237248)) (node (lf 118757524668552) (lf 1564735) (lf 16040911023) (lf 1867843)) (node (lf 1351843) (lf 1695949) (lf 3187075) (lf 1351843))) (node (node (lf 92918464454791) (lf 12819226791) (lf 8191327264458147414166) (lf 105563317338136)) (node (lf 10537312389) (lf 4228358203) (lf 1008928926708973774) (lf 16912449571)) (node (lf 4093878299) (lf 106115691372719) (lf 67076786634802) (lf 15436873824)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 3309861) (lf 8412490009117514285188)))) (node (node (node (lf 1335429) (lf 792726454291169416) (lf 13893165199) (lf 3195211)) (node (lf 96217938911367) (lf 11879686289) (lf 14967070875) (lf 123155772080156)) (node (lf 118207768879251) (lf 68723839311917) (lf 131407143297191) (lf 15302295604)) (node (lf 999903581552459918) (lf 1597507) (lf 1007675) (lf 999903581552459918))) (node (node (lf 11074084997) (lf 1925307) (lf 1008921229322190992) (lf 3309935)) (node (lf 10403094675) (lf 12550824083) (lf 16980386013) (lf 15302115358)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 1941613) (lf 13087801408)) (node (lf 6510092317) (lf 5839052807) (lf 1139548160517701820) (lf 6510092317))) (node (node (lf 13355786375) (lf 15906349229) (lf 118761350267028) (lf 117657408552976)) (node (lf 99516071190675) (lf 34088551858214) (lf 6376087639) (lf 1597603)) (node (lf 120407194837147) (lf 35738356211743) (lf 16040960177) (lf 876611)) (node (lf 1351717) (lf 1695939) (lf 3293443) (lf 1351717))) (node (node (lf 92919001325701) (lf 16040583343) (lf 9076798001593970114710) (lf 123155503644696)) (node (lf 1237015) (lf 4501284810151336230938) (lf 53332622934096) (lf 12886278208)) (node (lf 103914386186381) (lf 105015642808479) (lf 2023603) (lf 1884388)) (node (lf 100617059377319) (lf 13758931085) (lf 3162411) (lf 100617059377319)))) (node (node (node (lf 1597575) (lf 385069) (lf 1712209) (lf 3227987)) (node (lf 927837191354310790) (lf 12953460881) (lf 1810525) (lf 15771861020)) (node (lf 100615582834823) (lf 68723570810909) (lf 1108012517094375590) (lf 138550545711156)) (node (lf 6509813789) (lf 811075) (lf 1135045110511911098) (lf 6509813789))) (node (node (lf 13221601413) (lf 7315267629) (lf 12470404365078690807826) (lf 3219847)) (node (lf 12013723795) (lf 32988906012692) (lf 139103322218653) (lf 138549069316126)) (node (lf 13745439023113) (lf 103915996946589) (lf 15906676909) (lf 15436611648)) (node (lf 6510092305) (lf 127008023044231) (lf 8188051518) (lf 6510092305))) (node (node (lf 13356032135) (lf 4228259887) (lf 52232641470487) (lf 138548129792016)) (node (lf 12147925139) (lf 105015642742935) (lf 6375989279) (lf 15033720928)) (node (lf 120407194820755) (lf 4228341815) (lf 140753462198448) (lf 16913031292)) (node (lf 125905692598437) (lf 1925339) (lf 3227925) (lf 125905692598437))) (node (node (lf 112709673787525) (lf 1369121227842879504) (lf 15101272217) (lf 15771828248)) (node (lf 47830836387863) (lf 12819325083) (lf 1153045214564942040) (lf 15033761888)) (node (lf 990895282651873428) (lf 1581121) (lf 1859795) (lf 1884267)) (node (lf 127005875314855) (lf 1695823) (lf 3309867) (lf 127005875314855))))) (node (node (node (node (lf 286725) (lf 127005875298439) (lf 7449862223) (lf 3277117)) (node (lf 112711552966797) (lf 12953460911) (lf 6376087579) (lf 11275567132)) (node (lf 47830836371463) (lf 35738222026805) (lf 15504023779) (lf 16912810108)) (node (lf 6375858207) (lf 141300197728433) (lf 16577781943) (lf 6375858207))) (node (node (lf 1409359877) (lf 483363) (lf 15101206735) (lf 3162467)) (node (lf 936845489248256140) (lf 3959873587) (lf 12839366271999406604316) (lf 98966650126366)) (node (lf 118209782145171) (lf 106115557187741) (lf 909419) (lf 123157516910646)) (node (lf 6509813777) (lf 1613893) (lf 68727664771132) (lf 6509813777))) (node (node (lf 4764803079) (lf 12685025453) (lf 14430134419) (lf 10939924496)) (node (lf 29138736029715) (lf 103915996881045) (lf 9298167940976811278492) (lf 12214255651)) (node (lf 118757524684948) (lf 9298023808194401697964) (lf 1957999) (lf 14362894422)) (node (lf 319523) (lf 43985163288584) (lf 17248821441) (lf 319523))) (node (node (lf 1677795333) (lf 7449600047) (lf 51682885550102) (lf 11275534360)) (node (lf 10268876933) (lf 1107989974220062870) (lf 123710025097375) (lf 1925155)) (node (lf 981886983818403986) (lf 96111964126363120197550110) (lf 1007699) (lf 15772336214)) (node (lf 125906229502117) (lf 7315497029) (lf 3178789) (lf 125906229502117)))) (node (node (node (lf 9518817198302440767492) (lf 97318121808009) (lf 14027448463) (lf 3326271)) (node (lf 96216999387271) (lf 11879686313) (lf 14832853147) (lf 10469531676)) (node (lf 84023517438318590189256710) (lf 35738221977645) (lf 125909249589412) (lf 13087703092)) (node (lf 855771350710796430) (lf 1153027620231151792) (lf 8389615707) (lf 855771350710796430))) (node (node (lf 4630814725) (lf 1532079) (lf 123709085556881) (lf 3211631)) (node (lf 5570207763) (lf 12148170899) (lf 14832853149) (lf 13087522846)) (node (lf 118209782145159) (lf 139100906021021) (lf 1958123) (lf 15772074038)) (node (lf 6509797401) (lf 1026932878448541828) (lf 1153060609606910172) (lf 6509797401))) (node (node (lf 9597689991) (lf 11611185293) (lf 14832672917) (lf 105562780467216)) (node (lf 29139004465157) (lf 846776247694688404) (lf 53332690001951) (lf 548899)) (node (lf 10404369013426501156891) (lf 35738356244535) (lf 16040714415) (lf 1867971)) (node (lf 1368227) (lf 1679555) (lf 3195139) (lf 1368227))) (node (node (lf 92919001325703) (lf 11745419407) (lf 9076798002144061571222) (lf 10201096216)) (node (lf 12147990677) (lf 4094124083) (lf 1843297) (lf 16912769148)) (node (lf 51129237069845) (lf 106115691372703) (lf 2056439) (lf 15033262176)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 3211559) (lf 8412526040113556504708)))) (node (node (node (lf 1597573) (lf 92919873962120) (lf 16040845519) (lf 3293515)) (node (lf 113810124955783) (lf 106114751733905) (lf 14698569883) (lf 15302098972)) (node (lf 87421443301511) (lf 68723839311901) (lf 1108016365720846534) (lf 15436513332)) (node (lf 999903581552427150) (lf 565315) (lf 16980599003) (lf 999903581552427150))) (node (node (lf 13221568645) (lf 1053944579064430754) (lf 1728595) (lf 3342703)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 15101304989) (lf 15436333086)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 1639370194860736556) (lf 117660629778496)) (node (lf 4362280977) (lf 127008023109831) (lf 1153060608667254972) (lf 4362280977))) (node (node (lf 13355835527) (lf 15906218125) (lf 120960373522580) (lf 123154966773776)) (node (lf 10268876947) (lf 34088551858198) (lf 52232909938719) (lf 14362001443)) (node (lf 102814874558611) (lf 4362592311) (lf 16040730801) (lf 1925187)) (node (lf 29140078338053) (lf 1794255) (lf 3326211) (lf 29140078338053))) (node (node (lf 92919001391241) (lf 16040452239) (lf 15101272279) (lf 15302066200)) (node (lf 30238247673875) (lf 12819341499) (lf 123710025179345) (lf 1376323)) (node (lf 121508719730843) (lf 864796144299327662) (lf 2056419) (lf 1867883)) (node (lf 96218610196615) (lf 15906611405) (lf 3195179) (lf 96218610196615)))) (node (node (node (lf 1335443) (lf 368675) (lf 6510223439) (lf 3277139)) (node (lf 1187857) (lf 1466419) (lf 68725987057755) (lf 138548935098396)) (node (lf 118207768879239) (lf 68723570745373) (lf 1108016365720617126) (lf 105565330604086)) (node (lf 2080579601) (lf 1614019) (lf 2072701) (lf 2080579601))) (node (node (lf 11074183301) (lf 4094009381) (lf 1761491) (lf 83572547584016)) (node (lf 14161207443) (lf 29140413874196) (lf 16980353229) (lf 1376291)) (node (lf 13745371906056) (lf 139100905971885) (lf 16980484301) (lf 12885778496)) (node (lf 10625612833327407104016) (lf 963883583311200390) (lf 7382745150) (lf 10625612833327407104016))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 47834326425623) (lf 85772107743256)) (node (lf 86321931657349) (lf 855784546461073558) (lf 123710025195735) (lf 1867811)) (node (lf 120409073901723) (lf 4228341791) (lf 130857723101360) (lf 123159664394326)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 3162391) (lf 99517145063557))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 123159866687640) (lf 138548666662936)) (node (lf 30238247673863) (lf 16845889723) (lf 1153045214564942032) (lf 1867944)) (node (lf 990895282651873420) (lf 4362592317) (lf 1859763) (lf 1925350)) (node (lf 127004935774343) (lf 6376005711) (lf 3326251) (lf 127004935774343))))) (node (node (node (node (lf 155655) (lf 6715398561535624495238) (lf 14027448519) (lf 3162431)) (node (lf 918828891648401540) (lf 11879702673) (lf 4501428942933745877018) (lf 98966515908636)) (node (lf 47832447049751) (lf 68723839311931) (lf 130307497435301) (lf 100067638165556)) (node (lf 87421577519247) (lf 106115624304816) (lf 16577650871) (lf 87421577519247))) (node (node (lf 2483101701) (lf 10994736881380318609442) (lf 123709085573265) (lf 3228003)) (node (lf 936845489248256136) (lf 3691405331) (lf 15101305051) (lf 100066161770526)) (node (lf 100615985488007) (lf 139101174472891) (lf 876643) (lf 15302311990)) (node (lf 6510092319) (lf 15369609413) (lf 563017030879117372) (lf 6510092319))) (node (node (lf 2617434119) (lf 11879686285) (lf 14698569875) (lf 11275468816)) (node (lf 29139004465171) (lf 103366241173668) (lf 1826911) (lf 12215148598)) (node (lf 972861642219094152) (lf 9298023808194401632412) (lf 1648378493627121710) (lf 15033172035)) (node (lf 417827) (lf 745551) (lf 141304157438144) (lf 417827))) (node (node (lf 1677860873) (lf 11879702695) (lf 119311441649815) (lf 98966247473176)) (node (lf 12147957909) (lf 9076653868811560468630) (lf 122610245099679) (lf 1335403)) (node (lf 981886983952621714) (lf 106115691405495) (lf 1007667) (lf 138552827412566)) (node (lf 125906229436549) (lf 7315628109) (lf 3195173) (lf 125906229436549)))) (node (node (node (lf 1106053) (lf 792726454291169416) (lf 14966972615) (lf 3350935)) (node (lf 96217938927759) (lf 106114751766673) (lf 14967070931) (lf 13087506460)) (node (lf 87421443301523) (lf 35738221977629) (lf 1062975421309026468) (lf 117659824472116)) (node (lf 999886538786652302) (lf 140750441922736) (lf 8389615675) (lf 999886538786652302))) (node (node (lf 9463472261) (lf 1925295) (lf 14027432081) (lf 3244399)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 139103053766813) (lf 117658348077086)) (node (lf 6715326495144419672198) (lf 106115557138605) (lf 1925347) (lf 138550679928886)) (node (lf 4362313745) (lf 1630279) (lf 1153060609606910140) (lf 4362313745))) (node (node (lf 10134560903) (lf 15906218149) (lf 120960776290500) (lf 9664225296)) (node (lf 10182728842672787832836) (lf 103366241058964) (lf 6510338127) (lf 1597475)) (node (lf 87421711769747) (lf 4362592315) (lf 131407143362735) (lf 1884227)) (node (lf 1466531) (lf 1794253) (lf 3227907) (lf 1466531))) (node (node (lf 84122371432581) (lf 16040452263) (lf 9076770979996205891734) (lf 13087473688)) (node (lf 12147925125) (lf 4094124059) (lf 6510338141) (lf 12080971828)) (node (lf 4093878293) (lf 106115691307167) (lf 2023651) (lf 15772418144)) (node (lf 1368103) (lf 14832738501) (lf 3227943) (lf 1368103)))) (node (node (node (lf 1204359) (lf 96768366002312) (lf 16040714383) (lf 3342667)) (node (lf 113811198828687) (lf 12953460905) (lf 16846119067) (lf 15436316700)) (node (lf 100615985504407) (lf 33538661785629) (lf 1108016365720846502) (lf 12080472116)) (node (lf 2080612377) (lf 581699) (lf 16980598971) (lf 2080612377))) (node (node (lf 10000375941) (lf 1417261) (lf 6107619411) (lf 3252619)) (node (lf 14161191059) (lf 1482805) (lf 139103322218701) (lf 10604077086)) (node (lf 1253401) (lf 139101174472877) (lf 16980484325) (lf 123158187999296)) (node (lf 6509764625) (lf 118211393151111) (lf 8188182622) (lf 6509764625))) (node (node (lf 11208417415) (lf 1433647) (lf 120960776175764) (lf 15436218384)) (node (lf 99516339626131) (lf 30239925518358) (lf 6376054863) (lf 14362632278)) (node (lf 120407060603027) (lf 4362592303) (lf 17248919761) (lf 1597547)) (node (lf 1315075282931302404) (lf 1925327) (lf 3350935) (lf 1315075282931302404))) (node (node (lf 756683911430455428) (lf 8781505959783715618958) (lf 14564384921) (lf 15436283928)) (node (lf 47830433718291) (lf 12685107355) (lf 9445746397716005191888) (lf 1597608)) (node (lf 846763051944411276) (lf 864796144299262110) (lf 2056403) (lf 1925348)) (node (lf 127005338443943) (lf 14832738445) (lf 3244331) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 483373) (lf 6510223437) (lf 3178845)) (node (lf 114908697059465) (lf 3691421747) (lf 68725987057741) (lf 10603487262)) (node (lf 118209782161559) (lf 95507501207548606221221916) (lf 9076870067985174806694) (lf 12214362166)) (node (lf 4362330137) (lf 1630403) (lf 68726792364093) (lf 4362330137))) (node (node (lf 13221666949) (lf 7315234853) (lf 1794259) (lf 85771570872336)) (node (lf 12013756563) (lf 270245118056103956) (lf 14832738461) (lf 1376419)) (node (lf 119307280507017) (lf 139100905971869) (lf 16980484269) (lf 15772155968)) (node (lf 10625756967207314882576) (lf 1035941177349128326) (lf 17249050849) (lf 10625756967207314882576))) (node (node (lf 1122313) (lf 4228243495) (lf 51682885648454) (lf 86871619387416)) (node (lf 99516339658901) (lf 1107989974220161190) (lf 123710025195679) (lf 1867939)) (node (lf 837756402579759250) (lf 4228309039) (lf 1153052362329948336) (lf 15302574166)) (node (lf 125906229469349) (lf 1679437) (lf 3227927) (lf 125906229469349))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 6376104027) (lf 86871887822876)) (node (lf 47830433718279) (lf 12550824091) (lf 1153045214564909264) (lf 1884328)) (node (lf 990895282651824268) (lf 35738289143856) (lf 1728691) (lf 16913318012)) (node (lf 100617059360903) (lf 7449747535) (lf 3178801) (lf 100617059360903))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7616e857305c9 0x3a40f1833b059d 0xb9615482e083c7 0xd843c2c58b0b75) (w 0x92c12681768f0f 0x1e2e2b285ba8f13 0x11923c6c3f3010d 0xcc416444cd899a)) (q (w 0x1e4626887868f1f 0x1e4e2b9857d0a2d 0x114429b803f0759 0x10fc2ca85ad089e) (w 0x1e5e2b382d48f2b 0x137c1ee47998b76 0x15a4230479b89ca 0x1e7e14f82d48f3b))) (q (q (w 0x45401047a1820e 0x15c423847a3821e 0x32415d446b88d6 0x1e962b4830f08e3) (w 0x1c4a266c0fb0999 0x8d23d3c71b0a6e 0x11421b4c36906de 0x18ec30947a981ce)) (q (w 0x1eae23d86fa8c27 0x16da3d6c5370a11 0x138c23647af8b16 0x1ece2b285b68f63) (w 0x8d23dac58b0b71 0x72c0ec81df0eee 0x1ee61aa85ba8f6f 0x7d411a47bb8b16)))) (q (q (q (w 0x178631d85e08f7b 0xb223dfc0e70d0d 0xa2411a47c18ae6 0x1f1614f82bc8f87) (w 0x16d23e3c2970721 0x188c30a47c98a6e 0x1f2e11383c90bf6 0x36c3e6c2ad0591)) (q (w 0x89c2eb85fc8f9f 0x1f4621e84508bfb 0xb723e9c78b08bd 0x165c11a47d583f2) (w 0x177e31b85de8faf 0x11423dfc0e10f7d 0xaa416447d98982 0x1f7612182348fb7))) (q (q (w 0x1f7e261853d0b69 0x8623f0c33f0591 0x8523f1c1df052e 0x11aa3f2c1cb039a) (w 0x16442dd47e789c6 0x15c42bf82e28fd3 0x1fb62b385ba8fd7 0x89a3f7c4b709ed)) (q (w 0x9ac1bc45fb8bf6 0xa5c2b047f185ea 0x1fd63c584608fe7 0x1ab635086ad0041) (w 0x1fde08c811d0226 0x1b5c3a287a30d5d 0x161c17147a38fee 0x7340e786c70fef))))) (q (q (q (q (w 0x1fee15487e08ff3 0xe423fec297042d 0xc6c2d247ff8672 0x1692401c4a11003) (w 0x162c2d248058942 0x20262c585a2900f 0xd54169480b8a66 0x203e06e814a901b)) (q (w 0x103c408c49309d5 0x1602409c195031a 0x132c22f48158b32 0x20660d3865e902f) (w 0x151c1e486130c59 0xcac19e82348c27 0x206e14f82b88657 0x126240ec2a90595))) (q (q (w 0xb4a40fc153095e 0xd0411a4821853e 0xbec1ba4823865a 0x1752412c195031e) (w 0xab406045d58bae 0xdc412582348baf 0xaa417282cb0592 0x20a61578580904f)) (q (w 0x35c3e6482b8b32 0x1f36157823481af 0x2082416c58b0b41 0xd9c1c5482f86aa) (w 0xe3c19a83689063 0x173c00648338722 0xfb42a145cf8ba2 0x16922a1c55b0ac2)))) (q (q (q (w 0x134435745d18606 0x110c40a48358996 0x20e6299855c906f 0xb821f2c3e50b41) (w 0x1f360e682010f9a 0x160241dc2a9058d 0x7dc11a483d85fa 0x21061a585b8907f)) (q (w 0x89a421c5330b41 0xc8c11a45f78bee 0xcec1948234908b 0x211e0a984988677) (w 0xad2424c24b0591 0x159c3dc42b5817e 0x213603c817e9097 0x142a427c0670c8d))) (q (q (w 0x6b434548518a82 0x172400648538372 0x3cc23245c98b96 0x21561a582e48b97) (w 0xef242bc15307b9 0xa7c16b43bd873e 0x216e24d845090b3 0xe941e2485d8186)) (q (w 0x6b4342485f88aa 0x218e1d5850c90c3 0xef2432c56908c5 0x53c0bd486780b6) (w 0x21ae03e80a490d3 0xaec436c5670b49 0x21c6061845490df 0x1602439c4cb0df1)))))) (q (q (q (q (q (w 0x30243ac4410562 0xac443bc0d9029e 0x7ec37948798882 0x162c2d3487b8e3a) (w 0x21f603780a28b4f 0x29a43fc0f30281 0x54c0bd488180ea 0x221606181449107)) (q (w 0x1602443c43d08d9 0x282180c30105fe 0x1e443e488984da 0x222e17b834490fb) (w 0x2112446c31b0d15 0x92c1a34845865e 0x220614c8880911f 0x6540c8841310ad))) (q (q (w 0x16ea42bc39f0f36 0x4c2448c4d906b2 0x2112098c01d0032 0x224e1c7838b0506) (w 0x11a244ac08f014d 0x1114237489789c2 0x8d244cc587024a 0x145a192c325066a)) (q (w 0x12340b2489b8a0a 0x52c01982ca913b 0x13643c3489f81c6 0xe441b583249143) (w 0xc9441848a3871e 0x228c1488285046a 0x1c643cd86a49063 0xa441b4479b8e1a)))) (q (q (q (w 0x13fa451c38b0722 0x47c3fc48a589c6 0x109427084fe914f 0x22ae1d7851e9153) (w 0xc40a248ad8a8a 0xbd444748af8292 0xe3a447c2cb0592 0xcbc422836904ce)) (q (w 0xe4414783689163 0x23c13b48b38716 0x22c41b48283116b 0x22c6459832f108a) (w 0xd9c1b582910469 0xb7a45bc38b0722 0x17142ad48b98402 0x22f61b382349177))) (q (q (w 0x16ba443c475110d 0x9a43ee48bf8a6e 0x2306029851a8fbb 0xb1a461c0e708a5) (w 0x15f416548c58afa 0x232621e88c2918f 0x146a2eac5d50019 0x2112465c5050b06)) (q (w 0x81417148cd850a 0xe3c1b58844919f 0x22c05348d18722 0x235617a837691a7) (w 0xb8a46bc1e70595 0x236615482e504d6 0xb9246dc5851171 0x236446a48dd8b0a))))) (q (q (q (q (w 0x212416548d585ca 0x236441388d49093 0xe3a413c2a90592 0xb4445348d586d2) (w 0x237e2598450914f 0x238619b83270469 0x114a471c5050a29 0x3940a588e5806a)) (q (w 0xdb416e48e78ae2 0x23ae08b814491d3 0x1a22476c58b1121 0x22da477c72f062a) (w 0xe42466c8d1119a 0x143a468c32f0522 0x4d2287c5ad0aea 0x1e12478c2a9055a))) (q (q (w 0x9340f548f389b2 0xec3c648f58072 0x23d60e588f48f1b 0xefa2cdc5310b35) (w 0xe741d643bf873e 0x81e0e68206875b 0x7aa1e0c39f0781 0x72c0f441eb8396)) (q (w 0x7b60e581ec83d3 0x232215ac2ff0569 0x72c3ee42ff88ee 0x1e3e06f878e8fbb) (w 0x7c229ac5230a69 0xe6421d41f1838a 0x151e29285468877 0x75a281c5270a05)))) (q (q (q (w 0x16143e641d78386 0x1e561ec87948f9b 0x322e9c5d30019 0x17cc113400d8b9a) (w 0x17ce2fa82268b9b 0xf22113c5f9044d 0x18541e445f58c22 0xf2630b83c88bf3)) (q (w 0x10ea308c61b0875 0x186421d46158c3a 0x185e31385028877 0x181a281c6250a05) (w 0x18e42ee46078c72 0x173631c85cc8bbb 0x10ea2fac6390be9 0x18e4281443b8c72))) (q (q (w 0x179e31d85e68a07 0x17ca006c63b0019 0x18dc2ed45f38c76 0x17a631b85e88bb7) (w 0x18422f7c6370bdd 0x18dc30b46118c6e 0x89e31882268c2f 0x18822f1c6230bc5)) (q (w 0x188c2e946198c46 0x17e631185f88ba7 0x82306c60f0c19 0xe8401043d387a6) (w 0xe761ce80208743 0x82307c6cf0041 0xe4c010461b8eae 0xe7e1cf80208727))))))) (q (q (q (q (q (q (w 0x821d1c3a30041 0xf6401043cd879a 0x187637b802087b3 0x82310c74d0041) (w 0x1d6c01046238e66 0x189e3a280208c4b 0x82318c7210041 0x19bc01046378ea2)) (q (w 0x18ee3a480208c73 0x82337c70d0041 0x1a3c01046518ca2 0x7e00f83dc8043) (w 0xf72347c6d307b9 0x6c1ee4015802a 0xf76374868e8037 0x183a15ac1cf0569))) (q (q (w 0x1b9c30d460f8382 0xe4e36883928c37 0x140a1d1c1d10745 0x72430b45038392) (w 0x187635f861c8c2f 0x188a310c6df0c41 0x1bb431246238d96 0x189e36b86268c4b)) (q (w 0x18da318c6c70c61 0x198c31c46378dc6 0x18ee36d863a8c73 0x1942337c6c30cdd) (w 0x1a0c01046458c8a 0x19463e682dc8043 0x188a347c3cf0f29 0x1a72367c11b0222)))) (q (q (q (w 0x7aa369c30f0622 0x1ba616588490066 0x1bde08d81110739 0x1c361a9810705a9) (w 0x7ec390c5850a35 0x165c14683428e67 0x14dc2da85ad0ac6 0xaac29d83468e8b)) (q (w 0x231c16782cb0a16 0xd843d0474983be 0x1d4615682ca8e9b 0xecc2e7475783be) (w 0x1d6e23084650872 0xaa43cac1dd0595 0xc4418a86868f43 0x232621284f68f9b))) (q (q (w 0x1ea447bc4410739 0x44433748f988ae 0x7ec28b48fb8236 0x23fe26085b491fb) (w 0xe2c141828f1179 0xdac1c748bd8722 0x147c2a285b89203 0xb1a481c5750b12)) (q (w 0x23d40bf403d807a 0x9243eb48f5859e 0x8d23ebc5b50b62 0x173a147c28f0506) (w 0xd2c1c3490581ea 0x1fa626487e8920f 0x1e661b080f90f31 0x16542738443103d))))) (q (q (q (q (w 0x242609180c0903f 0x3d4485c2a705a9 0x243e2b482d4921b 0xe4a488c5970b61) (w 0x1142489c0db01de 0x188a48ac4c101da 0x245e00a801b003e 0x28248cc56705a5)) (q (w 0x16ea48dc08b00fa 0x3f4482491d86ba 0x247e07c82d4920b 0x148c29485a30f01) (w 0xc7e300831e9243 0x1682491c03b0759 0x163c2d249258a52 0x96c12e85b8924f))) (q (q (w 0x24ae1db801a9253 0x96c12c89191251 0x17fe2e685fe84b7 0x189245ac3731169) (w 0x249248cc12d024a 0xccc41d49258a46 0x24be2e08730925b 0x14942db49318eb2)) (q (w 0x164c2dd49338a52 0x115249bc34f126b 0x1041ce4939887a 0x24f61a585ba9277) (w 0xb9a49dc1cb1275 0x1cfc48b493f8256 0x18be3178546922f 0xb5a4a0c5930b71)))) (q (q (q (w 0xfbc262494381f2 0x1514420494588a6 0x15241da8418928f 0x106627480910852) (w 0x25262fc862b0a69 0x145a4a5c6350a8d 0x189a4a6c54b0402 0x1d9400f80150036)) (q (w 0x25462cb85b2929f 0x1f6a425c84b05a9 0xe324a9c33101da 0x15142db49558536) (w 0x1454137823492af 0x14fc2ba85970a36 0xeb24acc5b50b62 0x256e228845307de))) (q (q (w 0x14724aec01101b6 0x164097495f8a96 0x24ea097c46d08d2 0x541d649618036) (w 0x114422983ef12c7 0x133c26485f892cb 0x224c13988448993 0x8d2458c8b31162)) (q (w 0xb1a4b3c291050a 0x824b4c1cf0396 0xb3a4b5c0ed01de 0x36c4b5496d8662) (w 0x212e1aa884a92d7 0xe8201ec03d0591 0x23c052496f888a 0xdcc45c4971850e)))))) (q (q (q (q (q (w 0x3b419d82c89173 0x3e41a982d492e7 0xd4e1f883ac81f3 0x188a13dc5ff04f5) (w 0x29c054808b00f2 0x25d627685c68bff 0xe7a4bbc3110b45 0x12c425380b1002a)) (q (w 0x25e602c844f08a6 0x2224bdc10903e1 0xbe05280a7005e 0x6440c782710131) (w 0x25f62df85ac8133 0x16b24bfc4b308ad 0x259c48049818a6e 0x260e45b832711c2))) (q (q (w 0xef2467c585119d 0xbdc0b24985880e 0x11e408c87b0930f 0x262629985108f63) (w 0x158a460c0511181 0x7fc16e498b8a72 0x260e2e08982931b 0x6324c7c06f0295)) (q (w 0x1fac2374991811e 0x1bc30e47eb823e 0x514027814a9327 0x265e01a814a932b) (w 0x142a4ccc8c70a19 0x142a4cdc53b03ca 0x1414284499d8a0a 0x484093861c933f)))) (q (q (q (w 0x268e21e846e9343 0x1f424d2c34b11e5 0xd9c3ee49a788ea 0x12cc2da49a99076) (w 0x268e09689a29357 0x26b60e281c705a5 0x193a4d7c10108c5 0x106c21883c500ce)) (q (w 0x26ba4d8c395072e 0x1d624d9c399072e 0x26de2e189b58b16 0x14142c049b989f6) (w 0x26f614f82ba9377 0x15aa4dfc35505a9 0x14143a749c18b16 0x113c01f84509387))) (q (q (w 0xb24156893a938b 0x54c35549c7859e 0x6b434649c98d1a 0x27364e384549397) (w 0xe4a4e7c91308a1 0x9d40ca49d18166 0x275640b874293a7 0x27524e8c0e513a1)) (q (w 0xe5c4e8845108ee 0x275e24684950732 0x27061cd83991381 0x26e42b549d9853e) (w 0x11ec4dcc39b0732 0x12344eb8747053e 0x1d2a4edc71f0926 0xf1402f86f50fc6))))) (q (q (q (q (w 0x1ea23f1c395072e 0x276c38589dd88f6 0x123424a89d70e8e 0x276e4d9874293af) (w 0x244c22889df88ea 0x3c24f0c48d092a 0x114422780b3007e 0x26e2078c48d092a)) (q (w 0x278438589df053e 0x19b438f848d0926 0x3ac22849b993ae 0x123424a81570726) (w 0x27064e0875882af 0x1a32078c15701e1 0xc0c19c82bb0192 0xdec3ac89310b62))) (q (q (w 0xa7c2b5858b02af 0x123424b839b0732 0x275e4eb866d0e3e 0x24ec25085d10599) (w 0x17460a9815b0d1a 0xa742e887910d55 0x162c1cd83990ad6 0x123424a891308aa)) (q (w 0xccc48989cc8ba3 0x275c38585d10eb2 0x1d1c38f848d092a 0x14dc3a545d19372) (w 0x69c0d989c89373 0x12544e884509393 0x10c427e49d7891a 0x275a4f1c5bf13c3)))) (q (q (q (w 0x273c07849d788f6 0x1c7c4eb866d13be 0x1d1a078c48d092a 0x174439880f11392) (w 0x17460ef82ce81e3 0x27261cc8397102d 0x118a4e7c4c70f09 0x1bd24ebc399072e)) (q (w 0x541c949e580e6 0x27a621289e7803e 0x1bd24f5c40d0329 0x108c327814100ea) (w 0xcc40b249ed8fc6 0x1d432749ef85ee 0x1d1c1e284230dea 0x5040a2805f08f6))) (q (q (w 0x2e605c8395072e 0x118a1cac9e50281 0xe641cb839501e6 0xe564e880b90726) (w 0x1d0c23b89e50295 0x274405c8393072a 0xe562c1846e8173 0x13f24e8c3390b69)) (q (w 0xce42d849e58b8a 0xfa420489e693e3 0x11ec28084fb08ae 0x10ac4f449f38eaa) (w 0x27d62e886f493d3 0x27de3a581df0de9 0x3c43a589ef13e9 0x3c405f82ca81e3)))))))) (q (q (q (q (q (q (q (w 0x16ca078c91313ee 0x16242b549ef8982 0x1d1a4fac39b0732 0x1a344c084b3035a) (w 0xdec498829f13ea 0x3ac1c949f78b3a 0x16240ab49f98166 0x16744fb84c10ad6)) (q (w 0x270414f839b0732 0x3c4385829f0e96 0x3c638f80b90cda 0x19b44e0c1ab0d19) (w 0xb342be886293ef 0x79c1d5893902ea 0x67c355814f0726 0x27dc33689b30e86))) (q (q (w 0x3a41c941758e62 0x1cc44fb81750166 0x126c4c485a882eb 0xae41d581d31272) (w 0x67c355814f0726 0x1c2c14f831113f2 0x26cc3a189f702ea 0x2e43a5866d0e62)) (q (w 0x5d638f80f10eb2 0x2ce05f80b30fc1 0x1a3433681ab0e61 0x5d407880b90166) (w 0x53c07c86aa8167 0x2cc38589c1053e 0x1cc438f80b90cda 0x26bc3a140b381e2)))) (q (q (q (w 0xe641cb89c508ea 0x2fc21e89da817f 0x2e433683930966 0x2ce05981750e3e) (w 0x1cc405981b90e8d 0x2ce05c866d01e2 0x2e6236840f08dd 0x50205fc29f123d)) (q (w 0x67c35540f180ea 0x11441f7845281f3 0xfbe4a2845082eb 0x1cc23f0c2990151) (w 0x1d544f4491f8372 0x2fe1b080be928b 0x11b24c4c4b108ad 0x11aa4edc46900b2))) (q (q (w 0x102400d43b7876e 0x27de094847293d3 0x13da4fcc5370a15 0x14f41d644f7898e) (w 0x1b410b49fb8a6e 0x27fe0dc866c93fb 0x108c327806b11a5 0x1c2c35587e30836)) (q (w 0x162c2b5829f0f22 0xe6437a8931052e 0x27fc469c7310736 0x5924ffc71f0166) (w 0x1f62500c597092e 0x280e21e847701c2 0xdec2e381b30d1a 0x15aa502c74309da))))) (q (q (q (q (w 0x281e1cd8399053e 0x282623b80e70289 0x1c2a505c369070d 0x1d642c58a071412) (w 0x1d0c08e8a05125e 0x281618d82ba925f 0x2cc4e4892f13fd 0xbdc44e492f8e3e)) (q (w 0x280c4dc85af0b5a 0x281c2c4858b0eb2 0x47400b8a090e16 0x27fe4dc85b4913b) (w 0x24bc38f889d0165 0x28264e48742913b 0x283624a848d08a1 0x1aaa44ec89d1411))) (q (q (w 0x108c3f14a098342 0x1b4450488b10c9e 0x261c2d7464f8eaa 0x55c4dc848d0982) (w 0x281c2c4858b0eb2 0x1c2a0abc017053e 0x55e33681570c9e 0x1d3a3f1c9d90e15)) (q (w 0x131c3dd48b18776 0x2cc0ab891e930f 0x1c7c497889d0cda 0x27744d9866c82af) (w 0x94c0b28343092a 0x28042d885ad05ee 0x5c2df837b0966 0x55c3a3871f0166)))) (q (q (q (w 0x65407989d6892b 0x57c1b780930926 0x16c417b88e102ca 0x12cc24a87310b86) (w 0x55c3a387550da2 0x57e05980171402 0x140427d83f113d1 0x15dc2df82f78b5a)) (q (w 0x384506845112fe 0x12ec059875508f6 0x57e0ab874702be 0xe5c0af89af0cd9) (w 0x24aa0afc71f0732 0x4a427e847307da 0x165c24b816709c6 0x16c400b856d0aee))) (q (q (w 0x1d5425d83390b6a 0x138c0b044958b86 0x11d427d44938926 0x125e00b84930b86) (w 0x4a417d80950329 0x12dc0b081650036 0x12542498497091a 0x16c204ac0170eaa)) (q (w 0x270439841618b7e 0x1d0a24ac66d012a 0x55c3a3815f08ea 0x22762df8746892f) (w 0x125c44e84bb09f5 0x1d1c0af8743092a 0x3e224ac0b302ae 0x254398849509c6)))))) (q (q (q (q (q (w 0x55c3a380b30cda 0x124a04ac15f0e86 0x11aa07cc0171406 0x47407c84939162) (w 0x57c3a1809508f2 0x2560ab87470166 0x3e61dd81fd1195 0x4740afc9d70e85)) (q (w 0x1f344de449581e6 0x30c07380e10e16 0x1b437a44978286 0x125e24a84970f9b) (w 0x52244ec29f1409 0x1f363e6847b092a 0x1d0c09484e30925 0x124e3e6866d1366))) (q (q (w 0x22c635581970d19 0x12d427c84c70f0d 0x124c35588b11362 0x2543ac87cd0cda) (w 0x1c7c05981570e8e 0x1f344ef866c812b 0x2cc0ab8747012a 0x277c38f40958e3e)) (q (w 0x55e14b85628167 0x2ce059847b0cd9 0x16fc39887bb0eb1 0x13e428084c70b8a) (w 0x1f3600d89448927 0x1f32458c9b10925 0x14042ca842b084a 0x1d542df85370b5a)))) (q (q (q (w 0x1f3424787a8923f 0x140427d842b084a 0x36c47c448f8eaa 0x142424b81e71276) (w 0x1b4424985570a16 0x1d6424785c50e62 0x1c7c458866d123e 0x302247c9c30166)) (q (w 0x44c06982ad088a 0x1ea622084508aaf 0x279a247c48f0e95 0x9ac1c748b18036) (w 0x211447cc2810422 0x171437a81df0f8e 0x1f3248fc7550da2 0xfac3e6c4250eaa))) (q (q (w 0x12d418a868c9257 0x16fc3ac858b0b4a 0x261c3ac492f8936 0x24ac49784ff0966) (w 0x1c7c48f8731094e 0x123e3a5848f0166 0xeda458c7551161 0x3cc0af43b7823a)) (q (w 0xa541c8415f8232 0x10ac25c8492923f 0x24be1aa837e9257 0x13744a2c45f0e85) (w 0x281c2c48499098e 0x10fc04a8399072e 0x24ac25a84930f9a 0x1c7c059848f0e16))))) (q (q (q (q (w 0x10fc17b89f28927 0x32422b88df0cda 0x16c418182bb0186 0xa7c3aa858b0eb2) (w 0x251217bca070b12 0xe641cb84c709c6 0x103404f80988f9b 0x57c0c78143009a)) (q (w 0x32433687cd09f2 0x66415d86ab0186 0xbdc4db8731061e 0x1a3414f80b3012a) (w 0x123c3858a070926 0x12cc4da40998e3e 0x1c2c38f8a070132 0x15dc2d64099891e))) (q (q (w 0x27e1f483ed089e 0x404059c29f137d 0xbde22189da82bf 0xe3a1f6c3110571) (w 0x1fc054448f852e 0x13044e54493885e 0x1f364ff80990e8e 0x1a34495c29f08e1)) (q (w 0xc0c19983390e16 0x1c7c3ac89310f9a 0x176c30147cd8e62 0x1c2c32787308bb7) (w 0x1d1c3e6858b140e 0x1c7a301c71f0132 0x193e04c874711a6 0x24241c987950de9)))) (q (q (q (w 0x1c2c14e864f1226 0x1e44503856b0d56 0x1d0c21e86030b16 0xe6c1cc87cd1366) (w 0x2643a3871f012a 0x180e04c87470372 0x9ee3a986cd04f5 0x30c3e281d30a21)) (q (w 0x1c7c17f84530e16 0x10f4301866d08ee 0x1b362a6855a8c9f 0x24c445f88e1050a) (w 0xa7c4fa81b30e62 0x2643a387550da2 0x1d4e38f85370b3a 0x12544f681b30e61))) (q (q (w 0x1d4c385855707a6 0x2643a380950da2 0xeac22686030cda 0x130434685370c9e) (w 0x1d2c25e84ab1162 0x193e4e48746892b 0x125624a87430132 0x1a3608e81130725)) (q (w 0x12543ac89d90e3d 0x27b424b87308ea7 0x1c7c1d5868d0726 0x11dc07380990e8e) (w 0x19b417f80950aae 0xe5c4ea874b0c06 0x1c2c04c87470732 0x25624a87590ea6))))))) (q (q (q (q (q (q (w 0x125603680730725 0x125224bc1fd0429 0x1a360ef82190eae 0xaac10a87bd0725) (w 0xb2c122849510c6 0x17443468757118e 0x1b44073874b03be 0x1bd4301866d0eaa)) (q (w 0x81e10385168c07 0x1d6438f86030fc5 0x9ee11c827a8d1b 0x1d4e07384770fa1) (w 0x6ec1bf825904f5 0x24c415c8355105e 0x16cc2d685930606 0x1c2c14f8a0713ea))) (q (q (w 0x1c7c04c87470c06 0x1d2c29b859d012a 0x110c23640958d1a 0xb7415787dc8133) (w 0x7ec10a821705c6 0x2543aa874f0dea 0x9ee15882e284b3 0x1d3c37a81fb092a)) (q (w 0x16143a74495812a 0x1d0c1cc84628c07 0x2540798397023e 0x1a3424a82588d1b) (w 0x1f2212cc0950b0a 0x161c17344958b7e 0x96612c874e8d1b 0xb8a38fc4b3089d)))) (q (q (q (w 0x39c165475983f6 0xd401f81468f7b 0x14402987ea8f9b 0x34c16547d18b0e) (w 0x9340f447e383be 0x2540fd874e8fd7 0x234e02a8194917f 0x145c28d8411077a)) (q (w 0x254173857d0e9e 0x25245fc8bf098e 0x14ec28546038c06 0x1d3c489c5051213) (w 0xdcc1b8823503b6 0x1b4437a8603117e 0x3cc22f80950eaa 0xe6423180fb0d56))) (q (q (w 0x1d0c12c866d072e 0x166443a43978e96 0xe9c49d82351162 0x1b44285850903b6) (w 0x22c2301c0950eaa 0x14ec29c82351056 0xed41dd854b0c06 0x1b4428288cb0a2e)) (q (w 0x7ec21e85870eaa 0x1d3c37a874b012a 0x77c40e4397872e 0x1b463ce82d68c07) (w 0x11ac23683bb12dd 0x13bc2dd47438b06 0x1d2e1aa858b100e 0x1d3e0ef82ab058d))))) (q (q (q (q (w 0x156a3e1c27d0f85 0x16d4411854b0502 0x7dc1408216903b 0x22c62c282de9057) (w 0x145c28c85830779 0xf9c23f83c8917f 0x20a62c288289197 0x24c61ad835f0f95)) (q (w 0x92c4a2c04103d1 0x261e285896f8a12 0x19024d8c5050e65 0x20624d9c1bb034e) (w 0x17042da49b58372 0x208c4a849b78672 0x7c31c4951846a 0x26e633d80150036))) (q (q (w 0x175e22080db0bad 0xb524e0c2fb02c9 0x8d24e1c1010f3a 0x16c42d6825305ea) (w 0xa42ea88ca9393 0xae42d282bb0b46 0x272e2c588029197 0x75a4eac3190b49)) (q (w 0x16a24ebc5f70bd2 0x16a618c82b9047e 0x42416b804908c5 0xd5426587f493b3) (w 0x70c0e383ec93bf 0x27a641786c893cf 0x1fd24f6c62d0a8d 0x235a4f9c4d906b2)))) (q (q (q (w 0x46c088860f01c6 0x47c23749f58552 0x1e56077879493ff 0xb8c07181f90c1d) (w 0xaa44fa86030fc6 0x46c088860e93eb 0x28162c286e09403 0x27d650289f50db9)) (q (w 0x7e406d87950c1d 0x852503c2a905c6 0x1b22504c1dd0062 0x1a7c16289a913e6) (w 0x49c36a8215042e 0x2824307812d009e 0x2c407986e505b6 0x6ac14b86c885b7))) (q (q (w 0x3a401886810432 0xb7c02b860f03ba 0xaa450380b105b6 0x27ca018c9f50cc2) (w 0x281401842db81f6 0xc430186dc8063 0x180e100889a8063 0x29a018c0310d79)) (q (w 0x1ecc230489b8862 0x71c0e2880c8f67 0x27d629b899c9353 0x15fc1654a0783be) (w 0x6c00f860e9413 0x40416b4a0d802a 0x28460ef89f8941f 0x1b9427384e91419)))))) (q (q (q (q (q (w 0x71c0e28a0e9427 0x162c26585b6942b 0xc44d486c4942f 0x21143a782348063) (w 0x84428581f70a76 0x1af414b850503be 0x1b2437281c10dba 0x7dc4af40318062)) (q (w 0x257e07984728a77 0x286628c8407117d 0x1b8250dc3230e9d 0xc6c34040318062) (w 0x71c06180e1057e 0xafe01886c10386 0x287628b84110779 0x46c50fc06d0281))) (q (q (w 0x1cc158860e9443 0x7ec510814105c6 0x6943214a238b0a 0x280408b887d0d3e) (w 0xef420984071446 0xf0651084590782 0xf0437089b10db9 0x1cc0a5847b0db2)) (q (w 0xe1c14b86bc8783 0x21f636489ad0696 0x1af2510ca230d79 0x1b845108a010782) (w 0xc6c340887d0d8a 0xafc4f382b90606 0x71c01886c10386 0xc44f386c0857f)))) (q (q (q (w 0x12fc2568a0c8783 0x23041de487d8dca 0xa5c28b82170a92 0x1af428281fb1362) (w 0x1cca4f3c6e10dba 0x11644f34a01943a 0x279e50283c10d92 0x19844f38a0f0d89)) (q (w 0xafe0e381c5057e 0x28724f3c2d70d89 0x7ec2c289b10a0a 0x70c0e382bc940b) (w 0x13ca507c0310d82 0x13043404a218996 0x288e181830f0b62 0x16c2512c57708a9))) (q (q (w 0x288c3604a278982 0xc0c1c54a238062 0x1b040e182b91453 0x1b244d6834b0062) (w 0x3024d4c1c71352 0x1704375415982b2 0x9fc44a4a2b857e 0x26a451589e8912b)) (q (w 0x26a601886c1038a 0xc0c37281c1116d 0x13043e486dc916f 0x22dc364830f0d02) (w 0x1bac18180310d82 0x176c06748b7857e 0x87400580050642 0xae22edc16f044a))))) (q (q (q (q (w 0x1b040e181c7116e 0x22de4d486c50062 0x1baa4f4c4090a01 0x22de45b82bf0b7e) (w 0x1fd22edc2bf0bb5 0x240d3837d0216 0x17642ee84cb0016 0xae42ed830f019e)) (q (w 0x26a445b86d9141e 0x70c0058005038e 0x238a002c0310d82 0x49c37088570b0a) (w 0xec1f983ad0c1e 0x16dc22a834b0a8a 0x1b942b284350f16 0x1b1415f86eb0982))) (q (q (w 0x16fc5114009942a 0x724004856b0b12 0x13040bd814f02fe 0xc0c06182bf0dd6) (w 0x1a040e381c30572 0xc43608a0f0192 0x2600282db0d3e 0x49c04683730329)) (q (w 0x1e403e860f046a 0x2426381b50c86 0x5fc0bd814f02a2 0x1b1418181b90db2) (w 0x1a042608a150572 0x283c34f80c30192 0x1b940e081c705b6 0x1b0415f86eb0386)))) (q (q (q (w 0x1152004c0050062 0x1f7c0bf85771246 0xc0c34085b10f92 0xaf415c80c30192) (w 0xc436081c3038e 0x1bac25985c3000a 0xd943c5400b857e 0x4e430084610c0e)) (q (w 0x285415c83210342 0x1b642658a0f0192 0x71c00486c90016 0x894110821d0386) (w 0x1401886c1057e 0x262c28602800b 0x15f423288ad0f65 0x161416e82df01e6))) (q (q (w 0x7ec1df400b8996 0x4640a2403b881e 0x42e3728a0c811b 0x714079811f13cd) (w 0x72600286d5038e 0x11dc0e48885141d 0x42a10ec0050daa 0x156c2b1854d07d2)) (q (w 0x142402081e90502 0x16541a088230a16 0x14dc4c087c90aea 0x130401886e50382) (w 0x10ac2b141c18dba 0x32450741e98a7a 0x87433081c10d02 0x13fa0e0c0310d82))))))))) (q (q (q (q (q (q (q (q (w 0x11d446f421d8862 0xce43ef4221887a 0xf040e086ea844b 0x7043e386c88383) (w 0x70c15c83030d7a 0x7060e380310d82 0x1b1408583b51361 0x24e44068595074e)) (q (w 0x130429b86c90b66 0x1b540e381c50b82 0x183a085c1c1000a 0x85c10882b10066) (w 0x7ec1dd846705c6 0x1436a85831362 0x54c2cd8580857f 0x284a15ac301056a))) (q (q (w 0x6440bb817b07ee 0x1a7c1a580f3056a 0x1b144a189ad05ae 0x42c2e38297057e) (w 0x1b8436e85830a0a 0x30c15c8303038a 0x1436a8475087a 0x1af415e80c90d02)) (q (w 0x1b040e181c70382 0x11dc330410b8062 0x42e00286d50216 0x5243e880d50c1d) (w 0x47c0858145115e 0x21f215ac0050daa 0x1b744d88451076a 0x1436a843d0216)))) (q (q (q (w 0x283c34080c30dc2 0x7042e286d91006 0x1bac2c580310d82 0x30c06486810fb2) (w 0xad4330843d141e 0x1436a80310d82 0x70c3e241c18216 0xc436081c10d8a)) (q (w 0x51409c86608387 0x71c0e282d701e6 0x30c0e086c50216 0xec17141c18386) (w 0x111444c82b108da 0x51c3e880730c1e 0x72440686c50b0e 0x1436a81c7038a))) (q (q (w 0xee0e086c90216 0x11bc207887d08a1 0x2034362858708da 0x1b2408581c7038a) (w 0x42e00286d5087a 0x1b14095819f0d3d 0x324340810b101a 0x714061803b0cc2)) (q (w 0x1b2400286d5038e 0x283c01886c10382 0x96433640058d7a 0xee1cd86168063) (w 0x892085c39b0a05 0x161445c41c18b82 0x27e1f5809e8387 0x1a3a0e2c5871345))))) (q (q (q (q (w 0xfc4cb41c78956 0x7262b68902807f 0x89628c856f0a39 0x257212cc2ad0fc5) (w 0x76449642b58882 0xc0600f8960857f 0xdf629f82930ac5 0xe6e17582ed05a5)) (q (w 0xcc374806d0741 0x4f21e0c1cb0afe 0xcf42da43f38202 0x7e410a433d8a7e) (w 0xa9c16b43f780da 0x38c4c744678206 0x146623d814a8a07 0x77424783850431))) (q (q (w 0xe061c08218870b 0x21143e1826f041d 0xe041c2451d8a5a 0x39c03981dd059e) (w 0xe1626284548703 0x166e1e683d9073a 0xab42cd80570429 0xccc16581cf0afe)) (q (w 0xeb422a45db8662 0x180e14b89fc8bbb 0x85c3db81f70ee5 0x4fc2ed82970646) (w 0x1f0a2edc0e70702 0x164107851f0efa 0x15fc28e859b00ae 0xb2c4638573039e)))) (q (q (q (w 0x4fc2ed825903be 0xc8c199838101ce 0x287c2cd451d8662 0xb2c0e7857f0bb7) (w 0xe04073825903be 0x183e28e83310666 0x73c2bf82ad0bb5 0xccc1c080e70596)) (q (w 0x12342ee45db8662 0x11042eb8163079e 0x147407381408bbb 0x39c1e0859a8c2f) (w 0xeb41c243c18396 0x157427589d2870b 0xf2c1fa83eb09d7 0xfc41f484ea87eb))) (q (q (w 0xe141e583f508aa 0x175c2ee815b06d2 0x185c03683c10882 0x72c3bb88450f86) (w 0xcc428e860f0bb6 0x39c19783330646 0x1dda1c2c4770702 0xfc607383850ba2)) (q (w 0x1de439387910d65 0x170407387db0ba2 0x76414b83f11416 0xe144b480e7059e) (w 0x1fd21c2c3850f8e 0xfc608384d906c2 0xe1407385d10ed1 0x13ae0fa820e87eb)))))) (q (q (q (q (q (w 0x1b431d82590bb9 0x1daa28ec0e7027e 0xe0428e821703ee 0xc8c3e188450662) (w 0xe141fa86db0ede 0x18ec12c876887eb 0x14761c0838500da 0x174608a810f0c75)) (q (w 0xe141fa851d0282 0xf021c2c38101ce 0xccc1c0821713fa 0x52a1e0c1df0662) (w 0xad41e043f5841a 0x39c1c283f503be 0x1f0c27582348783 0xfbc2cd83db00da))) (q (q (w 0xcc40e7857f055a 0xb2c19783330646 0xe141c080e7059e 0x39c105814a87b7) (w 0xe721f7c3db070a 0x15fc15684530c06 0xe141c080e70592 0xf041f783db0396)) (q (w 0x19fa1c0c3db07de 0x18fa1c2c6410362 0xe161c2819b034a 0x13ea1e0c3110e95) (w 0x12ec2d943db93d2 0x10ac25c84fc87df 0x120424184f287eb 0x12e623a871e8903)))) (q (q (q (w 0xad2241c4830c29 0x1d0a275c0db0eae 0x7400884e30246 0x164426985b68a3b) (w 0x3ec26c87b28b37 0x3ec26a84608baf 0x176e3cb85b889ab 0x1426984d70f95)) (q (w 0x10b421380148bbb 0x172600285c88c07 0x1752006c0050019 0x142e745d5800a) (w 0x174e00285d28b9f 0x17f22fdc0050bf5 0x142fb45fd800a 0x173600285cc8bef))) (q (q (w 0x89a2f9c0050be5 0x143ad4227800a 0x185600287ca8c1f 0x24c230bc0051209) (w 0x144654643800a 0x1600289d68cc3 0x7c2336c0d90c39 0x17ea2f8c5d30be2)) (q (w 0x1e4c17146818ba6 0x1a7e28288fc8d1f 0x17ae0eb85d30bd5 0x1af626184af1371) (w 0x11142c3812508d9 0x85c01982108d83 0x1b262bc85ac8d8b 0x89436ac1cd107d))))) (q (q (q (q (w 0x17d430f84a48db3 0x1d0c1df846a8beb 0xaec01485ea88d7 0xec422f45eb8572) (w 0xeec28d46dd89ae 0x1d62370c58303fa 0x40416a46e58b0a 0x3ec23046eb853e)) (q (w 0x7ec28f474b89b2 0x1d6e14b87028eb3 0x1e1234fc5850d3d 0x14c1de4797906a) (w 0x1f2e2c288fc8f8f 0x14523e8c3af0449 0x27da3f1c51700b6 0x47c171483f8776))) (q (q (w 0x524058814a90af 0x2216072851890fb 0x1d9426581010da1 0x89428a81ef0b06) (w 0x119244cc52f0a5a 0xebc2e548ad8202 0x161428f85cb85ce 0xb5c2b489ae916f)) (q (w 0x142c4a285089173 0x237e08184609197 0x23f608980d5028d 0x209602c80551049) (w 0x1962103c3bb040d 0x1d6c39f81bb0532 0x142a481c76f0e06 0x8cc11787770f6e)))) (q (q (q (w 0x1f2a119c52f0a56 0xb4a3dbc52f0a5a 0xa7416342d38fda 0x824497880d0606) (w 0x1cfc381827903de 0x243c4d742098eb6 0x209445f47cb8202 0x160c3b283f10d72)) (q (w 0x14b41048517044a 0xb4429783d7045e 0xfbc34d42098eb6 0xc0c188830f0f06) (w 0x9e4295853106fe 0x82438c875b0e7e 0x1d6c39f83551206 0x9e621e84b88413))) (q (q (w 0xfbe259843d1389 0x82425cc7b70e59 0xd543e942098e06 0xeec3b287b70e5a) (w 0x131c381875b0e7e 0x17ca298c3af0412 0xb4a34dc5ed047a 0x1d6c39f86b986aa)) (q (w 0x145c0f78209098e 0x12e42c1852d0a5e 0x1c0c1eb8531077a 0x14b42c287588973) (w 0x14b411245318a5e 0x1d640f786b88eb3 0x1d6c39f85310e5a 0x12e410484c70e06))))))) (q (q (q (q (q (q (w 0x12e608b82dc8413 0x1df2298c1b90edd 0x135c33042098412 0x1ae62b982c68cc3) (w 0xefa3acc5fd0c69 0x8242ad405b80b6 0x20ba1dfc52b0a5a 0x1edc28b872d03de)) (q (w 0xb023adc52f0a5a 0xeb422747d383a6 0x240e0708144904b 0x1d0a25cc34b0971) (w 0x22b2482c119115e 0x14ac28448ad8996 0x8f42fb490f8a5e 0x4ec30b87c50576))) (q (q (w 0xa7c3aa852100ca 0xe9448787768277 0xd7c1ad813b078a 0x22fc0f7882105ae) (w 0x8cc38c829f0dc2 0x106c29783d70a5a 0x1d942c18207075e 0x8bc44c83af115a)) (q (w 0x14b4104855d0a5e 0x4ee3be82d10a56 0x1c0a103c2330e05 0x4ec396877d0f6e) (w 0x4ee39f85c50ede 0xefa117c2a10571 0x25d209dc67b0276 0x8ce09d859d06f6)))) (q (q (q (w 0x157421881b50cb1 0xe96104852b0a5a 0x12d4271847509f1 0xe961d2876e877f) (w 0xe9232cc5cd0c51 0x8ce09d867b0466 0x1104158812110ed 0x14b4119855a874b)) (q (w 0x14c2119c2090a56 0x8cc2ad87830b7e 0x824295852d0276 0x3fc2ea413b8cf6) (w 0xc2c2d140f781ee 0x1641de42338b1e 0x11402188b88a63 0x17cc2f6467b8202))) (q (q (w 0xd3c2fd487783e2 0xdb41c7489986ae 0x243e0f782d89173 0x1982491c4310abd) (w 0xb543c280470206 0x1e0c2c58311105e 0x14b41aa855b0b7e 0x8243aa852b0a42)) (q (w 0x1edc396829f0ede 0x81c38c87030efa 0x14ac29688ba8cc3 0x1d6a3b7c76f0412) (w 0x1df433087650b06 0x1cfc10387190e06 0x75415c46618ede 0x17b42f9800d061a))))) (q (q (q (q (w 0x4242de826103e2 0x212c41783550206 0x24dc3aa8521053e 0x173a0eac6610996) (w 0x75438c45218212 0x1c0c3db872d040e 0x1b420eac7650efa 0x30c0f7814101e6)) (q (w 0x1d43e284cb042e 0x1574285843303a6 0x1cfc1c087190eee 0xf44296876503aa) (w 0x824297852b07ae 0x1cb433084ed0276 0x7563be87030f6e 0x142c49d820b11f9))) (q (q (w 0x11dc45f87770a12 0x1df438181d50dc2 0xf5c295852f0276 0x5bc1bf413b8a5a) (w 0x81e11e85fa83ab 0x82620084030f5d 0x16e2105c58f0b45 0x25dc39e43d186aa)) (q (w 0x18121ebc5230a52 0x1fea200c321044e 0xc1c105443381be 0xc1e102851a8417) (w 0xd9c1b581cd0469 0x14ae09d82e105c6 0xf22296c5931239 0xd6c49a452f8b22)))) (q (q (q (w 0x176045805c8b1f 0x18162c982eb0b75 0x198634483390e39 0x143a117c30b045d) (w 0x14dc3e483030fa6 0x16fc2e087368e07 0xe601c87ea8e33 0x1cb60e781cd05bd)) (q (w 0x1c42057c103015d 0x46c312473f8b7e 0x1d6e2ba85088eab 0x242a3b2c5bf0e49) (w 0x1e9c4cf476f8206 0x8d23bbc7130e2a 0x4ec1b442358276 0x194609d865086d3))) (q (q (w 0x150a3bec13b1065 0x4ec41145438276 0xcee09d833a8f07 0xc923d3c13b1089) (w 0x4ec45143258276 0x1f4e09d88cc8f6f 0x22ca3eec13b0fb9 0x4ec46a47eb8276)) (q (w 0x208e09d88e08ff7 0x209a195c13b0655 0x4ec44948278276 0x5609d80149067) (w 0x1f5a422c13b1179 0x4ec14747d78276 0x6e09d801a851f 0x256200fc13b003d)))))) (q (q (q (q (q (w 0x4ec4b248938276 0x22ce09d89629147 0x259a45dc13b12e5 0x4ec4bc48bd8276) (w 0x235609d8982919b 0x2722418c13b1061 0x4ec3e148e18276 0x207609d881c8f87)) (q (w 0x180a485c13b12a1 0x4ec50546038276 0xc0609d8300923b 0x1b5236cc13b0db1) (w 0x17143e9413b8276 0x24c600a866e8dab 0xc7a49ac12705b9 0x7c318431f8b9a))) (q (q (w 0x152c45a4943802a 0x25161008287116b 0x18da4a8c9e30c95 0x256600a801f0036) (w 0x276245cc2971171 0x77c4cc495d853e 0x7c00d893092c3 0x24260ed89089263)) (q (w 0x258e00a801f0c39 0xe441c583670f85 0x208c3e1890092cb 0xdfa480c965064e) (w 0x259615c85eb0472 0x259e182830d0bf5 0x18fa4b4c3150d09 0x72c1654973836a)))) (q (q (q (w 0x10c43f04975839e 0x7400986308fc3 0x8d4041863092f3 0x5fc0bd8151029e) (w 0x4c4171497992f2 0x9fc0504131839a 0x5e40bf81870f06 0x46c3ea498380f2)) (q (w 0xa0414682348fab 0x1b1c3c18978931f 0x265e0a8823492f3 0x1e0c0bf817b00fa) (w 0x268e0ef883a9333 0x26a61b983710469 0x82257c4af122d 0x26b600a801f0036))) (q (q (w 0x1b923aac7550e5d 0x6c4b149af8562 0x250e00d894292c7 0x1cca1b3c3670469) (w 0x7c24e4c6e50afa 0x119c3b789d384be 0x275e2be82de88cf 0x24b60e5892d0dd9)) (q (w 0x145a4f3c1f91269 0xa241b449e98276 0x1fea4fbc38b0722 0x282e19b83270f86) (w 0x23621b3c36b06cd 0x49c31d4a0d8b0a 0x13944984a0f8242 0x7f44bc4a1389be))))) (q (q (q (q (w 0x1544112497983ee 0x287e11f82b8942b 0x288e2df842509f9 0x1d02418c5c51061) (w 0xdfa515c5c50b7e 0x14dc3ad49299252 0x7b4108475b9302 0x287428d4a2d8d8a)) (q (w 0x21242958826943b 0x90418f4a2f8552 0x26964d282de863f 0x8d414687c7042d) (w 0x1e4c39982730822 0x28c6157857d05ba 0x145a519c1db10a1 0x13945114a358a96))) (q (q (w 0x246e035891a946f 0x8d251cc5bf1301 0x214411a4a3b8a82 0x99c195874f118a) (w 0x18c23a7c2150432 0x1b43124851821e 0xcec1674a3d80e6 0x151428b4a3f81be)) (q (w 0x1f943a74a418b72 0x95c11a474f83be 0xa2e145891a8fcb 0x246e3fd824b0721) (w 0x16e2521c00f03d9 0x24b43654a4584c2 0x1cc03683a2925b 0x77c12c874f13f2)))) (q (q (q (w 0x12a425b89308e9f 0x7ec51886e4896f 0x24a61ab89289463 0x892523c0610279) (w 0x4544284a498a8a 0x196632c853490a3 0xb9a525c4110f8d 0x10943e34a4d86e6)) (q (w 0x29462158500949f 0x842529c15302f1 0x292252ac1cb039a 0xef428f4a49875e) (w 0x27de50589f694af 0x282e51c857513f1 0x15f41578a350469 0x29662c289a905ce))) (q (q (w 0x1654212842b0601 0x28e450587450eb6 0x100611e84008603 0x1b1c42880dd1305) (w 0x454311474580ea 0x1e0c4494a0b821e 0x130c257453b8a76 0x130e0e589f8895f)) (q (w 0x1f5a34dc69b03e1 0x1541de489384d2 0x297612680a494b7 0xe2452fc53f06d1) (w 0x14dc0f645af8b5e 0x19d44fe83bc94c3 0x156c36c8537080e 0x2954411854b0ac2)))))))) (q (q (q (q (q (q (q (w 0xc9c19b813b052e 0xafe15f836693fb 0x1cb2531c29714a9 0x7cc5164a6586da) (w 0x299e29e8562945b 0x8d409d854f0a2d 0x15b42ca8597122e 0x14fc11a454f8d96)) (q (w 0x165c4a685b514d3 0x156a535c5b10aea 0xef2536c53f048a 0x28dc1128a59024e) (w 0x1a3a537c7830402 0x99c2ad468f8b0a 0x29c2539ca3514e3 0x6ac349426f84de))) (q (q (w 0x29d608b82e694e3 0x8d253bc1ef1491 0x29e62ba8597129a 0x1e0c1a0854b14dd) (w 0x29ee2ba88ca94df 0x194212ac25502ed 0x165c51d4a7d9352 0x29ee53d85ac9477)) (q (w 0x1e0c2d88a3b0b69 0x29361008a4c9477 0x293206ec0dd1099 0x9d452b484d8b0a) (w 0x1e52049c0970126 0x11d41f740978552 0x214608b885087df 0x23f20f4c5bf03d1)))) (q (q (q (w 0x1d43f048fd88ee 0x130e0e884c28fc3 0x13524a6c5851299 0x16743bb44d5886e) (w 0x2be15380ae8eef 0x246a098c1cf0261 0x138c48242a78396 0x24e1368092920b)) (q (w 0x119a136c975104d 0x15d42a74467800e 0x209e0fd89788a9f 0xd4a48dc0131305) (w 0x115428389cd001e 0xb242bc85b30afe 0xcfc07682cf0982 0x2be21c80ae8a0f))) (q (q (w 0x1d12482c4791209 0x165c5344745822e 0x1e0c4bcc5b10b6a 0x15b42bc82e69307) (w 0x28c42088530939b 0x81a298c69f1362 0x54c0c842078ba6 0x6cc0dc865c949b)) (q (w 0xb4c53b85bc94af 0x13ea169c4cb102e 0xb4a254c4a909be 0x15b451a4a6986aa) (w 0x14144b7899c94ff 0x5760ae849892df 0x1514173834b0b79 0x3cc28d82250afa))))) (q (q (q (q (w 0x161440b8461075e 0x12ec40e4a818996 0x12ee2df84c30a6e 0x244619589110469) (w 0x152c41587c70db1 0x293c2b04a83845a 0xa042a5882b0db2 0xcf4415c911045a)) (q (w 0x2a162ba85b0949f 0x87e10f83050bd5 0x260a543ca6f14d5 0x195434984c1128a) (w 0x3fc23049458d62 0x14dc4b784949513 0x12ac25e89629517 0x274626089d0951b))) (q (q (w 0x2a3e1c682830fad 0xa141c64a918672 0x2a5619c89831527 0x1a141b684c11521) (w 0x1afc37986a30c8e 0x6b40db81a10372 0x192c33087ea9523 0x2a4438e86c70d4e)) (q (w 0x6e40d081b7035a 0x73c0e682e29523 0x2a6614e82e6952f 0x81e1758027040d) (w 0x2a4454dc5c10de5 0x289c32e4a918372 0xd9c1008a98944f 0xc0c19b88230576)))) (q (q (q (w 0x2a443324a998b0a 0x92446080a09523 0xb8c2bc857d0b66 0x29f2124c2050116) (w 0x5fa460c585152e 0x187254bc07901d6 0x1f40bf80eb0492 0x161453e88790682)) (q (w 0x28a124c4b30d7e 0x5e40a981870c06 0x4f403c80eb00be 0x1a1412480f31342) (w 0x6ac25986a30c8e 0x1bcc37d819f036a 0x29a0c3c6f11522 0x92604881950812))) (q (q (w 0x16c43eb82011399 0x2a4437d4603871a 0x180c0e689cc8faf 0x73417346038b62) (w 0x16143018a99039e 0x180c1b686a28c07 0x213a301c0f301f6 0x1afc2e184b3151e)) (q (w 0x15a41e18462909f 0xdb442783030576 0xf0e25985c30c06 0xce43c5834b151d) (w 0x1364323868508c2 0xf0c351819d032e 0x1afc3778603027a 0x61c3eb85c30966)))))) (q (q (q (q (q (w 0xe2c4498390830f 0x19940c386f08787 0x1b1412781ec830f 0x9a411a424f8422) (w 0x180e2a287b284d3 0x1f5e0fd85851401 0x1f92427c5891121 0x5fc4b381510106)) (q (w 0x8c07585d302f6 0xcdc51688228107 0x161453582970a62 0x26b23f2c5c30966) (w 0x21e626084ab097a 0x224e26081b90d25 0x29ac54280190fad 0x251636d894492cf))) (q (q (w 0x16244e689470a2d 0x296429f85b30aea 0x246c32a49a18b0a 0x4f407581b500be) (w 0x1a4c4d080f3141e 0x1ac436d81fb1126 0x224e0d5819f0372 0x19543c182991169)) (q (w 0x6d436d86b10d26 0x67c0d588930372 0x6e4388489383f6 0x14140f08862916b) (w 0x224e44981869237 0x151411287930b95 0x15943c585b70696 0x172e2c284cb1502)))) (q (q (q (w 0x61c0fd88930e6e 0x161425989669127 0x744470496788b2 0x21341a58a410aea) (w 0x21360fd858505ce 0x84c27e85550449 0x118c02f84c7075e 0x118e2b4813d0f3a)) (q (w 0xddc139869f0d65 0x3cc173884d05ea 0xa742b381d308c6 0x259c18182bb0582) (w 0x16140fd84b3033e 0xe8c1cf873286ef 0xdde2df83768aab 0x29ac0d58a6f0d0d))) (q (q (w 0x12cc36185850b7e 0x1a92399c37708b2 0xdde1bb8733033e 0x2964173894714d9) (w 0x3cc23147338b0a 0xa742b381d30e66 0x29ac18182bb0582 0x1b2c0fd85850b7e)) (q (w 0x1f4423244638966 0x3ec2eb84d90a8a 0xddc38484630d52 0xdde449818703f6) (w 0x121a231c3530b65 0x121e26984370b22 0xc2618483170bf5 0x4c218bc3e90759))))) (q (q (q (q (w 0x1704480413194ca 0x11642c283770262 0x12ec1804377830e 0x12cc39385bf07d3) (w 0x1cce0dc87248b23 0x61c1bb871d0b22 0x131c30185608b23 0x192c14b89e30862)) (q (w 0x12cc2e1813d00ce 0x25440d486608c07 0x250c2ca84df0b62 0x1a9c14b8a3703d2) (w 0x170c259860301f6 0x994103460386f6 0x1e2c02282bb057a 0x11943ce87b30872))) (q (q (w 0x25409e84cb08c2 0x297c54a40458e56 0x81e2e084c113a2 0x1a9c36381ad0d12) (w 0x180c392804501f6 0x61c1bb87070b22 0x12142f0814c808b 0xaf60fd85ca829b)) (q (w 0x22c21bbc2a10575 0x15141a5851f0afa 0x11943d9878b075e 0x19d2242c58508c2) (w 0x147e22c86630a62 0x1e2c2a288ab08bd 0x147c33445918b7a 0x1a6a022c187008a)))) (q (q (q (w 0xd7c1ad873d0cf6 0xb5c05983f3137a 0x40414f87c505aa 0x15143e887ca830f) (w 0x40448781010bb6 0x1c242edc3550a3f 0x61e02281870bc3 0x11840c1816b0299)) (q (w 0x7c421c80af0bda 0x18403282eb0be2 0xb5c1f989bd04be 0xb4404a829f0dd6) (w 0x3c09940af8202 0x284c04481950022 0x23c44a80a1085a 0x2a3c19c83371046))) (q (q (w 0x12cc2e182950d86 0x53621c85f08267 0x1c4426586d108c2 0x147c1a5835f0266) (w 0x19403386a50c92 0xfcc1f8805f00c2 0x404168809508b2 0x4ce02280af030e)) (q (w 0x1b440b5ca770f65 0x2bc3774183915a 0x21a2099c0450266 0xd7c0a6418781b2) (w 0x2544e186d108c2 0x1eca0a6c10105a2 0x4040c1442d9492 0xc9c45e41838996))))))) (q (q (q (q (q (q (w 0x26e41ef86148c07 0xee426984d704c2 0x16540e487b90b72 0x19e416880950b12) (w 0x18e40b081ef06aa 0x20bc08481030106 0xb4404a81870166 0x1c3432f86790cc6)) (q (w 0xc341828303053e 0x586187865d0982 0xd54265878b14d1 0x58433586730393) (w 0x199c022866b137a 0xc0c1e141618266 0x12cc3338663137a 0x58409980450b86))) (q (q (w 0x151451989e88773 0x271422785b706a6 0x15b42bb85890b2e 0x19ee2d885b5150a) (w 0x26e420d85490fe5 0x126c25584bd09e6 0x132c22c847d0cf6 0x126c1e1467b8ce6)) (q (w 0x1fac31e842309e6 0x198c265874d0cbe 0x19cc4de830302c2 0x11409986670772) (w 0x132c3c582d2808b 0xb4e02484648267 0x1121dcc10905ae 0x26e2022c1610b82)))) (q (q (q (w 0x12a41ed8501013e 0x289a04fc4b30cbe 0x20ba0b0c303061e 0x1a22254c0b312f6) (w 0x7340fd81f71306 0x15d42c48a408d37 0x1f1c112470d8ada 0x288c2ac85510426)) (q (w 0x263c0f4455189fa 0x15241de88b30032 0x165428b851b08aa 0x15b42ba85770b2e) (w 0x290c1de41e98966 0x13f450a8a230aa2 0x1f2e2c28a868aa3 0x1c9c36f86950d66))) (q (q (w 0x32422c83e90fa3 0xfa625984d9008a 0x29642b081271309 0x260c1a082810a96) (w 0x7ec2c28a6b0a76 0x1fce358853b8982 0xfa439286db0d26 0x114064845909b2)) (q (w 0x16244ab88b687d3 0x162449e85750af2 0x3cc2168464909b 0x21342d6853f14b2) (w 0x1a2c34182db0cfe 0x14ec4a1442d8d12 0x28dc2a884df07ba 0x16b429e85b10682))))) (q (q (q (q (w 0x116435984b303d2 0x15141d786d88a77 0x14ec07d85d708ca 0x7a42d88341065a) (w 0x10b425d84590966 0x32406184b30d36 0xb6c3f9432d808a 0x1c9436d86930e6e)) (q (w 0x1140648459065a 0x22cc22a432d87d2 0x1f421f4c5770b2a 0x10b62598a8b0966) (w 0x114064845909b2 0x6c00f839c8a77 0x1a0e1d583a707ba 0x11406484590859))) (q (q (w 0x1b661008982885b 0xb6c38e86cb090a 0x1a14259842d01f6 0x10b602280c90a76) (w 0x1cdc16d81b51289 0x324196842d0e4a 0xa04127432d808a 0x20744c1869b0a6e)) (q (w 0xaf436386890982 0x93e19680450192 0x172c216c1cd0db1 0x1b660dc871c8a77) (w 0x93c34284c10a76 0x93e19680450192 0x1ecc30784030c5d 0x49c4d0432d88ca)))) (q (q (q (w 0x15ec51a87d70f06 0x13042c2847d0fb2 0xd0452c453b83f6 0x14ea307c1fb1342) (w 0x1ac437d86db08b2 0x16fc3b2869305b6 0x11406480c30e32 0x11f43ec424f849e)) (q (w 0x10d409c84608a77 0x116423e88530fb2 0x93c26584ed0186 0x4c4480424f808a) (w 0xf0a098c4590b0a 0x1b1c34486610982 0x16c434d81e88c5f 0x1c9433084c10976))) (q (q (w 0xdec22c81310d12 0x131c511847c8263 0xfa42bb884d0fb2 0x10b40e087c90b62) (w 0x116434283390982 0x30c064824f0262 0x114064862f008a 0x14ea098c24f06f6)) (q (w 0x70626085b10aee 0x116415e86890cc2 0x7020f4c4ed06f6 0x7a434241c18672) (w 0x116409884ed0382 0x93c02280c90186 0x1a1a098c24f0b82 0x1c4a0e0c7090356)))))) (q (q (q (q (q (w 0x4c40e041e99516 0x1b0c22c84b30f96 0x1c2416d86a50e0e 0x4c438488b50262) (w 0x93e15e86ee8383 0x4c438381c10e7e 0x170436189008383 0x1184132878a8c5f)) (q (w 0x7a2196c32d0f66 0x21320f4c62f0966 0xce426085b1085a 0x1c4426581ad0d0e) (w 0x1c1c0e085c103d2 0x8a42a841318262 0x12ec4c1881d098e 0x12439b871908ca))) (q (q (w 0x40422c85f10306 0x7bc36582d1012a 0x28dc1f441c18982 0x70437941e98fbe) (w 0x2cc16b835f0d16 0x31414f81010dd6 0x1142f080c90196 0x106c42f41c18262)) (q (w 0xfa62e184b309fa 0x131c1f4853b0d25 0x12421a88ad08ca 0x11642f8895d0086) (w 0x40416b82d1012a 0x10e375835f053e 0xfa619c85c30785 0x10b61c382831331)))) (q (q (q (w 0x32409880c30085 0x70402280c50196 0x1b44169814c8087 0x6a4324414d8202) (w 0xcdc19387fb051e 0x12cc1f486870786 0x10b2169c6c30b86 0x1a1a1e1c3390982)) (q (w 0x19241a583c3035a 0x30c26581b71386 0xf0e1f886a50d86 0x1a941e182d30e21) (w 0x4c40e0804307e2 0x13043e54043808a 0x134c21b84608263 0x17dc2f784a88383))) (q (q (w 0x19d4180866485a7 0x12cc33184590262 0x4c61bd85bf0086 0x33c0ea825b03e1) (w 0x172400685d90bda 0x75641783550062 0xc0c0b0849503d1 0xa406682b90cba)) (q (w 0x2cc084810303aa 0x30c0988669053e 0x10c33384b3008a 0x15643fd41318b7e) (w 0x16542d885ad066e 0x198c27e842b1372 0x7a62598a370b7e 0x208c45e854b0abd))))) (q (q (q (q (w 0x14f44be89ab0b2e 0x7a426f84f51372 0x4c4335809f146e 0x10c0c084b30cc6) (w 0x27e02186730b7e 0xc42e485d9019d 0x33c01482b8819f 0x1624055810502c2)) (q (w 0xd6444889f30fda 0x41626c86670332 0x1992098c4b307d1 0x19ac33184590fca) (w 0x11432f85bf020a 0x41c19641618086 0x136401881610cd2 0x11432e80cd0cbe))) (q (q (w 0x19ac09880430cce 0x27c32f85bf020a 0x10c33180450ce6 0x41621c88de813f) (w 0x4c602182bd0cc9 0xae418189fb13dd 0x8c01484570aee 0x197406784c10fb2)) (q (w 0x27f433d41618186 0x19942e084ed08b2 0x58406681d50cd6 0x414276845908fa) (w 0x19a414f84cb0772 0x199c022809f0262 0x4444d740458086 0x45c4f986b0813f)))) (q (q (q (w 0x22c051413181e6 0x1364083884a82c3 0x96e205851483d3 0x3844de830f0d25) (w 0xe7438f43018186 0x5400f83dd0742 0xf6c0e3842b0036 0x16fc23d84b30a02)) (q (w 0x1bea1f4c0450787 0x11436d81311462 0x17f44a5413188b2 0x12a61b38650885b) (w 0x1b6c09888d50e6d 0x27bc1268a608263 0x263c036870d0426 0x20c0a8863b0df6))) (q (w 0x13040bd818702fe 0xc4181830f0d26 0x1ac436d876d026e 0x1dbc02283010e9a) (w 0x7bc059810906aa 0x20e0988725105e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3910970977696532963332),(4,1071983720276615343),(5,8523251546599468048471),(6,1769950938648330244),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(23,62871669684270893469147278),(24,548888),(28,98967322140813),(29,3252323),(30,103366241173637),(31,118760477499525),(33,9335092931777203462169),(34,1139537711398584407),(45,126457663250599),(46,59847953106111429574983815),(65,5132021625728509621624824538832949),(70,972895727683575956),(73,74357461319992923332534415),(74,1491011),(75,100617462030469),(76,9076798003793396162710),(79,1040432130579177619),(87,391843407707971604),(89,35737819324438),(92,9076770979996205965462),(95,30240126787609),(103,1033125766064871882756),(107,103366241001619),(110,8117414155484079988869),(120,761192459732680849),(123,15089828501747556081668),(124,1040457422433755271),(130,51682885427219),(133,3186787),(151,4990022473165680938130737479221394),(152,76473081495294283038326871),(153,1040384846075510839),(157,1040433780048076967),(166,423386197419827204),(171,1153051260939149481),(172,63475505413779753958277267),(174,75566055071195379099197599),(175,391848905400557593),(176,7674561686727914750087),(181,8522819148252306530326),(186,118761350340756),(193,1040384846075453465),(195,990895282786115731),(224,6107619350),(225,1040432131183337631),(226,972895730301067399),(227,140754468692184),(228,1040384846075535415),(234,160948829792582106638387822596),(235,160531650748420),(241,99517413433477),(244,47833118335007),(245,1026915284316102788),(246,1026919682631049348),(248,161631296610310),(259,1139516819469754525),(260,8389255239),(261,68726725025851),(270,1153045214564909201),(271,19949674366112482052947974),(272,139103322169492),(274,130857387475110),(275,1806001728584532012),(279,68723436593188),(281,68726724976693),(282,102266259734690),(292,62568921720526025079791752),(295,8523220019748178419764),(298,8744603462786566275220),(300,1031423831812808851),(301,9076838540037863366854),(308,860289795288826018),(310,9076662876011016405140),(311,140753327480999),(316,139103322169540),(317,1107986124788383891),(325,6383334645262242160775),(327,869296994543485073),(339,1153027619291439263),(346,125358822563987),(350,1040432130578718807),(351,76471679394125893476884642),(361,262469584863415205063920304172),(365,47833118138393),(366,104465886920854),(370,1107989974220185750),(379,9076798003793396162695),(383,118210654806169),(387,9076838540037124972679),(388,14905446626656480772125),(395,125358352932996),(399,269902967459890680502558244892),(402,869298643609600157),(405,1139514621721690274),(406,423386198158000132),(413,851279847053607069),(414,1153060607593193645),(425,130307430326404),(435,869299743725289634),(436,869299742987010207),(443,32989308690452),(446,1153060606787821713),(448,1008912431551160473),(450,86871888756833),(457,80273342496835),(458,8523368657784919343254),(459,67),(461,33539064520742),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(466,100615985537171),(470,125358017388676),(475,8191327264457945718919),(476,423386197420032007),(478,117661570228358),(479,1013428127618293917),(480,563003284097785909),(481,16980385945),(484,15053020595190753755202),(486,923326993851793540),(488,67077591801911),(489,932334193106534532),(491,105561505751093),(492,986377388634980484),(493,1153045214430691535),(494,119860593524899),(498,563017029805252677),(500,1139537714418712663),(502,562985691106394148),(503,139103322169477),(504,5838921759),(505,391843405828882440),(506,1153045214564819101),(507,824251651548455047),(512,307041168638452088749129244700),(524,1040449725315408017),(534,4095654608808867905580),(537,1139511323186667673),(541,1751949738842415122),(561,76473782489603824617488516),(563,161634048204819),(565,549710667369995814319500083332),(568,270245118056046617),(576,53332421533776),(577,1801492083522560018),(578,8523220012051395698710),(579,50583642497050),(583,140750441922729),(585,923334691171475592),(586,1139536614907412668),(587,1040424433662099591),(596,8523265057398753345686),(599,9335047910077265846336),(603,9335065932723052249140),(604,824250001945468991),(609,16980418723),(612,14942340134597927993410),(614,436896997308620825),(618,50033617788953),(629,118759403888787),(635,9445746396616225063007),(641,972877035583185029),(643,16980025501),(647,77380587570812985120686244),(652,123705326993544),(654,8523409190731656716435),(655,1040379346839592985),(656,119989097627488584571437060),(661,9076667379610442629270),(662,6308716575),(663,15053097165180512075842),(664,8523427204028507168930),(666,200118431744044),(673,9445868003702573760684),(675,201218077605934),(679,626473528496897839022126473280),(682,69822218352273219801628804),(683,968373436022988947),(711,6308716599),(712,74357461319966529617059902),(717,7382720599),(723,68726725247036),(724,563000534513369133),(727,633901773896446660992415580319),(740,1751936540138848260),(741,1040432130377392215),(742,1751958533056086060),(743,1787965337157812228),(744,8264857501485405077600),(745,1823994134176776196),(746,1842008532686258180),(747,60478978252825),(749,1040379347040919577),(750,262472003526792244406432153644),(751,3252503),(753,3318049),(755,3219749),(756,3252517),(757,19949489871648497523113990),(759,3252519),(760,2435177404754204606468),(761,1769972931565568044),(762,262472305979671133941301526556),(763,1783483730447679532),(764,14942340130748496445506),(765,1819512527466643500),(766,1842030525603495980),(767,4219216619733235869011128433573952),(769,1139516821281841314),(770,6308732987),(771,3187007),(774,3350847),(775,5132021624519694811278648414544022),(776,1787978535861379090),(777,33551602609416438540681262),(778,262470492037476332793191841836),(779,14647012062339038109700),(780,3318109),(781,80273342496875),(782,92368775725188),(784,125354124558468),(785,864771401797632064),(786,1134987379439861884),(787,963850593599782998),(792,819735405523927094),(795,126453636186244),(796,684627416702812184),(797,1008886589873487968),(801,262470492037476332793527459884),(802,657604719426961424),(807,15033098307),(808,1040435979809554582),(812,4021867631414518071340),(816,9334903781686459678748),(822,756691059061342340),(823,810728206269186100),(832,262463237744553761983627837444),(833,125908712800453),(838,7932955736241568268438),(839,1071983717189468310),(847,1071983720276615337),(854,711649014467035166),(860,135802303979684),(862,9335047910074916995096),(864,999917878961954963),(866,96768366002309),(868,1153060608667254963),(870,1153051260871901359),(871,7084373967159050666048),(872,423386197419933718),(873,1134992872366907445),(874,1013416031312847010),(876,864791190523265049),(878,5839142991),(880,1040455773166313607),(882,1040432131183288470),(884,8412530547011919970441),(885,391847256133115929),(891,7268841412844082880644),(897,77380587539282838314983444),(902,138004212793406),(908,141304223498304),(912,1040455772025577638),(918,135252682399907),(921,1008906376451637273),(929,69823657410009289765077124),(930,5131994374424140835062396730089526),(932,76170776109298042581254292),(933,47834258989081),(934,47832447229983),(935,1139536611954204825),(936,99516809379987),(937,120960708944025),(938,76167972019532010070442038),(939,1031423831812767891),(940,1652879341253935148),(941,1153060608197492932),(951,47832917008403),(955,139101375725620),(958,9445602257235269116061),(962,8389378110),(963,68725785419807),(964,779213455781740692),(965,6308913214),(966,108313439240333),(967,869294245831483545),(968,68725986746399),(969,130857387319462),(970,99517749076101),(971,963857190065283134),(972,51680737746969),(973,8302039248048467902494),(974,51682885394454),(975,34088551882774),(976,824258248953725061),(977,689133764974657566),(978,373834506756661273),(979,869298644079460514),(980,120960775782547),(981,119308287156320),(982,139103590695108),(983,8389509214),(984,9076811512392851906713),(985,60479448473622),(986,8389509182),(987,1153027620096721055),(988,67076518060087),(989,68725785501751),(990,99517749035161),(991,84122639171612),(992,135802303979668),(993,869296994543542434),(994,30240126828564),(995,117661570228361),(996,1153060608197492924),(998,972885831676248197),(999,12617949331),(1001,1153027619761332386),(1002,855784545856987271),(1003,8523413693229625057414),(1005,103366375415956),(1006,105015844151461),(1008,1013402835159752844),(1009,1108016365720846471),(1011,8302007728899599098006),(1012,6510305342),(1013,9445602263832338882705),(1015,77380587521269540660576461),(1016,860291444891771038),(1018,51682885484566),(1019,968374537145335958),(1020,118208439959606),(1021,9445602257235940229279),(1022,106114214838408),(1023,1153060605781213341),(1024,563017029805056029),(1025,563017030140600349),(1026,563017030140657693),(1027,8389361724),(1028,8389492796),(1029,15905824828),(1030,35737819299878),(1031,972863841443577989),(1032,1008928926440472731),(1033,67707742001203571594543246),(1034,9076816018191502762162),(1035,53332153090118),(1036,711652310518341656),(1037,32989040255012),(1039,1139531116677685405),(1040,34088551882790),(1041,1139516821281816738),(1042,8412706208290927378564),(1043,5132021624519178293435735890624566),(1044,9224412492627606724791),(1045,42540427886743340150269356747825422498),(1046,8389492828),(1047,35737819324454),(1048,1013416031312691357),(1049,9445602264933125603473),(1050,117658348167263),(1051,9076816018191838306482),(1052,130855843790957),(1053,103366375415972),(1054,9076816013242425368754),(1055,74357461301979076927676551),(1056,12818792558),(1057,130300517498972),(1058,9445602263833748193425),(1059,75566055071195379098968221),(1060,99517749108884),(1063,137994548289567),(1064,716156463525953590),(1066,1107986125795016767),(1067,9076766458802244731033),(1068,30240126844950),(1069,118761349873757),(1070,118761349423125),(1072,92369446510617),(1073,125909249327237),(1074,47833453846550),(1075,117661570228391),(1077,7674638263315883761806),(1078,68725651243059),(1079,563000534983155732),(1080,120960373522453),(1081,117659019255903),(1082,1126035161940942995),(1083,3910970977696532979718),(1084,139103053660188),(1085,1040437078246555702),(1086,118757524660360),(1087,84122572750871),(1088,936841641494454414),(1089,8117553784115361456276),(1090,123705326895237),(1091,1108009218291196054),(1092,6494042135699504857224),(1093,9298023808193998979227),(1094,7084252354570109820981),(1095,76169411045732989051043988),(1096,67076048298015),(1099,74357239914028594649227462),(1100,1819512527936544812),(1101,1013406682913554568),(1102,562980193548083220),(1103,972877037260972165),(1104,68725315657759),(1105,8412697201091672653972),(1106,9445746394417134698655),(1107,118209782243481),(1108,1153045214162247887),(1110,436896997308817433),(1111,118757524684933),(1112,1040435979809603750),(1116,1153027619761234079),(1117,815249400767201437),(1118,106115355779234),(1119,8781690634858308878470),(1120,1040432130780553366),(1121,972892981387763865),(1122,124807187701924),(1123,124806717800596),(1124,9445746397716005191887),(1125,8707894651362471149736),(1126,557138307421240675575851663511),(1127,1040432131183132807),(1128,140750441849005),(1129,8191250689517163823239),(1130,139101174423714),(1131,1031423832416747653),(1132,1107986125795221654),(1133,1040435979809603759),(1134,1040435979809628310),(1137,1108016365720871110),(1138,972892978166177925),(1139,135804182798469),(1140,869295344537821334),(1141,972878135497531540),(1142,68725315739679),(1143,9297978754048064987190),(1144,7896021713497137275014),(1145,68725315715103),(1146,68916889132202542184505492),(1147,950367834143244420),(1148,1153027619224363172),(1149,6752319063033396625460),(1150,118207768846472),(1151,1153060608666992797),(1152,9445872482560169549986),(1153,118757793144982),(1154,8523409190178344132761),(1155,106115489988671),(1156,125909249401001),(1157,76473265944715673285705885),(1158,34088551653395),(1160,77380587498728999716487330),(1161,127008962355364),(1162,1139529467074879645),(1163,981897982156210240),(1164,9298127387684947132540),(1165,127008962322565),(1166,7121289985950399873183),(1167,1153027620096778385),(1168,16912310332),(1169,9445804952208077619345),(1170,8389484636),(1171,68725651243067),(1172,67074571862063),(1173,270246217769000985),(1174,824258248550875200),(1175,35738154885168),(1176,981897982156111924),(1177,876638),(1178,855784545655709831),(1179,6308765755),(1180,120960709066900),(1181,108312969494662),(1183,74356870862035935812698271),(1184,7382483003),(1185,981897982156128310),(1188,32947139699609123953328172),(1190,127008761110703),(1191,981902380337037398),(1193,106115154485405),(1194,1153027620231151761),(1196,126458468614348),(1197,1026939476390346884),(1199,9076798001593970114583),(1200,1031432078955454612),(1201,119860593524904),(1202,163427732517905444268813729798),(1204,756690507694350397),(1205,99515802632220),(1206,869294244891959444),(1207,8707903660211597377704),(1208,936844940431990924),(1209,702640711069302809),(1210,12148039828),(1211,563017030878896181),(1212,9445872497403912110242),(1214,1139548160517742812),(1215,1139534415279980692),(1216,1153060609606852828),(1217,9445872497402972487837),(1219,8707894651363075195048),(1220,1013428677173084308),(1221,1153047412648550576),(1222,855784546259615879),(1223,102266461036706),(1224,7010550965365929853073),(1225,6198795139783477764230),(1226,118757524668551),(1227,6420241645857945133211),(1228,626464157218677831915835392145),(1229,125909249466541),(1230,129757876101284),(1231,129757876101316),(1233,1031427681043259561),(1234,74355690216362673466695711),(1235,123709823836308),(1236,860288145685758111),(1238,981897982155915292),(1240,1040457421293019305),(1241,86871083065409),(1242,86871619936321),(1243,1139540462862344349),(1245,9224480049372071608498),(1246,32989040254996),(1247,35737819299862),(1248,981889732597473426),(1250,120960776290437),(1251,887312492832915590),(1252,1040440377856041110),(1253,68725986730013),(1255,14966300734),(1256,1153060608667033757),(1257,161632437460998),(1258,563017029805056045),(1259,1108010315655078054),(1260,391858251249369095),(1261,9076798002144061571207),(1262,1013430876531761305),(1263,436896996973273110),(1264,1153045214564941969),(1266,1013431976714698945),(1267,855784545857036423),(1269,8191295734861366812822),(1270,215511728767022),(1271,1139548160517439645),(1272,9445872513898734166173),(1274,139103724937380),(1275,9445872482559229968543),(1276,139103590695076),(1278,633901773195564964533278941208),(1279,74356907868128918665355417),(1281,139102650605721),(1282,8523427204028507168902),(1283,1139537714687156393),(1284,116010624778388),(1285,7084265880767993774144),(1286,1040432131384664214),(1287,8264965591174996852832),(1288,1139536614974202025),(1291,68726859505751),(1292,8781690634858510205062),(1293,1031430430090764457),(1294,9076838540038198575238),(1295,490925348289396781),(1296,53332488675408),(1298,138003474841748),(1300,140750441922621),(1301,141302344679488),(1303,9076622342513583374484),(1304,8523359632990726799510),(1305,1139536614974136489),(1306,1108012517094187174),(1308,1139548160047980764),(1309,77380587539282836839481501),(1310,9297920205609078169724),(1311,6678505071188846551193),(1314,67074370428967),(1315,13745371906055),(1317,131406002446473),(1318,8191340761509711290518),(1319,5192923326018474139437177337356450),(1320,1153045214430691533),(1321,8117553768172308562060),(1322,11812544675),(1323,85772108308545),(1324,69822218365786218780942486),(1325,117661570228367),(1326,7674638263316420632718),(1329,12953395363),(1331,1153060606788083888),(1336,1008892084880941081),(1337,77380329325407001470845103),(1338,74355948493304303359090841),(1340,76473819464162811703558306),(1341,633901773380099974107588034728),(1343,1130530515231039654),(1345,8523359645635513254057),(1346,1153060608063275196),(1348,423386199231766535),(1350,139103053660328),(1353,1153027620231151791),(1355,990895282651799685),(1357,141304224088128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2654621,get4 s2654621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2654621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f415c802903a9 0x42404181d5853e 0x4dc1aa80b30ede 0x20e0988725008a) (w 0x42606380cd0ba5 0x1bea109c9f50ed1 0x20c38c873713ee 0x4c4392874d0d62)) (q (w 0x1c42041c3e90db6 0x20e02280830786 0x1142084c1090611 0xa5c1c44131887e) (w 0xc0629b896e849b 0xc262b8857f05bd 0x9240c688110329 0x7641634249811e))) (q (q (w 0x9342d783690af2 0x157a163c333052e 0x27c21c4c53f048a 0x165434143e98982) (w 0x258a25dc9810eb6 0x30c38144f58856 0x208c4bc450188aa 0x263c36682348a77)) (q (w 0x14dc2ba85971466 0x15fc3ca83ac8aa3 0x11ec4ee80e712fe 0x154425d43ad8966) (w 0x156623d83da8aa3 0x13fa1eec3dd0741 0x24422d6c42509ca 0xd6c2fd45af867a)))) (q (q (q (w 0x1a5c0d686768b63 0x17660d6867e8b87 0x41e1b081070fe9 0x1f2419b833314f5) (w 0x10a42b145e18a6e 0x2a340d886470536 0x1bcc4e886850bc2 0xba2f0c6fd0a6e)) (q (w 0x652017c0a504a2 0x10a4320863d10a2 0xb9a206c40d0812 0x190431e864b10a2) (w 0x1a82317c267050e 0x73433186c714ea 0x157c1a1862f1476 0x6e40dd840d0712))) (q (q (w 0x16dc3dc834b0a8a 0x1a0c26585bb034e 0xdec15b85010756 0x15dc2b685370d92) (w 0x26042ca85970b12 0xb1422a43438f92 0x29cc37f42c58a1e 0x16bc16286830a9a)) (q (w 0x15b429b86bf0dde 0x26042ca85770aea 0x1a12162c3430f92 0xb1426083438366) (w 0x8d2162c6fd0bc2 0xb1437d4389850e 0x103608280ce858b 0x19841b38283071d))))) (q (q (q (q (w 0xce40c0819b070a 0x23a20c0c823066e 0x39c22a4283822e 0x6c21480a68a03) (w 0x54c30e807f00d2 0x5ec06e817f030e 0x2a6c162406981c2 0x9942a340dd89da)) (q (w 0x15943c582c58b6e 0x24542bb89ee8a1f 0xd0c06e454d867e 0xc0442789ee8bc3) (w 0x14dc0f486f10866 0x232c19f80688603 0x2664114808f050e 0xc0435181bb0c8e))) (q (q (w 0x1bfc28286bf01ba 0x14dc2f084c101c2 0x153402240698dfa 0x178422c86ff08fa) (w 0x1a437e84ed0a6e 0x1ad437189f680d3 0x27dc48086a681bb 0xe120c0c37b0302)) (q (w 0x6064fb8181123e 0xb4a143c029019d 0xd5418685bd04c2 0x24cc49b81d5105e) (w 0x1a9c15e86b483ab 0x45c07842d3834e 0xc06344863f0cfe 0x55a078c74501e1)))) (q (q (q (w 0x17040c041578b82 0x6062e082970ffe 0x922078c0f10cad 0x1d14112827f04e6) (w 0x192c41380751332 0x38436386a70e52 0x15361c087388867 0x17ca081c1030a41)) (q (w 0x3844cc434d869a 0x1486363864b0d12 0x175606580c50ba9 0x932163c5c1058d) (w 0x93619982bf0b82 0x19d215fc0450ced 0xccc462454d8a9a 0x1d3c0ef8a110cd6))) (q (q (w 0x3722a6c4ed0a9a 0x1cec2e084cb020e 0x1aca06ec72900d2 0x29544fb8835020e) (w 0x1a422c82970b82 0x27f41c841078e72 0x1a2a2f0c2970b82 0xae4181816f13de)) (q (w 0x1c242a7829f0f8a 0x14240e983a70bc2 0x14dc282899d1466 0x1a42a68459020e) (w 0x60438e410781ba 0x41e03481070d8e 0x1b1c38e82c70d4d 0x4dc02181a10306)))))) (q (q (q (q (q (w 0x37603480dd020e 0x132c1dc810503a9 0x3740dc8715053e 0x4143a78676820b) (w 0x6e403487730e52 0x1e2c40b410581ba 0x10cc265834b075e 0x1d414c85210492)) (q (w 0x1a9c32584c10e8a 0x116402281c90d12 0x6ec0d9806909da 0x41e08280dd034e) (w 0x41c50385070d29 0x1a406e81b3020a 0x1cec26188d481bb 0x1ce2082c0dd0ee6))) (q (q (w 0x46c2aa86c5052e 0x1b7c04f81fb1462 0x24b41268738820f 0x11642ce8107008a) (w 0x41e03480dd020a 0x41408384c30a61 0x41606e806908b2 0x3840dd80f105a5)) (q (w 0x41416886970982 0x4140d980dd00d2 0x3c40dc867681e3 0x1a406e82bd020a) (w 0x37609382e680d3 0x130c25985511471 0xa8410f40f18b7e 0x1bfc0788772820b)))) (q (q (q (w 0x145a083c0690ed6 0x41a0b7c51510ce 0x1da2041c0690106 0x81406e418180d2) (w 0x8c411685ae81bb 0xeb4331882a8307 0x12cc19e897d0a7a 0x198c48841c98b7e)) (q (w 0x15d42bb8a3513ba 0x60c09d81c90ada 0x60e2df84b3067a 0x20a0e4c5bf149d) (w 0x60408384590306 0x1b7c0e441838dfa 0x1bf40c181370086 0x604259810708b2))) (q (q (w 0x6062d589868087 0x1bea0c1c0ab019d 0x281c041406980d2 0x1a6083804300d2) (w 0x28e429b826f14fd 0x41c19585bf0a0a 0x1a404184b30086 0x10c03484b3092a)) (q (w 0x10c03480f10d7e 0x1a653886728087 0x20e0d981bb0c7d 0x29e2083c3550de1) (w 0x222410741c98ada 0x1e40ee8a3f04fe 0x235a0eac0750026 0x11d4234421f81de))))) (q (q (q (q (w 0x7ec380422d887a 0x652124c11f05ba 0x1adc124805b0826 0x11cc23c876d09a2) (w 0x15fc16e84c708da 0x24cc08f858705c2 0x1cac29285291082 0x926079813c80b7)) (q (w 0x221a126c54911c5 0x614499426f8256 0x14a409586b70b72 0x1d8c2c388870a4a) (w 0x7ec3bd41858e56 0x614263893284ff 0x1c04503877a830b 0x68435b42bd8eea))) (q (q (w 0x21543da42c78256 0x149415e8781058e 0x19e43b1876d0b0e 0x1304307877a857b) (w 0x25dc3d287810d32 0x23a414e873d0ad6 0x1b9c291827f0d1a 0x14a42dc834b0a4e)) (q (w 0x134435b812b0a4a 0x1c043b686791266 0x16c0c282bd0e2e 0x13e202dc72b0ec6) (w 0x13e20c2c4df094e 0xb9a13fc4e513d6 0x171445c42bd823e 0x1fec19188bc858f)))) (q (q (q (w 0x1cd2169c8d10f6e 0x67c320432b8086 0x674326433d836a 0x16d219ec33d0d52) (w 0x21a1d6c53f066e 0xde0be817b006e 0x20820bdc58713fd 0xc6c49543af86c2)) (q (w 0x11ce19b83688867 0x125634184b1089d 0x130e0f388c710c5 0x269a290c49d0791) (w 0xe84234452781da 0x9cc347453d873e 0x14fe11482010ca2 0x15522a6c4c70f5d))) (q (q (w 0x7ec10a83f700e6 0x10c387409f813e 0x72c0e787bc87ef 0x72c4fa86de8a9f) (w 0xd5431845518dda 0x73c00e834b057a 0x7342c180190026 0x145c2a287b4857b)) (q (w 0xaf40e681d10b06 0x287215ec6e30aa2 0x15b60e881cd0032 0x59423d84b509f1) (w 0x8941ea84130326 0x131c36d88bf1432 0x1ed43c281330a8a 0x6411881d1039a))))))) (q (q (q (q (q (q (w 0xd540f486ad003a 0x15b42c2863106ea 0x8ac2a882bd0dae 0x4c37186230462) (w 0x117a0b2c01d0032 0x17d20f4c43708fe 0x72c285422b87ce 0x59433141d183a2)) (q (w 0x8c614b821082cb 0x640e7896b0595 0x25ac16642bd8396 0xd6c4a043758d86) (w 0x115e25a845687ab 0xdd21f5c3eb09f5 0x73c1818311062a 0x13ea0e7c1cb0032))) (q (q (w 0x117e26e8375894e 0x2a22293c4b50a4d 0x12942e9843709a6 0x186406580c9018a) (w 0x11e408c87e68aa3 0x16ae04783248aef 0x16be1c587dd0721 0x276a22bc47b08ad)) (q (w 0x46c31345b589ba 0x39c16445e18222 0x1b403986268c1f 0x18be062800c8c33) (w 0x1422126c3b50499 0x139c04c46518a72 0x122420786828cf7 0x160c21e874308de)))) (q (q (q (w 0x145420a8468881f 0x15e406044158b06 0x160c1da889688d3 0x1a3e2588a5088df) (w 0xb0234dc5050e41 0x1582363c0c90636 0xa7c1f646c99432 0x5e4445817e8d9b)) (q (w 0x26626e80988dbf 0x115a371c4ad08a1 0x36c228445781c2 0x138c23546e78882) (w 0x114401a88f68e07 0x12d422b89950296 0x1c661d38988806b 0xde204dc2750135))) (q (q (w 0x10bc533427585ea 0x4a4091853c86f3 0x2944498471f8e86 0x12de0e388a9096e) (w 0x1cfe212842b1261 0x712137c58704dd 0xc941c641c58776 0x150e2a585428e87)) (q (w 0x1df43db82850649 0x1d162658784850b 0x24c23a6c2b30181 0x2c42284495892a) (w 0x19bc24a84a70132 0x11bc37786e11236 0x1c5438985830a0a 0x160224ac43d08ea))))) (q (q (q (q (w 0x2c405a846d0922 0x103c05d8580816b 0x2d422884530916 0x2d62828583087a) (w 0x267a05dc5830499 0x103e341824d8a72 0x19bc05a80bb1262 0x141437786e11236)) (q (w 0x122e38986c30e2a 0x48c248c1a10d49 0x11a424c474f8cce 0x112434184e702b6) (w 0x1a1a0adc43d0896 0x126c250845501b2 0x1c6c299858b0b42 0x1242234c7770a12))) (q (q (w 0x2ec21e846902b6 0x1b8448d866f0e9e 0x1c4c38a85050dde 0x56e24584770cce) (w 0x56e0ad84950e21 0x26a008c0110169 0x1842e7409b882e 0x16ac0c940b580ca)) (q (w 0x129c39f4193870e 0x126c20d8a20882f 0x56c38784170e22 0x11a62688798882f) (w 0x16ea245c0d50cdd 0x107427942c5858a 0x105c27d4491899e 0xeec1ca441789fe)))) (q (q (q (w 0xac409282e2872b 0x171449144958b0e 0x39447244998536 0x11b62c1846c899f) (w 0xd922d5c4b11261 0x99430286150626 0x182c2c585bb0f5e 0x171434745f98bf2)) (q (w 0x1b8625688468c17 0x1d3e26e84e11261 0xe1a3adc4ad14a5 0xeac49c4765864a) (w 0x16ae25385aa8eef 0x18ba3bec5051465 0x914134462f8196 0x324348426985ea))) (q (q (w 0x1d623c1c70f0ce2 0x1e14162860504ca 0x166e2c584d30b36 0xea61d4807b07f1) (w 0xb9a1fcc4471029 0x1614100800904e6 0xaa417a82c88013 0x111c05e88dc888f)) (q (w 0x4941de40b7816e 0x1f6c05888dc888f 0x2dc2c082f905fa 0x2de15485050b0a) (w 0x94c17cc0db0599 0x80411a81e50a16 0x2dc00e82a90a0a 0xaa405882e28eb3)))))) (q (q (q (q (q (w 0xb323c5c5850eb2 0x7960f2850b04a6 0x79411a84470011 0x1c8428b84110f16) (w 0x5c00e80b70eb2 0x2615485050b0a 0x10fc34186510035 0x16417382fd0b02)) (q (w 0x8d41548513077a 0x15b4282894d1336 0x187205bc5490b0a 0xbf610281e583ce) (w 0x111e28688630739 0x81422389b105f9 0x141400480b70a36 0x111a05bc5850ada))) (q (q (w 0x1454102839f03ce 0x15b400485050a2e 0x79205bc0b70b0a 0x1414004844703be) (w 0x154c108861c83cb 0x72c0e681d10a2e 0x141400481e50026 0xeec18340098b0a)) (q (w 0x2dc00481e58b0a 0x161406e40098a0a 0x3760cf867e816f 0x233a0f3c11b119d) (w 0x68c3584205825a 0x1a0c28442fd8caa 0x101423f8612860f 0xdfc2dd85b904ba)))) (q (q (q (w 0x25dc1f3859d1242 0x97618888070b16 0x111e25384b112c5 0xc7a289c2af0fb9) (w 0x274c16b431f85d6 0x8ec2d1451585aa 0x1eba11dc31306fe 0xc4e3c2826584ca)) (q (w 0x9ba1bfc11f0bc1 0x3bc261426f89c6 0x154e22185b48987 0x1b822b6c587127d) (w 0x170429d4581887e 0x10561da84148a77 0xc7a2dac5830e3d 0x1494216431f8a46))) (q (q (w 0x17864ba8a2e885b 0x2a0a169c5c505a5 0x3b447a42298452 0x17e649985f88ca3) (w 0xe436f824b02fd 0x1b7e3c686de8dc3 0x77c50d813b0461 0xb1209dc5051336)) (q (w 0x14bc31a83c909a6 0x202411f881a8a5f 0x5ec31846358632 0x16920bdc39f0742) (w 0xb7a23fc58d08fe 0xc6c238458d86ce 0x44c08e863a88e3 0xbb417582d48e3f))))) (q (q (q (q (w 0xc9403e817c85d7 0x13e203ec36f06d2 0x3643d442ed884a 0x138c1f588a48e43) (w 0x524029870287d7 0x4642bb8479115e 0x1c0e2c387288aef 0x1eba3acc4e11191)) (q (w 0x8d21fec3ff07fa 0x4b434643ff9212 0x15f415783fe8f17 0x12f4255895887ff) (w 0x17042ad840b0976 0xa5c3b9853702ae 0x10c38241578dfe 0xdd626f83748817))) (q (q (w 0x77c50d87c30421 0x156e2758a3c8977 0x4443aa479588f6 0x178616885e10f42) (w 0x14623a4c7490ef1 0x1d263a483810f2a 0x80c112805504ed 0x80e3a4870480ab)) (q (w 0x1d26267857f113d 0x1c1451e82590ef1 0x206c08487c48eab 0x10fc25389dc8213) (w 0x1bb401a82028f2b 0x80e3b8847b01ce 0x1c14073855b0295 0x39c3aa81408ab7)))) (q (q (q (w 0x1d5407989de8eab 0x156c23b87670406 0x1d041c087048ab7 0x80e10184ed0ab6) (w 0x1cbc07385e10e09 0x16143bf455b8406 0x80e101872f0ab6 0xc4a2adc2a90fed)) (q (w 0x132c3dd45e18996 0x1e8643282d48eab 0x1c3a149c2930711 0xc7c2d2438982b6) (w 0xb9a18fc58b105a 0xffc38947a58f26 0x1b0c2be8a350f53 0x1f5a3dcc1fb0b0a))) (q (q (w 0x15142dc834b016e 0x7ec22c85850a2e 0xb6c35287130a0a 0x11438d858b0e12) (w 0x1a9205bc7b9026e 0x1ee405b82c7134a 0x11438d858503f6 0x8ac40440b7826e)) (q (w 0x1c4405b86ee858f 0xeec4e440b7849e 0x1254362866f025a 0xb9a127c1fb052e) (w 0x111409282b1107a 0x7840ed866f046a 0xffc2b642db8d86 0x1ed41a583590d4a)))))))) (q (q (q (q (q (q (q (w 0x151416d89f50e36 0x141434f80f9146a 0x7ec12787090e26 0x2dc38785850d86) (w 0x78438940b78dde 0x2dc333809f11f6 0x1ea204fc6ef0d86 0x1bbc04f86e50a7e)) (q (w 0x168204fc7150d86 0x2de24f84f307c2 0x210a127c0fb08c9 0x1514309855d093a) (w 0x4cc2c5835f142e 0x1c5c20d841f083a 0x1d5438482970e16 0x56c38783f70e36))) (q (q (w 0x1bbc388809f0e0e 0x4cc38a42db8e2a 0x56c387809f0e0e 0x8a419243e18e22) (w 0x1a1c1fd8297123a 0x285c24e84a10c26 0xd7c3528a21016e 0x242416d83e106c2)) (q (w 0x1c2438987150a0a 0x132c38d858b0eaa 0x1b0c0ad870f07ee 0x27c383870b0e2e) (w 0x50a114c6ef0e22 0x24c40c4807b0916 0x11ec2d5818509f2 0x2204048808b0452)))) (q (q (q (w 0x192421887e100ea 0x8a40cc81af0d4a 0x11e425b407b8d0e 0x62611483f70b7e) (w 0x131c27c81310e7d 0x8a43df84b50f0a 0x5a404f870706aa 0x1c240c4871b00f6)) (q (w 0x4c623d822880f7 0x1ee098807b0ddd 0x1c1c1aa851f0711 0x1ec333809f0e12) (w 0x10ac4c5407b8e2a 0x1e6c1f8870e8313 0xa5c0c4874f05b7 0x1ec2e287130dde))) (q (q (w 0xe2604f87070452 0xfcc34380c314a5 0x192404380670352 0x1a9427e84310e7e) (w 0x1c3c48d83f11212 0x14141c4809f0e0e 0x1bbc14b81890e2a 0x8a403d85c50e26)) (q (w 0x3f4523418982b6 0xc0c3db86a48713 0x1c6c2c585a507e2 0x126c0ad84b30e1e) (w 0x27c38386c30312 0x626114807b0b8a 0x1c1c0ad860b05b5 0x17140988417013e))))) (q (q (q (q (w 0x624333822900f6 0x77c30c821880f7 0x27e14b875f04b2 0xfa2098c7a700f5) (w 0xccc03d415b944a 0x8a61f183e48313 0xc9403d87831379 0xc0c09b86d70f4e)) (q (w 0x129c212894e85b7 0xcce34784fb09fe 0x14431280db0ead 0x1f0c26184bb0432) (w 0x10c37681df1436 0xe1a1f0c0430ef2 0x14144cd43e3917a 0xfde23a845e87cb))) (q (q (w 0x164c152835b05e5 0xffe2df87ee85e7 0xc9220bc4ad1105 0xc920b9c1731322) (w 0xb3c03d441b86de 0x15540e48874859f 0x1b2c3be832b01f2 0x107648d85050b0a)) (q (w 0x1554158812505cd 0x234a07cc58501f2 0x13643548a05024e 0x16e41a580f90e6a) (w 0x1514365858b0b6e 0x1a7c20e87411236 0x1d0434f85450a9a 0x1076282890885cf)))) (q (q (q (w 0x20a220fc40f122d 0x8d420f843f0b32 0x107620e85050d96 0x243ea804505cd) (w 0x107413980f90e6a 0x1b2c48d869f0822 0x107413980f90fae 0x104428286cb1236)) (q (w 0x4741ca40458d3e 0x9ce09f874881f3 0x188a173c2a90f79 0x10021cac6e7138a) (w 0xb5c16a82eb04be 0xc6c250886c85ab 0x1f4c03d42eb88e2 0x14402782dc8803))) (q (q (w 0x117e14d80a6883b 0x15bc47388cb1049 0x1ec1c086fe8917 0x130e4a9807a896f) (w 0xc64404823f0581 0x14fe3bb86fc89e7 0xf863b383e10e09 0x1d822a6c2030cf9)) (q (w 0x10c3ae45558086 0x15b6021875e8abb 0x15be2f9860906c9 0x1e24285825304a9) (w 0xfe61fc801e84ab 0xaec2b3c56712ed 0xdae1b588da8b27 0x8922d5c36d1269)))))) (q (q (q (q (q (w 0xbe22dcc549076a 0x3b44b642f9855a 0x2140bf464980f6 0x10fc3714085897e) (w 0xb26164807a8ccf 0x10fc4dd82c30b65 0xf72161c5950956 0x25a438243dd802a)) (q (w 0x96e203825a8cdf 0x222337c66f0de5 0x22605380a3048e 0x1ea051c50700f5) (w 0x6c1ee40ed81da 0x10fc2ca89ba848f 0xace15983f887bb 0x168a1fcc4a10d21))) (q (q (w 0x1d42283c319143e 0x12d4390468781b6 0x1a960d589728d3f 0x57622184e702b9) (w 0x258a198c33100f5 0x1a8c1ba860b0b5a 0x113e341844e8887 0x265408984cf0c39)) (q (w 0x133e07089030296 0x27642f545ad887a 0x16944de8565018e 0x31e14f831b0b52) (w 0x159607084770289 0x4f201ec03d00f5 0xe2a032c0650196 0x18521c5c38f0c06)))) (q (q (q (w 0x21cc2f080b70c0a 0x90438086f50df2 0x16a62c585a10b4a 0x17ae3c286430bf1) (w 0x105c3ad8335010d 0x135c2fa4603879e 0x1bfc05d86fc8c0b 0x2a5c0c3861c8c2b)) (q (w 0x19b6075866c8d87 0xf9c26b81af0be9 0x149e293807a8d8b 0x52c4ca81131325) (w 0x10ac1ff46e3828a 0x1b960dc86f287ff 0x258a06fc0df00f5 0xab403d44e989d2))) (q (q (w 0xea4045861c855b 0xd14122825310d6 0x26640a78151064a 0x1fc35f817902fe) (w 0x5f4134818c82ff 0x294027829302a2 0x36430e808b02c2 0x1afc4b8817f01d6)) (q (w 0x137c526404f80fe 0x3cc07d86a306da 0x3662e083ac80ff 0x1ea0a8c1d900f5) (w 0xb2c03d41618f1e 0x7660f1807a82ff 0x1ea0f1c2e500f5 0xcbc03d42938646))))) (q (q (q (q (w 0x39e073807a8597 0x1ea166c2cd00f5 0x34c03d40e981d2 0x36e06d807a81a7) (w 0x1ea071c0e300f5 0x77403d40ef81de 0xaa6154807a83bb 0x1ea172c2b70691)) (q (w 0xca403d42ab8556 0x77e0ef807a8647 0xd120f6c2b703d9 0xcfc03d4329856e) (w 0xcfe41d807a865f 0x1ea19dc33b00f5 0xbfc03d43459186 0xd26424807a85ff))) (q (q (w 0x1ea1d4c88f00f5 0x236403d426d84da 0x137e46b807a875b 0x1ea30ec83300f5) (w 0x231c03d46e7918a 0x1c1e478807a8ddf 0x1ea384c75700f5 0xad403d46e98dd2)) (q (w 0x1c2e45d807a856b 0x1ea387c96b00f5 0x155c03d4711938e 0x1c4e3de807a8aaf) (w 0x1ea38ac75300f5 0x1f0403d425984b2 0xe061c0807a8e2f 0x1ea281c50300f5)))) (q (q (q (w 0x25c03d44eb89d6 0x1ae635c807a812f 0x1ea38dca0d00f5 0x35c03d472192c2) (w 0x1cfe4d1807a81af 0x1ea36ac6d500f5 0x183c03d474f947e 0xafe15b82be8c1f)) (q (w 0x602328c65100f5 0x75403d4181856e 0xb4e169807a83ab 0x1ea2a7c54f00f5) (w 0x140403d42bd857a 0x1d463e7807a8a03 0x1b8201cc2b70071 0x4ec03d46e1856e))) (q (q (w 0x1b7e15b86de8277 0x1ea3a9c99b00f5 0x2403d421f843e 0x1d5e3ca807a8013) (w 0x1ea2adc55b00f5 0x80c03d44bb8976 0x1dde504807a8407 0x1ea3a4c74900f5)) (q (w 0x153403d42e785ce 0xe561ca807a8a9b 0x1ea04fc09f00f5 0xbe403d43e187c2) (w 0x9ce139807a85f3 0x1ea245c2b70915 0xb0c03d43e587ca 0x1ee343807a8587))))))) (q (q (q (q (q (q (w 0x189a027c2b7009d 0x1d7a15bc1270242 0x1b5c3b086f90a62 0x2fc25d875e8a63) (w 0xb6c1b7826b0d5e 0x171436b838f0722 0x9ae14b85310e46 0xccc3b3834b139d)) (q (w 0x171423d83c3091e 0xb6c135867085b7 0x1284063426b8df2 0xb32063c2d1012a) (w 0x58a16dc2ab0646 0x10f42274163891a 0x11ec01a432388ea 0xcce2c58800806b))) (q (q (w 0x5ae368816b08c9 0x1ecc10485070859 0xdbe2c584650f3a 0x1b2c2da80bf0d51) (w 0x246c39c444f88ea 0x1ce2227c71d089e 0x8b422781fb008a 0x107c39c40458b06)) (q (w 0x11d423784dd045b 0x129c48b441f887a 0x114379444f8962 0x107c4ed844f072a) (w 0x160c21e847508de 0xe562b9817e808b 0x4144b2830d10ed 0xe2c23987b6820b)))) (q (q (q (w 0xa740bf438b8b82 0x113e1d58720883f 0x113c31384970ec1 0x39c0ef82590c32) (w 0x12d43b842598df2 0x91a227c3110da6 0x532123c441087e 0x10fe065814d8996)) (q (w 0x11ce1a589a90f2d 0x5a437d83430de5 0x6ac2fa434389da 0x1c0426584d708fe) (w 0x169440483e70dea 0x176c378448d8b16 0x6ac342448f8012 0xc442478650892f))) (q (q (w 0x12c637f840b0606 0x1bec20584b5091a 0x191a246c4970996 0xa6c1c744978352) (w 0x17143c2834b092e 0x6b437d81ab0de6 0x3cc1b744bb8816 0x1564123848b0a56)) (q (w 0x169415785330936 0xc6c14888bd1012 0x14b437886d5071e 0x171430584431142) (w 0x12ec33286bf08f6 0xd2c2c583130d0a 0xa4620586f30f0a 0x16942d4831d0b35))))) (q (q (q (q (w 0xa4437d84a10922 0x116434287010b16 0x14140b742918816 0x5be37f86fd0b0a) (w 0x1a8c24d811704fe 0x201c08385450696 0x11643d7878511da 0x6cc3d586fb0816)) (q (w 0x12ec3328291062a 0x258a083c6850816 0x1bfc37e8615081e 0x1144058853c8523) (w 0x2642a984dd138a 0x18541488583088e 0x11d421e86bf0dfe 0x1a8c27282ec8163))) (q (q (w 0x102c379858b1122 0xbb625a80b10df2 0x12d417685c507b5 0x171427b810685db) (w 0x1a8a18ec0b10df2 0x1bcc27c84e50332 0xbb43428425063a 0xdbe3378806863b)) (q (w 0xdbc2e284d90885 0xbb418e849b020e 0x2c437c80430816 0x41c41886f085db) (w 0x171422184d907e2 0xc7605886f90d7e 0x258c37f840f0df9 0x6d4332436f85da)))) (q (q (q (w 0x10c4333864701c2 0x2244351836f030a 0x102c2c5831d0de6 0x191a0c2c0b10df2) (w 0x13e440484310d8a 0x41c26384d30b4a 0x1c042c581850cde 0x102c02184ed0dea)) (q (w 0xbb422380b10df2 0x41a0c2c31d0de6 0x61423d8665091a 0xbb637980b10df2) (w 0x26744cf844b0dc1 0x10c404848f0a66 0x1be4205847b0cca 0xbb425a86f30162))) (q (q (w 0x12c40c286fd0dfe 0x199437982ed096a 0x2c437c818508f6 0x1afc2e287b685db) (w 0x1a0218ec30305da 0x1a14261831900ca 0x10e412783b3032e 0x1364378836306ba)) (q (w 0x228447980fb0e96 0x1bd4380831d0d46 0x102c0c2847b0cca 0x65e17680b10df2) (w 0xd8c12783b10c25 0x23cc26a85d709b2 0x11840808364849f 0x184c29784370c1a)))))) (q (q (q (q (q (w 0x93c1bd87af063b 0xec438086f50816 0x125c21889e486bb 0xd74263847f0bea) (w 0x162c2d283e70936 0x11ec33281971012 0x1c0437a84ed0816 0x1be40c283b105da)) (q (w 0x11c436a435d8162 0x1afc380847f0bea 0x16941f384ed0dea 0x154415d43638b16) (w 0xb142e284010c66 0xd8c27686f50d7e 0xf9c1ad82f10de2 0x65c404858b0b4a))) (q (q (w 0xbb4205847b0cca 0x61405886f90762 0xc4c23f894885e3 0xec4178835d0436) (w 0x20242c585a507ce 0x2c437c840b032e 0x125a10dc7010dea 0x135c27e85f50862)) (q (w 0x13b437a8701098e 0x187a178c5c50936 0x40425283650c0e 0xbc418984650976) (w 0x199440483e7049e 0x1c0437a84ed08f6 0x169410d81e906f6 0x614176858b032e)))) (q (q (q (w 0x93e05886f90816 0x1fc1fd84f50abd 0x151437885f5117a 0x119408384bb05d2) (w 0xbc412787af0b1e 0x1afc10d81e90b8a 0x162c2d283e70a66 0x11ec33281971012)) (q (w 0x2c437c840b030a 0xbb438086f509da 0x1e1423f82f080ff 0x20242d283e700fe) (w 0x1994176858b032e 0x1be4205818508f6 0xc2c2d2407f8162 0x135424e831d063e))) (q (q (w 0x1bd4380837b0c26 0x2dc3c285e1142e 0x82426581ad0b16 0x1b9403f86fb0816) (w 0xaea058c07f0df6 0x5ba0c2c5f90272 0x1bcc261818507f6 0x1bc42b484370372)) (q (w 0x1334456881708ca 0x2dc0d686850162 0x285c2c584cb0a8a 0x1bec20584590dea) (w 0x236c37f40b180fe 0xdec1a186850e16 0x1bec073834908e6 0x1afc22c840b00fe))))) (q (q (q (q (w 0x1bc405886650552 0x162c402868482df 0xc0c0b786f30986 0x102c37882a90c1e) (w 0x2c4332807f0df6 0x132c0b4810682df 0xf8a083c07f0df6 0x1a140b083310556)) (q (w 0x132c3c2834b020e 0x1bec20586bf0de6 0x1d54058866500fe 0x1fc37d840b02de) (w 0x12fc217804e820f 0x1a0c1d58602809f 0x1b7421a86fd08aa 0x126c24e861307f6))) (q (q (w 0x6ec37984231442 0x38437a8701013a 0x178450b80b10cca 0x1164439858b016e) (w 0x276205807f0df6 0x105c3ad80f302e5 0xfec1d8896308ca 0x2c433280e10d7e)) (q (w 0x1694177842c82c3 0x184c24e848713aa 0x1bd4380804f02c2 0x2dc2f08a17020e) (w 0x1bec3c2834b0b16 0x21cc379840b00fe 0x191c03f86fb08b2 0x267437e409d813a)))) (q (q (q (w 0x126c29986e10dfe 0xdec188880712ee 0x102c021858b013a 0x199434280e1020e) (w 0x8043b2409d8162 0x191c37f800b0536 0x23cc0d286f10696 0x1a8c0d386f30f22)) (q (w 0x102c35f8685013a 0x41c4e5807f0df6 0x2e03f86fb0816 0x12b40a9803902f9) (w 0x1be437f8291133a 0x20b429986fd0016 0x1a8c4e58685093e 0xe603f86fb0342))) (q (q (w 0x173426482650fd1 0x1244314862b1292 0x258a04ec59f0a6a 0xd2c1fd819509ce) (w 0x1e142f581290116 0x126c24e84ef0d86 0x1fc37d86f50e02 0xc0c351800b0df2)) (q (w 0xe4027809d105a 0x272c34283030632 0x68435187010dea 0x1fc37d81b70c8e) (w 0x27627384e88073 0x2c600582910df1 0x27405881530325 0x1e141a5804f0536))))))))) (q (q (q (q (q (q (q (q (w 0x191c01c85a509de 0x1afc0d081b70d46 0x1a142c5800b0df2 0x1bec0dc86f31396) (w 0x1f40c9403980fe 0x1f40a9829080fb 0x2c37c804f013a 0x13e35f82e9117a)) (q (w 0x191a03ec4d10a59 0x272c34281b7009e 0x1fc37d807d0d46 0xe418585a50936) (w 0x1fc37d81b90de6 0x11dc26740398b16 0x1be421e80390cca 0x1bec4e586850016))) (q (q (w 0x2341c2403980fe 0x11dc07385ad0dc6 0x2c37c807f0df6 0x105c058404f8072) (w 0x130c37884690d46 0x6b434280ed0662 0x1fc37d804f0cca 0x13c33286e50072)) (q (w 0x14fa01cc07f0df6 0xe438284c101d6 0x2c2027c00b0df2 0x1c140d386a3103e) (w 0x1bec00586f90072 0x7fc3c5407d80fe 0x16ec378866d0696 0x162423484d102b6)))) (q (q (q (w 0xfa435183530af2 0x81c29d89b70f92 0x1f437983391536 0x280c2608665009e) (w 0x1be403f86fb0d7e 0x218401c87050016 0xb0a027c07f0df6 0x16540e385b30302)) (q (w 0x160c4fa85050956 0x1bf437f80b10a6e 0x199423b80390e0a 0x2e00586f9009e) (w 0x1e7a01cc2391035 0xd32023c821008e 0x14543cf85ed06a2 0x1e14f80070156))) (q (q (w 0x13e1af8a451041 0x1f633b80090ce9 0x19dc28289090cc9 0x1fe33183670cea) (w 0x19dc018825d0011 0x1fc335834b0cea 0x2ae42e85a4813b 0x12058c73f0015)) (q (w 0x206c066816d05e6 0x201c31a804f137a 0x972066c31b0b16 0x3f42e440eb86aa) (w 0x18d42d840fd81ea 0xa3c1c7410786be 0x3c607886f882a7 0x1d7a0adc2590ce1))))) (q (q (q (q (w 0x27c37c416181e2 0x39c01f895a813f 0x27c17f843d08ee 0xa4c0b18556807f) (w 0x153c388839d0662 0x11dc04682ff0e2a 0x39c4ca416381ce 0xeac01f416d88ee)) (q (w 0x27c17f816d02c6 0x27e10c800a807f 0x18dc005813b0c41 0x2c38487688277) (w 0x5b60ef800a82c7 0x5be06982ad02fd 0x183a0b9c3810015 0x5cc2e285af0556))) (q (q (w 0x109c0174173859e 0x7ac22981750d06 0x9c428187570e26 0x2f4098828f0c3a) (w 0x116409a8707003a 0xa4c1658331007e 0xbe0a2899502e6 0x87414d818b071d)) (q (w 0xbe23d8145005e 0x11ec3a4899500ed 0xbe2e2802f0a32 0x8343fd84eb0269) (w 0x1de16584590396 0x1dc53188f90261 0xfc4ca814b028a 0x11ec0b9802f0b8a)))) (q (q (q (w 0x12da017c00b0702 0x5cc2a7813106d6 0x1b5201fc02f0552 0x39c01f802f0a9e) (w 0xfe036800a805f 0x26f2036c2a903cd 0x38401a40778156 0x2ae08e8148806b)) (q (w 0x2f631888a702f5 0x2a09ac2150015 0x101421641738ffa 0x5f6014818282f7) (w 0x1cb416f81f30675 0x75435641818552 0x1bdc22b41838cfe 0x616088811b0042))) (q (q (w 0x62e0d581990cbd 0x3760c580dd0cb9 0x26d4358819f0ce5 0x1a652b80688317) (w 0x1ab40d7806f0c81 0x1bc31f41938cfe 0x64c0cc81a30042 0x5144ca814b0222)) (q (w 0x23aa0c9c47b01ce 0x64e0c980e708f6 0xaa420e83491351 0x65e06f826c832b) (w 0x64c06f847b0289 0x754139818483ab 0x5a41bd813702ca 0x64c06f85190326)))))) (q (q (q (q (q (w 0x18ec0d386ac830b 0x7564d982fc8327 0x64c0d380970df5 0x61408b811b0222) (w 0x6cc0c186a28327 0x4440ea81930d62 0x60e0c281170236 0x20c32a81af0d25)) (q (w 0xcc1ca83ad0e9e 0x594071814100de 0x60c0c2837b026e 0x6540b1863a80df) (w 0x5041bd813702ca 0x39c0c2818300de 0x1a12037c1850d62 0x6ec0d982d10602))) (q (q (w 0x1bfa041c06f01ce 0x5040dd865700ea 0x594154870b0e36 0x60c041837b026e) (w 0x1daa037c06f01ce 0x1a4c0cb80838b0a 0x60c0378199034e 0x1f4037c37b030a)) (q (w 0x28c35d40e3833e 0x58e0c086fe8147 0xb24350870b11b6 0x59607180ed0552) (w 0xd2c3c284d30c09 0x201c40483e702ca 0x149c16486af0606 0x13b40b482a901da)))) (q (q (q (w 0x38c05186ab0d6e 0x28c2c286b48147 0x49c4c640a381c6 0x11541ca83731276) (w 0x3b415e870b074a 0x15c40b482a9096a 0xdcc0b140e38146 0xaf438582c90386)) (q (w 0x28c0b482a901da 0x6e432a40a381c6 0x6ec33940e38c7a 0xa2c37d4163836a) (w 0xcec0ec80d70c76 0x1b6c0f183ad1352 0x99c37480a081af 0xb7c3858097011e))) (q (q (w 0x137c0ec80791352 0xaa406b8a0f01d2 0x1f40dc80830db6 0x28c0c5816301c6) (w 0x1f7419f407980de 0x13944d68081014a 0x49c00b89c1031e 0x22c1b880191352)) (q (w 0x1ae41218a5c802f 0xf3c044805105c6 0x49c00782a9002e 0x3e04580191352) (w 0x3c12282510149 0x6ac352808b0862 0x37400c89a900d2 0x1bc03e806f00f2))))) (q (q (q (q (w 0x3c4f3800a801f 0x3e037807901ba 0x5e09080970041 0x1c5c0108159068d) (w 0x15c438780970692 0x2c154801703c6 0x1bc06e837b0b3a 0x5e03c81ab001e)) (q (w 0x78a040c0430d21 0x1a7404085870256 0x1bc03c80dd002e 0x1c3c1d440178356) (w 0x6ac00b826f0102 0x1a406e837b0552 0x1f4007806f00f2 0x10c391400f80de))) (q (q (w 0x73c40581d0802f 0xe7436580430c4a 0x73c118862280df 0x18940e6800b1012) (w 0x14cc1d1893b13f2 0x1e6310839d03a2 0x1e41d187ad0c41 0x16640ae407d8c4a)) (q (w 0x22609582b68107 0x103a047c43108bd 0xaa42c640978796 0x1562a580548143) (w 0x2522051c5230cb1 0xc442c940d78a46 0x38e2c5892881bb 0x2a074c2890015)))) (q (q (q (w 0x5440054159851a 0x57613e800a82a3 0x2a0b1c2950015 0xa640054165852e) (w 0x60e140800a8303 0x2a03ac0750015 0x1c4005407380e6 0x1ae035800a80e3)) (q (w 0x2a0c2c1dd0015 0x7d4005418b83e6 0x64e0fb800a831f 0x2a0cac1fd0015) (w 0x76c005419783f6 0x70e0f0800a835f 0x2a0e6c1f90015 0x83c00541cf8422))) (q (q (w 0x2e10b800a83a3 0x1f120eac16d0a19 0x18c40ecc49b10e2 0x160c28d8197105a) (w 0x143429981d30c6e 0xf641d0839f060e 0x1e40ea807d07a6 0x65c28d41db8746)) (q (w 0xaac38584c483bb 0x167423d86cd0a02 0x77c366834483bf 0xe840e9807900fa) (w 0x72c11a83d9079a 0x14cc0ec882c83bf 0x188c01781ed060e 0xe8c03c807d03be))))))) (q (q (q (q (q (q (w 0xf4c1ec83a103a6 0x6bc31041d98396 0x77c0c981d883bf 0x159c1f641d98c6e) (w 0x18c40cb863683bf 0x75431041d983b2 0xe3c17a82e483c3 0x115c2e281e38722)) (q (w 0x7a62d3807c83cf 0xe1c0bb82fb02cd 0x126c0f48303123a 0x6c401080e108aa) (w 0x191404381e70c76 0x188c0b2800b00ea 0x14e41d083d903be 0x74c0ec81af0a66))) (q (q (w 0x1e428685090396 0x188403e859d0746 0xe8c03c81e0810f 0x772043c08702cf) (w 0x72c0ed41778b0a 0xe8c03c86210a1a 0xe1c0c5832483b3 0x4ac1b687f905ba)) (q (w 0xc4443741db85a2 0xa8407180a283bb 0xaec160823f07ce 0x77618881dd01ba) (w 0x1bac31841df80fa 0x21c31c834b06da 0xe3a0f0c1d90c4e 0x188c2e281e102ca)))) (q (q (q (w 0x26c2b041e183be 0x19140b28431011e 0x3ec09e819d00be 0x188c2e281e10d5a) (w 0x18e40ec862703be 0x72c286408f810e 0x1e431084550742 0x23e04780c30746)) (q (w 0x126c25a83330041 0x141a010c07d011e 0x18bc2f980ff0f3a 0x32c0a683650c12) (w 0x132c3c285e10b16 0x1f14279856e811f 0x1e142f0822f011e 0x8431d84cb0342))) (q (q (w 0x21c31c81d90c4e 0x1f61c9861b00fa 0xe8c03c850d0c41 0x18ec0dc807d03a6) (w 0x8604386390042 0x100c18e407982ce 0x285c45680b70b1e 0x132c3aa87450bc2)) (q (w 0x17c203ec3f10b16 0x742024c04900ca 0x1dfa047c181032e 0x74205bc7790d36) (w 0xb8a07fc159035e 0x28d407f8235055e 0x141402c805301ff 0x1de43bf80b70b0a))))) (q (q (q (q (w 0x3fa029c6ed039a 0x3fe37685850a0a 0x74404781650679 0x4ac48c867d0386) (w 0x196a047c0ff023e 0x19f435d8071033a 0x1c608f812b1232 0x59425481af039d)) (q (w 0x53624a807881ff 0x131c44340338066 0xd640d387710b7a 0x536039814c82cf) (w 0x59c35d891314b1 0x1c407f87410066 0x151420883bd011e 0x2dc2c285050a2e))) (q (q (w 0x1c637687790efe 0x1c2047c58710ad 0x1c60cb805380a6 0x2de0ac81830469) (w 0x3fe29c83a70a21 0x14e40b285c50ac5 0x13405241598856 0xfc432f404d8152)) (q (w 0x59e06a81448153 0x1e20cec0731109 0x72e43e81490236 0x16420b3c11102cd) (w 0xb74171834b0afa 0x16140cb848501e6 0x72c01f807883b3 0xaec01481d68397)))) (q (q (q (w 0x17cc18582a1045e 0xd6412e41df8bce 0x2ae01f80aa83c3 0x1cea0f3c0750291) (w 0x43c03c4045808a 0x5543a6410f822a 0x5560c282e6822b 0x7a628281c310c5)) (q (w 0x23c00582af016d 0x7ae1d582fe811f 0x5320f9c26110ed 0x5b40bf414d832e) (w 0x2a0fac2b5055a 0x7de16e82e30a26 0x4d20fcc1c300f1 0x44431d87690386))) (q (q (w 0x7ee3b581970236 0x78412e84b90d61 0x7f63b581970e8e 0xb8c08881550c75) (w 0x65c2c282a900da 0x3a400541ff8ed6 0x65c36d81fb0952 0x7fc0fe87370ed6)) (q (w 0x7ee22c855d0ee2 0x1cc03c811104f5 0x16140cb81fb007e 0x24c0c641fb8ed6) (w 0x9542b98369046a 0x11040a781150182 0x3840a0803f0c76 0x7a42e880cd0d26)))))) (q (q (q (q (q (w 0x1b6c3a380eb0e6e 0x1c941f886b10eda 0x11642ae877103f6 0x1ba049c76b0a0a) (w 0x7540b783950fc6 0xbc28281e902da 0x1cdc1e8854501ce 0x1dac2c58093005e)) (q (w 0x15743b881fb0e4a 0x502037c76908b2 0x65c005409380ea 0xb401587c4819b) (w 0xb618583768057 0x1a6a08ac3e70145 0x7dc09a418d832e 0x7ee0b287fe83ef))) (q (q (w 0xb2c098818b0141 0x8d40a8809e8143 0x7b2028c18f00a2 0x64c51a41318496) (w 0x6c00f8078831f 0x5b42884015802a 0x7e0ca81ce8037 0x13fa028c051039d)) (q (w 0x1a3c00a41ed88f6 0x1094253801483fb 0x11ec0f6868f09f6 0xdd4454801483db) (w 0x72a0ffc47507d6 0x59e23d8167033a 0x11d445483f703f9 0xdd427280148397)))) (q (q (q (w 0x73c3f8838e83fb 0x7f40b2839102ce 0x80623d81ed0d1e 0x152c0c980550d91) (w 0x6bc48942078a0a 0x5941038742841b 0x15040d7850a840f 0xfc0398020835f)) (q (w 0x9b2107c2b10043 0x156a069c11101a6 0x1d72096c1cd025a 0x1cc03c421180de) (w 0xb6c0c18051013e 0x5b40b780df0e9e 0x246048801480a3 0x37601680a301b9))) (q (q (w 0x74009801900f1 0x6610886728027 0x65c08f814d03ed 0x2a00ec50503ca) (w 0x17206fc1830326 0xeec0ca806b0252 0x17bc23385ce80bb 0x2164070887e80d7)) (q (w 0xaac41b412983de 0x169412085a0832b 0x85e0178674842b 0x1ce210cc30b124d) (w 0x12ac00a4217842e 0x1c9417586888437 0x8be0d58688843b 0x19a2118c19f0d61))))) (q (q (q (q (w 0x185c42c421d843a 0x21e07280868473 0xe1403a88fd0296 0x79433b40e588ee) (w 0x1dc45018692847f 0x2232120c311061e 0x66c35442438622 0x23c24a80208497)) (q (w 0x17040fd408f832e 0x124c04880a683f7 0x29e009838a8123 0x244127c4290029) (w 0x16a048c1810926 0x956294852507a2 0x72132c12b0cbd 0x1a9c35986b50b06))) (q (q (w 0x9c60d7890a84cf 0x9ce00984af0a6e 0x9c2132c11f04c9 0x9c600985370a0a) (w 0xb82047c013011d 0x4c4d48235055e 0x1a5c070867684f7 0x71c3ac801484fb)) (q (w 0x642140c5bf07fe 0x48c0a781870836 0x7a403c41238026 0x10f42c1883f0323) (w 0xa1600982848513 0xa2e26e84e10645 0x72a146c0131061 0x57413d41cb8b8a)))) (q (q (q (w 0x161c0ed812b01d2 0x12fc256801481d3 0x4c4cb803682bb 0xc2c18c85f6806f) (w 0x9ee00987ea83b7 0xda211ac0130469 0x4c192428f8026 0xa4e00988448523)) (q (w 0xf4a14ac0130ded 0x4c38542978026 0xa6e00988cc8533 0x11aa150c0131239) (w 0x4c48242ad8026 0xade0098366855f 0x296215ec0130da9 0x4c0e442c38026))) (q (q (w 0xb2e00989828393 0x266216ec0130a75 0x4c2da42e18026 0x46009801085cb) (w 0x15da134c01304d1 0x4c16942e78026 0xd6009803485a7 0x1420a9c01302a5)) (q (w 0x4c10340518026 0x2de00980b6840f 0x1262009c0130141 0x94c02680a50136) (w 0xe3c1b682b704a2 0x1362e284310526 0x11d4259828b0501 0x28609c80b28137)))))))) (q (q (q (q (q (q (q (w 0x234052c0d50041 0x1432046c1190292 0x1e42bd87cd0386 0x13841db80b90d82) (w 0x2ce23c811f0b0e 0x5240a280d10041 0xa5c08e80b881a3 0x1ca413786b484a7)) (q (w 0x69c35a42818ed6 0x1e14189856e8517 0x145a149c4d309aa 0x5da14bc505032e) (w 0x5de2c2819713ae 0xca215bc291070d 0x1d6c20b859904a2 0x8ac2d142518b02))) (q (q (w 0x296a175c58b100e 0x1e32176c8130826 0x61c22a8179066a 0x5020bcc14f0882) (w 0x840a042ef81c2 0xb741478a9285e3 0x83c0fb40d981b2 0x7de2c2819705c6)) (q (w 0x22c043c0d5010d 0x45c1d282f08117 0x130417040d581c2 0x226c0458144841f) (w 0x22e23d818100ea 0x1142170c1110041 0xa7423842e3848e 0x1e40e685aa85e3)))) (q (q (q (w 0x29c32042f3874a 0xbee0d086a685eb 0x17c03380910c99 0xaec143881a8123) (w 0xfc43974287853e 0x10fc05742fd8d76 0x88c0f8839a8603 0x180400683210bda)) (q (w 0x25416a80fd01ea 0x8e2006c23d05a2 0xb4404a85f710ee 0x3f6023887681eb) (w 0x42c2b584810875 0xa5a085c1d70bca 0xa3c0a941f18b0a 0x54e13d8327066e))) (q (q (w 0x1a72111c5550efd 0x160c38140818102 0xe2418c80f48473 0x3a435a40f5937a) (w 0x6a432540e98e52 0x6a432b423d8d12 0x267439341a98d2e 0x8bc38e427b8e52)) (q (w 0x6fc21083c4845f 0x8a62f181bf8452 0x74c0db82130ee1 0xbd432d42138f8a) (w 0x12ac127837c85ab 0x17044aa80d9051e 0x27d42e083790d66 0x1e206cc30302ca))))) (q (q (q (q (w 0x1a740ae8023030e 0x6b420c805d001a 0x3643b887670d76 0xc0c0e9821305aa) (w 0xa7c4de87c50712 0x54a006c37b017e 0x2a140c7405d8b82 0x160c26083390596)) (q (w 0x170402e86af0cfe 0x1b6402e82fa81b3 0x81202ec1b70c96 0x73c01981e50afa) (w 0xce0cb816502e6 0x207c1a080850029 0x55c0dc873a810b 0x1dfc3b0809b0ed6))) (q (q (w 0x17439241538ee6 0x1ac2006c00d00bb 0x36416a81b7014e 0x14dc47f40d9817e) (w 0x36439386610d12 0x54c2e0800d0192 0x1a2c0c78272801b 0x1ce40d680bb0a0a)) (q (w 0x54c2c1800d0e6e 0x1da42608270801b 0x4140dc806904ae 0xd544178389121a) (w 0x17604a805d053e 0x1414260818f04e1 0x17405087270d12 0x54c2c1800d0356)))) (q (q (q (w 0x20c04b8014801b 0x1760c7815d046a 0x141410686bb0d3a 0x1de405f81ad0176) (w 0x160c00687710e5e 0x24ec4cf400d82a6 0x14dc4fa82b103ca 0x8b439c83dd0a0a)) (q (w 0x253413840838b06 0x6e43b486930a0a 0x16e404181ab10f2 0x340cb803300a6) (w 0x29c39a400d82a6 0x2fc3e286af0142 0x8d4123882880a7 0xa5c4a681c90a92))) (q (q (w 0xe9c02987230b0a 0x27d4106899f03a6 0x1d9c3af85050a6e 0x2da006c153001a) (w 0xc5c4be85630b2e 0x12cc1f7809b06a6 0x14e0b085bf04f2 0x11d4271851d0511)) (q (w 0x1c6038872e8107 0x1de404186bb017e 0x54c00680530ece 0xb7422482e4801b) (w 0x1adc0c7899f0082 0x14dc4fa873d098e 0x16dc05f85830a0a 0x1d8c3c0877507a2)))))) (q (q (q (q (q (w 0x14a4292877b00b6 0x65c2e5400d801a 0x88c180872f0083 0x81c040408388b2) (w 0x32451587410696 0x88c057815f0dd6 0x230435d409788b2 0x15241de85d700b2)) (q (w 0x161414b818d0a8a 0x1dc410680970e5e 0x1de422c82230106 0xcb2006c00d0086) (w 0x13c4085405980ca 0x206c40380cb018a 0x18d414f858b137a 0x120c1e3850e80cb))) (q (q (w 0x31407a40838c22 0xec2b580830006 0x19418581db044e 0x18d414f81df0c5a) (w 0xb12032c58b009e 0x194394409787fa 0x1e2050c77b0ed6 0x7a4263883f0246)) (q (w 0x1adc2c1843d0936 0x24943ba89330d32 0x10cc032876307ae 0x172032c0a1017e) (w 0x160c05d8505041a 0x1d74050876900bb 0x19435884330d26 0x1c9a032c00d017e)))) (q (q (q (w 0x1c8c0d086a700ba 0x284032821d0e4a 0x3a439d4065801a 0x1ce2050c7610d2e) (w 0xcc354868b00ba 0x1d7c0f482f2817f 0x2fc34887350d5e 0xb440dc81a10142)) (q (w 0x8dc05140a19396 0x1ac41f3812b1182 0xd5c1a78977100e 0x1cdc188825d06b2) (w 0x1d1c3b5875d0066 0x342c580650142 0x2860e5804480cb 0x28405fc26b0e69))) (q (q (w 0x286032800d01d6 0x1a9c38e85c503fd 0x10c40da864a81b3 0x3641bd822f077e) (w 0x78438e40d98d4e 0x28439180d90396 0x286032800d012a 0xa34019804d0351)) (q (w 0x19405f804502ca 0x2d412440d98142 0x17dc14e82a30d1a 0x114205ac4f30576) (w 0xd2c1a780b50186 0x11d40cb86ab04ba 0x13b4140843d04de 0x126c0cf80e305a2))))) (q (q (q (q (w 0xb4402d8311100e 0x38c27980a280b7 0x201c2c5897707ce 0x22446040b58622) (w 0x1abc3af820d03d2 0x3640cf805b0ec2 0x16e032800d0142 0x190c2f18061037d)) (q (w 0x41c2e9804909ae 0x3140e0885900b2 0x1bac027876d0196 0x10cc05786350202) (w 0xada032c58b0602 0x3cc17682250326 0x1e1402c85450696 0x1a9c2658a1702ca))) (q (q (w 0x1ca410e87250e3a 0x16c22c800d00ca 0x136402c4065812a 0x8a4321408981f6) (w 0x28631a858b020e 0xf5c49085c51451 0x12426b80610142 0x216402c834b0be2)) (q (w 0x13c06580c50382 0x10cc05781010dd6 0x13b4044858b0b3a 0x1ed40bd87848093) (w 0x186279802d0ade 0x171406482850d11 0x201c24d89e08143 0x2be0b4831b047a)))) (q (q (q (w 0x278401b820d0e4d 0x1a2425a829107ea 0x95c18984c7015e 0x1a9c2e280a100c2) (w 0x124394872b0e3a 0x3404a808900ca 0x10434b403780b6 0x216c40340498d26)) (q (w 0xe1c0c583030612 0x1ad2032c36d056e 0x194050c6b10082 0x172a024c1650092) (w 0xb4439d873710f6 0x65c17888b080cb 0x178415b876b0d26 0x1db2057c36d04ae))) (q (q (w 0x122062c525142e 0x2bc03080c30192 0x1940b282d10142 0xe640444049818a) (w 0x11f402440658e96 0x16c0328459001a 0x1b1c33f4049806e 0x65c0e781d3054e)) (q (w 0x594146804d0352 0x128c06b404d8b8a 0x1cc418d88071012 0xb441eb802d0526) (w 0x83439c408989e6 0x17fa050c0f31182 0x19c32684310302 0xe94050813d00be))))))) (q (q (q (q (w 0xc4c26b80890d16 0x1cec1eb82d100c2 0x186032804d0d52 0x19e119822b0431) (w 0x2262b7842d0f69 0x22418c82c70429 0x162c26984d700ce 0xd2c07987a480cf)) (q (w 0x1ebc3c280590a8a 0x3dc02540598b0a 0xf7c1e485d50766 0x1ed400a825f04c6) (w 0x12e06585450a92 0x24402582970e71 0x134c26b806704a2 0x3243458059098e))) (q (q (w 0x1aa42c280610186 0xf5c39d887b0e62 0xb4402484ed009a 0x194006859d006e) (w 0x7a4507403780b6 0x65c11b82c30ed2 0x15443b586b11132 0xdec1eb825d0372)) (q (w 0x25dc188880707ce 0x193c0af87330b16 0xbaa024c06503ba 0x4e42b481c10dba) (w 0x2d42a888990a0e 0xf5c12e81ab069e 0xc4440383e706f6 0x13b41cb858b12ee)))) (q (q (q (w 0x3402d80370092 0x5e00b872e801b 0x43201bc32b0e81 0x428a8877075e) (w 0x17a42f781d70006 0x162c02781db0bbe 0x27d44de867d005a 0x19dc33c87c503a6)) (q (w 0xe0068669053e 0x19c433580330cea 0x19f2024c00d0cee 0x18d4025c1d313ea) (w 0x12433a800d0f8a 0x19dc33580330cd2 0x1a32024c00d0ce2 0xaec1ac829d04ca))) (q (q (w 0xc4188825d013a 0x1e42228828809b 0x6bc0e181c9046a 0x8fc026867d13ea) (w 0x14140c78003032e 0x19c42c180490cea 0x19d2001c00d0cee 0x3416084f30096)) (w 0x19dc0248003061a 0x3801a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,83568655507476),(2,3910970977696532963332),(3,32038932544244374887899155),(4,127008962437172),(5,11812520072),(6,10200981529),(7,12281454644),(8,8523427206779501207699),(9,1107991623890296884),(10,14631420108),(11,117659959001142),(12,123159664394264),(13,129757741613108),(14,9076838541687533265049),(15,127005405511815),(16,84122438541365),(21,37936842579973),(22,68723436593172),(23,12953264180),(24,548888),(25,127008022995127),(26,15100780697),(27,117660630089792),(28,270246217769164845),(29,3252323),(30,103366039478324),(31,10268778631),(32,127005874724951),(33,2072663),(34,1013428126543773721),(35,34088551882759),(39,67073900716079),(40,125904618725428),(41,16980385878),(42,1040435979339817095),(46,1040457422433673373),(52,123155772538945),(53,14647106643980539969540),(54,1040432129505288244),(55,123155570753623),(56,138553968263222),(57,10268778629),(58,10268844169),(59,65289742454717961103401013),(60,9798992004),(61,11007057972),(62,37782843009597785174892569),(63,869299743725125656),(64,117658214170652),(65,14759183389236107304978),(66,76472491118413632073080980),(67,10268876934),(69,1013397337601654929),(70,972895727683575861),(71,1040449723704746037),(73,84122707067025),(74,1491011),(75,1648386191282389073),(76,9076811514592278274198),(77,139103590686935),(78,860288144343277592),(79,11812503688),(81,490934144717930540),(82,84122639867957),(83,16980123807),(84,711652309847171096),(85,118761685459079),(88,125906699345972),(89,8449622213886526021785),(91,1523889),(92,9076770979996205965462),(93,127008962699471),(94,65289927048272686871511094),(95,123709420126272),(98,123153691795543),(99,4612122915423690072093),(102,127005875372168),(103,1033125766064871882756),(104,972863841443692597),(105,9076662876009137332276),(106,824246153520554037),(109,10000425012),(110,37781736060819481486000148),(111,15503581320),(113,68723839303727),(114,7932811606208407453793),(115,10268876852),(117,562986241667555381),(118,10537312308),(119,10000310324),(120,1139536614907363414),(124,8523368657784918974599),(126,262462028818774684700781150247),(127,15369609380),(129,14647106643980540108804),(132,262463237633904823839481896966),(135,87421443301508),(138,490943490566766636),(148,6161919669882254188597),(150,118209782014004),(151,4990022473165680938130737479221394),(152,1026924629963341877),(153,1040384846075510839),(154,11141415048),(157,869275001425002548),(166,8523364136589280223366),(168,11611185204),(170,100615582687284),(171,16980426945),(172,125909182554305),(173,1031441968183803928),(174,14832746653),(176,139103322161238),(177,12953460881),(178,1581233),(179,15100993689),(181,1040383196808011798),(182,15369281588),(183,90170222338100),(185,12953370760),(186,118761350340756),(187,127006882119863),(188,66498041238175718843768976),(190,1365185175439756402694),(191,97867541938228),(193,1450159),(194,11074052148),(196,139101174472756),(198,127008962560183),(199,135255434215599),(200,127008962134150),(201,15503581351),(202,9076816018191838306356),(203,15503646887),(206,15100747909),(226,1040450275608289415),(227,140754468692184),(229,15101255873),(230,12282290311),(231,11812520100),(232,96768164659336),(234,125909249589300),(236,127005874700375),(237,14610384314609596538926),(239,14499703850166802300972),(241,77380550483640913444962357),(243,118757524684945),(244,15504023685),(245,1031442522436575284),(246,140752589668505),(248,130857387729079),(249,4095654597812812046342),(250,118757189115956),(251,1040432129505411125),(252,125905155539078),(253,16980123805),(254,9445746398265492471967),(255,140752589611167),(256,1153045212618326169),(257,138548733771828),(259,9445773423160247959709),(260,8389255239),(261,68726725025851),(262,15504023725),(263,9334836215053907296401),(264,123159664861280),(267,125348620959768),(269,139103053660364),(271,125906027847732),(272,139103322169492),(273,15436791932),(274,130857387475110),(275,1806001728584532012),(278,1040451374516011072),(280,1008893184392568857),(282,12483674284),(284,16577650742),(285,563017027993190445),(288,67707778687474452799135797),(289,864776898751209525),(291,14161658060),(293,864777996383813661),(294,127008962617540),(297,609131789255712106652380577924),(298,7181353025),(300,1031441972680376372),(301,1108012517094465743),(302,562986241667612725),(306,968374535332282392),(307,968360791571349534),(308,12819341489),(309,123709421002838),(310,9076662876008936013876),(314,860291444891828382),(317,129754587234358),(318,126453836644376),(319,68010194893606654997422230),(321,869295344537821337),(323,18135916674773720695455750),(325,126454441189441),(327,106115691282591),(328,106115557081245),(330,887309742174822532),(332,97868213100596),(333,68010047292631918405255319),(336,869298093988085919),(340,12282388532),(341,12550823988),(342,67103352950438941372235908),(343,1040455223410417817),(345,9076816011044274528403),(346,125358822285364),(350,123708011634740),(351,1139494274447351832),(354,201218815934542),(356,103366039601204),(358,846774597487591476),(359,103365100077108),(361,123708011438132),(365,842263300809064500),(366,139102986444974),(368,824242854582886453),(369,990910679103406228),(371,1013428127484076185),(375,86321931665544),(379,9076798003793396162695),(380,103365100068916),(382,1135007172259709015),(383,118210654576692),(387,1062975421309206734),(407,139100905775156),(408,106115556941876),(418,972892981387534388),(420,97868145918004),(447,824242854582845526),(458,135800693096500),(476,423386197420032007),(478,117661570228358),(480,563003284097785909),(481,16980385945),(488,67077591801911),(490,7382458423),(496,1135024766794563636),(498,127008962355252),(504,5838921759),(505,391843405828882440),(508,7895909093815544946774),(510,8389271631),(518,232759023551496071958751133700),(522,8523413694331284504783),(526,104465886683271),(527,90169886015539),(534,499942443484299308),(551,9298154361448183603253),(555,123708212748441),(561,76473782489603824617488516),(564,53330005188633),(566,8523395679932775022742),(567,8523409190731657134287),(633,68723033874452),(650,1324088530372313094),(652,123705326993544),(655,1040379346839592985),(656,1010196854899879905402200621122),(659,123709487816756),(673,77380550654806286855954604),(675,201218077605934),(678,138546787024920),(690,118208037331094),(694,16980410582),(711,6308716599),(725,869295344537821319),(732,127008023109798),(737,126454307422305),(748,711654509541310489),(749,1040379347040919577),(750,262472003526792244406432153644),(752,68725987008559),(753,3318049),(763,1783483730447679532),(765,1819512527466643500),(766,1842030525603495980),(773,123709555318977),(794,68723168157741),(804,106113879220276),(829,9076784491345179041942),(833,125908712800453),(847,123709554925715),(862,9335047910074916995096),(871,7084373967159050666048),(873,1134992872366907445),(876,864791190523265049),(879,5111711973284187454605911764631605),(883,124807187562548),(887,124805576818740),(902,138004212793406),(906,120960708714548),(908,1031448024223162516),(911,8265109703064537825376),(932,972861641346555956),(936,12617670708),(937,125909249400884),(938,563003285574262839),(951,47832917008403),(955,116009483796532),(962,8389378110),(963,68725785419807),(968,68725986746399),(969,130857387319462),(972,51680737746969),(975,34088551882774),(976,391851654649405462),(977,689133764974657566),(984,9076811512392851906713),(986,8389509182),(989,68725785501751),(994,30240126828564),(995,117661570228361),(998,972885831676248197),(1025,563017030140600349),(1027,8389361724),(1028,8389492796),(1029,15905824828),(1030,35737819299878),(1031,972863841443577989),(1036,711652310518341656),(1037,32989040255012),(1046,8389492828),(1047,35737819324454),(1050,117658348167263),(1052,130855843790957),(1064,716156463525953590),(1068,30240126844950),(1102,562980193548083220),(1104,68725315657759),(1105,8412697201091672653972),(1112,1040435979809603750),(1120,1040432130780553366),(1142,68725315739679),(1143,9297978754048064987190),(1153,118757793144982),(1155,106115489988671),(1175,35738154885168),(1177,876638),(1180,120960709066900),(1185,981897982156128310),(1197,1026939476390346884),(1199,9076798001593970114583),(1202,163427732517905444268813729798),(1211,563017030878896181),(1230,129757876101284),(1231,129757876101316),(1247,35737819299862),(1253,68725986730013),(1255,14966300734),(1270,215511728767022),(1271,1139548160517439645),(1274,139103724937380),(1276,139103590695076),(1281,139102650605721),(1285,7084265880767993774144),(1296,53332488675408),(1317,131406002446473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2654621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x63c18384ab05b9 0x160c05d85050a6e 0x2164204895e8093 0x15241da81ef0ac2) (w 0x20a025c5830b72 0x89c01d856b015a 0x83411a82e90bee 0x13c0ef862d009b)) (q (w 0x19a414f80030cf2 0x160c282818f0066 0x19dc024867d0b16 0x19ac33a800d0ce2) (w 0x18d433e4059801a 0x19a402c86750092 0x19c433b866b0066 0x118c49c4059801a))) (q (q (w 0x1af402e80230606 0x33c14385b90e1a 0x6cc02381ef0cba 0x19dc1aa882f000e) (w 0x19e433981a70cbe 0xc06186710442 0x1972003c00d00b2 0x16e446080850366)) (q (w 0x1c334819704ca 0x88433981a70cbe 0x30c00686710cee 0x24ba001c0590006) (w 0x2302003c30d0072 0x25da011c65f04ca 0x9741ab834f022a 0x19f42c58311100e)))) (q (q (q (w 0x3402c80310006 0x19cc029867c8007 0x8c1ac81a704ba 0xc11b80070cd2) (w 0x19dc018867100b2 0x292c3c94003801a 0x1fc06688b102ee 0x19ac0b28669032e)) (q (w 0x116c04b83c48047 0x9c2b5851508ba 0x1401d80010056 0xa7c3e2802d0bee) (w 0x13c0ef85ed0c5a 0x941e240018b16 0x40c10483fd0056 0x163c0b582c50bee))) (q (q (w 0x201a002c58b009e 0xe3432e83030946 0xd2c2e28165040e 0x19cc1ea87b50bba) (w 0x1426b84cb0a8e 0x13c0ef862d0002 0x19e4018858b0cea 0x8c33582bf0cfa)) (q (w 0xc006867708b2 0x116433b80230c6a 0x3400182bf0cfa 0x49c0908190800b) (w 0x28c11b88c10cea 0x19a41a783e70cbe 0x201c40488ed01c6 0x19dc01880eb04ba))))) (q (q (q (q (w 0x3415f867d0622 0x86a001c003000a 0x3f44174005897a 0x127c290400d86aa) (w 0x9605f875c8047 0x1d7a013c4f301b9 0xb63b98003011e 0x10440fb811b0779)) (q (w 0x16140f8818d003a 0x68c35a40398006 0x540ac873b05ce 0x161c0f380990cae) (w 0x1d8408f84790166 0xc01680390ed6 0x8440b08766805b 0x44c4e782ac8073))) (q (q (w 0x1464001802100e6 0x1acc11083610ef2 0x3e423787b1010e 0x160c0168727087a) (w 0x1da43af800308f2 0x4dc01880ea8077 0xec3b940598006 0x74c405899c8077)) (q (w 0x16e14f83110572 0x5942e2803503c5 0x16c39a405d8006 0x1c8c01c820d00ba) (w 0xec001821101e2 0x1c641594039805a 0x8d407c808700f2 0x11e40f4820d087a)))) (q (q (q (w 0x160c282818f0176 0xd64157826680b7 0xc09b803104ba 0xe3c13a839080c3) (w 0x19615781650b8a 0x18600180610e3a 0x1ed40ef84db13d9 0x1aa402783610f0e)) (q (w 0x16439e8635055e 0x160c0c780650b16 0x14140c780610006 0x240c34940618b06) (w 0x11dc026871f113a 0x160c282818f03d2 0x77c3168003053e 0x1db431a858b009e))) (q (q (w 0xe401d80610e4a 0x16c001404d805a 0x74c120881a809f 0x1dc402489f50e6e) (w 0xe4026804f0e4a 0xe601d802d0006 0xee2c5831100ed 0x10f401d81cb0e75)) (q (w 0x1dfa01dc00308f2 0x1d84394803b0786 0xb400180390ed6 0x844078078805b) (w 0xe60688113023a 0x6741c881310401 0x203a01dc1650b8a 0xc068837f00e6)))))) (q (q (q (q (q (w 0xe601c8002809b 0x13e001829503ed 0x44404380210295 0x11ec39381f70236) (w 0xb4001806f0006 0x10c02c877880b7 0x7f40f64061805a 0x1ce435985c50c16)) (q (w 0xa032c00308f6 0x2284032403b8076 0x1bc030803b0e82 0xb4021805b0006) (w 0x934123829a8077 0x6340fb804f0a92 0xc23d81e903e2 0xe9c06182e2809f))) (q (q (w 0x21444cf802704fe 0x25dc353853307ce 0x126c1a5835706b2 0x162c188880704ba) (w 0x116409b8031002e 0x1b7a013c00308f6 0x1b4c227845701c2 0x22c023876f12ca)) (q (w 0xd5402c82fd021e 0x8340278027053e 0x10c03781370062 0xec0f48003005a) (w 0x90c03b402786f6 0x50c01084410d3e 0x18d450580010186 0x1d042c588a10d52)))) (q (q (q (w 0x13c02e871d0e7a 0xec0f48043041a 0xc016806f08f6 0x2940a44001804e) (w 0x1ad2013c003028a 0x9c394810f1142 0x88c23d819d02ce 0xb422c806f0002)) (q (w 0x45c0fb40018006 0xc39181a70d5e 0x47c0a681468077 0x3e40438727009f) (w 0xc01d8477087a 0x714043804e80b3 0x5d44a1405b88ee 0x7405e80870022))) (q (q (w 0x10f411c841501f2 0x7a4282803b08ee 0x46000800300b2 0x192c344807505dd) (w 0x5c42881bb1396 0x7a40d380410d4e 0x4400084590006 0x132c0ec8726803b)) (q (w 0x460088001003a 0x4dc15c817d0575 0x384107401d8006 0xee00180810ca6) (w 0x10623b843d08d9 0x1043b3803b1069 0x9842de81bb098e 0x74182800d04ae))))) (q (q (q (q (w 0x1c406804704aa 0xc3cf80f30366 0x441aa829f0002 0xc09b803104ba) (w 0xd54099801106aa 0xe2003c0110002 0x58c04f400d88ee 0xee4206401180ea)) (q (w 0xae40148003026e 0x8a00ec29f0576 0x18c51083c50412 0x4dc01881bd0846) (w 0x178c2fe83f10006 0x18d449985e10bf6 0x1ac01584cb0b1e 0x31c2f0801d03b6))) (q (q (w 0xc09b80310e82 0x24cc14f83b90086 0xe1a011c0010996 0xd2c014c30302ca) (w 0x132c0638785003a 0x59448381328057 0x4265801d0606 0x42200ec0070046)) (q (w 0x4409981d306be 0xee400181370062 0x42658933053e 0x7400081b10cb6) (w 0x400380230056 0x1b3c0fb40118086 0x1c74001873903d2 0x1e1200ec011000e)))) (q (q (q (w 0x426583870696 0x1582011c01d02ca 0x104c20382770706 0x152c0c982250f8e) (w 0x1a24011829101be 0x740b2801108b2 0x7dc17080cc8047 0x7400181650046)) (q (w 0x4403880011396 0x19ec11640118086 0x1e4435481190172 0x1cd423b843d0b06) (w 0x4400380010006 0x152412d8838803b 0x5e424d815d105a 0x53c06085730afa))) (q (q (w 0x1e8c22085650d5e 0x44039802100ea 0x8600180e102ca 0xc01081290015) (w 0x232005c01d02ca 0x2c348867f08ee 0xc00880010f22 0x2e2c580011006)) (q (w 0x1405c81190495 0x1a2c07c808708a2 0x280c23b843d0b06 0x400187410e6a) (w 0x760058011000e 0xc0fd800d0ecd 0x71c04388a2801b 0x10f405580490096))))))) (q (q (q (q (q (q (w 0x1a7404085c108ee 0x440018165001a 0x1aba006c01d0016 0x43b380a70336) (w 0x405580e48043 0x5a40018477011a 0x2c00e800d0042 0x16c38e400b8022)) (q (w 0x4fc0b9400d8e6a 0x1340cb800303ee 0xa0c357819b0d22 0x340008723032e) (w 0xc00380110016 0x66c01c8688800f 0x234043804f0d4e 0x400384770156))) (q (q (w 0xa2a003c0030016 0x40d9869701aa 0x2e00380030e52 0x1c39d87550e51) (w 0x10c003877f0002 0x1c0158728801b 0x1c3bf800d0002 0x2c39d400d8086)) (q (w 0x2e00682d1000e 0x6c404380930cad 0x3541418697039a 0x460018007022e) (w 0x1c03a81a50cad 0x46c0fc401d8006 0x740a0809f0222 0x4435a819b04fa)))) (q (q (q (w 0x1c09b877302ca 0x2c0b382110006 0x1d82005c003001a 0x1a5a005c00b000e) (w 0xc0d9877f1406 0x1164016800b000e 0xf04003873b0016 0x1ca40058459005a)) (q (w 0x36003873b000e 0x1dfa008c0390015 0x36006800702ae 0x11dc04680110cfd) (w 0xc00589cb0f22 0x1c3948001001a 0x47c23b80268003 0x600580030002))) (q (q (w 0x5b40fa839504a5 0x7ac21e847701ce 0x1c5400280038002 0x27ba002c0010406) (w 0x962003c001065e 0x400282030086 0x8d40008194800b 0x2ec0c781d50d06)) (q (w 0x42c1850507ca 0x363b3877f0017 0x2600b80090efd 0xd5422c851f0445) (w 0x24002867d001a 0x26000800d08b2 0x243a0845907c1 0xb32004c001001a))))) (q (q (q (q (w 0x3600085b3089a 0x2c04d80690e75 0x15f40068189000e 0x14dc00d89f90aea) (w 0x24002800102da 0x5b44fa8222800b 0x160008009000a 0x5403c848905ed)) (q (w 0x1c540f5839502de 0x19dc073800308ee 0xe0b6800b01fe 0x4001800102b5) (w 0x1443a983468007 0xb3c0bf82ab0002 0x142ce80e70dde 0x19aa003c00102da))) (q (q (w 0xc00280070eaa 0x74402b8146800f 0xeac1228079007e 0x5bc1a282ab068e) (w 0xb3c3bb817f006a 0x142ce80e708f6 0x8d2004c00102da 0x197412b80ed05b6)) (q (w 0x20241058315085a 0x19dc4ce820d0a66 0x1ed411d878509ae 0xd54002816d0b16) (w 0x64004866b0002 0x1e0018459000e 0xc0c29986e70a15 0x42508807105a)))) (q (q (q (w 0xbc16980a88013 0x197400480190002 0x1164003802f0c92 0x4002816d0006) (w 0x1e005876a8007 0x14cc32483f91059 0x170a004c99d0e6a 0x2c0dc873b0c92)) (q (w 0x1c000816d026e 0x1d840dc8008800f 0x140b680070eba 0x1922003c0010006) (w 0x25403e40098002 0xa4404400d85a2 0x8342998737051e 0x1ac43b5899d0bb6))) (q (q (w 0x5b41f880c5001a 0x107a008c001000a 0x7bc1f982d70186 0x59404f81cf00be) (w 0x56000810102da 0x1e00380110005 0x8d410582570859 0x1d844ce820d0a66)) (q (w 0x1429380ed05b6 0x1a5a008c00102da 0x101400886910016 0xd543dd83d10476) (w 0x2e0d580050b16 0x13b400580450049 0x9aa005c003000e 0x1e003800b0396)))))) (q (q (q (q (q (w 0x149415283b303e5 0x26fc3d0823b05b2 0x4042c5835507a2 0x8d2008c0050017) (w 0x1a2a00cc0b700aa 0xaac16680ed02e2 0xc0c17c80790032 0x14cc1a5882d1012)) (q (w 0x26740f4820d0a3e 0x40b680050e76 0xc00380150022 0x1e000807a8007) (w 0x3627680c50019 0x152c18187930599 0x14cc11a88090326 0x14394827b041a))) (q (q (w 0x40b680ed05b6 0x4ec0b2801e8023 0xc0c47782f90e3a 0x7a429988090022) (w 0x16740b6872904f6 0xe00080050006 0x73c09a82690839 0x1c10f8079039a)) (q (w 0x4154816d0162 0x415e40038006 0x1e000817e800b 0x3b2008c0010591) (w 0x406d40158002 0x6e00080ee8033 0xbfa00ec0010551 0x41a4401f8002)))) (q (q (q (w 0x8e00082b48043 0xf2012c0010531 0x429340278002 0xae00087508053) (w 0x1d22016c00104d9 0x42a640318002 0xee00083e08073 0xcc201ec00101cd)) (q (w 0x4169403f8002 0xbe000802e8083 0x612022c00100d9 0x400740478002) (w 0x1260008150801f 0x4b2025c00101a5 0x4009404d8002 0x13e00081548027))) (q (q (w 0x42000c001042d 0xc40a54011807e 0xc621e803d12b6 0xc2028c8190cd5) (w 0x144001803188ee 0x1cd40d386ae80a3 0xc3b4405180a2 0x1aa2028c05100ab)) (q (w 0x1440dc871d08d2 0x15c118873680af 0x1f344ad405180a2 0xf400f84770232) (w 0xc33a8003087a 0x15e001875e803f 0x7e02881b9003e 0x15400f80030e71))))) (q (q (q (q (w 0xac0138078803f 0x6c0238006804f 0x6e007801e800f 0x1e400c81250059) (w 0x161c00e804d000e 0x6600f801b0e6a 0x19d200dc03f0541 0x9a00fc003005e)) (q (w 0x742c3804d0026 0x1240b2801a8027 0x11a4359401b8012 0xc00987270006) (w 0x4c00d86948027 0x6400f81ad0006 0x4600a80108027 0x4e00180130ed1))) (q (q (w 0x15a00cc0030e4d 0xe402180138026 0xc3aa87388037 0xda013c01b0026) (w 0x9c00684590372 0x12c03c40278026 0x1c9c0228585009e 0xb7a015c0030ee6)) (q (w 0x65c2c2801d013a 0x6c01586770cd2 0x764111401b804e 0x9c2658459002e) (w 0x60c2a140178026 0x1a2c00a80250042 0x742ce873b035a 0x9c36c81b90006)))) (q (q (q (w 0x5c2ce85c70036 0x1164021803a802f 0x256a00dc013002e 0x3400f40218afe) (w 0x3600b801b0026 0x5400880470041 0x1762004c0030012 0x1e40e685ab0342)) (q (w 0x5c00c801d000e 0x7c23e80230012 0x5c0178459001a 0x1de2003c0030026) (w 0x1da2004c0030ada 0x14c003c003000e 0x22006c0030ef2 0x19d2004c00d08b2))) (q (q (w 0x36001875f0062 0x1d7c01481ab0d29 0x46001800d000e 0x4bc35984c70f31) (w 0x10f423a802303fe 0x1c2e2813705a2 0x160c00887390006 0xc006875f0ee6)) (q (w 0x3e0078726801b 0x1c9c00880330e71 0xc3b9875f001a 0x52c039810e801b) (w 0x1a540cc86b3028a 0x1c23d8001006a 0x2c0018675007a 0xc0078009001a)))))))) (q (w 0xfc402086b28003 0x1c0008739001a 0x1439340098006 0x1c00087390012) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h100 h106 h120 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2654621 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z980,(R u37 Z1969 37),Z3598⟩,⟨Z289,(R u120 Z1215 120),(R u37 Z2281 37),Z3941⟩,⟨Z522,(R u85 Z1493 85),(R Z2487 u80 80),(R Z4028 u20 20)⟩,⟨Z724,Z1634,(R (R u121 Z2945 121) u122 122),Z4158⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1049 21),(R u36 Z2024 36),Z3747⟩,⟨(R Z400 u80 80),(R u57 Z1242 57),Z2345,Z3962⟩,⟨Z550,Z1524,Z2700,Z4052⟩,⟨(R u16 Z784 16),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u16 Z784 16)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1085 21),(R u121 (R u106 Z2100 106) 121),Z3897⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2374 106),Z3983⟩,⟨(R (R Z612 u80 80) u92 92),Z1546,Z2797,Z4077⟩,⟨Z830,(R Z1815 u100 100),(R u120 Z3305 120),Z830⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3920⟩,⟨(R u106 Z498 106),(R Z1390 u92 92),Z2413,(R Z4003 u51 51)⟩,⟨(R Z666 u69 69),(R u63 Z1572 63),(R u120 (R Z2910 u116 116) 120),(R Z4126 u51 51)⟩,⟨Z925,(R u37 Z1908 37),Z3443,Z925⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1016,(R u101 Z1986 101),Z3608⟩,⟨(R Z298 u69 69),Z1219,(R u101 Z2304 101),Z3945⟩,⟨Z532,Z1506,(R (R Z2588 u116 116) u122 122),Z4035⟩,⟨Z768,(R Z1654 u92 92),Z3105,Z768⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R u120 Z2047 120),Z3810⟩,⟨(R Z405 u80 80),(R u121 Z1265 121),Z2358,Z3966⟩,⟨Z556,Z1532,(R u37 (R u21 Z2720 21) 37),(R Z4058 u51 51)⟩,⟨(R u16 Z788 16),(R u106 Z1756 106),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u16 Z788 16)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),(R u106 Z2154 106),Z3901⟩,⟨Z471,(R (R Z1337 u92 92) u122 122),(R u63 Z2385 63),Z3987⟩,⟨(R (R Z616 u80 80) u92 92),Z1551,(R u120 Z2838 120),Z4086⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z3317,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z172,(R u85 Z1157 85),Z2217,Z3924⟩,⟨Z502,Z1447,Z2426,Z4008⟩,⟨Z671,Z1582,(R u57 Z2928 57),(R Z4133 u50 50)⟩,⟨Z930,(R u101 Z1932 101),Z3491,Z930⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1037 u92 92) u116 116),(R u101 Z1996 101),Z3661⟩,⟨Z335,(R u120 Z1223 120),(R u101 Z2316 101),Z3951⟩,⟨Z541,Z1513,(R (R Z2593 u116 116) u122 122),Z4041⟩,⟨(R Z773 u80 80),(R (R Z1658 u80 80) u92 92),(R u63 (R u57 Z3117 57) 63),(R Z773 u80 80)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1069 85),(R u120 Z2057 120),Z3823⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R u106 Z2366 106),Z3972⟩,⟨Z560,Z1538,(R u101 (R u85 Z2746 85) 101),Z4065⟩,⟨(R u16 Z792 16),(R u36 Z1770 36),(R Z3207 u122 122),(R u16 Z792 16)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1110 85),(R (R u106 Z2166 106) u122 122),Z3905⟩,⟨Z486,Z1341,(R u63 Z2392 63),Z3991⟩,⟨Z647,Z1558,(R u120 Z2888 120),(R Z4090 u51 51)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z3322,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z179,(R u85 Z1169 85),Z2221,Z3930⟩,⟨Z506,(R u21 Z1458 21),(R u16 Z2450 16),(R Z4018 u20 20)⟩,⟨(R u16 Z687 16),Z1591,(R u121 Z2937 121),Z4139⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1937 101),Z3505,(R (R Z959 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1041 u92 92) u116 116),Z2009,Z3697⟩,⟨(R Z349 u69 69),(R u120 Z1227 120),Z2325,Z3955⟩,⟨Z545,Z1518,(R Z2643 u116 116),Z4045⟩,⟨(R u16 Z780 16),(R u37 (R u1 Z1677 1) 37),(R u121 Z3150 121),(R u16 Z780 16)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1077 21),(R u57 Z2080 57),Z3866⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2370,Z3976⟩,⟨(R u16 Z566 16),Z1542,(R u120 Z2791 120),(R Z4071 u50 50)⟩,⟨(R u16 Z796 16),Z1810,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u16 Z796 16)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),Z2170,Z3913⟩,⟨(R u106 Z492 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2401 63),Z3999⟩,⟨Z656,(R u63 Z1563 63),(R u120 Z2901 120),Z4099⟩,⟨Z920,(R u101 Z1898 101),Z3412,Z920⟩⟩,⟨⟨Z284,Z1182,Z2256,Z3934⟩,⟨Z518,(R u85 Z1482 85),(R Z2483 u80 80),(R Z4024 u20 20)⟩,⟨(R Z719 u80 80),(R Z1605 u127 127),(R u121 Z2941 121),(R Z4146 u50 50)⟩,⟨Z970,Z1957,Z3522,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z981,(R u37 Z1970 37),Z3601⟩,⟨Z290,Z1216,(R u37 Z2287 37),Z3942⟩,⟨Z528,Z1500,(R (R Z2511 u50 50) u51 51),(R Z4029 u20 20)⟩,⟨(R u16 Z727 16),Z1636,(R u121 Z3039 121),Z4159⟩⟩,⟨⟨Z35,(R u21 Z1050 21),(R u36 Z2029 36),Z3756⟩,⟨(R Z401 u80 80),(R u57 Z1245 57),Z2349,(R Z3963 u20 20)⟩,⟨Z551,Z1527,(R u37 (R u21 Z2710 21) 37),Z4055⟩,⟨(R u16 Z785 16),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u16 Z785 16)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),(R u121 Z2102 121),Z3898⟩,⟨Z459,Z1319,Z2375,Z3984⟩,⟨(R Z613 u80 80),Z1547,Z2804,Z4083⟩,⟨(R u21 (R u1 Z836 1) 21),(R u52 (R u36 Z1828 36) 52),Z3306,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3921⟩,⟨Z499,(R Z1391 u92 92),Z2415,(R Z4004 u51 51)⟩,⟨(R Z668 u69 69),(R u63 Z1573 63),(R u120 (R Z2911 u116 116) 120),Z4127⟩,⟨Z926,(R u37 Z1910 37),Z3473,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1018,(R u101 Z1987 101),Z3611⟩,⟨Z331,Z1220,(R u101 Z2310 101),Z3946⟩,⟨Z533,Z1507,(R (R Z2589 u116 116) u122 122),Z4036⟩,⟨Z769,(R (R Z1655 u80 80) u92 92),(R u63 (R u57 Z3106 57) 63),Z769⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1065 85),(R u120 Z2051 120),Z3816⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R u106 Z2361 106),Z3967⟩,⟨Z557,Z1533,(R u101 (R u85 Z2736 85) 101),Z4059⟩,⟨(R u16 Z789 16),(R u106 Z1758 106),Z3199,(R u16 Z789 16)⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1107 85),(R u106 Z2158 106),Z3902⟩,⟨Z473,(R (R Z1338 u92 92) u122 122),(R u63 Z2388 63),Z3988⟩,⟨(R (R Z617 u80 80) u92 92),Z1553,(R u120 Z2839 120),(R Z4087 u50 50)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z3318,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z173,(R u85 Z1166 85),Z2218,Z3925⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),(R Z2429 u127 127),Z4013⟩,⟨(R u16 Z674 16),Z1584,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4134 u51 51)⟩,⟨Z932,(R u101 Z1933 101),Z3495,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1038 u116 116),(R u101 Z1997 101),Z3663⟩,⟨Z343,(R u120 Z1224 120),(R u101 Z2317 101),Z3952⟩,⟨Z542,Z1515,Z2639,(R Z4042 u50 50)⟩,⟨(R Z774 u80 80),Z1659,(R u63 (R u57 Z3118 57) 63),(R Z774 u80 80)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1073 85),(R Z2059 u100 100),Z3824⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R u106 Z2367 106),(R Z3973 u50 50)⟩,⟨Z562,Z1539,Z2753,Z4066⟩,⟨(R u16 Z793 16),(R u36 Z1774 36),(R Z3209 u122 122),(R u16 Z793 16)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1111 85),(R (R u106 Z2167 106) u122 122),Z3908⟩,⟨Z488,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3992⟩,⟨Z648,Z1559,(R u120 Z2889 120),Z4091⟩,⟨Z883,(R u101 Z1894 101),Z3325,Z883⟩⟩,⟨⟨Z181,(R u85 Z1170 85),Z2222,Z3931⟩,⟨Z512,(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4019 u20 20)⟩,⟨Z705,Z1596,(R u121 Z2938 121),(R (R Z4141 u50 50) u51 51)⟩,⟨Z967,(R u101 Z1938 101),Z3517,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1044 21),Z2011,Z3701⟩,⟨(R Z352 u69 69),(R u120 Z1228 120),Z2329,Z3956⟩,⟨Z546,Z1519,(R Z2644 u116 116),Z4048⟩,⟨(R u16 Z781 16),(R u37 (R u1 Z1678 1) 37),(R Z3155 u127 127),(R u16 Z781 16)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1080 21),(R Z2086 u42 42),Z3868⟩,⟨(R u65 Z446 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2371,Z3979⟩,⟨Z567,Z1543,(R u120 Z2792 120),(R Z4072 u51 51)⟩,⟨(R u16 Z797 16),Z1811,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u16 Z797 16)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),Z2183,Z3916⟩,⟨(R u106 Z495 106),Z1384,(R u63 Z2402 63),Z4000⟩,⟨Z657,(R u63 Z1566 63),(R u120 (R Z2907 u116 116) 120),Z4100⟩,⟨Z922,(R u101 Z1901 101),Z3415,Z922⟩⟩,⟨⟨Z286,(R (R Z1205 u20 20) u56 56),(R u106 Z2262 106),Z3935⟩,⟨Z519,(R u85 Z1487 85),(R Z2484 u80 80),(R Z4025 u20 20)⟩,⟨(R Z720 u80 80),Z1606,(R u121 Z2942 121),(R Z4148 u51 51)⟩,⟨Z971,Z1958,Z3524,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z982,(R u37 Z1972 37),Z3602⟩,⟨Z293,(R u120 Z1217 120),(R u37 Z2291 37),(R Z3943 u20 20)⟩,⟨Z530,Z1501,(R u121 Z2516 121),(R Z4032 u20 20)⟩,⟨(R u16 Z734 16),Z1647,(R u121 Z3040 121),(R u16 Z734 16)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1053 21),(R u120 Z2045 120),Z3765⟩,⟨(R Z403 u80 80),(R u57 Z1248 57),(R Z2351 u42 42),Z3964⟩,⟨Z554,Z1529,(R u37 (R u21 Z2716 21) 37),Z4056⟩,⟨(R u16 Z786 16),Z1712,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u16 Z786 16)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),(R u121 Z2106 121),Z3899⟩,⟨Z462,Z1331,Z2379,Z3985⟩,⟨(R (R Z614 u80 80) u92 92),Z1548,Z2806,Z4084⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z3310 120),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3922 u20 20)⟩,⟨(R u106 Z500 106),(R Z1392 u92 92),Z2417,Z4006⟩,⟨(R Z669 u69 69),Z1574,(R u57 Z2924 57),Z4128⟩,⟨Z927,(R u37 Z1911 37),Z3488,Z927⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1027,(R u101 Z1988 101),Z3612⟩,⟨Z332,(R u120 Z1221 120),(R u101 Z2311 101),Z3947⟩,⟨Z534,Z1511,(R (R Z2591 u116 116) u122 122),Z4037⟩,⟨(R Z771 u80 80),(R Z1656 u80 80),(R u57 Z3111 57),(R Z771 u80 80)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1066 85),Z2052,Z3820⟩,⟨(R u1 Z415 1),(R u121 Z1271 121),(R u106 Z2362 106),Z3968⟩,⟨Z558,Z1536,(R u101 (R u85 Z2742 85) 101),Z4060⟩,⟨(R u16 Z790 16),(R Z1761 u100 100),(R Z3205 u122 122),(R u16 Z790 16)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),(R u106 Z2161 106),Z3903⟩,⟨Z476,(R Z1339 u122 122),Z2389,Z3989⟩,⟨(R Z642 u5 5),Z1554,(R u120 Z2842 120),(R Z4088 u50 50)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z3319,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z175,(R u85 Z1167 85),Z2219,Z3926⟩,⟨(R u106 Z504 106),(R u21 Z1452 21),Z2435,Z4014⟩,⟨Z678,Z1585,(R u121 Z2935 121),Z4135⟩,⟨Z934,(R u101 Z1934 101),Z3500,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1039 u92 92) u116 116),(R u101 Z1998 101),Z3668⟩,⟨Z344,Z1225,(R u101 Z2320 101),(R Z3953 u50 50)⟩,⟨Z543,Z1516,(R Z2641 u116 116),(R Z4043 u51 51)⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1666 1) 37),(R u121 Z3137 121),(R Z775 u80 80)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 (R Z1075 u69 69) 85),Z2064,Z3825⟩,⟨(R u65 Z440 65),Z1282,(R u106 Z2368 106),(R Z3974 u51 51)⟩,⟨Z564,Z1540,(R (R Z2776 u50 50) u56 56),Z4069⟩,⟨(R u16 Z794 16),Z1808,(R Z3210 u122 122),(R u16 Z794 16)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R (R u106 Z2168 106) u122 122),Z3909⟩,⟨(R u106 Z489 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2395,Z3997⟩,⟨Z650,(R u63 Z1560 63),(R u120 Z2895 120),Z4092⟩,⟨Z900,(R u101 Z1895 101),Z3327,Z900⟩⟩,⟨⟨Z184,(R u85 Z1171 85),(R u106 Z2250 106),(R Z3932 u50 50)⟩,⟨Z515,(R u85 Z1475 85),Z2466,(R Z4020 u20 20)⟩,⟨Z707,(R Z1601 u127 127),(R u121 Z2939 121),(R Z4142 u50 50)⟩,⟨Z968,(R u101 Z1939 101),Z3519,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1045 21),(R u36 Z2016 36),Z3703⟩,⟨Z353,Z1235,Z2332,Z3959⟩,⟨Z547,Z1520,(R Z2645 u116 116),Z4050⟩,⟨(R u16 Z782 16),(R u101 (R u65 Z1692 65) 101),Z3158,(R u16 Z782 16)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1081 21),(R u121 (R u106 Z2093 106) 121),Z3895⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2372 106),(R Z3981 u20 20)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1544,(R u120 Z2793 120),Z4073⟩,⟨(R u16 Z798 16),(R Z1813 u100 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u16 Z798 16)⟩⟩,⟨⟨Z139,(R u21 Z1133 21),Z2185,Z3918⟩,⟨Z496,(R Z1388 u92 92),Z2409,(R Z4001 u50 50)⟩,⟨Z660,(R u63 Z1569 63),(R u120 (R Z2908 u116 116) 120),Z4124⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z3422,Z923⟩⟩,⟨⟨Z287,Z1213,(R (R Z2274 u100 100) u124 124),Z3938⟩,⟨Z520,(R u85 Z1488 85),(R Z2485 u80 80),(R (R Z4026 u20 20) u50 50)⟩,⟨(R Z721 u80 80),(R u16 Z1609 16),(R u121 Z2943 121),(R Z4149 u51 51)⟩,⟨Z972,(R u37 Z1960 37),Z3525,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z983,(R u101 Z1985 101),Z3606⟩,⟨(R Z296 u69 69),(R u120 Z1218 120),(R Z2299 u173 173),Z3944⟩,⟨Z531,Z1504,Z2586,Z4034⟩,⟨Z761,(R (R Z1653 u80 80) u92 92),(R u121 Z3041 121),Z761⟩⟩,⟨⟨(R u1 Z38 1),(R u21 (R Z1059 u5 5) 21),Z2046,Z3769⟩,⟨(R Z404 u80 80),(R u57 Z1251 57),(R u106 Z2356 106),Z3965⟩,⟨Z555,Z1530,(R u37 (R u21 Z2719 21) 37),(R Z4057 u50 50)⟩,⟨(R u16 Z787 16),(R u106 Z1755 106),(R (R Z3182 u64 64) u190 190),(R u16 Z787 16)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1105 85),(R u121 Z2109 121),(R Z3900 u20 20)⟩,⟨Z465,(R (R Z1336 u92 92) u122 122),Z2382,Z3986⟩,⟨(R Z615 u92 92),Z1550,(R (R Z2829 u51 51) u56 56),Z4085⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R (R Z3313 u124 124) u127 127),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1156 85),Z2205,Z3923⟩,⟨(R u106 Z501 106),Z1393,Z2421,Z4007⟩,⟨(R Z670 u69 69),Z1580,(R u57 Z2925 57),Z4131⟩,⟨Z929,(R u37 Z1913 37),Z3489,Z929⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1036 u92 92),(R u101 Z1995 101),Z3613⟩,⟨Z334,Z1222,(R u101 Z2313 101),Z3948⟩,⟨Z539,Z1512,(R Z2592 u122 122),Z4040⟩,⟨(R Z772 u80 80),(R (R Z1657 u80 80) u92 92),(R u57 Z3112 57),(R Z772 u80 80)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1068 85),(R u120 Z2053 120),Z3821⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),Z2365,Z3971⟩,⟨Z559,Z1537,(R u101 (R u85 Z2745 85) 101),Z4063⟩,⟨(R u16 Z791 16),Z1765,(R Z3206 u122 122),(R u16 Z791 16)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),(R (R u106 Z2164 106) u122 122),Z3904⟩,⟨(R Z481 u42 42),(R (R Z1340 u92 92) u122 122),(R u63 Z2390 63),Z3990⟩,⟨Z645,(R u63 Z1557 63),Z2851,(R Z4089 u51 51)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),Z3321,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨Z178,(R u85 Z1168 85),Z2220,Z3927⟩,⟨(R u106 Z505 106),(R u21 Z1455 21),(R u16 Z2439 16),(R Z4017 u20 20)⟩,⟨(R u16 Z683 16),Z1587,(R u121 Z2936 121),Z4136⟩,⟨Z936,(R u101 Z1936 101),Z3501,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1040 u92 92) u116 116),(R u101 Z2000 101),Z3670⟩,⟨Z346,(R u120 Z1226 120),(R u101 Z2322 101),(R Z3954 u51 51)⟩,⟨Z544,Z1517,(R Z2642 u116 116),Z4044⟩,⟨(R u16 Z778 16),(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),(R u16 Z778 16)⟩⟩,⟨⟨(R u65 Z66 65),Z1076,(R u57 Z2076 57),Z3854⟩,⟨(R u65 Z441 65),Z1288,Z2369,Z3975⟩,⟨Z565,Z1541,(R u120 Z2790 120),Z4070⟩,⟨(R u16 Z795 16),Z1809,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u16 Z795 16)⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R (R u106 Z2169 106) u122 122),(R Z3911 u51 51)⟩,⟨Z491,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2399 63),Z3998⟩,⟨Z651,(R u63 Z1562 63),(R u120 Z2899 120),Z4093⟩,⟨(R (R Z906 u20 20) u50 50),(R u101 Z1896 101),Z3328,(R (R Z906 u20 20) u50 50)⟩⟩,⟨⟨(R Z190 u100 100),Z1180,(R u106 Z2253 106),(R Z3933 u51 51)⟩,⟨Z516,(R u85 Z1481 85),Z2482,(R Z4021 u20 20)⟩,⟨(R Z718 u80 80),(R Z1603 u127 127),(R u121 Z2940 121),(R Z4143 u50 50)⟩,⟨Z969,(R u101 Z1940 101),Z3521,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1046 21),(R u36 Z2022 36),Z3742⟩,⟨Z386,(R u57 Z1239 57),Z2343,Z3961⟩,⟨Z548,Z1521,Z2646,Z4051⟩,⟨(R u16 Z783 16),(R u101 (R u65 Z1698 65) 101),Z3178,(R u16 Z783 16)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),Z3896⟩,⟨(R u65 Z449 65),(R (R Z1313 u58 58) u154 154),(R u106 Z2373 106),(R Z3982 u20 20)⟩,⟨Z600,Z1545,(R u120 Z2794 120),Z4074⟩,⟨(R u16 Z801 16),(R Z1814 u100 100),(R u120 Z3304 120),(R u16 Z801 16)⟩⟩,⟨⟨Z141,(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3919⟩,⟨Z497,(R Z1389 u92 92),Z2412,(R Z4002 u50 50)⟩,⟨(R Z665 u69 69),(R u63 Z1571 63),(R u120 Z2909 120),(R Z4125 u50 50)⟩,⟨Z924,Z1905,Z3425,Z924⟩⟩,⟨⟨Z288,Z1214,(R u37 Z2278 37),Z3940⟩,⟨Z521,(R u85 Z1490 85),(R Z2486 u80 80),(R (R Z4027 u20 20) u51 51)⟩,⟨(R Z723 u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2944 121),(R Z4152 u51 51)⟩,⟨Z979,(R u37 Z1961 37),Z3545,Z979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
