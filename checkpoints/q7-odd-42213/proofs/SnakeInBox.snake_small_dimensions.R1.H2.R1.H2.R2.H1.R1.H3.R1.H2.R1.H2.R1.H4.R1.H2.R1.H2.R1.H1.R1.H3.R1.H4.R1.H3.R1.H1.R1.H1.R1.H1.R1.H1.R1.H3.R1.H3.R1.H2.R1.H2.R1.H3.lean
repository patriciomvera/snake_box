import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s995638 : Store4 := (node (node (node (node (node (lf 1106053) (lf 14967038159) (lf 1106053) (lf 1106053)) (node (lf 103914386186389) (lf 141303956185273) (lf 103914386186389) (lf 103914386186389)) (node (lf 1378133375436881971) (lf 3522871) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832738501) (lf 3408255) (lf 14832738501) (lf 14832738501))) (node (node (lf 147337511043085) (lf 23891583012) (lf 147337511043085) (lf 147337511043085)) (node (lf 55528894308389) (lf 69827243663455) (lf 55528894308389) (lf 55528894308389)) (node (lf 1396149973036613654) (lf 3490133) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 186923151433748) (lf 2064508) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 1220629) (lf 139104396091621) (lf 1220629) (lf 1220629)) (node (lf 8560081976655523119240) (lf 1157564758855909600) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8389107741) (lf 3375461) (lf 8389107741) (lf 8389107741)) (lf 136904298930389)) (node (node (lf 1543675913) (lf 24831279154) (lf 1543675913) (lf 1543675913)) (node (lf 7449485359) (lf 3375401) (lf 7449485359) (lf 7449485359)) (node (lf 21475328048) (lf 3375481) (lf 21475328048) (lf 21475328048)) (lf 139103322218701))) (node (node (node (lf 13221568645) (lf 193520556802128) (lf 13221568645) (lf 13221568645)) (node (lf 8117288054694580748428) (lf 8523833403) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1387137825643986964) (lf 3375425) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8781650092566125265038) (lf 1179664) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 9731956871) (lf 24025874535) (lf 9731956871) (lf 9731956871)) (node (lf 125906229469349) (lf 1153061708313116862) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094124083) (lf 3424599) (lf 4094124083) (lf 4094124083)) (lf 121510599237829)) (node (node (lf 46732801187861) (lf 1957999) (lf 46732801187861) (lf 46732801187861)) (node (lf 483373) (lf 3514795) (lf 483373) (lf 483373)) (node (lf 139100906021045) (lf 3408231) (lf 139100906021045) (lf 139100906021045)) (lf 122060556427418)) (node (node (lf 1269787) (lf 2039991) (lf 1269787) (lf 1269787)) (node (lf 3288703017) (lf 3260715) (lf 3288703017) (lf 3288703017)) (node (lf 118211393151111) (lf 3473785) (lf 118211393151111) (lf 118211393151111)) (lf 121510330736797))) (node (node (node (lf 13221666949) (lf 9445746397716005191888) (lf 13221666949) (lf 13221666949)) (node (lf 999903581619568790) (lf 1711436586065559612) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 101167217803412) (lf 3547567) (lf 101167217803412) (lf 101167217803412)) (node (lf 7583965201) (lf 1490998) (lf 7583965201) (lf 7583965201))) (node (node (lf 13892968591) (lf 132506789404841) (lf 13892968591) (lf 13892968591)) (node (lf 1324087980348211239) (lf 141304358969585) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819325083) (lf 3211615) (lf 12819325083) (lf 12819325083)) (lf 120960574849172)) (node (node (lf 117108525670533) (lf 1974385) (lf 117108525670533) (lf 117108525670533)) (node (lf 12483674284) (lf 3375385) (lf 12483674284) (lf 12483674284)) (node (lf 1564735) (lf 3342701) (lf 1564735) (lf 1564735)) (lf 68725987057693)) (node (node (lf 12550627475) (lf 1892535) (lf 12550627475) (lf 12550627475)) (node (lf 62125695639569) (lf 3227955) (lf 62125695639569) (lf 62125695639569)) (node (lf 2686984) (lf 3219847) (lf 2686984) (lf 2686984)) (lf 1826911))) (node (node (node (lf 139273) (lf 9445746397715736690848) (lf 139273) (lf 139273)) (node (lf 15100813457) (lf 140754468700348) (lf 15100813457) (lf 15100813457)) (node (lf 30239992635415) (lf 3490121) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 1867876) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 7674638256168252850312) (lf 1080992019110461608) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 22542605918217) (lf 141304224751841) (lf 22542605918217) (lf 22542605918217)) (node (lf 4094074909) (lf 3473761) (lf 4094074909) (lf 4094074909)) (lf 999917878962077846)) (node (node (lf 1237015) (lf 9445818464107209818288) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 3522845) (lf 7315267629) (lf 7315267629)) (node (lf 11732696719070832541742) (lf 3482023) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 123709890977949)) (node (node (lf 10478164998020038606868) (lf 3080313) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 132503030800529) (lf 3473717) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794255) (lf 3416479) (lf 1794255) (lf 1794255)) (lf 15101321435)))) (node (node (node (node (lf 1204357) (lf 17114587351) (lf 1204357) (lf 1204357)) (node (lf 103914386186381) (lf 1153058409375531192) (lf 103914386186381) (lf 103914386186381)) (node (lf 1482805) (lf 3277117) (lf 1482805) (lf 1482805)) (node (lf 15906480325) (lf 3441023) (lf 15906480325) (lf 15906480325))) (node (node (lf 86321394720901) (lf 129757943210180) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894341157) (lf 69826438225983) (lf 55528894341157) (lf 55528894341157)) (node (lf 136901614280873) (lf 3539285) (lf 136901614280873) (lf 136901614280873)) (node (lf 22817710100) (lf 2080894) (lf 22817710100) (lf 22817710100))) (node (node (lf 3557007381) (lf 139104396091597) (lf 3557007381) (lf 3557007381)) (node (lf 8560118005452542083208) (lf 3350935) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 68723570810909) (lf 3391845) (lf 68723570810909) (lf 68723570810909)) (lf 136354006221012)) (node (node (lf 18790662164) (lf 2089209) (lf 18790662164) (lf 18790662164)) (node (lf 7449468967) (lf 3162411) (lf 7449468967) (lf 7449468967)) (node (lf 125907840311429) (lf 3408249) (lf 125907840311429) (lf 125907840311429)) (lf 123709890863261))) (node (node (node (lf 11074117765) (lf 123709890961569) (lf 11074117765) (lf 11074117765)) (node (lf 8117414157133615939732) (lf 1702429936701104186) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916265447573) (lf 3408193) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 1277980) (lf 1712209) (lf 1712209))) (node (node (lf 113809185431687) (lf 24025817126) (lf 113809185431687) (lf 113809185431687)) (node (lf 125906229436549) (lf 141304359002361) (lf 125906229436549) (lf 125906229436549)) (node (lf 8254890043) (lf 3473751) (lf 8254890043) (lf 8254890043)) (lf 120960776315076)) (node (node (lf 99516339626131) (lf 69826572574823) (lf 99516339626131) (lf 99516339626131)) (node (lf 163831125229612) (lf 3547567) (lf 163831125229612) (lf 163831125229612)) (node (lf 103915996946589) (lf 3424615) (lf 103915996946589) (lf 103915996946589)) (lf 1810525)) (node (node (lf 10537361555) (lf 2089175) (lf 10537361555) (lf 10537361555)) (node (lf 7583703085) (lf 3326251) (lf 7583703085) (lf 7583703085)) (node (lf 2687056) (lf 3506553) (lf 2687056) (lf 2687056)) (lf 139103053717661))) (node (node (node (lf 13221798021) (lf 8302034753247350751392) (lf 13221798021) (lf 13221798021)) (node (lf 999903581619536014) (lf 1711436585126035516) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 103366241058964) (lf 3375433) (lf 103366241058964) (lf 103366241058964)) (node (lf 132506252353743) (lf 1736788) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 44533509398541) (lf 136905372803301) (lf 44533509398541) (lf 44533509398541)) (node (lf 1324114368627277863) (lf 141304358969569) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1548349) (lf 3342687) (lf 1548349) (lf 1548349)) (lf 22952001623)) (node (node (lf 117110136348821) (lf 13577312605488510795824) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703013) (lf 3408153) (lf 3288703013) (lf 3288703013)) (node (lf 4228341815) (lf 3285391) (lf 4228341815) (lf 4228341815)) (lf 68725718556701)) (node (node (lf 14698111123) (lf 1761463) (lf 14698111123) (lf 14698111123)) (node (lf 7583703057) (lf 3277107) (lf 7583703057) (lf 7583703057)) (node (lf 22012362760) (lf 3277179) (lf 22012362760) (lf 22012362760)) (lf 69825498701911))) (node (node (node (lf 2751602697) (lf 9445746396616225063072) (lf 2751602697) (lf 2751602697)) (node (lf 123705863938193) (lf 139104060407996) (lf 123705863938193) (lf 123705863938193)) (node (lf 1396149973036711974) (lf 3375445) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 132506252353681) (lf 1884262) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 7674638256168252833928) (lf 1941613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1333091880732508168) (lf 141304224686305) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8389107765) (lf 3490145) (lf 8389107765) (lf 8389107765)) (lf 123709622509781)) (node (node (lf 5838921751) (lf 9445818464106941382832) (lf 5838921751) (lf 5838921751)) (node (lf 7315234853) (lf 3326245) (lf 7315234853) (lf 7315234853)) (node (lf 1144019321196298414) (lf 3359091) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 123709890928845)) (node (node (lf 10478164998020038606860) (lf 3080313) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3691421747) (lf 3506485) (lf 3691421747) (lf 3691421747)) (node (lf 14631420108) (lf 3441021) (lf 14631420108) (lf 14631420108)) (lf 15101321431)))) (node (node (node (node (lf 1204359) (lf 1843297) (lf 1204359) (lf 1204359)) (node (lf 121506572230797) (lf 8523849851) (lf 121506572230797) (lf 121506572230797)) (node (lf 1387141674136125476) (lf 3211583) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 15906611405) (lf 3473791) (lf 15906611405) (lf 15906611405))) (node (node (lf 95118293082253) (lf 1062977070777794724) (lf 95118293082253) (lf 95118293082253)) (node (lf 1315079681447624741) (lf 1720444884832075838) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 101717040857256) (lf 3359063) (lf 101717040857256) (lf 101717040857256)) (lf 186923151433748)) (node (node (lf 5704491029) (lf 139104396091565) (lf 5704491029) (lf 5704491029)) (node (lf 8560118009301034123400) (lf 3416479) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 95509714816837451367415836) (lf 3457381) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14832853147)) (node (node (lf 18790662152) (lf 2040039) (lf 18790662152) (lf 18790662152)) (node (lf 11879702695) (lf 3195179) (lf 11879702695) (lf 11879702695)) (node (lf 125908377182341) (lf 3424633) (lf 125908377182341) (lf 125908377182341)) (lf 139103322218653))) (node (node (node (lf 13221601413) (lf 141302345474257) (lf 13221601413) (lf 13221601413)) (node (lf 8117414157133615890572) (lf 2072701) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103366442524836) (lf 3440961) (lf 103366442524836) (lf 103366442524836)) (node (lf 7584096337) (lf 1376296) (lf 7584096337) (lf 7584096337))) (node (node (lf 13892722831) (lf 132506789404901) (lf 13892722831) (lf 13892722831)) (node (lf 1368103) (lf 141304359002353) (lf 1368103) (lf 1368103)) (node (lf 4228341811) (lf 3490135) (lf 4228341811) (lf 4228341811)) (lf 120960776315028)) (node (node (lf 117110136283283) (lf 69826438291503) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532077) (lf 3383707) (lf 1532077) (lf 1532077)) (node (lf 139100905971885) (lf 3457383) (lf 139100905971885) (lf 139100905971885)) (lf 68725987057749)) (node (node (lf 12550643867) (lf 2089143) (lf 12550643867) (lf 12550643867)) (node (lf 3288670225) (lf 3178801) (lf 3288670225) (lf 3288670225)) (node (lf 22012362760) (lf 3539321) (lf 22012362760) (lf 22012362760)) (lf 139103053652125))) (node (node (node (lf 7231862348606289805445) (lf 9445746397716005191840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 140754468831452) (lf 10805813393) (lf 10805813393)) (node (lf 846777897163456660) (lf 3424585) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123709085573265) (lf 1753174) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 7674566190327676371080) (lf 132506789388457) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 127004935774343) (lf 141304358904033) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389107771) (lf 3408225) (lf 8389107771) (lf 8389107771)) (lf 22951944214)) (node (node (lf 117110136283269) (lf 1657386792527724592) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094042157) (lf 3522841) (lf 4094042157) (lf 4094042157)) (node (lf 4228309039) (lf 3375473) (lf 4228309039) (lf 4228309039)) (lf 123709890978005)) (node (node (lf 981886983818403986) (lf 2039929) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 91882494582086001678942224) (lf 3391797) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 22012362760) (lf 3375485) (lf 22012362760) (lf 22012362760)) (lf 192422991364191))) (node (node (node (lf 335881) (lf 23891640421) (lf 335881) (lf 335881)) (node (lf 123156108116112) (lf 1153060608667254972) (lf 123156108116112) (lf 123156108116112)) (node (lf 1396149973036711958) (lf 3391829) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1744981) (lf 1966192) (lf 1744981) (lf 1744981))) (node (node (lf 10403094675) (lf 68727060930661) (lf 10403094675) (lf 10403094675)) (node (lf 128105521160357) (lf 141303956250849) (lf 128105521160357) (lf 128105521160357)) (node (lf 4094009373) (lf 3514795) (lf 4094009373) (lf 4094009373)) (lf 136903762043093)) (node (node (lf 14429642899) (lf 9445818463007429755056) (lf 14429642899) (lf 14429642899)) (node (lf 3288719399) (lf 3211559) (lf 3288719399) (lf 3288719399)) (node (lf 21475344444) (lf 3391859) (lf 21475344444) (lf 21475344444)) (lf 139103322218709)) (node (node (lf 103914654638235) (lf 3080313) (lf 103914654638235) (lf 103914654638235)) (node (lf 3959857203) (lf 3522869) (lf 3959857203) (lf 3959857203)) (node (lf 14832771277) (lf 3359103) (lf 14832771277) (lf 14832771277)) (lf 15101321423)))) (node (node (node (node (lf 9798992004) (lf 193520556818524) (lf 9798992004) (lf 9798992004)) (node (lf 121508719730843) (lf 8389615675) (lf 121508719730843) (lf 121508719730843)) (node (lf 1387141674136125460) (lf 3350935) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 14966989007) (lf 3506559) (lf 14966989007) (lf 14966989007))) (node (node (lf 918828892453707908) (lf 1892455) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517145063557) (lf 1720444884831944766) (lf 99517145063557) (lf 99517145063557)) (node (lf 136351858475176) (lf 3408215) (lf 136351858475176) (lf 136351858475176)) (lf 186923151433748)) (node (node (lf 5704687637) (lf 139104127590605) (lf 5704687637) (lf 5704687637)) (node (lf 8560118009301034107016) (lf 3449251) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 103916399665309) (lf 3359079) (lf 103916399665309) (lf 103916399665309)) (lf 14967070875)) (node (node (lf 18790645768) (lf 2040023) (lf 18790645768) (lf 18790645768)) (node (lf 1450033) (lf 3244331) (lf 1450033) (lf 1450033)) (node (lf 125358017388676) (lf 3449251) (lf 125358017388676) (lf 125358017388676)) (lf 139103053717709))) (node (node (node (lf 11074183301) (lf 141302345375905) (lf 11074183301) (lf 11074183301)) (node (lf 999887088542466190) (lf 68726792364093) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 103366442524820) (lf 3522881) (lf 103366442524820) (lf 103366442524820)) (node (lf 6510223377) (lf 1474612) (lf 6510223377) (lf 6510223377))) (node (node (lf 13892706439) (lf 136905372803303) (lf 13892706439) (lf 13892706439)) (node (lf 56628540153895) (lf 141304359002337) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685107355) (lf 3539287) (lf 12685107355) (lf 12685107355)) (lf 118761551593620)) (node (node (lf 99516339626117) (lf 140203907735727) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532079) (lf 3178765) (lf 1532079) (lf 1532079)) (node (lf 139100905971869) (lf 3506535) (lf 139100905971869) (lf 139100905971869)) (lf 53332555767837)) (node (node (lf 14698127515) (lf 1892567) (lf 14698127515) (lf 14698127515)) (node (lf 7583703081) (lf 3195187) (lf 7583703081) (lf 7583703081)) (node (lf 22012362760) (lf 3187075) (lf 22012362760) (lf 22012362760)) (lf 9298167940976811278492))) (node (node (node (lf 1122313) (lf 9445746397716005126304) (lf 1122313) (lf 1122313)) (node (lf 15100813469) (lf 140754468831420) (lf 15100813469) (lf 15100813469)) (node (lf 1499191) (lf 3457353) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 1835104) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 7674638247921714299016) (lf 136905372803241) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1384489) (lf 141304224751857) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 3440993) (lf 4094074925) (lf 4094074925)) (lf 188022797295638)) (node (node (lf 810733704834072708) (lf 141303419363561) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288702989) (lf 3440925) (lf 3288702989) (lf 3288702989)) (node (lf 8523341879) (lf 3441009) (lf 8523341879) (lf 8523341879)) (lf 139103322218715)) (node (node (lf 1286173) (lf 3080313) (lf 1286173) (lf 1286173)) (node (lf 97318524493969) (lf 3424565) (lf 97318524493969) (lf 97318524493969)) (node (lf 1794253) (lf 3391869) (lf 1794253) (lf 1794253)) (lf 192422991355990))) (node (node (node (lf 92918464454791) (lf 195720318328868) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351717) (lf 2089087) (lf 1351717) (lf 1351717)) (node (lf 1396146124410372118) (lf 3424597) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 22817767509) (lf 2031736) (lf 22817767509) (lf 22817767509))) (node (node (lf 84672462880915) (lf 1639378441600868396) (lf 84672462880915) (lf 84672462880915)) (node (lf 6789194545579406164104) (lf 1157564759124410592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8389107757) (lf 3539297) (lf 8389107757) (lf 8389107757)) (lf 136904298930391)) (node (node (lf 14429642887) (lf 1007667) (lf 14429642887) (lf 14429642887)) (node (lf 4228259887) (lf 3260711) (lf 4228259887) (lf 4228259887)) (node (lf 21475344432) (lf 3252619) (lf 21475344432) (lf 21475344432)) (lf 123709890928797)) (node (node (lf 121506840682651) (lf 3080313) (lf 121506840682651) (lf 121506840682651)) (node (lf 3959873587) (lf 3506487) (lf 3959873587) (lf 3959873587)) (node (lf 15906513101) (lf 3383707) (lf 15906513101) (lf 15906513101)) (lf 17114603743)))))
set_option maxRecDepth 65536 in
private def p995638 : Prog := (q (q (q (q (q (q (q (q (w 0xe9602780a70229 0x41a1d3c3790685 0xc921d4c0fb008e 0xeb618983ab86fe) (w 0x18a1d7c37906ed 0x92c15243b180b6 0x9c01580368767 0xeac168402782f6)) (q (w 0xa9c12f811c8057 0xb1c164838305fe 0x5ea01bc329065a 0xb1e0fe81f983f2) (w 0xb7a168c37f06f9 0xdfc1b042df86a6 0xb5a1bec27b06fa 0xc2a16bc2f706ce))) (q (q (w 0xd6c13042f786f2 0xdc4172430b859a 0xd341ac832a86b7 0xede1bc831c876b) (w 0xc7a1dcc33d0675 0x55c153431f86ce 0xeee1578298854f 0xd521dec0fb0211)) (q (w 0xdaa1aac34706fe 0xb2619d827b0592 0xbaa026c04d000d 0xd8a161c0cb0586) (w 0xa62175c2f506f2 0xcf417d42f5829e 0x68c08482fb8642 0xbec0d1410981f6)))) (q (q (q (w 0xc341b3836485f7 0xc860af830d84f2 0x68c19dc3b706c5 0xdfc1a343bf84f6) (w 0xf0e0f282f48783 0x9da1e2c18102f5 0xd9c1bd433b8676 0x13602a804c878f)) (q (w 0xdda1e4c0e702c1 0xb8a1bbc15d05ee 0x8406582cf06de 0xb3e1b383288043) (w 0xd9c18a43298706 0x3420b9c173066e 0x6ca0a4c149029a 0x3ec08d414d83e6))) (q (q (w 0x23c098815a866f 0xc740cf408f8126 0xcf4196415b858a 0xcda17fc2ff065b) (w 0xdd414843cb82ae 0xdde1bb829086eb 0x47a1e6c18d0411 0x2541c5411f85fe)) (q (w 0xcf418c42ff8712 0xb5616582d48633 0xa440d3831f06f5 0xcf618e81a0863f) (w 0x67a1bdc01d02e1 0xb2c18041cd839a 0x5ce0b982088603 0xbf21dec0470779))))) (q (q (q (q (w 0x63c0b942cb8596 0x56e0ad833485fb 0x32a1e7c18d02d5 0x51c06842e785ce) (w 0xc640b5414b8296 0xc5e1ac831687a3 0xb1619a82c50679 0x6d2169c3b705a5)) (q (w 0xae02d83b10056 0x3ec08fc11f0369 0xc6c0cf433d80b6 0x16c0da8325059a) (w 0x6841698062859b 0xf4e0a0815c8763 0x1a17bc2f70639 0x55c1bb40138026))) (q (q (w 0xd6c198431d850a 0x97c14843318196 0xb861bf82e086b7 0x7cc1eac285054d) (w 0xf6602381a287af 0xd0e1bc83430439 0xd021edc0450055 0x74c18f434186fe)) (q (w 0x68218fc1430092 0x74e02281a183a6 0xd5a1bfc3670705 0xdfc1a5435786ce) (w 0xd361ac834c8697 0xd12170c2e1068d 0xd5c18a434586b2 0x6c0c8817504aa)))) (q (q (q (w 0xa441e383648323 0xd8212ac28504ee 0xd0419243158756 0x682192c1b50442) (w 0xc4418741a18676 0x2e005808c861f 0x6421a0c1dd0359 0xb8c065419181e2)) (q (w 0xb9617280ca85c7 0x402065c2e90195 0xbcc08042e985e2 0x406177810085e3) (w 0xa2a130c35d04c1 0xde4130428b86e6 0xb6618882d884c3 0xb92171c36f05c5))) (q (q (w 0xdc408042e586e2 0xba61af82e88203 0xb6a065c3530195 0x401342db860e) (w 0x9e1d3821e8003 0x44210fc2eb020d 0x3c08642eb8152 0x19c16981a6801f)) (q (w 0xb4e0e78045021b 0x5ce0c6801d02e5 0x1ac01fc05d007d 0xb14103404b8096) (w 0x514065830280bb 0xb16057822a828b 0x8a202ac0550359 0x8c01d42ef8496)))))) (q (q (q (q (q (w 0x46e12f811a85e7 0xa4212fc0ff04c1 0x3841524287850e 0x10403340e181be) (w 0x37408d80e08523 0xb8c17640e181be 0xa9606c823e8237 0xdac181c31906f5)) (q (w 0xba4173430784fe 0x482096c12d05cf 0xa4a06ec0df01ba 0x4d414340df81aa) (w 0xa1e1a28368826b 0xa9615282c306a1 0x37a0bac18f02e9 0xc641b540d981b2))) (q (q (w 0x6bc0c081ee81bf 0x9f41a6836885d3 0x91612282968623 0xe7a1a3c2ad0531) (w 0xb8405d4353860e 0x7bc04a80348177 0xb60bc802d032e 0x25606881490489)) (q (w 0x6ba0a4c26706a5 0xdda0bcc1ad078a 0x1720f7c1d10282 0x9160e7805d808a) (w 0xe8a170c1bd0359 0x2ec11543538406 0x3c0874357815e 0x5260a48394801f)))) (q (q (q (w 0x81a0bac01902e9 0x67c1c942c98592 0x9fc1b183b706b3 0x81413582be86bb) (w 0x46e08d80f486bf 0x9da1b2c2610701 0xed4114427786c2 0x4fc06c816086cf)) (q (w 0x4fe02d81b481b3 0x5b41b4c0190711 0x1920b6c18b0336 0x26e04d836f86d2) (w 0xc5609f831504f5 0xe8a1b8c047077d 0x440d6437382ae 0xbac0b343778356))) (q (q (w 0x741c640038006 0xbae091816780ca 0xde610a82b306e5 0x69a1bdc1a30725) (w 0xda0d3c045039e 0xaac1d181f302ae 0xe321bfc13f00b6 0x8bc11b839b058a)) (q (w 0xc5c0b5818d073a 0xf6c1c5422f869a 0x4a1dac06f0703 0x48c0d881110006) (w 0x2bc1c7838d009a 0xc0408e812101f6 0xe4c02d813f065e 0x7140bb8157076a))))) (q (q (q (q (w 0x98c13283a30736 0xe1c88267072a 0x732090c24f0551 0xc2c13b41778676) (w 0xf40088056849f 0x460e281ad0356 0x6ec02bc3150729 0x4603780108357)) (q (w 0xdac154c319079d 0xa2a1dac27b0677 0x55c0a980d30196 0x574082816102aa) (w 0x3ec165830f0272 0x34e1b9815c8197 0xa6c14a8133055a 0x90410e83988517))) (q (q (w 0xc3414543738476 0xd8c1d383728517 0xf16145830d84f6 0x7141e3c3b5073a) (w 0xd0c1b143dd8742 0xf7e1cc834384f6 0x71415d830d0529 0x4cc15780d287c3)) (q (w 0x6ca1f1c29b052a 0x9ac199839503ea 0x54c07583a30586 0x5740b0815502ae) (w 0x62c0b540eb8266 0x104054811283eb 0xe4c1b881a3071e 0x9ec1b183b70376)))) (q (q (q (w 0xb0c04c82128587 0xe2418a839503ea 0xc8407780f3071a 0x3ac1dd83a302ae) (w 0xf8c11d83430732 0xdac18783ab0632 0x71c13d836d06c2 0xe5c1f0839d038a)) (q (w 0xe7c1c883a107ba 0x8f41a140eb8006 0x6ac02a801081df 0xd8c1db81d30726) (w 0x3ac1c881c504f6 0x1bc1c58003073e 0x82008c073000e 0x5740b081550066))) (q (q (w 0x82403d813501b2 0x1bc1c581d10282 0xc3c16c83af0772 0x9ec1b6836306d6) (w 0xe7c0758011072e 0xe03483910006 0xab4008c3b50739 0xab409080948043)) (q (w 0x15619d839c8067 0x9ea039c2210731 0x4ac12f409586da 0x3ae1e7839c81b3) (w 0x3ec09d830b06e9 0x48606f827a81e7 0x5ea095c01702e1 0x37c0b841938326))))))) (q (q (q (q (q (q (w 0x5f40c940df84f6 0x9f4143822082fb 0xa1e13583a284bf 0x64a161c06b0715) (w 0x14400343338332 0x6841c94051807a 0x6861c58041009a 0xcee0ae8157050d)) (q (w 0x9ec1a1c36d061e 0xc541ca838b0282 0x6c4043811286eb 0x521eec0ab02ca) (w 0xc6408980830256 0x56055827b06d6 0x62c00c80350711 0x52c018816b02e2))) (q (q (w 0x340b1808d02f6 0xdac18c80150012 0xe5c04b81cb04f6 0xf741c9835902ee) (w 0xd8c03583b7000e 0x1a006c37504f6 0x3401e8015809e 0x8d4112400d86ea)) (q (w 0xc1c1ce823b071a 0x72c1cb83cd0526 0x27c0d781b10376 0xee4003810502ca) (w 0xdac03582cb075e 0x14413d836d06c6 0x3ec09d83710726 0xe541ba800d071e)))) (q (q (q (w 0xa14143400d862a 0x9e41b182610063 0xe541c7808381f6 0xda2046c391062a) (w 0x2140048171005a 0x6bc0bc81df03d2 0xe64077839d035a 0xdac18c8003001a)) (q (w 0x4ae1c883a104f6 0x7ec04b816d0425 0xd640bb81cb072e 0xc541ca812b0726) (w 0x341cc80ef073a 0xc641b183b70006 0xe441d0827b06d6 0xad414780d28257))) (q (q (w 0xd640e58217043a 0x6ac0fd809702da 0x3bc1ce8315072a 0xe9c1db836d061e) (w 0x9ec1b5831906c6 0x5c07c82f281a7 0x63c0b8838905fe 0x5241c6816b0316)) (q (w 0x1dc09580d3072e 0xe64077839d062a 0xdac18c8003001a 0x361c883a104f6) (w 0x34e1c581410675 0x9ec1b6830f001a 0xe841c88315072a 0x1ac18780d2801b))))) (q (q (q (q (w 0xc541ca827b06da 0xe841c8800d000e 0xf400a81a0801b 0x361d0808d001a) (w 0x56054825f0731 0x23618a826b0729 0x6ec1c98045077d 0x92c188822881a7)) (q (w 0xe54077c26f0736 0x90c0c9412b862a 0x58e15d82950422 0x58c0e581dd06b9) (w 0xe7402b81fb01a6 0xe4404683a30256 0xc006806b0716 0x49c04f8014811b))) (q (q (w 0x574099810f0226 0xcc02a401584ea 0x5440ab83a306a6 0xe541b6830f002a) (w 0x1c41c8831504f6 0xf4006808d072e 0x98406582c2802b 0x3ec13d836d06c6)) (q (w 0xa341c88015071e 0x6ac1bb4015801a 0x49a019c00703ba 0x1560878113014e) (w 0x104022838b029e 0xe3c1b183b70346 0xe4c13a837104f6 0x1c00683910066)))) (q (q (q (w 0xd1c0754033802a 0xd640e5836b0632 0x69c1c5814f033a 0xe3c13d8363076e) (w 0x3540a2407186e2 0x574070808d81b2 0xe8c0ab8321028b 0xb440d3807102c7)) (q (w 0xd841878301076e 0xdc413d836d06c6 0x7ac1e34071851a 0x13402a416d8716) (w 0x4e4021821e80ab 0x1541c780fb04f6 0xc03b8075025e 0xe5c038839304ea))) (q (q (w 0xe4400a80070066 0x1c41c9816d001a 0xe440068033072e 0x5340f98036801b) (w 0x99c1ca401580b6 0xe8c0ab80150067 0x5fc0bd403784c6 0x1c610a821b03fa)) (q (w 0x1c0e081dd06ed 0x5b401b839682db 0x69417b815c806f 0xb4a024c0490272) (w 0x3c091838d003a 0xe8c0ab8049071e 0x1d413181cf025e 0x540a441398716)))))) (q (q (q (q (q (w 0x53c0078123071a 0x8a4059401582ae 0x11c1de810d0172 0x38415082e505ba) (w 0xcdc1448207026e 0xc2c19a815d02be 0xc0416583c105a2 0xc8c18d83b7061e)) (q (w 0xe3c07d8157033e 0xe8a00ac139002a 0x5600a80b384c6 0xa74193823b004d) (w 0xe640a4837f027e 0x48c04f80ab071a 0x53c007804f0226 0x30414080be804f))) (q (q (w 0x2b405c80e7071a 0xe8c0ab83cb02be 0x5c09982990556 0xb5416580670752) (w 0xc8c04f830f0602 0xe3c02381a30212 0x4e400a81cb004e 0xe7c01b8393000e)) (q (w 0x561c88003001a 0xe3c02382fb0751 0x4cc0978075029e 0x1040058112804f) (w 0x47407d81a3071e 0xcbc1938301076e 0x6fc1ca805b027e 0xe8c0ab809700e2)))) (q (q (q (w 0xae40f283bb053a 0x1141d8400b804e 0x13e0df839500b6 0x3c09181910719) (w 0xe741c48049071e 0x55c10c817d032a 0x3e0e5804f03fa 0xe2402280190219)) (q (w 0x8ec0bd800f0132 0xa6414b81cb03c2 0x2c1c582630746 0x541cb82b9004e) (w 0xc1c880370726 0x2e003800d073e 0xbf2007c2b90785 0x1741c540158032))) (q (q (w 0x79c0f683970726 0x2ca013c1cb03c2 0xb5c03c403782ae 0xbac0874049820e) (w 0xc0408e80fb071e 0x4fc197805b05aa 0x99c1ca803d006e 0xc3c01b815c807b)) (q (w 0xe5409f832f0266 0xe44005803d04ce 0x122005c00d073e 0xde07d81430086) (w 0xba201ec181035d 0x6b2021c2e1037a 0xf24062403d807a 0x8bc175801d071a))))) (q (q (q (q (w 0xcac0568065002e 0xcbc02d82d5061e 0x1340218395027e 0x7440348037071e) (w 0x1261c583970742 0x16c024835b023d 0xe5409f8327075e 0xdc1c7804d0086)) (q (w 0xe841c5839703a2 0xe2c1d0814100d2 0xbe41a28220806f 0xea021c13b020a) (w 0xf340c5839d01f2 0xee00a83890412 0x4d40aa823d0235 0xebc0ae81610526))) (q (q (w 0xec19f8335061e 0x49405b80430146 0xe4408180fb0276 0xb41ce4049802a) (w 0xe3c091838d02e6 0x2403f80850092 0x5941cc803d02f6 0x6b40e580150712)) (q (w 0xdc02881af0742 0xe7c1c880030016 0x561cb8007001a 0x584073822f018d) (w 0xec19f8339061e 0x4ec02180a1071a 0x5408a838f01f6 0x59400480130732)))) (q (q (q (w 0x72c043808500fe 0x1c02881ad035e 0xe7c00580370742 0xe5c1c88003001a) (w 0x27c07380c08013 0xcf40828161015a 0xb2c18780fb0276 0xcbc16a8065002e)) (q (w 0x52a009c05b027e 0xe9406180c701ca 0xe3a00ac2eb014e 0x741c680150026) (w 0xb541178065002e 0x16c09f832f0656 0x1c00481bd072a 0x2c01b83970742))) (q (q (w 0xe44001800d073e 0xc1c8803700d6 0x26005800d073e 0xe540068267073d) (w 0xe6c12482288027 0xb60a680b2802b 0x4c0e6831b0756 0xe7c1cb80090726)) (q (w 0x2600583a1001a 0x6cc196838707a9 0xd941ea4013872a 0x7c40ff83a3050a) (w 0xd2c114403781f6 0xe6a01dc24b0766 0xa1401d804384ca 0xdc1c740498742)))))))) (q (q (q (q (q (q (q (w 0xb14181834e806f 0xf52027c237071a 0xda028c34d070a 0x144162838d0246) (w 0x6fc009403783e2 0xaf402780370506 0x85a009c04303e2 0xd641c581cb0136)) (q (w 0xc9c16a83b703a6 0xe4c02d813f065e 0xde0df81c1072a 0x72c1c581410639) (w 0xaf410c821100fe 0xaf41998013006e 0xde0ab80488027 0x16c12583670369))) (q (q (w 0x99c13283950736 0xde01b839c8093 0xe8400180090026 0xe44006839f0016) (w 0x2602d81b68007 0xe0c16781fb072a 0xe52005c3a107aa 0xcb409f401383f6)) (q (w 0x2ca028c2c5069e 0xe006839f0006 0xe240cd80990431 0x89c1ab823901da) (w 0x5a40dc400d816e 0x1760f0817b00be 0x19e04f80a900e5 0x4fa035c1570075)))) (q (q (q (w 0x72c1ac4071875a 0xadc1ea83a080e7 0xcb418b838701d6 0x1e60f9814d0656) (w 0xe740c6807102d5 0x1c603c83a30562 0xe841ce828500d5 0xacc15c82bd0746)) (q (w 0x2a4192839880d7 0x68c0208111013e 0xb141c6812300b6 0xf641c7832b069a) (w 0xe4c09f8327076e 0x1fe1cb80798382 0xa0c14c810b0681 0x3c1c0408583ba))) (q (q (w 0x21e04c836e801f 0xc5c04381f50431 0x4fc197832b05aa 0x76c0bd805b03fa) (w 0x72c0e282cd0726 0x26e1cb806b00fe 0xc5c04381f50435 0x4fc197832b05aa)) (q (w 0xe5c035809b00b6 0x1ae1ca839b00fe 0x3e00780850725 0x9941c8826700d5) (w 0xe7407c825a80d7 0x63c0c682490712 0x1fe0b582290316 0xcac18b834d045e))))) (q (q (q (q (w 0xe54028838d027e 0x9941cd839104ce 0xf5c1d1405180d6 0xe840a683290562) (w 0x21615882b70746 0xe54035807100a1 0xe7a028c39104ce 0x1ae1c88051062a)) (q (w 0x57c0ae80dd0119 0xcc2038c301061e 0xb2403d81f701ae 0xe840e8814102c2) (w 0x24c1ce82ff055a 0xd4c02f8029076a 0x54c0ab81550746 0x1ee1c4839502a2))) (q (q (w 0xbb41b582a901e9 0x35407f82e304f6 0x57c0ae811d01ba 0x194183801900f6) (w 0xc3c18082d505b2 0xe44035800300d2 0xe7c04a8051073e 0x841d0406980a2)) (q (w 0x58c028839f02ee 0xc041db82d1034e 0xdb41b18361061e 0xe7c0bb837104f6) (w 0xa2a010c39100a2 0x7ac1e2407b86e6 0x95c0c4408d8716 0x2740d481970446)))) (q (q (q (w 0x5a4017808f0372 0x79c03a817b019e 0x164120828b038a 0xe4c160808d00ee) (w 0x81414f82bf0042 0xe7c035839500d2 0xc002839100a2 0x364152821c80d3)) (q (w 0xb440ae80e1027a 0xd841878301074e 0x9ec190836d06c6 0x94404680690732) (w 0x55c15f82c1051a 0x1441cf8205053e 0xa1c01083930722 0xa2a010c06b072a))) (q (q (w 0xa2a034c24303ce 0xe4c122838b03da 0xafc160824300d2 0x71c100820302f6) (w 0x1441cf802103e2 0x1ac1ca82050722 0x1a607d824e8043 0x20e18a80830729)) (q (w 0x2360f883d506a5 0x44c09380bd00fd 0x4cc1c58053021e 0x55c142815d03de) (w 0x9ac13783a30736 0xc541ca81770726 0xd841e0836d061e 0xe3c13d836b0632)))))) (q (q (q (q (q (w 0x1441cf80210106 0xa9a041c3a10722 0x56c1c9408f86fa 0x2560e581eb040e) (w 0x8040d8818302f5 0xe3c04083710726 0x25417a8299052a 0xa62040c1c703e2)) (q (w 0x804097817b004e 0x7c40e3808100ea 0x65c0004027800a 0xe341ce801f01f2) (w 0x24c04e8307076a 0x17c0668131005e 0x7140c2807502f6 0x8140028299052e))) (q (q (w 0xa5418680108003 0x4bc03a81c5003f 0x20c01380050002 0xc028839f0042) (w 0xbd41db80728003 0xdc413d838f06c6 0x7ac00f40278726 0xe7c0108001004e)) (q (w 0xe7c02b808300a2 0x24a000c39100a2 0x5ec02f8131005e 0x17410581e100ea) (w 0x7e00281fb038a 0x8ec0bd824707bd 0x34c0dc829b02d2 0xe2c03a805f025e)))) (q (q (q (w 0x1600f800503f6 0xe8c1f0812b0739 0x1c2002c00504d6 0xe8c0ab817100c2) (w 0xedc18c83bb0346 0xdb41b1836b029e 0xe4c1b8827b071e 0x79403b828d0376)) (q (w 0xe7c0358395000a 0xe5c1c8800300a2 0x5140af401f8002 0xc04168802182ae) (w 0xdb41b18361061e 0xe72013c37104f6 0xabc15d83a301de 0xa62017c395072e))) (q (q (w 0xbc0f2821500fa 0x1ac1ca8005003e 0x1441cf8001072e 0xe5c0fd83910006) (w 0x1603583950002 0xc3c03783d30715 0xe8c0ab827b06da 0xe8418a839504d6)) (q (w 0x21c109401f873e 0x8ac0ed818b0232 0xe6c0bd826102d6 0xe8c1378169050a) (w 0x7ec0dd826b0372 0x3dc068402f80be 0xa401a8039004a 0x5c400b80190712))))) (q (q (q (q (w 0xc64183838d03ea 0x9604b827b06d6 0xe4c0e9838b00da 0xedc1e08319005e) (w 0xd8c1b0836b05aa 0xc541ca827b06da 0xe7c00283a1003e 0xe5c1c8800300a2)) (q (w 0x77c1ac40018002 0x9c1c940038396 0xe541dd81bb0746 0xe441d08315029e) (w 0x164048400580ee 0x640ae806502a2 0x9400380230712 0x4cc0a3808d0096))) (q (q (w 0xb4404b808b0112 0xdb41b0830f05aa 0x1418a827b072a 0xdea002c3910002) (w 0xedc002804100a6 0x9ec1b88363071e 0x161c881ab0726 0x141b183b70005)) (q (w 0x34c0e1400584f6 0x9d4002838b0356 0xa440d640058722 0x6413d836d05aa) (w 0x7e1c980990712 0xe841d18285011d 0x86c0f882bb056a 0x4840fa40238426)))) (q (q (q (w 0x25c1c540238046 0xedc0d18045004b 0x14011827b06c6 0xe44011801f0722) (w 0xc441624005800a 0xa1a00fc39b071a 0xc1c5814104aa 0xd841d5813f072a)) (q (w 0xedc1ac81dd0742 0x140e5827d06c6 0x8d400f40038722 0x4ac1d14005845a) (w 0xeac09f839504d6 0xc1ce827f06c2 0xa1407940038722 0x72c0ed8358803f))) (q (q (w 0x9e1ed80248047 0xe4c03180410079 0xedc011821b004e 0x16c197832705aa) (w 0x260f880130012 0xacc15c800b0745 0x84a004c1f10012 0x10a005c1e3012e)) (q (w 0x57418482d10766 0xa14005838b0282 0xe8c1d0839d02ae 0x2415982b9057a) (w 0x2e1c88003073e 0xc6c1d5813f0065 0xe4c1c58045034a 0x8440e581db03c6))))))) (q (q (q (q (q (q (w 0xe7c1c880090016 0x2cc1cf40098006 0xe7c1c880490006 0x74006400b8006) (w 0x504012400d8466 0xe5400783a1063a 0x3413182670746 0xe8a006c123071a)) (q (w 0x77413183a1003e 0xac019400f8396 0xe7c0078393008e 0x341c8838f0006) (w 0xb1c10882190396 0x2c1ce82650736 0xe44001839f0012 0x2402782828013))) (q (q (w 0x2c1ce82650736 0x26001839f0722 0xe84142803b0739 0xaf401b83a28017) (w 0xe4400482b30572 0x10a004c003073e 0x5bc18983c1058a 0x5ec0ca83890036)) (q (w 0xedc0e9400d8316 0xe4c1c582c50692 0x7241cd81d503b2 0xe7c000839104ca) (w 0xe7c1c8800d0006 0x94a006c0090006 0x3c412582c506aa 0xccc0ca839d0712)))) (q (q (q (w 0xa540e4823b02f6 0xae40c580010722 0x2ea007c003073e 0xe2407882c50036) (w 0x5ec1998195073a 0xe6c057800f03ae 0xe8413182650746 0xc1cf8391001a)) (q (w 0x61c0fc400d8012 0x36004800d001f 0x92c11483d1069d 0x9941cd82630746) (w 0xe7c004818b0027 0xa1418f401b8006 0xe841c9838b071e 0x75c0ea81d90246))) (q (q (w 0xccc11b81c90506 0x24000801b073a 0x98c1d1800d071a 0x2a006c003073e) (w 0xaf4106820f06f2 0x241c8800d0572 0x9941cd82630746 0x240078003073e)) (q (w 0xc009839e8017 0x2c0cc839d0316 0x1e402140098012 0x241c881bf072a) (w 0xe5a001c003073e 0x2618b8003079e 0xcac133802d0729 0x2600183970012))))) (q (q (q (q (w 0x214132807f0735 0xd3418b8009073a 0xe5c09f832b045e 0xb540b383910006) (w 0xe4409f805b065e 0xdc41cf40098066 0xd1c1d1400b8012 0xe2c01081cb029e)) (q (w 0xedc16881a706b2 0xd8c1b0830f0602 0xe840ce827b06da 0xc1cb839102ee) (w 0x2c1c78009073e 0x36183838c8017 0x15413d81330685 0xe7c1c8800b0726))) (q (q (w 0xfc003400f8012 0xe4c000804d001e 0x19c00640018016 0xd8c1d38009073e) (w 0x9641188014800f 0x8fc146835f04ba 0x29407c82db06a2 0x8ec0c5838901b6)) (q (w 0x8740b581750442 0x2400183970732 0xd8c1d3810304a2 0x3e05b836b0632) (w 0x2b405a822b0735 0x5c1c480f90182 0x3c00280df02ea 0xe5c004839f0722)))) (q (q (q (w 0xc641e080010006 0xe7c006800706d6 0x241cf827b0012 0x15c004839f04ee) (w 0x6004839f0722 0x32c1c581eb00f5 0x2c1c980310742 0xe9c18a839500d2)) (q (w 0xe3c13d836d06c6 0xe44004839f0002 0xe7c00183970022 0x9cc1ca40018012) (w 0xe00082a30366 0x57407e81370235 0xc00c826102be 0x5c417782a1049a))) (q (q (w 0x9c41d1839b0452 0xc3c1b1800104da 0xdac18c83ab06da 0x9ec1b083c1060e) (w 0x9ec1b083ab0366 0x9b41d14005872a 0xb9a003c0010542 0x45c096815d0252)) (q (w 0xc0ac40098002 0xc1405880e902be 0x324178810105be 0x38c00081170012) (w 0x8a4115800704c2 0xc3c1d583c10366 0x9ec1b6836306c2 0xe6a001c005072a)))))) (w 0xe000800304e2 0xe00182730001 0xe7a000c2690001 0x10006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok995638 : (runProg 5 (evenMask 217) (s995638,get4 s995638 0) p995638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h58 h59 h64 h79 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s995638 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u79 Z2426 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z703,Z3096,Z703,Z703⟩,⟨(R (R Z1256 u9 9) u17 17),Z3579,(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩,⟨(R u101 Z1936 101),Z3882,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,⟨Z898,Z3225,Z898,Z898⟩,⟨(R (R Z1366 u28 28) u59 59),Z3713,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R u33 Z4099 33),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z459,Z2790,Z459,Z459⟩,⟨Z1038,(R Z3315 u96 96),Z1038,Z1038⟩,⟨(R u32 Z1516 32),Z3775,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2261⟩,⟨⟨(R u12 Z567 12),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u21 Z1133 21),Z3508,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3858,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,Z2369⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z719,(R u57 Z3118 57),Z719,Z719⟩,⟨(R (R Z1312 u28 28) u58 58),Z3614,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2009,(R u33 Z3904 33),Z2009,Z2009⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z924,(R Z3261 u125 125),Z924,Z924⟩,⟨(R u21 Z1452 21),Z3719,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z2154⟩,⟨⟨Z478,Z2806,Z478,Z478⟩,⟨(R u21 Z1046 21),Z3337,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1533,Z3786,Z1533,Z1533⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z618,(R u123 (R u121 Z3029 121) 123),Z618,Z618⟩,⟨(R u32 Z1193 32),Z3522,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1809,Z3862,Z1809,Z1809⟩,Z2373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2482,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z773 79),(R (R Z3181 u58 58) u64 64),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3620,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u36 Z2030 36),(R u33 Z4051 33),(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩,⟨⟨(R u79 Z346 79),Z2680,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z957 u3 3) u17 17),Z3295,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u85 Z1487 85),Z3752,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z503,Z2859,Z503,Z503⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3432,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1553,Z3817,Z1553,Z1553⟩,Z2345⟩,⟨⟨(R u79 Z656 79),(R u123 (R u121 Z3040 121) 123),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1201,Z3557,Z1201,Z1201⟩,⟨(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52),Z3868,(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52),(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52)⟩,Z2382⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z2486,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z812 79),(R (R Z3207 u122 122) u125 125),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1355,Z3658,Z1355,Z1355⟩,⟨Z2051,(R u33 Z4087 33),Z2051,Z2051⟩⟩,⟨⟨Z404,(R Z2696 u100 100),Z404,Z404⟩,⟨Z992,Z3302,Z992,Z992⟩,⟨(R u32 Z1512 32),Z3761,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R Z2218 u105 105)⟩,⟨⟨Z512,Z2909,Z512,Z512⟩,⟨(R u21 Z1080 21),Z3458,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1579 u15 15),Z3830,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2359⟩,⟨⟨(R Z694 u16 16),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1227,Z3568,Z1227,Z1227⟩,⟨(R u101 Z1895 101),Z3875,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u79 Z2412 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u79 Z2427 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,(R Z3104 u122 122),Z705,Z705⟩,⟨Z1288,Z3602,Z1288,Z1288⟩,⟨(R u101 Z1937 101),Z3883,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z284,(R (R Z2588 u113 113) u122 122),Z284,Z284⟩,⟨Z901,Z3231,Z901,Z901⟩,⟨Z1435,Z3715,Z1435,Z1435⟩,⟨(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R u33 Z4101 33),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u12 Z471 12),Z2793,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1039,Z3328,Z1039,Z1039⟩,⟨Z1519,Z3776,Z1519,Z1519⟩,(R (R Z2273 u76 76) u100 100)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u123 (R u121 Z3026 121) 123),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1142 21),Z3517,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1757,Z3859,Z1757,Z1757⟩,Z2370⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2474,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z720,(R (R Z3129 u45 45) u53 53),Z720,Z720⟩,⟨Z1326,Z3615,Z1326,Z1326⟩,⟨Z2011,(R u33 Z3947 33),Z2011,Z2011⟩⟩,⟨⟨Z333,(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),Z333,Z333⟩,⟨Z929,Z3291,Z929,Z929⟩,⟨(R u21 Z1456 21),Z3721,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z491,Z2811,Z491,Z491⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3339,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1543,Z3787,Z1543,Z1543⟩,Z2329⟩,⟨⟨(R u79 Z645 79),(R u123 (R u121 Z3037 121) 123),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1197 32),Z3525,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52),Z3863,(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52),(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52)⟩,Z2374⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2483,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z775 79),(R (R Z3184 u58 58) u64 64),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3652,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2045,(R u33 Z4081 33),Z2045,Z2045⟩⟩,⟨⟨Z369,Z2684,Z369,Z369⟩,⟨(R (R Z959 u3 3) u17 17),Z3296,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1500,Z3757,Z1500,Z1500⟩,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59)⟩,⟨⟨Z504,(R Z2882 u52 52),Z504,Z504⟩,⟨(R u21 Z1077 21),Z3433,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 Z1554 32),Z3823,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2348⟩,⟨⟨(R u79 Z657 79),(R u123 (R u121 Z3041 121) 123),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1202 32),Z3559,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),Z3870,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52)⟩,Z2388⟩⟩,⟨⟨⟨(R u36 Z160 36),Z2487,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z818,(R (R Z3209 u122 122) u125 125),Z818,Z818⟩,⟨(R (R Z1363 u28 28) u59 59),Z3707,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z2057,(R u33 Z4089 33),Z2057,Z2057⟩⟩,⟨⟨Z405,Z2753,Z405,Z405⟩,⟨(R (R Z1014 u28 28) u52 52),Z3304,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u32 Z1513 32),Z3762,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2250⟩,⟨⟨(R u12 Z522 12),Z2910,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u21 Z1083 21),Z3496,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1601 u96 96),Z3833,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2366⟩,⟨⟨(R Z695 u16 16),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u57 Z1239 57),Z3569,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3876,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,(R u79 Z2415 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2435,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z706,(R u57 Z3106 57),Z706,Z706⟩,⟨(R (R Z1310 u28 28) u58 58),Z3608,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1939 101),Z3884,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z287,(R Z2593 u122 122),Z287,Z287⟩,⟨(R (R Z904 u2 2) u17 17),(R (R Z3233 u59 59) u64 64),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3716,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,(R (R (R Z2142 u34 34) u41 41) u58 58)⟩,⟨⟨(R u12 Z472 12),Z2794,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1040,Z3331,Z1040,Z1040⟩,⟨Z1525,Z3780,Z1525,Z1525⟩,(R u101 Z2311 101)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u123 (R u121 Z3027 121) 123),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1156 85),Z3519,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1758,Z3860,Z1758,Z1758⟩,Z2371⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2475,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z723,Z3158,Z723,Z723⟩,⟨(R (R Z1336 u89 89) u122 122),Z3616,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u36 Z2028 36),(R u33 Z4020 33),(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨(R u79 Z335 79),Z2674,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z936,Z3292,Z936,Z936⟩,⟨(R u21 Z1458 21),Z3722,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z495,Z2824,Z495,Z495⟩,⟨(R u85 Z1062 85),Z3341,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1544,Z3789,Z1544,Z1544⟩,Z2341⟩,⟨⟨(R u79 Z647 79),(R u123 (R u121 Z3038 121) 123),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1199 32),Z3545,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44),Z3864,(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44),(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44)⟩,Z2375⟩⟩,⟨⟨⟨Z87,Z2484,Z87,Z87⟩,⟨(R u79 Z805 79),(R (R Z3205 u122 122) u125 125),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R Z1340 u122 122),Z3654,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2046,(R u33 Z4083 33),Z2046,Z2046⟩⟩,⟨⟨Z401,Z2686,Z401,Z401⟩,⟨Z972,Z3298,Z972,Z972⟩,⟨(R u32 Z1504 32),Z3759,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59)⟩,⟨⟨Z505,(R (R Z2885 u52 52) u64 64),Z505,Z505⟩,⟨(R u21 Z1078 21),Z3439,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u32 Z1558 32),Z3826,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2356⟩,⟨⟨(R Z669 u69 69),Z3052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1205,Z3564,Z1205,Z1205⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3873,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,(R (R (R Z2406 u15 15) u39 39) u45 45)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z829 u76 76) u96 96),(R Z3210 u122 122),(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3708,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2117,(R u33 Z4095 33),Z2117,Z2117⟩⟩,⟨⟨(R u65 Z437 65),Z2764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1030,Z3307,Z1030,Z1030⟩,⟨(R u32 Z1514 32),Z3763,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2252⟩,⟨⟨(R u79 Z551 79),Z2911,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1130 21),Z3500,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3835,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,Z2367⟩,⟨⟨Z700,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z700,Z700⟩,⟨(R u57 Z1242 57),Z3570,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1933 101),Z3880,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u79 Z2417 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z707,(R u57 Z3112 57),Z707,Z707⟩,⟨(R (R Z1311 u28 28) u58 58),Z3613,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1986 101),Z3885,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R Z298 u69 69),Z2594,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z923,(R (R Z3234 u59 59) u64 64),Z923,Z923⟩,⟨(R (R Z1445 u76 76) u96 96),Z3718,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R (R (R Z2143 u34 34) u44 44) u58 58)⟩,⟨⟨(R u12 Z475 12),Z2796,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1041,Z3333,Z1041,Z1041⟩,⟨Z1532,Z3784,Z1532,Z1532⟩,(R u101 Z2317 101)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u123 (R u121 Z3028 121) 123),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1182,Z3521,Z1182,Z1182⟩,⟨(R (R Z1761 u97 97) u100 100),Z3861,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2481,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z772 79),Z3178,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3619,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u36 Z2029 36),(R u33 Z4036 33),(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨(R u79 Z344 79),Z2678,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z945,Z3293,Z945,Z945⟩,⟨(R u85 Z1481 85),Z3724,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z502,Z2841,Z502,Z502⟩,⟨(R u85 Z1066 85),Z3372,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1545,Z3791,Z1545,Z1545⟩,Z2342⟩,⟨⟨(R u79 Z648 79),(R u123 (R u121 Z3039 121) 123),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1200 32),Z3555,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52),Z3866,(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52),(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52)⟩,Z2379⟩⟩,⟨⟨⟨Z141,Z2485,Z141,Z141⟩,⟨(R u79 Z807 79),(R (R Z3206 u122 122) u125 125),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1341,Z3656,Z1341,Z1341⟩,⟨Z2047,(R u33 Z4085 33),Z2047,Z2047⟩⟩,⟨⟨Z402,Z2691,Z402,Z402⟩,⟨Z989,Z3301,Z989,Z989⟩,⟨(R u32 Z1511 32),Z3760,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R (R (R Z2196 u35 35) u41 41) u59 59)⟩,⟨⟨(R Z506 u76 76),Z2890,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u21 Z1079 21),Z3454,(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R u32 Z1560 32),Z3828,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2358⟩,⟨⟨Z671,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z671,Z671⟩,⟨Z1214,Z3566,Z1214,Z1214⟩,⟨(R u101 Z1891 101),Z3874,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R (R Z2408 u15 15) u39 39) u45 45)⟩⟩,⟨⟨⟨Z173,(R (R (R Z2563 u49 49) u52 52) u58 58),Z173,Z173⟩,⟨Z883,Z3211,Z883,Z883⟩,⟨(R (R Z1365 u28 28) u59 59),Z3710,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R u33 Z4097 33),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z2777 u38 38) u53 53),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1036,(R Z3313 u96 96),Z1036,Z1036⟩,⟨(R u32 Z1515 32),Z3764,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2255⟩,⟨⟨(R u79 Z556 79),(R u57 Z2925 57),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u21 Z1131 21),Z3503,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3854,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,Z2368⟩,⟨⟨Z701,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z701,Z701⟩,⟨(R u57 Z1248 57),Z3578,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u101 Z1934 101),Z3881,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u79 Z2418 79)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p995638 ok995638)
