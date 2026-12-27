import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1499305) (lf 1612349146650951718) (lf 3309933)) (node (lf 918828892453707908) (lf 125907840311429) (lf 132507192058063) (lf 13423263816)) (node (lf 1286173) (lf 7449862223) (lf 1720444884832075838) (lf 1286173)) (node (lf 22542605918217) (lf 2056411) (lf 3309867) (lf 22542605918217))) (node (node (lf 10000343173) (lf 1548349) (lf 132506789388489) (lf 3187075)) (node (lf 7674638256168252833928) (lf 118210990497927) (lf 13577312605488510795824) (lf 16644751446)) (node (lf 999903581619568782) (lf 62127843434569) (lf 17249050873) (lf 999903581619568782)) (node (lf 11879686309) (lf 53332690034775) (lf 3178821) (lf 11879686309))) (node (node (lf 11208302727) (lf 1564855) (lf 68727060930661) (lf 12214992912)) (node (lf 12147957909) (lf 128107132035209) (lf 811091) (lf 12147957909)) (node (lf 10805813393) (lf 123709085556937) (lf 3350935) (lf 10805813393)) (node (lf 8781505959783715618958) (lf 140202699612375) (lf 3293515) (lf 8781505959783715618958))) (node (node (lf 40134926016521) (lf 581699) (lf 9298240007368016167116) (lf 139648178307096)) (node (lf 14429905047) (lf 7315529805) (lf 8523833435) (lf 14429905047)) (node (lf 125905424130181) (lf 14094467220) (lf 3391773) (lf 125905424130181)) (node (lf 3959857203) (lf 106993846205060452603936802) (lf 3514795) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 2039989) (lf 1071984270166999206) (lf 3285391)) (node (lf 11745239183) (lf 47834058006599) (lf 132507191861423) (lf 15436529766)) (node (lf 88521223397525) (lf 14966989007) (lf 1153061709118554302) (lf 88521223397525)) (node (lf 1333091880732491784) (lf 1843419) (lf 3391797) (lf 1333091880732491784))) (node (node (lf 11074117765) (lf 68723570810925) (lf 132506789159081) (lf 3416479)) (node (lf 12013723795) (lf 127008023044231) (lf 132507192107217) (lf 139653010145376)) (node (lf 18143888220177) (lf 62128917192781) (lf 17249018097) (lf 18143888220177)) (node (lf 15906349229) (lf 69825498701903) (lf 3227975) (lf 15906349229))) (node (node (lf 11208417415) (lf 2089151) (lf 68726792429645) (lf 138548129792016)) (node (lf 6641530511650192507012) (lf 1044945627757707400) (lf 2056419) (lf 6641530511650192507012)) (node (lf 811043) (lf 132506252353737) (lf 3383707) (lf 811043)) (node (lf 62125695672361) (lf 14967038159) (lf 3408215) (lf 62125695672361))) (node (node (lf 110512261111943) (lf 1728707) (lf 1957999) (lf 1491107)) (node (lf 1261025489527685140) (lf 15906513101) (lf 17114816731) (lf 1261025489527685140)) (node (lf 1368103) (lf 1540282755446358038) (lf 3211559) (lf 1368103)) (node (lf 6863008549520194945170) (lf 1603340847750594596) (lf 3391845) (lf 6863008549520194945170)))) (node (node (node (lf 1597587) (lf 2039961) (lf 136904835916005) (lf 3441009)) (node (lf 13892968591) (lf 56630687948871) (lf 8855513644349823500462) (lf 2031798)) (node (lf 10537312397) (lf 16040714439) (lf 141304359002353) (lf 10537312397)) (node (lf 1433773) (lf 1843405) (lf 3522869) (lf 1433773))) (node (node (lf 7231862348606289805445) (lf 12684992669) (lf 893035) (lf 3539325)) (node (lf 15944596496389) (lf 1646665) (lf 9445818464107210014896) (lf 16644882534)) (node (lf 1297089471455658000) (lf 62127843385361) (lf 3162371) (lf 1297089471455658000)) (node (lf 7449485359) (lf 140202833862875) (lf 3424585) (lf 7449485359))) (node (node (lf 1122313) (lf 17114325167) (lf 110016824868412175078228012) (lf 12215058456)) (node (lf 10268893331) (lf 1695949) (lf 1859763) (lf 10268893331)) (node (lf 1351717) (lf 6107619411) (lf 3375385) (lf 1351717)) (node (lf 16174686383) (lf 1843297) (lf 3539287) (lf 16174686383))) (node (node (lf 110512261177481) (lf 55530236715013) (lf 69826572574799) (lf 2031651)) (node (lf 10805780629) (lf 15906480269) (lf 68727732019261) (lf 10805780629)) (node (lf 10847144907794593103878) (lf 122060220809366) (lf 3375401) (lf 10847144907794593103878)) (node (lf 1387141674136125460) (lf 1062977070778040484) (lf 3539301) (lf 1387141674136125460)))) (node (node (node (lf 4630585349) (lf 4228341787) (lf 132506789404873) (lf 3539313)) (node (lf 7674566190327676371080) (lf 118211393167559) (lf 62129856946225) (lf 2031683)) (node (lf 10403111055) (lf 16040714383) (lf 17249067257) (lf 10403111055)) (node (lf 3288703013) (lf 1679517) (lf 3309887) (lf 3288703013))) (node (node (lf 4764803079) (lf 174826577149998) (lf 1941739) (lf 3441023)) (node (lf 10537312403) (lf 1477224663142154248) (lf 9445818463007429755056) (lf 16644964464)) (node (lf 1319065) (lf 114912858284177) (lf 3252619) (lf 1319065)) (node (lf 11745419407) (lf 15101321431) (lf 3162443) (lf 11745419407))) (node (node (lf 22541666164741) (lf 2105521) (lf 132507057627309) (lf 126454038577176)) (node (lf 14429642899) (lf 1794243) (lf 2056315) (lf 14429642899)) (node (lf 29140078338053) (lf 1728659) (lf 3490073) (lf 29140078338053)) (node (lf 132503030833297) (lf 193520556703776) (lf 3408225) (lf 132503030833297))) (node (node (lf 9887797121270329483268) (lf 15369576645) (lf 110620845065368920025317422) (lf 12215287860)) (node (lf 10537361555) (lf 7449747535) (lf 208915598770236) (lf 10537361555)) (node (lf 6715398561535624495238) (lf 6376087635) (lf 3522857) (lf 6715398561535624495238)) (node (lf 846776247694688404) (lf 1892455) (lf 3457383) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 1499289) (lf 128108608413863) (lf 3342701)) (node (lf 1171471) (lf 15369543813) (lf 132507192058031) (lf 14362787926)) (node (lf 10477894764999764770828) (lf 7449731087) (lf 1720444884831944766) (lf 10477894764999764770828)) (node (lf 1333091880732508196) (lf 1794203) (lf 3326251) (lf 1333091880732508196))) (node (node (lf 11074084997) (lf 33539064504349) (lf 136904835899593) (lf 3219847)) (node (lf 10134659219) (lf 127007083520135) (lf 13577312605488510795824) (lf 126458870415456)) (node (lf 999903581619536014) (lf 62128917192783) (lf 17249050865) (lf 999903581619536014)) (node (lf 11879686285) (lf 69825498701915) (lf 3227973) (lf 11879686285))) (node (node (lf 13355786375) (lf 17114325175) (lf 62129722662989) (lf 125353990062096)) (node (lf 10537312389) (lf 1044949476249747652) (lf 811059) (lf 10537312389)) (node (lf 10805780625) (lf 132505178579145) (lf 3416479) (lf 10805780625)) (node (lf 1450033) (lf 14967070935) (lf 3342667) (lf 1450033))) (node (node (lf 40134926082057) (lf 811075) (lf 8855504637150434525356) (lf 12215091228)) (node (lf 118209782145159) (lf 7315497029) (lf 8523833403) (lf 118209782145159)) (node (lf 125905692565637) (lf 1761367) (lf 3490077) (lf 125905692565637)) (node (lf 3557187603) (lf 15504023779) (lf 3539297) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 16711590041) (lf 1044962122311188646) (lf 3342703)) (node (lf 13892722831) (lf 56630151028807) (lf 140203773452495) (lf 1491051)) (node (lf 10537361557) (lf 16040730831) (lf 1153061709118423230) (lf 10537361557)) (node (lf 97318121808009) (lf 16980386011) (lf 3424565) (lf 97318121808009))) (node (node (lf 13221601413) (lf 68723570810909) (lf 136904835670185) (lf 3441021)) (node (lf 7748434236364146507923) (lf 7896134315035445444742) (lf 141303419363505) (lf 126459138850916)) (node (lf 53328528777241) (lf 53331750395921) (lf 17249018081) (lf 53328528777241)) (node (lf 15906218125) (lf 69825364451415) (lf 3342663) (lf 15906218125))) (node (node (lf 13355901063) (lf 12819325111) (lf 68726792429613) (lf 139647641436176)) (node (lf 1237015) (lf 1044949476249747592) (lf 2056403) (lf 1237015)) (node (lf 1351843) (lf 132505178546321) (lf 3244301) (lf 1351843)) (node (lf 62125695639569) (lf 17114587351) (lf 3424599) (lf 62125695639569))) (node (node (lf 110510650499205) (lf 1859779) (lf 69826572574823) (lf 1597603)) (node (lf 1261021641035644936) (lf 1679557) (lf 17114816699) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 1540278906820018198) (lf 3227943) (lf 56628003282983)) (node (lf 1482805) (lf 1603336999258325028) (lf 3424613) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 16711491737) (lf 128108608659657) (lf 3457393)) (node (lf 927837190414786694) (lf 56630687883271) (lf 9372026984762365821102) (lf 16912924796)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 17249067261) (lf 6936696433977169445004)) (node (lf 1925293) (lf 2072801) (lf 3211583) (lf 1925293))) (node (node (lf 1105927) (lf 16980091053) (lf 909419) (lf 3359103)) (node (lf 29139004497941) (lf 44535120453701) (lf 8892402629997261095088) (lf 16107044971)) (node (lf 10805813401) (lf 62128917192721) (lf 3187075) (lf 10805813401)) (node (lf 4228243495) (lf 15101321435) (lf 3457353) (lf 4228243495))) (node (node (lf 22541666164743) (lf 2105535) (lf 139104396091621) (lf 10201096216)) (node (lf 10268893319) (lf 1679555) (lf 1728691) (lf 10268893319)) (node (lf 29140078370853) (lf 5839151123) (lf 3408153) (lf 29140078370853)) (node (lf 132503030849681) (lf 193520556818512) (lf 3359067) (lf 132503030849681))) (node (node (lf 110512261243017) (lf 11953832472922519257092) (lf 69826572574767) (lf 2031779)) (node (lf 1269787) (lf 1695823) (lf 208915598884972) (lf 1269787)) (node (lf 100617059360903) (lf 118211594469526) (lf 3408169) (lf 100617059360903)) (node (lf 1387137825643986964) (lf 1044961022799544484) (lf 3359079) (lf 1387137825643986964)))) (node (node (node (lf 4630683653) (lf 8254906427) (lf 132506789404841) (lf 3391859)) (node (lf 7674638247921714299016) (lf 127007486189767) (lf 62129722499121) (lf 2031811)) (node (lf 855771900466610318) (lf 8781650092566125265038) (lf 17249067249) (lf 855771900466610318)) (node (lf 4094042157) (lf 2072733) (lf 3326271) (lf 4094042157))) (node (node (lf 2617434119) (lf 12819325111) (lf 1958123) (lf 3506559)) (node (lf 12147925139) (lf 1477224663142137864) (lf 1007715) (lf 16913465468)) (node (lf 1319057) (lf 132506252353743) (lf 3260675) (lf 1319057)) (node (lf 16040452263) (lf 140202833862863) (lf 3195211) (lf 16040452263))) (node (node (lf 40133852209157) (lf 2105505) (lf 139104127590605) (lf 10201423896)) (node (lf 118209782145171) (lf 1053962173398220994) (lf 8523849851) (lf 118209782145171)) (node (lf 55528894341157) (lf 14698602707) (lf 3522841) (lf 55528894341157)) (node (lf 11879653521) (lf 1153045214564843680) (lf 3440993) (lf 11879653521))) (node (node (lf 86321394720901) (lf 13490495621) (lf 110621361578709332567638062) (lf 16644472884)) (node (lf 12550643867) (lf 6375989319) (lf 1153060609606910140) (lf 12550643867)) (node (lf 8486322024707362447522) (lf 8255135771) (lf 3162411) (lf 8486322024707362447522)) (node (lf 12282388647) (lf 1612349146651181126) (lf 3506535) (lf 12282388647))))) (node (node (node (node (lf 1335429) (lf 2039991) (lf 127008828350631) (lf 3211631)) (node (lf 9731956871) (lf 8412634141899923931268) (lf 140203907735759) (lf 15033876576)) (node (lf 10478020867438799962132) (lf 100949364644900102929432590) (lf 1720444884026638398) (lf 10478020867438799962132)) (node (lf 1333088032240467976) (lf 16846151899) (lf 3178801) (lf 1333088032240467976))) (node (node (lf 13221568645) (lf 68723570860085) (lf 128108474212521) (lf 3375485)) (node (lf 10403094675) (lf 127008023109831) (lf 1657386792661942320) (lf 16644833376)) (node (lf 999903581216882830) (lf 53331750395977) (lf 17249050849) (lf 999903581216882830)) (node (lf 11611185293) (lf 53332690001999) (lf 3342661) (lf 11611185293))) (node (node (lf 11208351879) (lf 1564847) (lf 68727060930637) (lf 126453501706256)) (node (lf 12147990677) (lf 936859236700815496) (lf 679987) (lf 12147990677)) (node (lf 15100813457) (lf 123709085556881) (lf 3514795) (lf 15100813457)) (node (lf 26941189333009) (lf 17114587355) (lf 3359055) (lf 26941189333009))) (node (node (lf 110510650499207) (lf 1614019) (lf 9298240007368015970476) (lf 16644276252)) (node (lf 18143619768341) (lf 7315496973) (lf 17114833147) (lf 18143619768341)) (node (lf 125906229436549) (lf 52232641372183) (lf 3522845) (lf 125906229436549)) (node (lf 12550856883) (lf 1876069) (lf 3162467) (lf 12550856883)))) (node (node (node (lf 1597575) (lf 1384601) (lf 1071983720075411622) (lf 3375473)) (node (lf 11745222791) (lf 56630687899719) (lf 140203773452463) (lf 1925302)) (node (lf 103914386186381) (lf 14027448463) (lf 1153061708313116862) (lf 103914386186381)) (node (lf 11342749833) (lf 2072795) (lf 3473717) (lf 11342749833))) (node (node (lf 11074183301) (lf 12685107357) (lf 8855486620552901755048) (lf 3473789)) (node (lf 1220629) (lf 8486430125394151096454) (lf 141303419347153) (lf 16644866148)) (node (lf 53328528777233) (lf 62128917192777) (lf 17248952545) (lf 53328528777233)) (node (lf 3288719399) (lf 69825364418639) (lf 3375433) (lf 3288719399))) (node (node (lf 13356032135) (lf 12819292335) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 47830433718291) (lf 1044949476249731208) (lf 2056371) (lf 47830433718291)) (node (lf 1368227) (lf 8855446076609906966728) (lf 3326221) (lf 1368227)) (node (lf 11216124826914795126800) (lf 17114587343) (lf 3473751) (lf 11216124826914795126800))) (node (node (lf 110511187370117) (lf 1613893) (lf 62129856897103) (lf 15436374118)) (node (lf 1261025489527685128) (lf 1941709) (lf 9372081034554964132026) (lf 1261025489527685128)) (node (lf 56627600613383) (lf 1540282755446259734) (lf 3309863) (lf 56627600613383)) (node (lf 33538661720085) (lf 1603340847750348836) (lf 3457381) (lf 33538661720085)))) (node (node (node (lf 1089541) (lf 1116992775226982552) (lf 128108608659625) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 98530627489893313900199942) (lf 9372022478413690945710) (lf 17047142526)) (node (lf 10805764239) (lf 16040845519) (lf 141304358969585) (lf 10805764239)) (node (lf 1532079) (lf 1843357) (lf 3244351) (lf 1532079))) (node (node (lf 1543577607) (lf 16980091037) (lf 876643) (lf 3383707)) (node (lf 29138736029701) (lf 1477224663142154308) (lf 9445818464107209818288) (lf 2031723)) (node (lf 10805813393) (lf 123709085573321) (lf 3195139) (lf 10805813393)) (node (lf 7449468967) (lf 123710025162959) (lf 3490121) (lf 7449468967))) (node (node (lf 40133852209159) (lf 1548465) (lf 132507057823949) (lf 123155503644696)) (node (lf 118207768879239) (lf 1695939) (lf 137454121795762) (lf 118207768879239)) (node (lf 29139809902597) (lf 1761491) (lf 3424537) (lf 29139809902597)) (node (lf 11879686289) (lf 193520556818464) (lf 3318163) (lf 11879686289))) (node (node (lf 6198790635083801870468) (lf 11953940561512599404548) (lf 69826438291535) (lf 12215189544)) (node (lf 1270046982634954770) (lf 5436465223) (lf 1711436586065690684) (lf 1270046982634954770)) (node (lf 127005875364007) (lf 122060220711062) (lf 3424553) (lf 127005875364007)) (node (lf 1387141674136010772) (lf 1062975421309026468) (lf 3408231) (lf 1387141674136010772)))) (node (node (node (lf 4630814725) (lf 8254873627) (lf 136904835915977) (lf 3252619)) (node (lf 7674638256168252850316) (lf 113812943986823) (lf 1657386792662171728) (lf 123158724870216)) (node (lf 999887088542466190) (lf 1712209) (lf 17249067233) (lf 999887088542466190)) (node (lf 7315267629) (lf 1135030266031079580) (lf 3350935) (lf 7315267629))) (node (node (lf 4765048839) (lf 1564859) (lf 2056427) (lf 3539327)) (node (lf 10537345173) (lf 114912455614601) (lf 1007699) (lf 17047683198)) (node (lf 15100813457) (lf 123709085573265) (lf 3293443) (lf 15100813457)) (node (lf 16040583343) (lf 15101321423) (lf 3244363) (lf 16040583343))) (node (node (lf 22541666230281) (lf 1153025970829394080) (lf 139104127590573) (lf 131951596797976)) (node (lf 12282159239) (lf 1679437) (lf 8389615707) (lf 12282159239)) (node (lf 55528894275589) (lf 14430134419) (lf 3195163) (lf 55528894275589)) (node (lf 16174686377) (lf 1859683) (lf 3473761) (lf 16174686377))) (node (node (lf 95118293082253) (lf 125907571875973) (lf 110621361574202983892762670) (lf 1491011)) (node (lf 14698127515) (lf 7449731143) (lf 2089087) (lf 14698127515)) (node (lf 1384489) (lf 12765696389844703002650) (lf 3195179) (lf 1384489)) (node (lf 855784546461073558) (lf 1612349146651181094) (lf 3539303) (lf 855784546461073558))))) (node (node (node (node (lf 1597573) (lf 1482905) (lf 1071984270166999238) (lf 3244399)) (node (lf 96216999387271) (lf 1630279) (lf 140203907735727) (lf 15302312036)) (node (lf 10478020867438799912972) (lf 14027448519) (lf 1153061709118554334) (lf 10478020867438799912972)) (node (lf 1333091880732508168) (lf 14967070875) (lf 3375413) (lf 1333091880732508168))) (node (node (lf 10000375941) (lf 33538661785629) (lf 136905372803273) (lf 3391869)) (node (lf 12013707411) (lf 127007486173319) (lf 1657386792527724592) (lf 138553498501216)) (node (lf 1318945) (lf 62127843418185) (lf 141303956250849) (lf 1318945)) (node (lf 15906218149) (lf 69825498701911) (lf 3211591) (lf 15906218149))) (node (node (lf 13355835527) (lf 17114325167) (lf 68727060930605) (lf 16644177936)) (node (lf 12147925125) (lf 8560226109437932765320) (lf 1666398938913718322) (lf 12147925125)) (node (lf 319523) (lf 132505178579089) (lf 3547567) (lf 319523)) (node (lf 62125695688745) (lf 140202699579599) (lf 3359063) (lf 62125695688745))) (node (node (lf 110511187370119) (lf 1630403) (lf 9298226494919463764140) (lf 1490979)) (node (lf 10330320810210796666888) (lf 1712333) (lf 16980598971) (lf 10330320810210796666888)) (node (lf 6641602578041397330052) (lf 1540282755446358086) (lf 3277089) (lf 6641602578041397330052)) (node (lf 12282388627) (lf 1603340847750594628) (lf 3375461) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 2039977) (lf 132506789404901) (lf 3408241)) (node (lf 13892706439) (lf 47833655336967) (lf 9372026984762366017710) (lf 16107618416)) (node (lf 10537361549) (lf 14966972615) (lf 1148555359906676926) (lf 10537361549)) (node (lf 10994736881380318609442) (lf 1794205) (lf 3506485) (lf 10994736881380318609442))) (node (node (lf 13221798021) (lf 16980091067) (lf 9150666052579047833768) (lf 3506557)) (node (lf 29138736029715) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 15435915366)) (node (lf 53328528744465) (lf 53331750363153) (lf 9482770506747171700960) (lf 53328528744465)) (node (lf 4228259887) (lf 123710025195735) (lf 3408201) (lf 4228259887))) (node (node (lf 7305658333200028598407) (lf 17114325175) (lf 110016824881924623630434348) (lf 92369177608216)) (node (lf 47830433718279) (lf 12175328519692063703106) (lf 1859795) (lf 47830433718279)) (node (lf 1859747) (lf 8855446076609906966672) (lf 3522833) (lf 1859747)) (node (lf 11879702673) (lf 9371954918371161194702) (lf 3490135) (lf 11879702673))) (node (node (lf 110512261111941) (lf 55530505183301) (lf 62129856897071) (lf 1925283)) (node (lf 1261025489527668744) (lf 1679501) (lf 2072701) (lf 1261025489527668744)) (node (lf 10846892702916925472774) (lf 122060220809414) (lf 3326247) (lf 10846892702916925472774)) (node (lf 1387141674136125476) (lf 1062977070778040516) (lf 3506533) (lf 1387141674136125476)))) (node (node (node (lf 872488965) (lf 4228358203) (lf 136905372803303) (lf 3506545)) (node (lf 6493974569610265067656) (lf 98531217785703672605851654) (lf 1974385) (lf 15436636262)) (node (lf 12819112087) (lf 14966972559) (lf 141304358969569) (lf 12819112087)) (node (lf 1053944579064430754) (lf 2072781) (lf 3277119) (lf 1053944579064430754))) (node (node (lf 2617319431) (lf 1564735) (lf 1007723) (lf 3408255)) (node (lf 10268876947) (lf 1477220814650114056) (lf 9445818464106941382832) (lf 2031851)) (node (lf 1319069) (lf 132505178595529) (lf 3227907) (lf 1319069)) (node (lf 7449600047) (lf 140202833862871) (lf 3539273) (lf 7449600047))) (node (node (lf 40134925950983) (lf 2105533) (lf 139104396091565) (lf 125354526933016)) (node (lf 12282159251) (lf 1794255) (lf 17181909224) (lf 12282159251)) (node (lf 55528894308389) (lf 1794259) (lf 3473689) (lf 55528894308389)) (node (lf 16174686381) (lf 1585320401457250336) (lf 3375457) (lf 16174686381))) (node (node (lf 1155085) (lf 125907840344261) (lf 69826438291503) (lf 16644374568)) (node (lf 1270064576834265106) (lf 6376005711) (lf 208915598884924) (lf 1270064576834265106)) (node (lf 127005875298439) (lf 999917328870719638) (lf 3457321) (lf 127005875298439)) (node (lf 12148056213) (lf 1062977070777794724) (lf 3424615) (lf 12148056213)))) (node (node (node (lf 9463472261) (lf 9224227824150620029082) (lf 136905372803301) (lf 3449251)) (node (lf 7674638256168252850312) (lf 127008023060679) (lf 1657386792662171696) (lf 16644636744)) (node (lf 999903581619568790) (lf 53331750412361) (lf 141304224751857) (lf 999903581619568790)) (node (lf 7315234829) (lf 1826911) (lf 3547567) (lf 7315234829))) (node (node (lf 10134560903) (lf 17114325179) (lf 1941613) (lf 85771570872336)) (node (lf 10268876933) (lf 128106595147913) (lf 1007667) (lf 139654889193596)) (node (lf 1843361) (lf 132505178595473) (lf 3326211) (lf 1843361)) (node (lf 16040452239) (lf 17114603743) (lf 3260747) (lf 16040452239))) (node (node (lf 40133852274697) (lf 565315) (lf 130307497500845) (lf 16644243480)) (node (lf 14429642887) (lf 5436448837) (lf 8389615675) (lf 14429642887)) (node (lf 125905692598437) (lf 1613973) (lf 3277083) (lf 125905692598437)) (node (lf 16174686353) (lf 6913040483) (lf 3490145) (lf 16174686353))) (node (node (lf 112710479126669) (lf 15369609413) (lf 140203907735783) (lf 1597622)) (node (lf 981886983818403986) (lf 5302181903) (lf 1720444884832075870) (lf 981886983818403986)) (node (lf 26940786663461) (lf 1827035) (lf 3244331) (lf 26940786663461)) (node (lf 1499317) (lf 1612345298024710182) (lf 3178861) (lf 1499317))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd9a360c28d06cd 0x176a361c291074a 0xf542aac5550c3e 0x1b1e26d85028d8b) (w 0x8fe11f8247032d 0x17a2123c4bd0a05 0x1b2630785e98c52 0x15442a485c706d9)) (q (w 0xdba366c0ed0d97 0x18d42e346cf878e 0x1b4e31486268da3 0x1b5e27986d58bb2) (w 0x140236cc44907aa 0x1b442a846db88d6 0x13141b446dd86d2 0x1b8631a86328dbf))) (q (q (w 0xa641ba46e38c4a 0x9ec1b046e5876a 0x183a374c0c70dcf 0x1bae24e84f30da6) (w 0x1a9a376c0b303e1 0x65a353c5210a56 0xfea377c23d048a 0x18a42b046f187be)) (q (w 0x1bce09f86a48ac3 0x1afe28c85210d7d 0x1bd6108820d0ced 0x18cc37bc6350bad) (w 0x162a37dc3d70df3 0xf2c1b8458b8c3e 0x92428546fd86aa 0x144c35e46ff8796)))) (q (q (q (w 0x173235fc6bf0d76 0xfba2fcc5f90c2a 0x1bdc2e34701884a 0x177a381c3670def) (w 0x87407b45df8bc2 0xa7c1b940f786f6 0x193c107865e843b 0x12f427f437b8dea)) (q (w 0x13ea37ac3670c9f 0xa841ba470589ca 0x1576311855c8e0f 0x17cc306c6350c19) (w 0x15162a285628e13 0xb3c2c085d50b81 0xc0c37a4563831e 0x15042c142ff85fe))) (q (q (w 0x9240914303831e 0xe3c1cc82da8b07 0x1c2e31485888deb 0x1a6e339869b0025) (w 0x63a386c6350be5 0x183431945818b02 0xb6a387c4a50c1b 0x160a388c37f05d6)) (q (w 0xda22c1c13f077e 0x6540f44713848e 0x534107820902f2 0x162e2c5862a83d3) (w 0x8ac38ac4f703e2 0x187c31547178166 0x7d42c584f68e33 0x1c761aa83708e37))))) (q (q (q (q (w 0x1c461b8871106c1 0xc3c1c3c387079d 0xfca1e7c1230236 0x814328471f84f2) (w 0x1c8e29084d68e43 0x7a405480a70e21 0x13b20f4c35503f6 0x5340bc8519032a)) (q (w 0x13b630f85ca83f7 0x1c461b385cb8c72 0x176c2d8c61f0b61 0xf5c393c2b90e4b) (w 0x15fc30e85368e53 0x69c232472b8002 0x15d2396c3ef07e6 0xf4a2bac6110c3e))) (q (q (w 0x133428746118dae 0x1b5e36a84f6899b 0x12ec1f4472f87b2 0x1cce1d383668e63) (w 0xfaa22dc45b07dd 0x150429f473582ae 0x15060f284d48a7f 0x18ec39bc5df07a5)) (q (w 0x1cee13683ee8e73 0x60a2e7c5e10b9d 0x1b541ec418382ae 0x1c0e38183d48e7b) (w 0x1cfe34384410d1d 0xb6a3a0c32d07b1 0x12dc258830708b2 0x1b5c1ea445984ce)))) (q (q (q (w 0x1d1637b83d48e87 0x65a3a3c40309ad 0x17842da474989d6 0x156e2a3855a8b6b) (w 0xccc1eb474b81de 0x14e429b80008e9b 0x14e636280ee8a6f 0x12c425b82e908cd)) (q (w 0x1d3e07d811e88cf 0x13ca3a8c05d01d9 0x151c2bc42e385c6 0x1d4e19682b88af3) (w 0x151c2c8475580c6 0x1646395818e8a8f 0xf62395c43f09e5 0xcb415a47578e4a))) (q (q (w 0x15fe2bf818e856b 0x184a2dec5bd059d 0x1d662ee86138c2a 0x1d4a3adc3d9094e) (w 0x3ba3a9c32d0eae 0x18a42a9475d80a2 0x18542d9475f8b12 0xf623b0c5570b67)) (q (w 0x23b1c0ef0aaa 0x15da298c5330a62 0x15de2ab85338c2a 0x1d223b2c12b07a9) (w 0xf14287443d887a 0x1d9e0f2821e8e93 0x13fa3b4c4e50a11 0x814341476b897e)))))) (q (q (q (q (q (w 0x3bc3af81f28edb 0x1d1e29087468edf 0xfca3b8c5d707a9 0x14a434747738506) (w 0x1dde03180ec8eeb 0x11042a1862709e5 0x1dee127850e8ef3 0x7ea3bec1570309)) (q (w 0x83c0f484d50702 0xd5402682670d1a 0x7a63a38405054a 0x1cb4340826d0569) (w 0x1a3414382d10536 0x13d20fdc5ad092e 0xfbc331843f0456 0x7ec15582790dea))) (q (q (w 0x100c02682670c4a 0x7ee3468747080a 0x4dc1e783130de9 0x32c11b87170cc6) (w 0x1ccc1b686c7098a 0xa1c13385c70c66 0x1a3426d84fd07a2 0x13ca15ac683074e)) (q (w 0x152431281fb0e7e 0x1a4c26d8497056a 0x1dd40f487210e8e 0x7ee03e809c83d3) (w 0xad60f884bf09ed 0xf3e2a185890c4e 0x7a4202c5190d29 0xdb437b83d683d3)))) (q (q (q (w 0x4142b085528a87 0x15263b080ec820b 0x48a0ecc1d90139 0x1df22c4c0ed0196) (w 0x3e405545c780c6 0x7a433c40ab8172 0x189e3a585e283d3 0x100c26b820903d1)) (q (w 0x163c15a41e9840a 0x8440f442b58c5e 0x100e31a857083d3 0x13ca319c0a50239) (w 0x8a427a46f58882 0x6e40494747888e 0x13fc306849e8127 0x1d2e1dc871c8c1b))) (q (q (w 0xd823b0c575030d 0x130c1f4477586aa 0x61a3c0c1f30eff 0x13041fd478380c6) (w 0xae23c3c36b0f0b 0x22404f47898662 0x1e3623584fe8f17 0x18e2387c70f09fd)) (q (w 0x1c642f5478f8c3e 0xdca3c8c4f50e33 0x36c34d479386aa 0x8b411881968f2b) (w 0x1e5e1df850a845b 0xfea3ccc3110925 0x1022384c49f0e12 0x12ec1fd479b87c6))))) (q (q (q (q (w 0x17ae30f85ea8f3b 0x17da3cfc5e10bdd 0x136c387478f8f1e 0x1e8619d83da8e1f) (w 0xf6a3d1c3b907b5 0x17ca19dc33b076a 0x110427a44038806 0x17b630a85ec8be7)) (q (w 0xd8230ac02506c1 0xcc415d40c18182 0x14fe29f80008f4b 0x10023d3c0610575) (w 0x22409147a9851a 0x1eb6042809e8f57 0x127a3d7c3df07f9 0xf7c1ff47b188d6))) (q (q (w 0x22c18d47b3851a 0x1ede21e85088f6b 0x17da3cfc79f0ab1 0x8bc0cb45f78c3e) (w 0xf8c203461f8466 0x142c243843c8f73 0x13241fa47bb8a1a 0x11602280928f7b)) (q (w 0x1252049c14d02f5 0x99c157417b8876 0x124621d8490855f 0xab2247c43b091d) (w 0x99c15542ad84ce 0xa1613282848557 0x124a0a6c14d02f1 0x10e423041798876)))) (q (q (q (w 0x118e21c846288c3 0x59a21cc43908c9 0x10ec3cc41678296 0x114621884508877) (w 0x1132227c431089d 0x51c0b7444d8862 0x51e0a3817082df 0xa520b8c25f04e9)) (q (w 0x98414b427584c2 0xa5e219847a852b 0x11f2139c25f04e5 0x10cc23c44658866) (w 0xf8621a83e088f3 0xbfa0c9c19308b1 0x14f400042ff875a 0x116629a8000886b))) (q (q (w 0x63a000c53b0001 0x15f40c7447b8af6 0x11f62dc82ce831f 0xb3a249c5bb059d) (w 0x170416744958b7e 0xb3e2e182ce8a6b 0xdf2182c5c50609 0x17941f0437d8ba6)) (q (w 0x131e30d84c687c3 0xdf2182c6350609 0x18a4263437d8c6a 0x14ee2f08558898f) (w 0x153a29ec59f0ac9 0x188423d454f8b3e 0x11f6310847c88f7 0x11621f0c62107c1))))))) (q (q (q (q (q (q (w 0x188c0c744598c46 0x124e3118492831f 0x168a2acc61d0ad5 0x18742d445658c3a) (w 0x630480008ad7 0x10d224ac6090929 0x175429a44358baa 0x15ee2ce859a8a6b)) (q (w 0x15322b7c59d0add 0xb54009454d8b3a 0x9a6134801285ab 0x4a132c2650025) (w 0x9ac009426784ce 0xb4e169801284d7 0x4a16cc2d90025 0x1a5c009457d8cfe))) (q (q (w 0x4600882da8027 0xb6a2cdc66b05b5 0x3416d4007800e 0xb6e337859a801b) (w 0xf820a7c14f04d5 0x19a42be41498292 0x4e336801284d7 0xfb21f0c1570f01)) (q (w 0x7842c843ed82ae 0x7c40aa857d83c6 0x9e4166459b83ea 0x1a6a2cec3490842) (w 0x1adc003800d0022 0x17ac3bf81ee8b3f 0x13d4318862b0a8e 0x14da2d1c1570882)))) (q (q (q (w 0xda41b68353051e 0x6242ba84a68b53 0x15d60e5805d0666 0x12ec2c685ed07d1) (w 0x11040ab85a303de 0xdca2d1c5a3097e 0x12ec27945b98196 0x16ee2f486d307d2)) (q (w 0x16422dfc7570575 0x142a2c8c16b02da 0x73c0cb45c189ca 0xca416745c383aa) (w 0x110c24e45c58646 0x2c605880ee8ba7 0x1a6a2eac55b0c31 0x11422f0c06b00ca))) (q (q (w 0xf52228c5350c02 0x7fc34845e58df2 0x90412486948c13 0x13ec17684628c33) (w 0x186e1e0859e88c7 0x143230ec3cb06dd 0xa7416246218492 0x18a61cd86648c47)) (q (w 0xa6436746358256 0xf241e1859e8cd7 0xe5c07083710787 0x11ac1fd466d86aa) (w 0x1ac050466f87be 0x144c2e0467f80f6 0x1b3e03287ac8d2f 0xf623abc24904b9))))) (q (q (q (q (w 0x37c383477f8652 0x1c1e22083e681bf 0x1a6a3c0c4df09ed 0xf0a33fc67f0d9e) (w 0xe642cf46cf8732 0x38c3ca4799871e 0x6bc0d885008f2b 0x6bc0d885048f5b)) (q (w 0x6c628d8756835f 0x7360e6847b0b09 0x113a2c2c29f06dd 0x93c2e0444f833a) (w 0x1efe070871c8eaf 0xfea0d8c13b0361 0x113a17dc2fb0602 0xf7c1f3430185c2))) (q (q (w 0x1f0e22b86ee8f83 0x10c422783030c05 0x10dc21984fe889f 0x180e23f850c886f) (w 0xae23e2c3dd07d1 0xbe427f47c780c6 0x13d23e4c3a907ae 0x1a523e5c44b0336)) (q (w 0xc7c15c47cd8796 0x1cc639887ca8f9f 0x1f2e07785770311 0x19023e8c4bb0f91) (w 0x11e23e9c68f03be 0x138c28046078c0e 0x18fc1cd86488a03 0x192600882668c7f)))) (q (q (q (w 0x4dc3dd81d704b9 0x11323eac51b0492 0x11e2226c5350c02 0x1f0c25c46018c16) (w 0x5d420444b984ba 0x1c9415d47c38906 0x19fe09a867e8faf 0x1efe1cf87bf0d41)) (q (w 0xdc23ecc4c90a1d 0x38c1b947db8f2a 0xd541bb47dd8542 0x1c9e39383d88fbf) (w 0x1cc23f0c6e10a09 0x17a40ccc19d0332 0x8fc3db47318da6 0x1ede28d81d703a2))) (q (q (w 0xf9a3f1c3970b3d 0x112416f84f30e32 0x77c09d825c8e33 0xd2c09d84b88fcb) (w 0x161225cc52303be 0x45404d458586aa 0x12042cf409b8142 0xcdc1a1859e822b)) (q (w 0xd8417582848fcf 0xe7409a80988fd3 0x1fae16b808b067e 0x3ba2f2c5e50d8d) (w 0x136c3a1479f8f3e 0xbac00382848fdb 0xe8c2de428586c2 0x1f842eb42eb8752)))))) (q (q (q (q (q (w 0x16e614385b88fc3 0x135a3f7c41709ad 0x15dc07645158a2a 0x75c0e881968aef) (w 0x75e2aa83d683a3 0xaa41b947f181de 0x1fd610486088fe7 0x18423ebc7d707a5)) (q (w 0xa8432447f789b6 0xf241b746498532 0x19416543c98532 0x101c0dd814c8ff3) (w 0x94161414d8816 0x2ec1b041bb8596 0xb2e0de84908177 0xfa43d7817f093d))) (q (q (w 0xd7413447fb8c26 0xf5437c84fe86bb 0x1ff626d84fe8df3 0x1ffe0e980890139) (w 0xf9a400c30b02f1 0xf5a137c26f0892 0xf413a42fb85f6 0xbe417a83fa84eb)) (q (w 0x181414b42f985f6 0x27c00f809c852f 0xbee1e0836e803f 0xf5a224c3110559) (w 0x1baa401c12f065e 0x1832402c46b09b6 0x202306c46b09b6 0x68c01382ef0222)))) (q (q (q (w 0xaba013c099013e 0x11fc3db4111861e 0x1ede02182ac85df 0xda2403c28d0e51) (w 0x1da237bc3d50dee 0x22408d48098a26 0x203603382689017 0xa2e236828b07f5)) (q (w 0x1bda407c46b0a09 0x13e2408c743097a 0x7a4204473d8e7a 0xa341b641e9880e) (w 0x334067853e9027 0x20562de82cf0b52 0x11c414482ff0609 0xfea17fc6e10da2))) (q (q (w 0xf7c38343058bf2 0x17e628c850a88e3 0x1e1a383c05f0f49 0xae23c3c6d10e1a) (w 0xf7c1f447a58b5a 0xe841a886f6902f 0x1d0436a84f88def 0xf8c26a46d5888a)) (q (w 0x206e09583d89033 0x101a243c4870a19 0xeec286481d8536 0x20860d38166903f) (w 0xd82411c48b0819 0xf34286482584f2 0x8cc27d4485890a 0x17c2119c45d09ca))))) (q (q (q (q (w 0x108c26b44fb8a8e 0xdc41878372904f 0x145621385149053 0x1a62415c41d09ad) (w 0x11a41fd482d8422 0x20c620884d6905f 0xdc2419c35506dd 0xd5441ac36f0096)) (q (w 0x149e29384d6906f 0x1b261f386c90939 0x135a41cc45f02cd 0x17c076483b8a32) (w 0x141c165850a907b 0x20fe21384d68597 0xb22420c12f0e99 0x132c41a48438546))) (q (q (w 0xee61dc80de908b 0x20920d5c1ab0871 0xc2c286484786b2 0x4fc1ed48498612) (w 0x6a60d484389097 0x135a426c6fb0a09 0xb0a427c4270a52 0xa6419b842104f2)) (q (w 0x214e18482c490a3 0x215606a837500ce 0xfba42bc2ad06dd 0x20841f74859899e) (w 0x216e267882187e6 0x7f205bc0b7108d 0x15640a3485d849e 0x6960d2816690bf)))) (q (q (q (w 0x5a423484cd10b9 0xb12266c3ff07f6 0xaa41ae486180d6 0xaba1aec37506e2) (w 0xb0c16683110086 0x2196017816690c7 0xfec1ff81b502dd 0x1ed619c87b482df)) (q (w 0x18ca433c4db0df1 0xd0400646338146 0x15f40f84869866a 0xbee1ad82fa8afb) (w 0xd6e26d822b09ed 0x1242435c22909ed 0xa52436c1bf0632 0x11041f4486f85ea))) (q (q (w 0x1e6e0ba879a90e3 0x3ba327c64f06d1 0xd54412487380ba 0x1da623f876890eb) (w 0x21de28784cb06ed 0x21e626d83a709fd 0x3ba43dc32f0e51 0x814338487d8252)) (q (w 0x12f439946678cce 0x13da17ac7c905ea 0x1e3c3c646718c62 0x194e41686528f1f) (w 0x6aa0a4c2630291 0x126c18041ab85e2 0x8ce289823284c7 0x6c2178c5110ed1)))))))) (q (q (q (q (q (q (q (w 0x10c422841b183be 0x114616887ea8603 0xbfe19083ad05fd 0x144633b80710c8d) (w 0x1da633b80690d35 0x9ca39ac3df0e69 0x6123e4c5bd0aca 0xdaa3f5c16d00a6)) (q (w 0x20b61468353019a 0xf7c43fc28d07f5 0x220e06683689103 0x11043a085bb0bb1) (w 0x221e146836a910b 0x48c092813301fd 0xf341e2859e8267 0x222e22088049113))) (q (q (w 0x22360d681b50949 0xf823cbc2490f2d 0x10c1ba488f8bd2 0x9ec4304891807e) (w 0x13841d584fe90c3 0x166e333859a9127 0x14c22c8c6670b21 0x199c00045318cce)) (q (w 0x116633384588003 0x14da29fc6670a7d 0x199c21a45378cce 0x16063338580886b) (w 0x15fa181c6670605 0x199c23d457f8cce 0x63e333818e88f7 0x158a2d4c6670b51)))) (q (q (q (w 0x199c0e645638cce 0x113e333844e839b 0x15f240ac6671029 0x684259457d8cce) (w 0xe9c2824667834e 0x225629f82ce8a0b 0x7ca44bc14104b9 0xe842de489982ae)) (q (w 0x134410f489b874a 0x103c204421f8992 0x22760ab81888813 0x215a36dc4db0db5) (w 0x158a42bc83706aa 0x1cdc30b489f888e 0x228628c85088e6f 0xfba451c441093d))) (q (q (w 0x131a432c3f110ca 0x91c36044c786a6 0x1642452c6d10dc2 0x622453c1e103c6) (w 0xc0c30548a980c6 0x22b623785629157 0x100e0c184030f5d 0x221a346c2050d19)) (q (w 0x10d42b647af8da2 0x5fc1fe416f82de 0x15b62f485f7102e 0x18b438685eb0ff5) (w 0x1fee1ef86250c56 0x17dc36084c110fd 0xe9c43c863909da 0x22c61d383d2915f))))) (q (q (q (q (w 0x1fec27948b3865a 0x1c46388878c8ff7 0x18e426085f710fd 0xa34235878d0e22) (w 0x55c22085ba8e23 0x22de0ab81ee916b 0xab2313c6270e81 0x55c43848b9808e)) (q (w 0x7840f7487187be 0xea423a84fe9177 0xffe2c883fe917b 0xd640f380d70155) (w 0x79e19283d88157 0x14fa45fc0630575 0x13d2460c0cd019e 0x158c27ac4df044a))) (q (q (w 0x1d2e070874a9187 0x282462c4db0f19 0x1a3435b407780ee 0x1ade25d83fc8d1b) (w 0xff2463c46b0f1a 0xf4a464c1b3036e 0x11c08e48cb865a 0x14c06780ea919b)) (q (w 0xe401e8186919f 0xa4c1b54295852a 0x51a468c8c10a7e 0x234e0c28189035a) (w 0x1a5a46ac03d0309 0x127435948d78492 0x236e07d811a91b3 0x1eee3ea82310f75)))) (q (q (q (w 0xb3a3eac85f0afd 0x85c281485f89c2 0x6d425048dd89c6 0x1ee20c3c1c7030e) (w 0x15fa250c40f08fe 0xfda46fc1c9038e 0x22ea470c4530842 0x15bc0a348bb844a)) (q (w 0x15be144828d059e 0x13ca11ac23504b9 0xc6428748e3897e 0xe446a48e58246) (w 0xec01a81848073 0x69201ac03906d6 0x90c34b40398052 0x6962c883fc8077))) (q (q (w 0x1a5e0a9822703e9 0x10261f1847f0811 0xada46ac2430a15 0xfba02bc28f00ae) (w 0x11740b342b7881e 0xade1f182b688bb 0x65a11fc68d047d 0x1a3437741978d1a)) (q (w 0x119e34684668ddf 0x8b2396c68d0e59 0x1a3430f422d8d1a 0x1e34680068c3f) (w 0x322e1c68d0b85 0x1a34008400d8d1a 0x12e634684b88023 0x742142c68d0509)))))) (q (q (q (q (q (w 0x1a3417741d18d1a 0x1926346864885df 0x9aa346c68d10d1 0x4a434c0070022) (w 0x4e0038011001a 0x121a473c469096d 0x12fc0f7448784a2 0x92c0cb48e989ee)) (q (w 0x10a425b48eb849a 0x3443448ed8692 0x23be23784a490d3 0x23b2478c13f0d09) (w 0x7760ee842910c6 0x10a6475874f032d 0x1a6a3a7c473093d 0x1292431c0dd01ae))) (q (q (w 0x21b409047598eb2 0x344069869a91db 0x34e1de859e81a3 0x191a244c4890969) (w 0xa243d248f3813e 0x11ac3ce47a585fe 0x1d3e3d6874e8f3b 0xe9419182910a85)) (q (w 0x150e222889e8647 0x23322fcc2490bf1 0x16cc15c47ad8096 0x115413b83f6913f) (w 0xb3418382ae919b 0x21b428748f58592 0x9f41fb48f78246 0x1cb20b0c42502c2)))) (q (q (q (w 0x1d7c07448f9899e 0x23f62e283d291f7 0xa3436084bb0609 0xccc1ec43058e22) (w 0x9340fe48ff825e 0x167c2748796849b 0x4fc1ed82e71092 0x22523cbc249077e)) (q (w 0x1032424c2930522 0x22c04f489589a2 0x14941d386a49203 0x1032292c4ef0d7e) (w 0x1d5c35e440d8556 0xc123abc39f074e 0x107c347430588d6 0x108c34349038d0e))) (q (q (w 0x8cc11f49058d02 0x142418a85c0920f 0x4bc3a8490989ca 0x75427384628ea3) (w 0x21ca231c25d0b86 0x1d342aa8873825e 0xd2c473474d825e 0x156446f48e783be)) (q (w 0x7d22acc8d30312 0x1a5c2cd48d38442 0x19e610286789217 0x115c11f490d8412) (w 0x243e3af80ea88af 0x1c14176837f0b3d 0x2024484848d0c3e 0x19cc119823f0b82))))) (q (q (q (q (w 0x8fe179859e8467 0xfca246c43f0e75 0x12c222ec3ef08ba 0xbbc23f82f108ae) (w 0x9f40b283f285e3 0x126024840a88af 0x102e38686e1118d 0x7d22e0c41905e1)) (q (w 0x9dc22d47058ebe 0x105c20c869e88b7 0x74e0e9878a8e77 0xfc23c5c4811039) (w 0xffa0d0c8650342 0x1b321f8c1e303c2 0x172401a43ff850e 0x14c07640358ae6))) (q (q (w 0x9360ba824c9013 0x103240ec46d1159 0x236048808d037e 0x1e2a048c4211199) (w 0x674227440d8832 0xbc628d82f0833b 0x212220cc4310a85 0x14743cb444f84c2)) (q (w 0x1e2e219881c8a87 0x1eea046c1b90119 0xc843d241b98492 0x15be147856e8643) (w 0x15ba0dcc51b0371 0xecc069426184c2 0x23ac3d5842881a7 0xf3424587b48767)))) (q (q (q (w 0x4ce12881328853 0x47a128c8ab08c9 0x5540f9446581fa 0x21bc44d87028adf) (w 0x16ae29b853f0b56 0x340088007029d 0x18c0ab876e8f2f 0x1b7636e80e88edf)) (q (w 0x78c06688fb03e5 0xd4c06686dc8f4b 0x1b2e36580e88dbb 0x51a3d5c70b111d) (w 0xd5c2cf4037806e 0x65c14d84e70a82 0x116c339879b080e 0x9e41f7871f034e))) (q (q (w 0xf5a0a3c41307c6 0x1dac0f944e78eb2 0x178c2eb85470dc2 0x1c8e20e87228a83) (w 0x156c1d385e307a9 0xbc4031869501de 0x81434786690d02 0x1d661cd866285e3)) (q (w 0x1e6e095876b840a 0x18c31342f185e2 0x1e6c10286810f77 0x672178c2f10f37) (w 0x1df40f381e1035a 0x1eac29985e303e6 0x154c2ab855b0e16 0x55c03180ef0f96))))))) (q (q (q (q (q (q (w 0x2126102868e903b 0x2122437c2431211 0x1c8c17884170f36 0x8141c9868485e3) (w 0x3a2178c2f1082f 0x81433a479b8aaa 0xbc639082f1111f 0x1742a088e70c8d)) (q (w 0x22ae0ab87f107ae 0x77c30f8483096d 0x1b1443986470972 0x170435e88ab063a) (w 0x1d5c339869f0e76 0x12de35c84ef103a 0x12c41c6827f0229 0x103c22983ef0342))) (q (q (w 0x77c11a411587c6 0x4ac32386650482 0x1ab425b8127025e 0x197c33d86b9022a) (w 0x234c23141158cee 0x178c32385470276 0x19cc3f883d700ba 0x1d720d0c6ad02ae)) (q (w 0x2242c7809f0a76 0x88430f825503ea 0xccc323813b08c6 0x19cc12081a1063a) (w 0x1d5c3568157092e 0x2640df843a8343 0x15041eb831d058e 0x11a40a880230052)))) (q (q (q (w 0x9e40a3871f08ba 0x1af41f1867b0826 0x18c19687f08053 0xa609d8028828f) (w 0x1d3432381470d3e 0x19dc33d81a10466 0x45424b87570cbe 0x60a08ac65f0c6a)) (q (w 0x12642398569006e 0x150422c85790f56 0x14c02c85e30bb2 0xde0ab87f107ae) (w 0x14fc2e283510b55 0x1b740a3805300b2 0x126c3d541a18652 0x68407787cb0aa6))) (q (q (w 0x1ad43568157006e 0x1a7c01486dd0d32 0x144c33d83f9028e 0x13bc35f874d0c8e) (w 0x148c35c86770a4a 0xbc432f8691022a 0xa6178865f0c6a 0xa401bc3930d49)) (q (w 0x22430f402985e2 0x51e17a83d6822b 0xef40d0c08b0245 0xf8c209871e837f) (w 0x8d61c687e28467 0x1a42178c89f0aad 0xa410082f5841e 0x88c11385808053))))) (q (q (q (q (w 0x10ee0f081f087af 0xb6c006801104c9 0x181a132c28304fe 0xdb432785a905fa) (w 0xa4059862884ff 0x1176067880885fb 0x193c1b481b7048d 0xbf433d424784fe)) (q (w 0xbf6102868484ff 0x1daa231c2050d01 0xa6014827f0166 0x91e36886e1048d) (w 0xa6014867904fd 0xda20ebc1d701d9 0xda61d5827f86a2 0x194410280290cbd))) (q (q (w 0xc0c30044998052 0x12de10886608963 0x9e421088591049 0x7ac10a44b988a6) (w 0x14961008690842b 0x1506323805f0d3d 0x1cca2b4c4231075 0x1b4436f45a9898a)) (q (w 0xbc407745ab8aa2 0x1706102866285e3 0x19a2300c1ad0399 0x1c140774607840a) (w 0x15262a482b88c53 0x193e05988cf1215 0x8bc30f81d10911 0x12161248484845f)))) (q (q (q (w 0x9a2244c0a30191 0x86c11c42db85b6 0xc1210dc80f0f1a 0x2302182c711097a) (w 0x164058467380b2 0x1b8436881468163 0x13fc0db8478828f 0xfdc1f1842e88f3)) (q (w 0x9b421f815107ea 0x1843d384a70312 0xfd2030c2b10396 0xc94167442f899e) (w 0x19e6235889289ff 0x1abe21988810d5d 0x10c6218843311b1 0x1ecc24981b5052d))) (q (q (w 0x188214bc6af1102 0x2bc29f46218a26 0xce448046af816a 0x109413c82c68d7f) (w 0x1b76234887e858f 0x9a236fc4250e3d 0x10c1614705800e 0x3740fe4711859a)) (q (w 0xcdc1a180068e67 0x33c149836c8e9b 0xd4e1a988828ebb 0x5be146882d02dd) (w 0xa4e06782930f0d 0x1d9a3b5c18d0599 0x5dc399423b8476 0x1d9e10186908e67)))))) (q (q (q (q (q (w 0xe9c18247a78422 0x202610286888f67 0x5ba33dc90d0cf5 0x65a0b7c6d10e1a) (w 0x13ac3e184070326 0xbbc28484c909d2 0x64e121851b08fe 0xbbe359832d0861)) (q (w 0x1ad4218c2050d15 0x48c08a87e48d67 0x12043dc41158482 0x1f0e11587428f73) (w 0x5ec333481d8256 0x5ee0c882d10686 0x3aa42cc2e500f1 0xec446a48818196))) (q (q (w 0x1df40d681889107 0xab20d6c15700c6 0x19d244fc307001a 0x10941fb42f585ea) (w 0x15b431c48ab84f2 0x2314235860d0c6e 0x10222b6c44107be 0x182026c4a1009a)) (q (w 0xca42e940618662 0x174e20883f28813 0x9bc4438379052d 0xbdc2f486d10e1a) (w 0x3b42a485530aa2 0xa341ef83f90d9a 0x9be20f882081db 0x48c189831910ed)))) (q (q (q (w 0xbde2c5835a852f 0x1a6a156c3070559 0x16005800f000a 0xfea005c22b0b45) (w 0x9ca007c3fd04ea 0x81413542758b4a 0x16303800486f3 0xeca1fdc13f0f45)) (q (w 0xacc1f3458b81c2 0xf9e20e814c8567 0x158a2d2c46b10fd 0xde434d46078e9e) (w 0x183625e836a86f3 0x116205fc0bf06c1 0x1b4c4744821815e 0x1540b748778e16))) (q (q (w 0x15dc0c4405580b6 0x5be03181d680b7 0x1af20ebc2050d29 0x216a43fc695040a) (w 0xc3404b488784f2 0x17620a0c1410142 0x11541f7487790ee 0x221c41248ad883e)) (q (w 0x7bc25f85f2910f 0x17c42f685470c5a 0xd822f9c441102e 0xbe1aa802f005a) (w 0x227a429c85306e9 0x227e1ed83890722 0xdcc1bf830f04c9 0xdba1aec35506ba))))) (q (q (q (q (w 0x532463c407062a 0x15dc3be40498092 0xe3c003414d80c6 0x8ac0fa45778732) (w 0xd6405d48cd8166 0x174e1f185d28177 0x99a05fc27b017d 0xe72467c02d014e)) (q (w 0x1fb2469c2d105ae 0xa6400347ed874e 0x13843c646498c92 0x169c2b5849305d6) (w 0x32c143854885d7 0x124e1aa871d06de 0xe7c0b785b90e51 0xc064416f8926))) (q (q (w 0x17ac15986f08927 0xf7c312862b0e1a 0x152636b83d28567 0x3a2d3c5290fdd) (w 0x3e38686e105d6 0x8b4118848308cd 0x7260e484a685d7 0x29c1b8838509a9)) (q (w 0x2a426a43858146 0xe141b0838106ba 0xada054c3e306aa 0x1e6c1ec42b788aa) (w 0x128402682aa86bb 0xaae476850e809b 0x20ca1c2c0850239 0xebc42b4467860e)))) (q (q (q (w 0x1b440643af85ae 0x12860ef889680db 0x162a23cc4790a05 0xa7416344d5826a) (w 0x237411c458b80d2 0x136c28187fd036e 0x3ba281c5350b32 0x2424945b98a76)) (q (w 0x1b5e097883c8927 0x180a165c4e90595 0x136c3e146038a36 0x1ca605a88208de3) (w 0x1eda0a3c3a7028d 0xdce4148373057e 0x4d42e1823d11b5 0x7f4022811a847b))) (q (q (w 0xfba022c1e501f6 0xa9c41141e584ca 0xe3c24942a782ee 0x174a3cdc35706c2) (w 0xf8c13281e51072 0x2cc43e45d38822 0x2c422e85368f6f 0x12ec417850e8f87)) (q (w 0x6dc3fe47ef89b2 0xe442cf480d8d8e 0x3ec09048218712 0x144e289886e9047) (w 0x2162242c51b0909 0x52c467419f833e 0x4f609e81be8297 0x1ee20dfc4e91105))))))))) (q (q (q (q (q (q (q (q (w 0xf3414b440f881e 0xa9615288c6852f 0x12c2233c30908cd 0x4d41d944b18866) (w 0x8be291822e8767 0x1523d2c0af0f49 0x10dc281405580c6 0x1860be8060886f)) (q (w 0xde215bc277056d 0xeac23c4503800e 0x182e42f860b059e 0x1bb23dcc4db0de9) (w 0xb9c3d146ed8456 0x6cc0db84008f47 0x109e2138526905f 0x51a293c2050d25))) (q (q (w 0x51e2a8855b0bc6 0x3f627480fd0555 0xaae27483c50a15 0x14e2274c1550a7d) (w 0x19cc077453980c6 0x17141ec467381d2 0x203241cc3d50742 0xa8c3fc483d874e)) (q (w 0x11bc0b583fc8ff3 0x1f3e14487ce87fb 0x1c7a42bc0210ee9 0x2166267885b0046) (w 0x1c0e1d083510e05 0x76202ac0550bad 0xe1c08d41d980fa 0x6fe28e81be870f)))) (q (q (q (w 0x217e1f782ed0e59 0xb861e982e109e5 0x1320e4c4470391 0xb5c165404d890a) (w 0x21be18988b88597 0x139a0eec34903b9 0x6c3e4487d88d6 0x434405822c8037)) (q (w 0x914116410d826a 0x7543778822826b 0xf1c30d41d58b86 0x186e3ce878c848b) (w 0x1e7606180b906f1 0x2122373c0c30dcd 0x954175480b909e 0x1bb43af87b684ab))) (q (q (w 0x1d7e405846285d7 0x2332411c84f08c5 0x36438e42f785ee 0x213c3738378909f) (w 0x1ae206fc35501be 0x36437246e78ebe 0x213e14e82c28dcb 0x46e08f83170235)) (q (w 0x131a0ffc1ff0cf5 0x36c1bc431783c6 0x74c30f40db81c6 0x5cc04381c081c7) (w 0x5ce2c98238810f 0x5ca0e9c02105a9 0xc640fd4173831e 0x5e60c8880102f2))))) (q (q (q (q (w 0x5e443282ed0871 0x198c2ef88410c82 0xe9c43c881d0c76 0x96c347869509b6) (w 0x20c4294851904b2 0x11a4349867b041e 0x5e620883e303d2 0x5e40c7c2110ca1)) (q (w 0x20c429586830d0a 0x1243f941798412 0x2ec2e940498552 0x9ac054886904ca) (w 0xd5402482a50cd2 0x1261f18411041e 0xf8c024802f0ee5 0x20c429081790822))) (q (q (w 0x13b42d481ee805f 0x21e431e86390a8e 0x2a643b83d48093 0x11920bcc30b0699) (w 0x81401741e9878a 0x96e3a2836c805f 0x198a135c0b30eb1 0x1a1c33d800b072a)) (q (w 0xaa60ab85ba854b 0x1df42ac803d0ea9 0x55c03185730b5e 0x1a142d182250552) (w 0xfe4104867b054a 0x110410786750d16 0x82601786870d1e 0xa6c2f587c507cd)))) (q (q (q (w 0xe3c37a88690c56 0xbc34384410732 0x78c0578898854b 0x237c2f885370a8e) (w 0x16413684a707da 0x1fe42ac82c9063a 0xa9401982a300ca 0x190433185730c1e)) (q (w 0x15d411582250552 0x19f41fc81570b46 0x1a1c22086750d16 0x83c486841d005e) (w 0xbe10486810d1e 0x20ac01784db0809 0x1a12017c2090d02 0x1a04415802f0a56))) (q (q (w 0x1c8c349402f8412 0x4ac3134209805e 0x9ac1cd86850cc6 0x18c3fa867b0726) (w 0x83c33a82090d02 0x63c01786930d1e 0xe9c2fc8694805f 0x19cc41c4209873e)) (q (w 0x5be031816e854b 0xba154c12d0de1 0x12c2017c5a7040a 0xe8413f41b7836e) (w 0x81e103867a84ff 0x15221a6c5770fd1 0x1d1c46143c589ba 0x1016245881e87cf)))))) (q (q (q (q (q (w 0x10a2208c3a70fed 0x1a34382441d8536 0xb6a214c341066a 0x68c04042db800e) (w 0x140a040c09f0132 0xe7c419409f801a 0x27e008809e8347 0xb6a062c0c50cf5)) (q (w 0x1f841ea42db801a 0x12c61bf809e88cb 0x27a263c90f1131 0x27a281c38d072e) (w 0xb7c25343418682 0x18c26342df87da 0x21cc2aa88fe894f 0x14861128780898f))) (q (q (w 0x1526059890f0dd9 0xd0c13b876b0121 0x1894194800e8ab3 0x11ac22086f50dd6) (w 0x136c45e84db07be 0x23d40018886801f 0xbc1b0806d0416 0x82e05b82790846)) (q (w 0x169e017889f1065 0xb2a2d4c7ad055d 0x23122e9c02f0762 0x1b8c3dc461f8e72) (w 0x8cc248400f801e 0x10e42308191034e 0x11861e688e48323 0xd820d0c3cd0341)))) (q (q (q (w 0x9428784918996 0x223c33b417982f2 0x1ccc0bb88948c4f 0xa6442a41778546) (w 0x25c02182ac8547 0x10e437807d03f6 0x14da03ec4df062d 0x33c066889b002e)) (q (w 0x3a40778765020e 0xad42a985d90a8a 0x48a00bc0b3079e 0x1cf2084c1250212) (w 0x1d0a0fdc329088a 0x1b8c1ad431789ba 0xc9c15d4669918a 0x7e433d42bb85c6))) (q (q (w 0x3260f580c883f3 0x19ea063c0c70cf5 0x59433d41f783ee 0x59e0f5816682cb) (w 0x19ea060c0c10cf5 0x1ba433d42e38c12 0x19d60f5885a8c13 0xa222bc4570cf5)) (q (w 0x7ac137402983d6 0x12660f5849884df 0x19ea244c1eb0911 0x7ac01c40bb8176) (w 0x19ee0f5879a8073 0x2162249c1eb0925 0x7ac443468383d6 0x1b8e0a981f483d7))))) (q (q (q (q (w 0x113622681ad0ac5 0x140a02fc05f0f6d 0xe6404f46e99212 0x2d42b746eb871e) (w 0x1bc626d87168adf 0x1c1603288610d35 0x27c1dd83351095 0x174e1c885170ba6)) (q (w 0x150a27dc4fb1199 0xcd41a045d38ba6 0x21407c82d2866b 0x684091811f0b3e) (w 0x14127886301fa 0x3f60d5842e810b 0x594063803106c2 0x23ca018c0bb0d36))) (q (q (w 0x1af2063c31d0666 0xe9c20541658492 0x8a40ad85f28357 0xdfc173859e849f) (w 0x102e16482990683 0x42217c3550cd5 0x461c883890dca 0xd7c162889103a5)) (q (w 0x9ec1dc837883a7 0x19241da81d306c2 0xd54002809f066a 0x4600883910712) (w 0x9dc22a842107dd 0x10843a682cc83a7 0xd7e3b686a084ef 0x143a1dcc0bd1049)))) (q (q (q (w 0x108c34844558492 0x9e405b806d059a 0x1a4a2f9c203000a 0xe72335c6630456) (w 0x17cc21486e585ce 0x1c5e00280b706ae 0x57c3f382e90871 0x9e436f82130e02)) (q (w 0x57e2f98357099e 0x1c5c05e820b0ecd 0x2f60af8355000a 0x15f20afc307000d) (w 0x54c0aa84c307fa 0x23ba0f8c1f503e2 0x8ac1e7420b838e 0xba418382da8427))) (q (q (w 0x9e421287010592 0x140368357099e 0x57a174c5f3016e 0x133c164867508b6) (w 0x11ac1d384e682bf 0xff422a86bc87fb 0x191c332812d0396 0x19dc35286b90d62)) (q (w 0x132c1cd835506be 0x4b40e583fc8873 0x1ae435886470cca 0xff61af86770d4a) (w 0xc2c19c83090871 0x108c21084130a06 0x1b413c80bd02be 0x142f98429063a))))))) (q (q (q (q (q (q (w 0x81c17480b706ae 0x1a34311809e80db 0x19c13c83890722 0x1b405f80b706f2) (w 0xb140238026817b 0x81e209884282bf 0xb14281837f0dc9 0x35415082a306ea)) (q (w 0x3c408e40d580ce 0x11c04f837f0706 0xde441283070096 0x1b417380bf016e) (w 0x3440a18384808f 0xd3c04f83410706 0x654099404b85ce 0x344027877b0126))) (q (q (w 0xc341fe86bd09ca 0xce418488d30616 0xb24211804b05ae 0x19c103831d008e) (w 0x2dc1bc80bd01aa 0x9e403683b9017e 0x4b41ec4047841a 0x84c32385d90666)) (q (w 0x19c056813902be 0x1ae433285030d76 0xb14211829d0d4a 0x19c05e8047059a) (w 0x9e406080b706f2 0x1b441280bf0772 0xb0c0338266808f 0x1cc137404b859a)))) (q (q (q (w 0x99c34d814f0592 0x9e406080b7000a 0x11c210806d017e 0xa8407885a8809f) (w 0x81c164837f0706 0x20940278067001a 0x1084025833705ce 0x9e405b806d017e)) (q (w 0x792023c047000a 0x12e1ce879708a6 0x199432383a70551 0x141c41f86bd0d76) (w 0x13e1a584a9095a 0x13e027818d1155 0xd7c02788230d49 0x12241ba83490562))) (q (q (w 0xe04412802100ea 0x12c1ab837f071a 0xb9c1a4834b066e 0x11c13c82c90586) (w 0xe34025404f8842 0x19e4288421072e 0x1d2036c52d03b9 0x1a0c0a288250042)) (q (w 0x9e4088806d07b6 0x16741a48421008e 0x1a0c412406d8a5a 0x1ce13c806f0042) (w 0x1a42049c18b02cd 0x1c7425684d701c2 0x8401682cd07ee 0x2de43a842104f2))))) (q (q (q (q (w 0x11c05b848906e1 0xbda05bc35510ea 0x21fa05ec09102a2 0xdfc1ce80bd0796) (w 0x59a05ec01100ce 0x108428a817b0ab2 0x2f433240bf8122 0x8c05f865f0d76)) (q (w 0xe743728091059a 0xa7c03380b706fe 0x108402382790022 0xadc1574067809e) (w 0x1b4469409185a2 0x19c027806d855e 0x20940a58818816f 0x208402583570702))) (q (q (w 0x24421080b70536 0x12ca048c067009e 0xc4447a86670126 0x8d401487e7005a) (w 0x2441c684b908a6 0x197c027842104f2 0xb603386a1008e 0xb411988e100d9)) (q (w 0xb6033804f04f2 0x234c229851f095d 0xabc15e8311084e 0x19c016802f11ea) (w 0xb62108279009e 0x1a40e9859d0739 0x209425c81eb099e 0xb400184930cf6)))) (q (q (q (w 0xb6210804704f2 0x19d413483370b15 0x9e4002835905b6 0xcdc427404f8842) (w 0x63403a400d801a 0xb24161871f0696 0x209405c8267029e 0x340238005009e)) (q (w 0x10840168399071e 0x1cc13b404f84f2 0x9e4016838f009e 0x115c16a402d8842) (w 0xe3c26782db001a 0x140628399104a 0x9e401680bb0842 0xb0c1a4804a809f))) (q (q (w 0x1413382d305aa 0x9e401680bb0842 0xd0c388404b809e 0x133c304400d801a) (w 0x34025404f88ae 0x1084016804f04f2 0x12e0fb83f6801b 0x9e40168421104a)) (q (w 0x1af2033c00d06ae 0xd7c35d86a50822 0x19c21f84a90a0e 0xc741c0838d0712) (w 0x13c16c88350e22 0xdfc05d80050842 0x341ab8279005a 0x12e256804a80cf)))))) (q (q (q (q (q (w 0xb64388882500ce 0x2ec0028421009e 0x341ab8279005a 0x19c02584d680cf) (w 0x1402782d90e22 0x341ab88250176 0x3613c8421005a 0x1a92016c3a70fe1)) (q (w 0xe407e404b872a 0x9c04c81db104a 0xc035801f0062 0xcd401b812704f2) (w 0x2084045800d0712 0x199409486470d4a 0x9e023865f0096 0x1941bc8633108d))) (q (q (w 0x34c04580270102 0x4a432383911042 0xe2419a804b0cca 0x49c023865f0d4a) (w 0xc605c8846804f 0x75418787050589 0x1bac19c808b0cfe 0x49c13c80050062)) (q (w 0x4ac332812f0c8e 0x9e023865f004e 0x1ac032803106f1 0xc24085811c806f) (w 0x6f4124848e8073 0x1fc2027c31b0212 0xe7c1de86a50666 0x9e41618413009e)))) (q (q (q (w 0x11c32f800d0d72 0xa7404780ad004e 0xe405c80c30d36 0x30c34d808f007e) (w 0xdc32380510172 0x1af41d3884c8073 0x11a411b82490666 0xe5418d81230d4a)) (q (w 0x21f4358404f8d72 0x1a44120817700cb 0xc5435286bd0666 0x13c1cf83bd1112) (w 0xa7401f87690396 0x1ae40048003011e 0x72c032400985a2 0x1bc01186770466))) (q (q (w 0x3435c8333004e 0x1a6c0558690809f 0x1a9435e804f809e 0x191c1cf83bd1112) (w 0xe9c027406585a2 0x21d435086470d7a 0x1cb418c87d8809f 0x1d407c84250242)) (q (w 0x3402382790d36 0x20c2c4406785a2 0x197c2ad854f012a 0x1a42f188fe80d3) (w 0x19c03786770396 0xccc02782490736 0x2403283950d4a 0x11c32f800d0d72))))) (q (q (q (q (w 0xdc3238051004e 0x2601c88750d42 0xb04412839b11f1 0x9e416880390012) (w 0x2609b86eb001a 0xe7c1d38165023d 0xe60e383d6806f 0x1d409d803707a9)) (q (w 0x3bc2ad85e302fa 0xde32f80b300a2 0x1884483886d0249 0x2104016839f0d7a) (w 0x29401b85110666 0x8424980c90912 0xa42ad85e3000a 0x3bc2a982130d76))) (q (q (w 0x19940598051004e 0x197c00686b90012 0x1784323402d808e 0x178c016884711fe) (w 0x14401380ef0ab6 0x1ae400486650166 0xb8c023865f001a 0x1c7441484b0805b)) (q (w 0x6341aa88ab05da 0x8433b87690146 0xde01686a110ea 0x61435e816910b9) (w 0x15cc31b8151118a 0x1aec176821307ee 0xe7c1bf82350b3e 0x1a443ed83731052)))) (q (q (q (w 0x28c053821d0d62 0x3435c82790176 0xd54004866500a2 0x1a8443a8021015a) (w 0x1a4201bc037005a 0x8401b83790fba 0xb4350887506aa 0x8406482e2805b)) (q (w 0x7c2010c009008e 0x151c2fb80b30456 0x1b6c31e863903fe 0xfc02081fd046e) (w 0xce35a86990066 0x7e430780b30425 0xfd421f81a90f62 0xde40198690806f))) (q (q (w 0x191c0e580370046 0xafc35886770e0a 0x133c3968413084a 0x209435d86bd09a6) (w 0x841c883930ba6 0x11c32f86b904f2 0xe2419a80090cca 0x8601686a5001a)) (q (w 0x14401385b90569 0x8ac023865f0166 0x2433283930d76 0x1a9413c80210176) (w 0x104c42f4009805a 0x219a010c6b107c6 0x242a016c3a708d6 0x10042a3816d02d6)))))))) (q (q (q (q (q (q (q (w 0xf3c27b85f50c62 0xce115846b09b6 0x147428682430d21 0xc4405980330d7a) (w 0x208433286bb061e 0x1ac433b83950726 0xb142098425050e 0x1a941c48335059a)) (q (w 0x1a6400686b904f2 0x2435a80470cbe 0x1fbc338403785c6 0x1a440f882430a8e) (w 0x1c7406580e700a6 0x17d41e586b50d32 0x17642a982a50d42 0x1a6435a80b30426))) (q (q (w 0xbec372403f8cee 0xfc3584041858a 0x1a840208287053e 0x1ad434c8677054a) (w 0x17642a9810107a2 0xfe35d80b30426 0x5840c882530e91 0x1c741c082cb0912)) (q (w 0xb3420582e70dca 0x11c13c8875053e 0x234c1718009001a 0x13e212803707a2) (w 0x10200bc1fb002d 0xfc00b86a1009e 0x1a6400686b904f2 0x9c35a80470cbe)))) (q (q (q (w 0xdc1e882e30012 0xa5200bc1010d76 0x13dc25e860d11a2 0x155c36986d10a66) (w 0x230422e85530aa2 0x15ac05a80af0a6e 0xad429d8672807f 0x72c35f86468083)) (q (w 0x4dc020803f0386 0xac41d0889b059e 0x1a6435a81fb05e6 0xb3c4608810807f) (w 0xfc054831702aa 0x1a840fd85250cee 0x199437582f3085e 0x11c32f8699002e))) (q (q (w 0x1ae400480270d6a 0xb8c35d8037001a 0x19cc22e86ae802f 0x22c0ea80c6807f) (w 0xf641cf8647026e 0x191a020c3d511fe 0x484065808b0ea2 0x4dc1248889023e)) (q (w 0xe841be80f3009f 0xfc167835109ba 0x14e17986b50d32 0x1f64188830b058d) (w 0x1cb4124888900cb 0x9e40298677084a 0x175c2f1855b05c6 0x1aec21786a10082))))) (q (q (q (q (w 0x197c0138009006e 0x1400686b9008e 0x1094032872c80a7 0x191a032c00d04f2) (w 0x1d6c0e181cb0282 0x19433b804f021e 0xca422282491112 0x1042f1855b00a6)) (q (w 0x8ac33286eb0732 0x11c32f8005002e 0x3435c8009004e 0x5e17186bb006e) (w 0xb435082990591 0x9e439683e30d62 0xdc00480270d72 0x1bac00b86bd0d76))) (q (q (w 0x37a020c399001a 0x1ac401686a10786 0x1ae41cc80410826 0x1aec01b8027001a) (w 0x2312020c0170d7a 0x1a44010802d0f7e 0x19941ad86250dc2 0x9e400b86bd0082)) (q (w 0xb8c013800d0d72 0x20e200bc6bb006e 0x1e141b34021807e 0x11b414886d10e1a) (w 0xe6c00b402d874a 0x19dc36280b08083 0x10433285250cbe 0x1060238027006e)))) (q (q (q (w 0xe9c1cf88d70d79 0x10600b80370082 0xe6c14c848910a5 0x1043508875046a) (w 0x240238279002a 0x39a00ac01705c6 0x72c06584a50baa 0x191c1ba846b00ba)) (q (w 0xce418486b10cee 0xb142098425063a 0x10bc14c86bd0592 0x9e443a80ad046a) (w 0x11c32f800d0d72 0x10600b8009004e 0x96c1d386210d79 0x127a027c2870622))) (q (q (w 0x1e423481070072 0x14d4180854d0f6a 0x178c34b877f059e 0x156c2b0870b0c26) (w 0x3a432385530aae 0xf941638677098e 0x13bc00486b50d32 0x1bdc02780b3002a)) (q (w 0xc8c11a839b0cca 0x10435080290d62 0x9c1718037002e 0x3435c80470cbe) (w 0x2418e835c8013 0x9c1cd86650166 0x197c00b82e3006e 0xe9c1ea4009808e)))))) (q (q (q (q (q (w 0x9c348803b0d7a 0xdc02086a1002e 0xb9408140398bae 0x14f430985bd0946) (w 0x178c2ee81af0d86 0x86c2e284bd01ee 0x11ac449878d07aa 0x157c01d86bd074e)) (q (w 0x429b86910b32 0x33c06688c1086a 0x2cc00486b50d32 0x54013839b0cca) (w 0x1ac400686b9006e 0x197c00b82e30052 0x1b4402086a1008e 0x140a000c0390dc2))) (q (q (w 0x232411c40098a26 0x1e3428284bb09c6 0x1ae435086bd08d6 0xe6370870d073e) (w 0x165401c80090d21 0x1b443ae83530a6e 0x3401b80150d32 0x5c17180290d62)) (q (w 0x10435080470cbe 0xe7c3b88001073e 0x601380370002 0x26305857b0471) (w 0xeba00ac88d0d6d 0x152c0cf4027805e 0x1a7c40986a08053 0x167c0178012806f)))) (q (q (q (w 0x110c29f82748027 0x661f583e90032 0xb1201cc78f0cdd 0xee184827b10ae) (w 0x18a2020c4db09e5 0x4a023c0b500b2 0x8ac27c40138722 0x14e10b8500809f)) (q (w 0x1661cb838d0c91 0x2841c182e7000d 0x95c12c81130282 0x4ac397400780f6) (w 0x19e196888a80cb 0x1a61e083c7013d 0xd02036c20f0c4d 0x442d3406f8612))) (q (q (w 0x1d6219825080e7 0x6a03cc25f0f91 0x4dc0ea401b84be 0x20e09a810c8103) (w 0x952022c24b0089 0x110c16f408f84ae 0x24e0ed86268123 0x189a04ac42b0c4d)) (q (w 0x106c31340a1882a 0x29610086268147 0x59a038c0710c4d 0x5f421640a782fa) (w 0x2c60be82148153 0x29a030c49700c1 0x29e1f783f3034e 0x6240c281990c01))))) (q (q (q (q (w 0x2e608b8072816f 0x2ee01782110cb1 0x2f631d85fb0c35 0x1a7c32385410f11) (w 0x2bc0f181f2817f 0x1bf407086848183 0x31e1418774818b 0x215a064c2870345)) (q (w 0x6d40c140d1804a 0x10ea069c1c71146 0x13a416740d5844a 0x39e20c84451176) (w 0x1d60e480750939 0x7d2074c56502e1 0x56c1f440f1921e 0x8a422587910896))) (q (q (w 0x3e61d3875c81ef 0x117c0b182810f79 0xe2419d809e81fb 0x2052080c13f0f46) (w 0x1b0426283510ade 0xe241de809e8207 0xf6c1c483348213 0xeec1d8809e8217)) (q (w 0xf6a085c3910216 0xdba086c3910212 0x143426588450892 0x7a404f410f8a16) (w 0xf2c0874111852e 0xe841e241138492 0x22343ea8261044a 0x45e147828d065a)))) (q (q (q (w 0x11ec0a4807d0a61 0x71c0aa81710b42 0x45c2e38783030a 0xa3419681c900c6) (w 0x61c03a407d851e 0xa3403e844509ea 0x18c3aa88bf0f9e 0x8ea03ac6d3065a)) (q (w 0x170c08c822d09d6 0x4dc04d8099039e 0x18c3e7810280fb 0x1a402c88328137) (w 0x192202cc005072e 0x1a6002838f0732 0x17f431e87d105f1 0xd1404f41038bc6))) (q (q (w 0x1d2c3484117867a 0x21bc15680988233 0x1a4c2b686868133 0x47e11486e2823b) (w 0x49639a80630f3d 0x1a42096c01d02e1 0x1bec45e4133814a 0x150443d4135863e)) (q (w 0x2da09cc69f0c8e 0x17a436985331176 0x2de2a985570e16 0x1c22034c0690c39) (w 0xfdc1f9843f07ba 0x6ec16682870046 0x542b1402384fa 0x1c34309828b0f16))))))) (q (q (q (q (q (q (w 0x12ec26e84df088e 0x1cbc39e85d70bba 0x1a7c19687410daa 0x1d8a00ac6990d6a) (w 0x1a7c3238541065e 0x894114857e8283 0x5163dd869e8287 0x20a41b7803b0f29)) (q (w 0x1a441c685030c92 0x1ab400586bb072e 0x4ac05981450002 0x4cc352865f0cca) (w 0xee00283550d72 0x22a415d80e911bd 0x15e436985b1110a 0x17642ed822503da))) (q (q (w 0x16fc39780b50bc6 0x18c35a81450e82 0x1baa074c69f065a 0x516002823d0116) (w 0x22426a806f0139 0x97411682310106 0x2c40708241028a 0x3a4093812f0c8e)) (q (w 0xe6c35d852f09b6 0xec35c81330d7a 0x1be002865f0d4a 0x32c3ef83990489) (w 0x178c143855b0eee 0x1a7c03187410ea6 0x44407080b08107 0x20c09382490732)))) (q (q (q (w 0x4cc352865f00de 0x1612037c03b0d72 0xd8c00786b10d9e 0x1ab415886990d6a) (w 0x1a435e40838002 0x1bc1cd86bb0106 0x1ae435283550076 0x2c407081148077)) (q (w 0x84c35d85230276 0x14e4077839f0aa6 0x4cc34f814100c6 0x2cc352812b0076) (w 0x1a42034c0050cbe 0x146c37f406f8cda 0x151c31884f709b2 0x8ac17b88cd0d7a))) (q (q (w 0x1ab40ab806f0d76 0x197c33280690002 0x113201dc03b0266 0x47c06a84f303ce) (w 0x1c2c36985330bc6 0xea42a985570ab6 0x18c29c80ef0746 0x904058406989b6)) (q (w 0x55c05b406f8fca 0x48c18983768107 0xe3c1cc83c3013e 0x90434880e106aa) (w 0xee01d81370d22 0x14037813b01c5 0x14dc01e82b880df 0x1cc40e6857f065e))))) (q (q (q (q (w 0x22ec0d6889d0b8e 0x155c38585330b66 0xf60ab80630aa6 0x199201dc1190075) (w 0x2c6059809d872a 0x1bba05bc005032d 0x1421e40e1800a 0x446002822c81c7)) (q (w 0x6e208ac00503a1 0x141d94119800a 0x48e002822e823f 0x2020a0c0050325) (w 0x140474081800a 0x16002807c811f 0x19201dc7a70075 0x5ac3b040658456))) (q (q (w 0x192a03ec20b038e 0xea033c64300ce 0x3241e9414580da 0x156c2d985e30eaa) (w 0xf4a064c32d0aae 0xa1c1cf87550e4a 0x52619687930e3a 0xe7c41b80d906f1)) (q (w 0x31c1b0826d0fae 0x52406580eb015a 0xd5419680630192 0x324440814881b3) (w 0x146403340c980c6 0x20cc04c863f0c8a 0xac00187d7073e 0xd843f4826d004a)))) (q (q (q (w 0x2b40598127025e 0x2a426b80c902de 0xbc196835501b2 0x1464089400380c6) (w 0xc4244025805e 0x118c01d81450e42 0xacc40240038076 0x19e23584410f72)) (q (w 0x145c08780b90df9 0xe4404f4099876e 0x2cc01940a9876a 0x1a3c34a86630d12) (w 0xa1c359874b0cfa 0x9c0548833072a 0xc20b852705fa 0x2e60a2803b005e))) (q (q (w 0x2b406380db0ca1 0xa1c32685270066 0x1c7441983950726 0x197432d86530152) (w 0xce01786590caa 0x195c1c980670a4d 0x195433080270066 0xc05c86590cba)) (q (w 0xce01d802f028a 0x14ac054813f00e5 0xc019869d004e 0xc06280278076) (w 0xc01780988007 0xec108803b004e 0x19f400786868007 0xf24281400f8d66)))))) (q (q (q (q (q (w 0x119c388402786aa 0x209a019c6eb0f3a 0xbc40440678a56 0x9e013852680e7) (w 0x9e443a84230065 0x5542fa81a48067 0x130c0f081e302a6 0x198c37882f70426)) (q (w 0x2b4102867d0066 0x3a019c6b310ea 0xd8c2358033040a 0x75c15886e700e6) (w 0xfea007c721004e 0x149c342838b066a 0x9e00782050d4e 0xce01780110d45))) (q (q (w 0x19c39f87fb0d0d 0xcc23582050d0a 0xce26d82b10dce 0x9c01980110d51) (w 0x514001803b001e 0x1f3406f866a801f 0x13f434986870b46 0x15a402c82b10dce)) (q (w 0xc0a2800f040a 0xe01d82110076 0x78c06585910299 0x20a41388223044e) (w 0x27c09286290ede 0x198c1cb812b0166 0xd54359839b071a 0x18c01786890cfa)))) (q (q (q (w 0xc24b875f0ca2 0xec102868702ae 0x10c3c9400f828a 0x128407580e10196) (w 0x88432087d30106 0x1a438d8127025e 0x18c33e86b3092e 0x55c17b866309b6)) (q (w 0x11443a886408023 0x20a4068802b0196 0xd343f48775007a 0x4405680b5015e) (w 0x3c29382f70cc6 0x194434a868702ae 0xbc1aa82050cfa 0x14a424b875f028a))) (q (q (w 0xc01d841f07a2 0x14cc2e3400f8d66 0x9c40cd8557114e 0x18a43e580ef0ede) (w 0x460318157024a 0xc294800f09ad 0x14a4080400f8076 0xec00782050d0a)) (q (w 0x202c01d80250006 0x84401d8003092e 0x1ecc35240038076 0x1a8424c83930d62) (w 0x16cc02b400f8006 0x155c0aa812d0a6e 0x152407580f103c6 0x159411580b300c6))))) (q (q (q (q (w 0x12f42e786c2804b 0xe9c1488039017a 0xae07d80b6804f 0x1abc29b815d03e9) (w 0x151c27680f906a6 0xce1d3863d0c72 0x8e42c3870d1191 0x4cc25f84e3116e)) (q (w 0x1a64019878d101e 0x1aec1c986a5074e 0xce1ef80030d42 0x8e40e381b30805) (w 0xe9c235880f00a6 0x6413181888073 0x1fac06088171162 0x15e42a385e90bbe))) (q (q (w 0xe431e86370c76 0x17fc019813302ae 0x125423e82cf0b2e 0xf7c35a86990b7a) (w 0x1a7c00086ad004e 0x1a8435d83930d4a 0x1cdc20440198006 0x18d437c40278652)) (q (w 0xe9c35c846b09c2 0x9c00c83930d4a 0x1a7c1d380010d5a 0x197c1c9800f0d4a) (w 0x1aec24c86b108d6 0x1af435c80030d42 0x1843278130801f 0x11cc34880a5007e)))) (q (q (q (w 0x1a7c35c86b50d32 0x6600186a10d7a 0x1c1c24e80a10919 0x18c42bc833100c2) (w 0x18b4309862b0b62 0x554460402787c6 0xfc09888cd004a 0x640138133004b)) (q (w 0x1ac435c86a10d32 0x15e42ad80030d3e 0x18ac2d886310a8e 0xb3c356862d0c26) (w 0x1a6424a85670b7a 0x1a7c31282ff0d6a 0xc35086b90d7a 0x9e1b280ea8033))) (q (q (w 0x1ae4019c5a30265 0x197c00c800f0073 0x13dc31785df1166 0x1ae435e800f09b6) (w 0x6600186a10d3e 0x72414780b10b35 0x1a643a781330f8e 0x1b8431885470d6a)) (q (w 0x184c31585b10c4a 0x177c45986a50c5a 0x1af426d84f70c5e 0xc9c22280030d42) (w 0x197c00c869f0d72 0xe9c0254019801e 0xee00186bd0d42 0x151c198832d0049)))))))))) (q (q (q (w 0x159c31e870f0ab6 0xb3c239880d038e 0xc842b185bd092a 0x1a6401d813300c6) (w 0x1ae435e86a10d6a 0x8a411280030d3e 0x3c32f822b0cca 0x184c30340258032)) (q (w 0x189431686e105fe 0x1a6401284410dea 0x136c35c86a10d6a 0x894001869f0d7a) (w 0x9600780190452 0x177c01dc8b30095 0x136c22284f30c5e 0x1a8434f86b90d7a))) (q (q (w 0x3c11586650006 0x1ab200cc019004a 0x9627780170066 0x2d413985650285) (w 0x2941f083ed01a6 0x17ac30980250d22 0x18ac31685790a8e 0x1ab422086f50c62)) (w 0x13bc32f86b5002e 0x1ae415886bd09b6 0x25801e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644874441),(1,1761333),(2,631412290930379380057690964104),(3,77679387575490026620911749),(4,4259615214973086985745635910923229260908281902),(5,4612194980714175078429),(6,16175112393),(7,9372063014103637000245),(8,17614360282425264705092823679706013716),(9,123709689544806),(10,614078710388724329625340575776),(11,138555109974217),(12,628948502213127245533375316021),(13,32039854985043498058162197),(15,7674638256168252850309),(16,479164097896708586432611495425655628365849),(17,4706086067456739052640894651785264),(18,76775940211563934220124213),(19,84628312646250248966144008),(20,1783485376896278532),(21,95669055627419),(22,15237519568273341603919),(23,2040039),(24,125907571548307),(26,15348082927576656674823),(27,103372308125991632708026390),(28,9150665993196761743413),(29,106394622418282895381291081),(31,1012719580152844824450391343129),(32,208915733127276),(34,62266579616683673146015888),(35,18135842833758628912242693),(36,2576175537922622588514282166984740),(37,16644284512),(38,9408924972111030304968),(39,1711436585125715997),(42,874016801191287242531287539721),(45,14508622630536774728990728),(47,10330505473189151449105),(50,37783433305404294717218841),(54,2039848),(55,42540427928838136746249643871542091817),(56,110510650499112),(57,2039910),(58,2556477962420886202241935869930525863129012786327024115737),(59,7674638256168252801037),(60,32039854985043498058162180),(62,4169428075403597389832),(64,999896434592587918),(66,42374172997506639345862977524197367940),(67,71938096854073946101915783),(70,8523413693230765957263),(71,76171219011327288455700637),(72,911231467481404650877782196265),(73,11879456808),(74,136904835670056),(77,255944746921214765512029718413402192626781014425149465),(78,16644841500),(79,14631420108),(81,132506789404712),(82,1499176),(83,70126147164355527891656745),(85,12282208403),(93,16710942744),(95,99141067694259250158682137),(96,1387137824704372755),(105,911213334036886345598858813481),(106,1387177408666705940),(113,140204578291884),(115,28135300469020532069232304747031250388287192449030),(116,41210124660775008622347162195580944409),(118,1405117107302171006416665046932851714827665416),(123,4612235513113841410093),(124,103367843513969610435272711),(126,1130529414310109317),(129,15938558893469087686688),(130,10367340402996542652436),(132,15101321420),(133,1153061707440529568),(134,140752589553824),(136,12685000861),(138,16174760113),(139,123709689569425),(140,140203907596445),(141,932349587209011350),(142,623990695286736554524389654569),(143,8191178622027387027601),(145,9335137998563561824445),(153,2031656),(154,314473646016451016044577366048),(156,614078711089628541882651115545),(158,1013423728363749521),(160,1148550411701772471),(161,14610384314609596538926),(163,10367642179909597126688),(185,477416199010238508),(188,347127895643040239978147344869288372674693),(199,16711598104),(206,37480832969660160073408558),(208,9408771827179080302737),(213,124826276857168573766492198),(216,140203907317905),(219,33854018585804027585839148),(223,140202833830071),(228,13577366650331427348521),(236,72845455256526777952116878),(260,9224493533224059527255),(271,1022421581635739802),(282,16980574414),(287,136354073247823),(291,68623971425745345577507974570825662468),(294,1040432131183337622),(295,4612194981816908029997),(301,3579091736498079531030),(306,125908712800453),(309,1139510764839837717),(319,1540284404982276118),(322,8412697197792869286036),(329,15237506057473787895815),(339,9408879933364500881543),(341,140754602909886),(359,15053020595190753755202),(368,114860939934234693262360653),(369,2031668),(373,37780887443024900887027720),(375,1657456611449118793),(376,24181209932196912868524040),(378,1490984),(382,16711942240),(385,1842030525603495980),(386,4685981958111276752969),(395,4612122919274396745760),(425,1540282755445891091),(430,3579028655863706599444),(431,1753174),(436,1540300897656692758),(444,9798992004),(445,327704),(446,15237560095721782919194),(451,5152286703870634715870868393869454),(487,1878069768117198868),(496,107605761626495690282967060),(499,4237311749177297981555786200275051154778791982),(504,487301963791058876397327453678848872620036),(511,60147527905544420282515464),(514,9445881510652964102334),(518,1085494518957596873),(519,1085494519158923462),(524,309519165997544756919495245870),(526,1148544912465666193),(536,2039915),(538,1823994134176776196),(539,7748194943147316844747545991725117),(551,262474421489161483201370275844),(556,1769950938648330244),(560,9408965491310919418006),(561,16711745608),(562,4685968444013859553312),(568,13134644792563942072388),(572,945896811412547764048678862926),(578,17114734799),(579,1153061708514443439),(584,16845930644),(588,1139537709519003701),(595,250085952787434856848308748308),(603,139654687866904),(614,7261734054629727131314445433454662),(637,13171538247721515458585),(639,1010191112170163810792387452994),(641,2072782),(649,140204712779959),(656,208915598368821),(659,16913473660),(667,1787965337157812228),(668,29319919442325929816432660),(669,3514649),(670,3547421),(673,17114792161),(674,3514653),(675,3547445),(676,37780887443024900887068680),(682,2892057),(685,3547417),(686,3219739),(689,262470492037476332793191841836),(692,140204444524745),(694,38388006967746293205286953),(695,11363433067675876794373),(698,34156139337704901708029969),(699,13825712261),(700,3547433),(703,1783483730447679532),(704,1819512527466643500),(705,140202833264782),(712,2150190453584585897409895756611588),(721,4612194980714644938793),(722,108203546837467422681391177),(725,1265563178176503830),(728,3449161),(729,3481929),(730,3514697),(733,1878069771338817572),(736,16711385116),(738,123314603042287727034376258),(741,3137879),(743,3514711),(745,140203840512201),(751,3514721),(754,4686035998008270110752),(756,3416421),(757,3449189),(758,3481957),(764,140204511797470),(769,1148550411634589886),(774,1540298698364862486),(776,4612235516962065334352),(777,3481969),(778,115458654150789),(780,1564798),(783,38388006967746292936851536),(788,18135842811238431282331656),(820,38388006967746292735189021),(821,1135007172124975157),(828,14093884491596093415511),(831,74961075566961964667256977),(845,136349240836228),(855,15089733919008555704326),(864,12618036868861838114889),(867,1720444885033271358),(868,34156213174253781957345348),(869,28412966809682178847457300),(870,28412966809682178847457288),(872,3383639),(873,3416445),(875,10330613570575056158737),(876,37783433323428041827393568),(877,14093884498193834369086),(878,13208945173718406717513),(880,3383679),(883,16107044936),(884,140754603188414),(885,1687709),(886,11363757328498918924313),(889,16644317280),(890,1711436586065731685),(892,4686022494356415168544),(897,436899197473046560),(901,3416373),(902,3383655),(904,1044949476249731207),(905,115465033918152339079282710),(906,4612235490570833117204),(908,4612235513113841639501),(912,16711352344),(915,3579028678406714949640),(916,14499438108649850052614),(917,208923115102330),(925,132506789404744),(926,4612172460518827065376),(937,4169401049959085899784),(938,99136086609449551411879961),(939,77380587624830883626475607),(940,16980033564),(941,4169450602749797728288),(943,16711024712),(950,16711860310),(956,1878069772278440037),(959,1585329197751574560),(963,15237506057473788264470),(965,279808000370424893023302664236),(972,16644685981),(974,10537312390),(976,9445818456959444705440),(978,3209972179399069605907),(980,13208364209365737611302),(981,15385071001762416369684),(983,15237474523479968129046),(984,13577375657532561612848),(985,4685981958111478079561),(988,1711437685778686053),(992,1603340847884836932),(993,8052809885368284702762095335383058),(995,12101424440460527869977),(997,14508622630536774728974344),(1001,100067437314064),(1004,1148548762098712766),(1009,139104865697998),(1010,1153054008510218385),(1013,10920936384940078211079),(1014,4686035998007800332320),(1016,29319919473846178935898120),(1022,1720444885033402462),(1023,8892267488468502978700),(1025,12986944728737324933137),(1027,255044968012293734397047472136),(1028,16711991398),(1030,1720444885033271343),(1035,1603340847884836900),(1037,1585320400517308441),(1038,37783433305411991298613273),(1040,16644841678),(1043,140754200338633),(1046,12618036865012607426579),(1047,1612345296145604655),(1053,17114800360),(1054,14093884498192760496175),(1060,16712073328),(1073,136351724003460),(1077,1711436586065240109),(1078,131957436235919),(1080,107599010140683813456879657),(1081,10330613552982870097937),(1084,14093884498193632993367),(1093,4686036006804967432272),(1101,119687567288493311217205314),(1104,1148555360645005502),(1106,124826276812127629019258942),(1110,9187564042126802657476),(1111,38388006954235494054682697),(1114,15385147569556372758569),(1120,15089828501747556081668),(1122,14093884498193834369118),(1125,1585329197751713865),(1126,11363757328497979400217),(1135,14610330271413866733609),(1137,208915598770227),(1144,12215132256),(1147,631424986754742959875395158166),(1150,1010265461698437987236542365762),(1153,1121524412534620260),(1154,1121524412534521928),(1158,2039860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x13bc00b80390d59 0xd429b4033801e 0x30446f80b50982 0x55c04883e107d2) (w 0x1ab401982250266 0x197c35a8699002e 0x1b4c27780030d42 0x18ac2f586310a8e)) (q (w 0x1114279862d0c26 0x136c35c8019004a 0x233200cc00f0d7a 0x157422c80f502b2) (w 0x33c11c81730b26 0xd4c363880d0432 0x1b44370837d06d2 0x1a6431886250a8e))) (q (q (w 0xd441d584db0d6a 0x5ca012c0030d42 0xeac37086c7101a 0xcc2eb803a8067) (w 0x13dc435822b0cca 0x1ad434f80250a42 0x3c26d86b90cbe 0xc35080190d7a)) (q (w 0x1ab401286f4806b 0xd426d84ef002e 0x1af4007865f0032 0x5fc3d840198d72) (w 0x1a4405280e703de 0x1ea436d84c3105e 0xa4c309882d0b4a 0x151c368870d0dc2)))) (q (q (q (w 0x13dc31886250c5a 0x11ac26d86b50d32 0xc141d683ab051a 0x9600186a10d3e) (w 0xc35087b30095 0x1a7c012822b0cca 0x7403c40258cbe 0x222c23888170e32)) (q (w 0x5c356844107be 0xac426d84ef0d6a 0x1b842f588c5075a 0xc35086250c56) (w 0x1ee400b86ac803b 0x94277801d006b 0x1ae435e800f0032 0x18dc3698034803b))) (q (q (w 0x64012801d0cf2 0x3c27780030d42 0x4ca007c6b90d7a 0x4ac196872700c6) (w 0x1ac433286a5051a 0x1aec24c839b0726 0xc34f86b90d42 0x150c35240198cbe)) (q (w 0x18c0138754803b 0xf3c2a985af014a 0x1ab2012c0030d42 0x29434d85a30506) (w 0x143c3ec8491054e 0x199405586eb0916 0x1a9401280ad0166 0x90c32f869f0d72))))) (q (q (q (q (w 0x4a012c39f001e 0x9428e81bf080a 0x4e00782430d62 0x132c3ce8615000d) (w 0x143428780dd10c6 0x90c375848b0342 0x13c43ad4007826e 0x191c09781cb01d2)) (q (w 0x1a9419680a5000e 0x197c34f800f0d72 0xe541158665073e 0x1ac4009822b0cca) (w 0x184c03a80a4800f 0x176c2ee85790b62 0xcb41e985e30bb2 0xc35086b50d32))) (q (q (w 0x3c27e86b90cbe 0x1c007869f003a 0x52003c0190d22 0x5e400f40138256) (w 0xb440458081012e 0x2142bb80c300f6 0x29200ac1370486 0x16cc2ad85dd0042)) (q (w 0x191c05f812f0b6e 0xfe435a8699002a 0xe7c35c869f051a 0x7600186a10d4a) (w 0x4e2009c22b0025 0x1baa010c647025e 0xfe40078015079a 0x1a8414686a50042)))) (q (q (q (w 0x7432f80030d3e 0x197c35280130cca 0x3fa009c00f0d72 0x1bcc2c1812101ae) (w 0x142c27581bf07a2 0x21b41ca851d0486 0x147412183f90a1a 0x3c00c80070026)) (q (w 0x6400983bf0d22 0x1e0078691000e 0x4e323841d0dd5 0x1da00ac5d3000d) (w 0x41c09d809300e2 0x156c29e8647007e 0x18c418e83330b8a 0x8ac095804f0e7a))) (q (q (w 0x1a8435a86990166 0x4c33240198006 0x2940ab800b0aea 0x197c00b86ad0882) (w 0x126435d8007001e 0xc35086910d62 0x5435240138d72 0x29a009c00f0026)) (q (w 0x42a00ac0e301fa 0x5e352851d0de6 0x1e2c31684df07cd 0x1f0436485ed08de) (w 0x34a00ec3df0882 0x8d2012c5730c1e 0x16ea013c6bb0a26 0x1dfc39e85d903da)))))) (q (q (q (q (q (w 0x1201ac3290882 0xce40d0806b00f6 0x1609b8243010a 0xd7401a801b0039) (w 0x143238333025e 0xac435a86990dd6 0x19941d2839f07f2 0x93c1d084410032)) (q (w 0x435680030d42 0x13643bc40058d72 0xd9426688f70bea 0xe7c1ef83f90196) (w 0x643328137000a 0x9c22082430742 0x1ab400780130d22 0x1a8432f80070002))) (q (q (w 0x23f2002c6b90006 0x177c012830304fe 0x17bc2f482250da2 0x93c43885a30bce) (w 0x1ab435a8699014a 0x1ae400186a10002 0x4ac18b80188037 0xccc30840198456)) (q (w 0x684230864709b2 0x6433281370dd6 0x1104121801b0196 0x1ae400086ad004e) (w 0x3c0098691000a 0x1c00b80070cbe 0x13143d74001801e 0x1b2c35040058aa2)))) (q (q (q (w 0x12143f140078006 0x4ac00383a70d7a 0x1a94332838d0166 0xc35083930736) (w 0xaa003c0010cbe 0x218c34d811b010e 0xcfc04581d9003e 0x2ac009c6eb001f)) (q (w 0x8dc0ef8691002f 0x1ff4363864708d2 0x175c31d81371006 0x207436885cf0cca) (w 0x197c00083a7006e 0xa3400386bb09b6 0x1a7c00186a10d62 0x152400280ea8033))) (q (q (w 0x1a8405980a500c6 0x27432f80030d3e 0x1aec00c86a50d22 0x1a84358828d000e) (w 0x1635e869f0006 0x189200cc7990cc9 0x11a426c84f70f0e 0x96c1cf850d0a16)) (q (w 0xa34095822b0a36 0x92434f80030d42 0x208200dc65f0002 0x6c00c401d890a) (w 0x14242801d0d4a 0x1ac414680070d76 0xc34f80010d42 0x1b5c2aa8802800b))))) (q (q (q (q (w 0x1c4c41e8008800f 0x1b842f180d505c2 0x156c38586d30da2 0x18c07585530aa2) (w 0xfe424b8289014a 0x292004c3a709b6 0x17442ad80eb00c6 0x1ad434c800906da)) (q (w 0x1aec32f869f0002 0x1a8435e83a70932 0x172c1b440098006 0x1abc30282cf08f2) (w 0x66144828f0e52 0x18ec3fe84690025 0xb8400c836d0b9e 0x77c12386250bae))) (q (q (w 0x1c0048647016a 0x207433281370156 0x1a6435e84db074e 0x1a7c00084970d6a) (w 0x126435d83f90cbe 0x1a4412080030d42 0x16ac0754007800a 0x18c14280ad094e)) (q (w 0x1ab4051839f0996 0x50430182ab0a12 0x146c026848508fe 0x1a843488241000e) (w 0x197c001869f0002 0x103c4104007800a 0x55c1b586ad050e 0x197c37688cd098a)))) (q (q (q (w 0x1a8424c86bb0002 0x1b442a9870b0006 0x199405980eb0aa2 0x1a440528063072a) (w 0x1a7c00280070d4a 0x48c11a40058cbe 0xcbc22986470fca 0x4417886ad063a)) (q (w 0xe6c33280b30256 0x435a86990a46 0x1a8414686910482 0x4cc32f80630006) (w 0x26a003c69f0d62 0x1c2c36885b31136 0x154c2a885570a6e 0xbc40778155064a))) (q (q (w 0xa34115812b0c52 0xe1c08f400980c6 0x3c08882310112 0x8423481df0fca) (w 0x90435e83a7115e 0x1a7c350828d07a2 0x12143754011826e 0x199405580110027)) (q (w 0x1ad434c80090023 0x197c00186a10002 0x2cc00840098d3e 0xc000865f0012) (w 0xb8404d40098d62 0x1b4c36885b30bc6 0x15442ab855b0e16 0x4ec00b40118aa6))))))) (q (q (q (q (q (q (w 0x84234866503be 0x136c1d388af103a 0x1aec004851b0d7a 0x1ac41468133000e) (w 0x33c065869f0002 0x143488241019a 0x1e00186a10cbe 0x55c35e804d0d59)) (q (w 0x8ac09586290fda 0x126435d80010166 0x1a7c03180030d42 0x134404640098cbe) (w 0x120c0ba824d0382 0x4dc120825d0222 0x3ec08d8044802f 0x4dc12081df022a))) (q (q (w 0xcbc09787f08033 0x1bac240800e8037 0x6405581370482 0xe3c11f8478801f) (w 0x1ca437083990c0a 0xe9c401801b0bae 0x1a8434c86bd09b6 0x18c00084970006)) (q (w 0x3c323851b0cbe 0x243328019002e 0xfe424c86bb014a 0x32c34f8001000e) (w 0x197c0028691019e 0xfc2003c0030d42 0x130c0aa81530e1a 0x17c17586290aa2)))) (q (q (q (w 0x8ac05980630252 0x4a4082805e8013 0x4f408d864701e6 0x8ac410865f0166) (w 0xe4c35d83950cca 0x1a7c00386a50de6 0x1434882410196 0x14b41a4810c800b)) (q (w 0x3e1a5867e800f 0x1e35286f3000d 0x714111819d0f55 0x1f2c31485530656) (w 0x55c02e88730fe2 0x18a200bc12b0166 0x1f94037822100a2 0x1d5c00b401b8696))) (q (q (w 0x125c35d801b0c8e 0xc35082410002 0x197c09580b302ae 0x1f0c0148106802f) (w 0x14ec2a2805d102e 0x163c31480470bda 0x2cc466822b0b1a 0x6e0ab812b0f4a)) (q (w 0x6c35d8523002d 0x197c00186a10d32 0x1ac434880050002 0xd2c25a40178266) (w 0x21cc234843f0c8e 0x17b429d8879102e 0x161c2c6858f0dc2 0x1a8432f800103ea))))) (q (q (q (q (w 0xb3a00ec1570006 0x1b3402488c108ea 0x17436c8317089e 0xe9c26d8157025e) (w 0x3e0078646803f 0x7405a80af003e 0x1ad434c825d0442 0x1a8409b80010cbe)) (q (w 0x32c02d401d8006 0x191c097805d0032 0x1af2010c1c303be 0x904010801d0026) (w 0x3435681570cbe 0x41cd86bb0156 0x71401985628027 0x1f2c2a88147044a))) (q (q (w 0x17409788730c52 0xcc0818436803b 0x6142b885790dc2 0x2d400f82250b22) (w 0x1743d286d9003a 0x3dc1d38157025e 0x19fa00ec3df09b6 0x74323834b03be)) (q (w 0x1aec009851b0d7a 0x5c332839b0156 0x1ad434c800d0d5a 0x1a4400280010cbe) (w 0x4cc00186a10d62 0x218c20685768027 0x45400c80fb043e 0x1cec120808f04ba)))) (q (q (q (w 0x3600681370562 0xbcc1128229036d 0x1bac3f685e50df2 0x19941fc8497025e) (w 0x1af426d83a7103a 0x197c24c86bb0282 0xac439d80030d42 0x43488013000a)) (q (w 0x207433280ab001e 0x50435e84db074e 0x1a4400282b10e76 0x4c24c86bb0002) (w 0x3e00186a10cbe 0x32c097805d07fd 0x191c07d821f080e 0x77c08a84ab0032))) (q (q (w 0x9040068257001e 0x136c1d3881d0cca 0xac439d81410d7a 0x1a8432f84990d76) (w 0x1a4400980a50006 0x140038001000a 0x634882030002 0x2022002c02f0d11)) (q (w 0xc3b6802f0f66 0x118c00088490002 0x410286950002 0x361028000800f) (w 0x1e000800705f9 0x3e3a984bb00a9 0x42fc83cd0a05 0xd7a003c00709ca)))))) (q (q (q (q (q (w 0x3c03240038006 0xa34196812b1036 0x1a3c3448693031e 0x4017867d0006) (w 0x2003c00d000e 0x1e003800f8b82 0x1e003800d0d01 0x1e00382fd0001)) (q (w 0x11a009c3a70d29 0x6040fa401782aa 0x156c2a381ab01de 0x2cc1ea85e30bae) (w 0x5cc0d981aa8033 0x89c1ea84650bae 0x1a2c17a80190446 0x4017868908d6))) (q (q (w 0x63c00040198d2a 0xc0098019003b 0x4e00382b10dce 0x4009812b031d) (w 0x1a4c30c86e88027 0x6600084fd0a32 0x195a00fc09509ad 0x6400940218422)) (q (w 0x1fb434a4013801a 0xe9c33440198456 0x2c482883a804f 0xac4373801900da) (w 0x15a42d180208033 0x1c00c80008043 0x200cc0030026 0x9c25b837b0042)))) (q (q (q (w 0x6409580bb0dce 0xc00382b10002 0x170400680130456 0x1e00082fd0002) (w 0x400383930a4d 0xe2408b810c8027 0x14ac00488f10c82 0x1a2c3408689051a)) (q (w 0xbc001867d07a2 0x4009806d0002 0x740008205000e 0x7a004c001040a) (w 0x1aaa00cc0010a56 0xbc29588270016 0xac448284d68017 0x55c27d8870803b))) (q (q (w 0x63c005852b003a 0xac437380010032 0x4c0038009001a 0x1b40004007801e) (w 0x1c1cd85268013 0x1cc000400b8002 0x15bc0678536801b 0x106427988e30c1a)) (q (w 0x3e1d085210afe 0x3c009c2050cf9 0x20b417781c91196 0x1b4401686170bba) (w 0x16d42d985470da6 0x1f42db85af0b5a 0xa3419680630eaa 0x2c000800d08c6))))) (q (q (q (q (w 0x1a52006c0090006 0x81415889051076 0x238c2b78434801f 0x18b43f585810182) (w 0x8942b980250a8e 0x22d412785f10bda 0x11040ab88710b46 0x1cc1d3800f801e)) (q (w 0x66000800b0006 0x9e4018871106f1 0xac4482811d0046 0xc7424d820508d6) (w 0x18dc36980410c3e 0x1cc27788c50ada 0x340398019001e 0x4003800b0012))) (q (q (w 0xbf400080130862 0xfc27f400b8002 0x3603188070e06 0x1c8400588490001) (w 0x2e00082110002 0x1e0058395000d 0x2005c3a90269 0x14e40044005800a)) (q (w 0xc1d3869304d6 0x1a2c008800c801f 0x136c002828d0016 0xe9c33e8009001e) (w 0x4ac3ac400b8006 0xc7439584b4801b 0x173436985b30f8e 0x161c2b7400f8b92)))) (q (q (q (w 0x50c0b98537114a 0x39438a82250452 0x1b04416836d098a 0x11dc294800f01f2) (w 0x22bc34587d308d2 0x1a4c26d8005051a 0x4005812f001a 0x19f40048007092e)) (q (w 0x43af8003074e 0x27a005c007092e 0xe441c481090f42 0x36294868511e2) (w 0x2e0058001000e 0x52007c3970d25 0x82413284870992 0x1b344818687073e))) (q (q (w 0x18c33e849701da 0xaac04f800f051a 0x1a5424286190a52 0x1c00180090016) (w 0x19ac00b40118002 0xe7c44d81190a6e 0x198a009c68b0cfa 0x19f4343801b0dd6)) (q (w 0x14a4155809f001e 0x2c34a84850c32 0x400380030012 0x16d42e7809a802b) (w 0x5e2fe85fb0a8e 0x13241ee86dd1141 0x27c13288ac8033 0x4c00b8019002a)))))))) (q (q (q (w 0x19f400880cd019e 0x3c27782dd0d16 0x186429482ab013e 0x240058695090a) (w 0xe00080070006 0x1fc1a387ff0221 0x4ac32086630362 0x27c0018127025e)) (q (w 0x186429484850556 0x1c00080050d2a 0x1c000800d0016 0x400384970ebe) (w 0x43908001040a 0xb8c000c0010422 0xc000890c8007 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R u92 Z1425 92) 96),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨(R Z298 u69 69),Z1757,Z2838,(R Z4053 u27 27)⟩,⟨Z671,(R u37 Z1972 37),(R (R Z3233 u59 59) u64 64),Z671⟩,⟨Z992,(R u110 (R u101 Z2310 101) 110),Z3524,Z992⟩⟩,⟨⟨(R u65 Z63 65),Z1500,Z2685,Z3866⟩,⟨Z405,Z1800,(R Z2882 u52 52),(R Z4130 u60 60)⟩,⟨(R u79 Z774 79),Z2017,(R u96 Z3303 96),(R u79 Z774 79)⟩,⟨(R u85 Z1103 85),Z2383,Z3632,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u79 Z1585 79) 96),Z2764,(R Z3902 u27 27)⟩,⟨(R u106 Z501 106),Z1863,(R u57 Z2926 57),(R u106 Z501 106)⟩,⟨(R u96 Z817 96),Z2048,Z3328,(R u96 Z817 96)⟩,⟨Z1180,Z2420,Z3668,Z1180⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1672 1) 37),Z2800,Z3939⟩,⟨(R u79 Z557 79),(R u37 Z1908 37),(R u57 Z3117 57),(R u79 Z557 79)⟩,⟨Z925,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3452,Z925⟩,⟨(R u57 Z1242 57),Z2511,Z3763,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R u92 Z1433 92) 96),(R Z2642 u123 123),Z3823⟩,⟨(R u79 Z334 79),Z1770,Z2842,(R Z4058 u27 27)⟩,⟨Z698,(R u101 Z1986 101),(R Z3259 u123 123),Z698⟩,⟨(R (R Z1015 u28 28) u52 52),(R u110 (R u106 Z2356 106) 110),Z3564,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z67 65),Z1518,Z2692,Z3875⟩,⟨(R u65 Z446 65),Z1811,Z2888,Z4140⟩,⟨Z788,Z2025,(R u96 Z3308 96),Z788⟩,⟨(R u85 Z1111 85),Z2390,Z3645,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u79 Z1589 79) 96),Z2770,Z3916⟩,⟨Z506,(R Z1868 u108 108),(R u121 Z2939 121),Z506⟩,⟨(R u21 (R u1 Z849 1) 21),Z2054,Z3341,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1195,(R u79 Z2426 79),Z3718,Z1195⟩⟩,⟨⟨Z177,(R u101 (R u65 Z1703 65) 101),Z2806,(R Z3986 u27 27)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1934 101),(R u121 Z3143 121),(R (R Z588 u28 28) u44 44)⟩,⟨Z936,(R (R Z2193 u44 44) u59 59),Z3500,Z936⟩,⟨Z1282,(R (R Z2563 u52 52) u58 58),Z3776,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u92 Z1439 92) 96),Z2675,Z3828⟩,⟨(R u79 Z346 79),Z1782,Z2855,(R (R Z4062 u27 27) u60 60)⟩,⟨(R u110 Z715 110),(R u101 Z1996 101),Z3292,(R u110 Z715 110)⟩,⟨(R u85 Z1060 85),(R u110 (R u106 Z2366 106) 110),Z3570,(R u85 Z1060 85)⟩⟩,⟨⟨Z87,(R u96 Z1540 96),(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨Z470,Z1818,Z2907,(R Z4151 u60 60)⟩,⟨(R (R Z801 u15 15) u32 32),Z2030,Z3317,(R (R Z801 u15 15) u32 32)⟩,⟨(R u21 Z1133 21),Z2411,Z3654,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u79 Z1599 79),Z2778,(R Z3924 u27 27)⟩,⟨(R u79 Z539 79),(R u101 Z1889 101),(R u121 Z2943 121),(R u79 Z539 79)⟩,⟨Z883,(R u57 Z2076 57),Z3432,Z883⟩,⟨(R u96 Z1217 96),Z2435,Z3724,(R u96 Z1217 96)⟩⟩,⟨⟨Z186,Z1728,Z2814,(R Z4011 u60 60)⟩,⟨(R u92 Z603 92),(R u101 Z1941 101),Z3167,(R u92 Z603 92)⟩,⟨(R Z962 u27 27),(R (R Z2219 u108 108) u123 123),Z3508,(R Z962 u27 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2589 u122 122),Z3783,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1461 21),Z2679,Z3832⟩,⟨Z401,Z1796,Z2863,(R Z4097 u60 60)⟩,⟨(R u79 Z761 79),(R u101 Z2000 101),(R u96 Z3297 96),(R u79 Z761 79)⟩,⟨(R u21 Z1077 21),(R u110 (R u106 Z2373 106) 110),Z3611,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1574 u15 15) u27 27) u32 32),(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨(R u106 Z492 106),(R (R Z1843 u44 44) u52 52),Z2911,(R Z4162 u60 60)⟩,⟨(R u96 (R u79 Z809 79) 96),Z2044,Z3322,(R u96 (R u79 Z809 79) 96)⟩,⟨(R u85 Z1167 85),(R u79 Z2415 79),Z3661,(R u85 Z1167 85)⟩⟩,⟨⟨Z155,(R u96 (R u92 Z1650 92) 96),Z2795,Z3933⟩,⟨(R u79 Z551 79),(R u101 Z1898 101),Z3105,(R u79 Z551 79)⟩,⟨Z900,(R u121 (R u106 Z2100 106) 121),Z3437,Z900⟩,⟨Z1224,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3759,Z1224⟩⟩,⟨⟨(R Z270 u5 5),(R u106 Z1752 106),Z2829,(R Z4034 u27 27)⟩,⟨(R u79 Z645 79),(R u37 Z1961 37),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u79 Z645 79)⟩,⟨Z983,(R u37 Z2287 37),Z3515,Z983⟩,⟨(R Z1339 u122 122),Z2594,Z3789,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1426 92) 96),Z2630,Z3817⟩,⟨Z300,(R u106 Z1758 106),Z2839,(R Z4055 u27 27)⟩,⟨(R Z693 u46 46),(R u37 Z1974 37),(R (R Z3234 u59 59) u64 64),(R Z693 u46 46)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u110 (R u101 Z2311 101) 110),Z3525,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),Z1506,Z2687,Z3868⟩,⟨(R u65 Z434 65),Z1801,(R Z2883 u64 64),Z4134⟩,⟨(R u79 Z775 79),Z2019,(R u96 Z3305 96),(R u79 Z775 79)⟩,⟨(R u85 Z1105 85),Z2385,Z3635,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1586 96),Z2765,Z3910⟩,⟨(R u106 Z503 106),(R Z1865 u108 108),(R u57 Z2927 57),(R u106 Z503 106)⟩,⟨(R u96 Z820 96),Z2049,Z3331,(R u96 Z820 96)⟩,⟨Z1182,(R u79 Z2421 79),Z3670,Z1182⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1678 1) 37),Z2802,(R Z3945 u27 27)⟩,⟨Z558,(R u37 Z1911 37),(R u57 Z3118 57),Z558⟩,⟨Z928,Z2170,Z3456,Z928⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),Z3764,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1436 92),(R Z2644 u123 123),Z3825⟩,⟨(R u79 Z335 79),Z1771,Z2849,(R Z4059 u27 27)⟩,⟨(R u110 Z704 110),(R u101 Z1987 101),(R Z3260 u123 123),(R u110 Z704 110)⟩,⟨Z1027,(R u110 Z2358 110),Z3566,Z1027⟩⟩,⟨⟨(R u65 Z68 65),Z1519,Z2693,Z3876⟩,⟨Z455,Z1813,Z2894,Z4141⟩,⟨Z790,Z2026,(R u96 Z3309 96),Z790⟩,⟨(R u85 Z1112 85),Z2394,Z3651,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1591 79),Z2771,Z3917⟩,⟨Z512,(R Z1869 u108 108),(R u121 Z2940 121),Z512⟩,⟨(R u85 (R u65 Z862 65) 85),Z2056,Z3375,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1201,(R u79 Z2427 79),Z3719,Z1201⟩⟩,⟨⟨Z180,(R u101 (R u65 Z1704 65) 101),Z2811,Z3992⟩,⟨(R (R Z589 u28 28) u44 44),(R u110 (R u101 Z1936 101) 110),(R u121 Z3144 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z943,(R (R Z2194 u44 44) u59 59),Z3501,Z943⟩,⟨Z1288,(R (R Z2565 u52 52) u58 58),Z3778,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1440 92),Z2676,Z3829⟩,⟨(R Z349 u69 69),Z1785,Z2856,(R Z4063 u27 27)⟩,⟨Z718,(R u101 Z1997 101),(R u96 Z3294 96),Z718⟩,⟨(R u85 Z1064 85),(R u110 (R u106 Z2367 106) 110),Z3608,(R u85 Z1064 85)⟩⟩,⟨⟨Z88,(R u96 Z1541 96),(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨Z471,Z1819,Z2908,Z4154⟩,⟨(R u79 Z804 79),Z2031,Z3318,(R u79 Z804 79)⟩,⟨(R u21 Z1140 21),(R u79 Z2412 79),Z3656,(R u21 Z1140 21)⟩⟩,⟨⟨Z149,(R u96 (R u92 Z1639 92) 96),Z2790,Z3926⟩,⟨(R u79 Z543 79),(R u101 Z1890 101),(R u121 Z2944 121),(R u79 Z543 79)⟩,⟨Z894,(R u57 Z2080 57),Z3433,Z894⟩,⟨Z1218,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3733,Z1218⟩⟩,⟨⟨Z187,(R Z1734 u42 42),Z2815,(R Z4012 u60 60)⟩,⟨Z618,Z1958,(R (R (R Z3179 u46 46) u58 58) u64 64),Z618⟩,⟨Z979,(R (R Z2220 u108 108) u123 123),Z3509,Z979⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2591 u122 122),Z3784,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1462 21),Z2680,Z3835⟩,⟨Z402,Z1797,Z2875,(R Z4098 u60 60)⟩,⟨(R u79 Z771 79),Z2009,(R u96 Z3299 96),(R u79 Z771 79)⟩,⟨(R u21 Z1078 21),(R u110 (R u106 Z2374 106) 110),Z3612,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1580 96),(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R u106 Z495 106),(R (R Z1844 u44 44) u52 52),(R u57 Z2923 57),(R Z4165 u60 60)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2045,Z3323,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u85 Z1168 85),Z2416,Z3663,(R u85 Z1168 85)⟩⟩,⟨⟨Z156,(R u96 (R u92 Z1651 92) 96),Z2796,Z3934⟩,⟨Z554,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z554⟩,⟨Z901,(R u121 Z2102 121),Z3439,Z901⟩,⟨(R u96 Z1225 96),(R Z2486 u108 108),Z3760,(R u96 Z1225 96)⟩⟩,⟨⟨Z284,(R u106 Z1753 106),Z2830,(R Z4047 u60 60)⟩,⟨(R u79 Z647 79),(R u37 Z1969 37),(R Z3206 u122 122),(R u79 Z647 79)⟩,⟨Z984,(R u37 Z2296 37),Z3517,Z984⟩,⟨(R u92 Z1369 92),(R (R Z2615 u52 52) u59 59),Z3791,(R u92 Z1369 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1427 92) 96),Z2636,Z3820⟩,⟨(R u79 Z331 79),Z1761,Z2840,(R Z4056 u27 27)⟩,⟨(R Z694 u46 46),Z1983,(R (R Z3236 u59 59) u64 64),(R Z694 u46 46)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z2316 101),Z3545,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z65 65),Z1507,Z2689,Z3873⟩,⟨(R u65 Z437 65),Z1808,(R (R Z2884 u52 52) u64 64),(R Z4138 u60 60)⟩,⟨(R u79 Z776 79),Z2022,(R u96 Z3306 96),(R u79 Z776 79)⟩,⟨(R u85 Z1108 85),Z2387,Z3641,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u79 Z1587 79) 96),Z2767,Z3911⟩,⟨(R u106 Z504 106),(R Z1866 u108 108),(R u57 Z2928 57),(R u106 Z504 106)⟩,⟨(R u96 Z823 96),Z2052,Z3337,(R u96 Z823 96)⟩,⟨Z1188,(R u79 Z2424 79),Z3680,Z1188⟩⟩,⟨⟨Z174,(R u101 (R u65 Z1692 65) 101),Z2803,(R Z3958 u60 60)⟩,⟨Z566,(R u37 Z1915 37),(R u121 Z3132 121),Z566⟩,⟨Z929,Z2188,Z3458,Z929⟩,⟨(R u121 Z1274 121),Z2541,Z3765,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u92 Z1437 92) 96),(R Z2646 u123 123),Z3826⟩,⟨(R u79 Z343 79),Z1773,Z2850,(R Z4060 u27 27)⟩,⟨Z705,(R u101 Z1988 101),(R Z3262 u123 123),Z705⟩,⟨(R u92 Z1029 92),(R u110 (R u106 Z2361 106) 110),Z3568,(R u92 Z1029 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1529 96),Z2696,Z3877⟩,⟨Z459,Z1814,Z2899,(R Z4145 u60 60)⟩,⟨Z792,Z2028,(R u96 Z3310 96),Z792⟩,⟨(R u21 Z1130 21),Z2399,Z3652,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1596 79),Z2776,Z3918⟩,⟨Z516,(R Z1870 u108 108),(R u121 Z2941 121),Z516⟩,⟨(R u85 (R u65 Z868 65) 85),Z2058,Z3380,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1206 u32 32),(R u79 Z2428 79),Z3721,(R Z1206 u32 32)⟩⟩,⟨⟨Z182,Z1712,Z2812,Z4004⟩,⟨(R (R Z590 u28 28) u44 44),(R u110 (R u101 Z1939 101) 110),Z3155,(R (R Z590 u28 28) u44 44)⟩,⟨Z946,(R (R Z2195 u44 44) u59 59),Z3505,Z946⟩,⟨Z1305,(R (R Z2567 u52 52) u58 58),Z3780,Z1305⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1444 92),Z2677,Z3830⟩,⟨Z378,Z1787,Z2858,(R Z4064 u27 27)⟩,⟨(R u79 Z755 79),(R u101 Z1998 101),Z3295,(R u79 Z755 79)⟩,⟨(R u85 Z1066 85),(R u110 (R u106 Z2368 106) 110),Z3609,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1542 96),(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨Z473,(R (R Z1839 u44 44) u52 52),Z2909,(R Z4156 u60 60)⟩,⟨(R u79 Z805 79),Z2042,Z3319,(R u79 Z805 79)⟩,⟨(R u21 Z1142 21),Z2413,Z3658,(R u21 Z1142 21)⟩⟩,⟨⟨Z150,(R u96 (R u92 Z1643 92) 96),Z2791,Z3931⟩,⟨Z547,(R u101 Z1894 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z547⟩,⟨Z897,(R u121 (R u106 Z2093 106) 121),Z3434,Z897⟩,⟨(R u96 Z1222 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3756,(R u96 Z1222 96)⟩⟩,⟨⟨Z188,(R Z1737 u42 42),Z2823,(R Z4018 u27 27)⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1959 37),(R (R Z3180 u58 58) u64 64),(R (R Z639 u5 5) u15 15)⟩,⟨Z980,(R (R Z2221 u108 108) u123 123),Z3510,Z980⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2592 u122 122),Z3786,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1467 21),Z2681,Z3854⟩,⟨Z403,Z1798,(R (R Z2880 u52 52) u64 64),Z4105⟩,⟨(R u79 Z772 79),Z2011,(R u96 Z3300 96),(R u79 Z772 79)⟩,⟨(R u21 Z1080 21),(R u110 Z2379 110),Z3613,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨(R u106 Z498 106),Z1851,(R u57 Z2924 57),(R Z4166 u60 60)⟩,⟨(R u79 Z812 79),Z2046,Z3325,(R u79 Z812 79)⟩,⟨(R u85 Z1170 85),(R u79 Z2417 79),Z3665,(R u85 Z1170 85)⟩⟩,⟨⟨Z158,(R u96 Z1656 96),Z2797,Z3936⟩,⟨(R u79 Z555 79),Z1905,(R u57 Z3111 57),(R u79 Z555 79)⟩,⟨Z903,(R u121 Z2106 121),Z3443,Z903⟩,⟨(R u96 Z1226 96),Z2488,Z3761,(R u96 Z1226 96)⟩⟩,⟨⟨Z287,Z1754,Z2832,(R Z4051 u27 27)⟩,⟨(R u79 Z648 79),(R u37 Z1970 37),Z3211,(R u79 Z648 79)⟩,⟨Z989,(R Z2299 u46 46),Z3519,Z989⟩,⟨(R Z1393 u123 123),(R (R Z2616 u52 52) u59 59),Z3792,(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 (R u92 Z1432 92) 96),(R Z2641 u123 123),Z3821⟩,⟨Z332,Z1765,Z2841,(R Z4057 u27 27)⟩,⟨(R Z697 u46 46),(R u101 Z1985 101),(R Z3258 u123 123),(R Z697 u46 46)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z2317 101),Z3563,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z66 65),Z1517,Z2690,Z3874⟩,⟨(R u65 Z440 65),Z1810,(R (R Z2885 u52 52) u64 64),Z4139⟩,⟨Z777,Z2023,Z3307,Z777⟩,⟨(R u85 Z1109 85),Z2388,Z3644,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1588 96),Z2768,(R Z3915 u60 60)⟩,⟨(R u106 Z505 106),Z1867,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u106 Z505 106)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2053,Z3339,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1189,Z2425,Z3716,Z1189⟩⟩,⟨⟨Z176,(R u101 (R u65 Z1698 65) 101),Z2804,(R Z3985 u27 27)⟩,⟨(R Z586 u28 28),(R u110 (R u101 Z1933 101) 110),(R u121 Z3138 121),(R Z586 u28 28)⟩,⟨Z930,(R (R Z2191 u44 44) u59 59),Z3472,Z930⟩,⟨(R u121 Z1277 121),(R (R Z2562 u52 52) u58 58),Z3775,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u92 Z1438 92) 96),Z2674,Z3827⟩,⟨(R u79 Z344 79),Z1774,Z2854,(R Z4061 u27 27)⟩,⟨(R u110 Z706 110),(R u101 Z1995 101),(R Z3263 u123 123),(R u110 Z706 110)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u106 Z2362 106) 110),Z3569,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1530 96),Z2698,Z3878⟩,⟨Z462,Z1817,Z2906,Z4148⟩,⟨Z795,Z2029,Z3311,Z795⟩,⟨(R u21 Z1131 21),Z2409,Z3653,(R u21 Z1131 21)⟩⟩,⟨⟨Z139,(R u79 Z1598 79),Z2777,Z3922⟩,⟨Z521,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z521⟩,⟨(R u85 (R u65 Z875 65) 85),Z2061,Z3399,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u96 Z1216 96),Z2429,Z3722,(R u96 Z1216 96)⟩⟩,⟨⟨Z183,Z1724,Z2813,Z4008⟩,⟨(R (R Z591 u28 28) u44 44),(R u110 (R u101 Z1940 101) 110),Z3158,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z957 u27 27),(R (R Z2217 u108 108) u123 123),Z3506,(R Z957 u27 27)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2588 u122 122),Z3782,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1449 21),Z2678,Z3831⟩,⟨Z400,Z1788,Z2859,Z4090⟩,⟨(R u79 Z756 79),(R u101 Z1999 101),Z3296,(R u79 Z756 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 (R u106 Z2372 106) 110),Z3610,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨(R u106 Z489 106),(R (R Z1842 u44 44) u52 52),Z2910,(R Z4157 u60 60)⟩,⟨(R u96 (R u79 Z806 79) 96),Z2043,Z3321,(R u96 (R u79 Z806 79) 96)⟩,⟨(R u21 Z1144 21),Z2414,Z3660,(R u21 Z1144 21)⟩⟩,⟨⟨Z151,(R u96 (R u92 Z1645 92) 96),Z2794,Z3932⟩,⟨(R u79 Z550 79),(R u101 Z1895 101),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u79 Z550 79)⟩,⟨Z898,(R u121 (R u106 Z2096 106) 121),Z3436,Z898⟩,⟨(R u96 Z1223 96),(R (R Z2460 u44 44) u64 64),Z3758,(R u96 Z1223 96)⟩⟩,⟨⟨Z247,Z1750,Z2824,(R Z4031 u60 60)⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1960 37),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z644 u5 5) u15 15)⟩,⟨Z982,(R Z2222 u123 123),Z3512,Z982⟩,⟨(R u92 Z1328 92),(R Z2593 u122 122),Z3787,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1496,Z2684,Z3861⟩,⟨Z404,Z1799,(R (R Z2881 u52 52) u64 64),(R Z4111 u60 60)⟩,⟨(R u79 Z773 79),Z2016,Z3301,(R u79 Z773 79)⟩,⟨(R u21 Z1086 21),Z2382,Z3620,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1583 96),Z2753,Z3896⟩,⟨(R u106 Z500 106),Z1854,(R u57 Z2925 57),Z4167⟩,⟨(R u96 (R u79 Z813 79) 96),Z2047,Z3327,(R u96 (R u79 Z813 79) 96)⟩,⟨(R u85 Z1171 85),(R u79 Z2418 79),Z3666,(R u85 Z1171 85)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1666 1) 37),Z2798,(R Z3937 u60 60)⟩,⟨(R u79 Z556 79),(R u37 Z1906 37),(R u57 Z3112 57),(R u79 Z556 79)⟩,⟨Z922,(R u110 (R u106 Z2161 106) 110),Z3446,Z922⟩,⟨(R u96 Z1228 96),(R u57 Z2490 57),Z3762,(R u96 Z1228 96)⟩⟩,⟨⟨Z288,(R u106 Z1755 106),Z2837,(R Z4052 u27 27)⟩,⟨(R Z669 u69 69),(R u37 Z1971 37),(R (R Z3232 u59 59) u64 64),(R Z669 u69 69)⟩,⟨Z990,(R u110 (R u101 Z2304 101) 110),Z3521,Z990⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z2618 u52 52) u59 59),Z3810,(R u96 (R u92 Z1421 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
