import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2731451 : Store4 := (node (node (node (node (node (lf 155653) (lf 1532067) (lf 1144036915530088654) (lf 126454038577176)) (node (lf 110511187370117) (lf 1387141674136010772) (lf 2040039) (lf 16644489270)) (node (lf 47832446984199) (lf 69823216672815) (lf 3309863) (lf 47832446984199)) (node (lf 1368227) (lf 1794255) (lf 3440993) (lf 1368227))) (node (node (lf 4630683653) (lf 15906218125) (lf 129757741613220) (lf 12214255651)) (node (lf 96216999387271) (lf 101717107974313) (lf 2089087) (lf 14362001475)) (node (lf 13745439023113) (lf 1441187619047604256) (lf 3375413) (lf 13745439023113)) (node (lf 125905424130181) (lf 14966972559) (lf 3178861) (lf 125905424130181))) (node (node (lf 4765048839) (lf 26941189333009) (lf 893035) (lf 17046986878)) (node (lf 1543675923) (lf 136901614182553) (lf 3293443) (lf 1925332)) (node (lf 103914386186381) (lf 117111747322053) (lf 3309887) (lf 103914386186381)) (node (lf 56628540137479) (lf 14497259668) (lf 3375485) (lf 56628540137479))) (node (node (lf 40134925950981) (lf 11879686289) (lf 13503584176538449985582) (lf 14228553780)) (node (lf 99516339658901) (lf 4362575917) (lf 3326229) (lf 2031723)) (node (lf 4362346521) (lf 118210990497927) (lf 3539273) (lf 4362346521)) (node (lf 10920940892388331913224) (lf 136903762026649) (lf 13087408144) (lf 10920940892388331913224)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 6913040483) (lf 11275567144)) (node (lf 110512261177481) (lf 101167217803412) (lf 2089175) (lf 109964048269376)) (node (lf 100615582834835) (lf 12953575611) (lf 3457321) (lf 100615582834835)) (node (lf 55528357437477) (lf 15906480269) (lf 3309923) (lf 55528357437477))) (node (node (lf 13221568645) (lf 7449485359) (lf 57731273252903) (lf 1335363)) (node (lf 927837190414786694) (lf 106115288719513) (lf 1720444884026638398) (lf 2031683)) (node (lf 1261025489527668744) (lf 12953559225) (lf 3506485) (lf 1261025489527668744)) (node (lf 6641602578041397330052) (lf 5436416017) (lf 3244399) (lf 6641602578041397330052))) (node (node (lf 13355835527) (lf 35737416605713) (lf 1941739) (lf 11274838056)) (node (lf 1220629) (lf 4228358203) (lf 3449251) (lf 126458199326806)) (node (lf 846764701413179532) (lf 125908377247941) (lf 3440961) (lf 846764701413179532)) (node (lf 100617059377319) (lf 1761367) (lf 3473789) (lf 100617059377319))) (node (node (lf 40134926082057) (lf 12953460881) (lf 1958097) (lf 16644472884)) (node (lf 117110136316053) (lf 106115557138589) (lf 3375385) (lf 17047683198)) (node (lf 12953329821) (lf 12101532530700077023300) (lf 3293515) (lf 12953329821)) (node (lf 828755251310133384) (lf 14967070875) (lf 139647641436176) (lf 828755251310133384)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 13134568226422340206660) (lf 13423050824)) (node (lf 95118293082253) (lf 34638307680295) (lf 1761463) (lf 126456722931776)) (node (lf 100615582834823) (lf 17114325179) (lf 3195179) (lf 100615582834823)) (node (lf 55528894341157) (lf 6376005711) (lf 3457381) (lf 55528894341157))) (node (node (lf 13221666949) (lf 7449600047) (lf 13208364209916567371814) (lf 14362001443)) (node (lf 82209907429036952849072136) (lf 106115288703145) (lf 17047683264) (lf 14228717640)) (node (lf 7969822186296669536392) (lf 680003) (lf 3424567) (lf 7969822186296669536392)) (node (lf 8412526040113556504708) (lf 14027448465) (lf 3482023) (lf 8412526040113556504708))) (node (node (lf 13745036271623) (lf 97318524493969) (lf 1639370194860933164) (lf 126455112319016)) (node (lf 1243022085866012676) (lf 12685107355) (lf 3383707) (lf 139652339056726)) (node (lf 855771900466610318) (lf 8412670172895966150788) (lf 3547567) (lf 855771900466610318)) (node (lf 100617059360903) (lf 1540278906820018198) (lf 3408255) (lf 100617059360903))) (node (node (lf 110510650499207) (lf 3959873587) (lf 1007715) (lf 13087719478)) (node (lf 117110136283269) (lf 864795044787617948) (lf 3490073) (lf 117110136283269)) (node (lf 88521223381137) (lf 12101532530700077006856) (lf 3408215) (lf 88521223381137)) (node (lf 483373) (lf 8523604055) (lf 98966247473176) (lf 483373)))) (node (node (node (lf 1409359877) (lf 11611185293) (lf 13134568226422339960868) (lf 2031772)) (node (lf 918828891648401540) (lf 1396146124410372118) (lf 1007675) (lf 139650862661696)) (node (lf 12282159239) (lf 1581121) (lf 3326251) (lf 12282159239)) (node (lf 99517413531813) (lf 7449862223) (lf 3424615) (lf 99517413531813))) (node (node (lf 2617319431) (lf 12819226767) (lf 57731273498665) (lf 1925283)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 3219847) (lf 14363033686)) (node (lf 10537361555) (lf 1613893) (lf 3359035) (lf 10537361555)) (node (lf 30239321546759) (lf 14027399313) (lf 3252619) (lf 30239321546759))) (node (node (lf 13745036271621) (lf 11879702673) (lf 1957999) (lf 139649252048936)) (node (lf 99516339626131) (lf 4362575931) (lf 3457297) (lf 15435915366)) (node (lf 999903581619536014) (lf 47833655336967) (lf 3408201) (lf 999903581619536014)) (node (lf 26940786663461) (lf 136903762043093) (lf 83572547584016) (lf 26940786663461))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 811059) (lf 125356540198966)) (node (lf 30238247673863) (lf 35738356211759) (lf 3178789) (lf 30238247673863)) (node (lf 319523) (lf 972891882211819656) (lf 3539287) (lf 319523)) (node (lf 1433773) (lf 17114587355) (lf 109961363914776) (lf 1433773))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 778321) (lf 15771828248)) (node (lf 110512261111941) (lf 103915996881045) (lf 2040023) (lf 139650191573046)) (node (lf 10256632912558071889926) (lf 11732417495893935570990) (lf 3375401) (lf 10256632912558071889926)) (node (lf 1351717) (lf 1053962173398220994) (lf 3490145) (lf 1351717))) (node (node (lf 4630814725) (lf 1433647) (lf 129757741613220) (lf 12215148598)) (node (lf 11745239183) (lf 101717107974297) (lf 1720444884832075870) (lf 14362894422)) (node (lf 1261025489527685140) (lf 1441187618913386528) (lf 3391797) (lf 1261025489527685140)) (node (lf 99517413499013) (lf 1712209) (lf 3309933) (lf 99517413499013))) (node (node (lf 10134560903) (lf 35737416622097) (lf 909419) (lf 98967321215016)) (node (lf 3422724115) (lf 9150449853405433594024) (lf 3318163) (lf 2031828)) (node (lf 720662262378037388) (lf 125907840344261) (lf 3350935) (lf 720662262378037388)) (node (lf 88858040197222780681601030) (lf 118761551593620) (lf 3391869) (lf 88858040197222780681601030))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 16040911055) (lf 117659824472116)) (node (lf 117108525703317) (lf 4094074925) (lf 3211543) (lf 2031851)) (node (lf 4362346513) (lf 7896134315035445444742) (lf 3162443) (lf 4362346513)) (node (lf 101716168335525) (lf 136903761928345) (lf 109960827043856) (lf 101716168335525)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 106993846205060452603936802) (lf 12080873524)) (node (lf 110512261243017) (lf 103366241058964) (lf 2089143) (lf 14228652096)) (node (lf 10268893319) (lf 12953575607) (lf 3506473) (lf 10268893319)) (node (lf 29139809902597) (lf 1062963875027648652) (lf 3375461) (lf 29139809902597))) (node (node (lf 11074117765) (lf 4228243495) (lf 61029808365607) (lf 1597603)) (node (lf 1187857) (lf 101717107875993) (lf 2089209) (lf 2031811)) (node (lf 6789122479188201341064) (lf 7121298999747529801888) (lf 3522869) (lf 6789122479188201341064)) (node (lf 8412526040113757855906) (lf 1513254010252492816) (lf 3285391) (lf 8412526040113757855906))) (node (node (lf 13355901063) (lf 35737416572945) (lf 1958123) (lf 13087604776)) (node (lf 29138736029715) (lf 4094124083) (lf 3482023) (lf 14362173526)) (node (lf 10805764239) (lf 117111747289221) (lf 3473729) (lf 10805764239)) (node (lf 96218610196615) (lf 47834326425623) (lf 3539325) (lf 96218610196615))) (node (node (lf 79791760605864921497911300) (lf 3691421747) (lf 1941681) (lf 139650057355316)) (node (lf 99516339626117) (lf 106115557073053) (lf 3408153) (lf 99516339626117)) (node (lf 10805780625) (lf 12101424440460528091144) (lf 3342667) (lf 10805780625)) (node (lf 828759099802173576) (lf 14899962010) (lf 10470227992) (lf 828759099802173576)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 13134568226422340206628) (lf 1736860)) (node (lf 112710479126669) (lf 34638307581975) (lf 2040025) (lf 12885778496)) (node (lf 118207768879239) (lf 12819292335) (lf 3244331) (lf 118207768879239)) (node (lf 55528894275589) (lf 7449747535) (lf 3539301) (lf 55528894275589))) (node (node (lf 13221798021) (lf 11879702695) (lf 13208337187768711561254) (lf 14362632278)) (node (lf 82209907429036952849055752) (lf 106115288703129) (lf 3162371) (lf 117661166649416)) (node (lf 7969822190145161576584) (lf 811075) (lf 3473719) (lf 7969822190145161576584)) (node (lf 1368103) (lf 14027432137) (lf 3359091) (lf 1368103))) (node (node (lf 22541666164743) (lf 11879702697) (lf 15906676941) (lf 11275165736)) (node (lf 86321931657363) (lf 104466222637210) (lf 3211529) (lf 126459138850916)) (node (lf 999887088542466190) (lf 1630279) (lf 3227973) (lf 999887088542466190)) (node (lf 127005875364007) (lf 1540282755446259734) (lf 3441023) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 3691405331) (lf 1007699) (lf 109963377180726)) (node (lf 1237015) (lf 1564735) (lf 3522841) (lf 1237015)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 3424599) (lf 106113677893785)) (node (lf 876591) (lf 8523604047) (lf 100065759117336) (lf 876591)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 15839568068) (lf 17046929534)) (node (lf 1171471) (lf 1396149973036613654) (lf 8523833403) (lf 13423370312)) (node (lf 14429642887) (lf 35738356260913) (lf 3178801) (lf 14429642887)) (node (lf 125905692598437) (lf 14966989007) (lf 3457383) (lf 125905692598437))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 57731273269289) (lf 2031651)) (node (lf 7674638256168252850316) (lf 106115288604825) (lf 3227907) (lf 15302557796)) (node (lf 12550643867) (lf 55530236715013) (lf 3391803) (lf 12550643867)) (node (lf 56628540153895) (lf 5839151123) (lf 3449251) (lf 56628540153895))) (node (node (lf 22541129293829) (lf 97318390276241) (lf 69826438291535) (lf 100067638165556)) (node (lf 117108525670547) (lf 4094124085) (lf 3178773) (lf 15772467302)) (node (lf 1318945) (lf 56630687948871) (lf 3424585) (lf 1318945)) (node (lf 10920940892388331929636) (lf 119311441764505) (lf 10470162448) (lf 10920940892388331929636))) (node (node (lf 92918464454789) (lf 1387141674136125460) (lf 679987) (lf 126456051843126)) (node (lf 47830433718279) (lf 69823350956087) (lf 3309861) (lf 47830433718279)) (node (lf 417827) (lf 972891882211803272) (lf 3318163) (lf 417827)) (node (lf 1417379) (lf 14967038159) (lf 14228324376) (lf 1417379))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 778273) (lf 16644243480)) (node (lf 92919001391241) (lf 103366442524836) (lf 2039991) (lf 12885450816)) (node (lf 10256777044238822162438) (lf 11732696719070832541742) (lf 3408169) (lf 10256777044238822162438)) (node (lf 29140078370853) (lf 14027432133) (lf 3514795) (lf 29140078370853))) (node (node (lf 9463472261) (lf 3288719399) (lf 1892455) (lf 12885426211)) (node (lf 13892722831) (lf 136901614297269) (lf 1720444884832075838) (lf 15436636262)) (node (lf 1261021641035644936) (lf 106115691421881) (lf 3424565) (lf 1261021641035644936)) (node (lf 125906229502117) (lf 5436465225) (lf 3342701) (lf 125906229502117))) (node (node (lf 11208302727) (lf 35737416605737) (lf 876643) (lf 100066832859176)) (node (lf 1812127763) (lf 9150418326558640242840) (lf 3326211) (lf 17047388286)) (node (lf 846764701413228692) (lf 125908377215173) (lf 3375425) (lf 846764701413228692)) (node (lf 88859811084653856798556166) (lf 14295793812) (lf 3416479) (lf 88859811084653856798556166))) (node (node (lf 40133852274697) (lf 12953460905) (lf 16040911023) (lf 126455917625396)) (node (lf 99516071190661) (lf 106115557187741) (lf 3227927) (lf 17046683755)) (node (lf 10805813401) (lf 1646665) (lf 3195211) (lf 10805813401)) (node (lf 828759099802173604) (lf 1117012018962530504) (lf 126453501706256) (lf 828759099802173604)))) (node (node (node (lf 1335431) (lf 3020201997) (lf 1876069) (lf 12215091254)) (node (lf 7379382255801213173892) (lf 846777897163456660) (lf 1892567) (lf 117660629778496)) (node (lf 12282175639) (lf 12953575599) (lf 3522857) (lf 12282175639)) (node (lf 55528894308389) (lf 1695823) (lf 3391845) (lf 55528894308389))) (node (node (lf 13221601413) (lf 7449468967) (lf 61029808136231) (lf 13423108168)) (node (lf 44533509398537) (lf 136901614297257) (lf 2089153) (lf 17046683715)) (node (lf 7969714099905612644488) (lf 565315) (lf 3359031) (lf 7969714099905612644488)) (node (lf 8412490009117514285188) (lf 14027448521) (lf 3309935) (lf 8412490009117514285188))) (node (node (lf 13356032135) (lf 11215841098488869093392) (lf 1941613) (lf 14228455464)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 3514795) (lf 15772336214)) (node (lf 12819062935) (lf 125908377182341) (lf 3506497) (lf 12819062935)) (node (lf 127005338443943) (lf 1540282755446358086) (lf 3359103) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 3959857203) (lf 1712305) (lf 105565330604086)) (node (lf 117108525670533) (lf 103915996946589) (lf 3424537) (lf 117108525670533)) (node (lf 12953329817) (lf 12101532526851584983048) (lf 3178833) (lf 12953329817)) (node (lf 828759099802157192) (lf 1826911) (lf 10939990040) (lf 828759099802157192)))) (node (node (node (lf 873787397950718084) (lf 12685025453) (lf 13134550210374361710628) (lf 14362574934)) (node (lf 112710479093893) (lf 1396149973036711974) (lf 2039993) (lf 15772155968)) (node (lf 12282159251) (lf 140200551833775) (lf 3260715) (lf 12282159251)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 3359079) (lf 88255274378863047984037892))) (node (node (lf 1105927) (lf 12819243183) (lf 130857387475110) (lf 15302156388)) (node (lf 6493974569610265067656) (lf 101716973658265) (lf 3187075) (lf 16644636744)) (node (lf 7969822190145161560200) (lf 1614019) (lf 3506487) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 114912724066449) (lf 3391859) (lf 30239724216359))) (node (node (lf 40133852209159) (lf 106114751783057) (lf 15906676909) (lf 15771959336)) (node (lf 99516071190675) (lf 1548349) (lf 3227913) (lf 16644866148)) (node (lf 999903581619568790) (lf 47834058006599) (lf 3342661) (lf 999903581619568790)) (node (lf 8486322024707295297670) (lf 999917878962077846) (lf 3506559) (lf 8486322024707295297670))) (node (node (lf 110511187370119) (lf 92484965266054652776169490) (lf 1007667) (lf 14228570166)) (node (lf 30238247673875) (lf 35738356244535) (lf 3195163) (lf 30238247673875)) (node (lf 106113677893777) (lf 936859236700815496) (lf 3473751) (lf 106113677893777)) (node (lf 876603) (lf 69825364418639) (lf 105563317338136) (lf 876603)))) (node (node (node (lf 4630585349) (lf 12684992653) (lf 15839568036) (lf 11275624488)) (node (lf 1216014783430647814) (lf 855785096552431766) (lf 892989) (lf 1736771)) (node (lf 14429905047) (lf 1441187619047702576) (lf 3211569) (lf 14429905047)) (node (lf 99517145063557) (lf 14966972615) (lf 3506535) (lf 99517145063557))) (node (node (lf 2617434119) (lf 1450033) (lf 57731139051561) (lf 2031779)) (node (lf 7674638256168252850312) (lf 136902151184553) (lf 3252619) (lf 15436775526)) (node (lf 14698127515) (lf 1459205866317692932) (lf 3211583) (lf 14698127515)) (node (lf 56627600613383) (lf 119311307415701) (lf 3187075) (lf 56627600613383))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 69826438291503) (lf 105565196386356)) (node (lf 117110136283283) (lf 35738221977645) (lf 3227925) (lf 16644882534)) (node (lf 35736342700049) (lf 56630687883271) (lf 3457353) (lf 35736342700049)) (node (lf 10920940888539839889416) (lf 136903762026697) (lf 10939924496) (lf 10920940888539839889416))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 1666398938913718322) (lf 12214689846)) (node (lf 47832447000599) (lf 69823350956079) (lf 3211559) (lf 47832447000599)) (node (lf 811043) (lf 181426532761666) (lf 3375457) (lf 811043)) (node (lf 1532077) (lf 17114587351) (lf 117657945423896) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 193520355377184) (lf 139648178307096)) (node (lf 110511187435657) (lf 103366442524820) (lf 2089191) (lf 13087801408)) (node (lf 10268893331) (lf 106115691405495) (lf 3424553) (lf 10268893331)) (node (lf 24741763391493) (lf 13758931085) (lf 3539297) (lf 24741763391493))) (node (node (lf 11074084997) (lf 4228259887) (lf 61029942616163) (lf 12886237248)) (node (lf 11745222791) (lf 106115288719529) (lf 1720444884831944766) (lf 1925187)) (node (lf 1261025489527685128) (lf 12953575609) (lf 3473717) (lf 1261025489527685128)) (node (lf 125906229436549) (lf 5436465169) (lf 3211631) (lf 125906229436549))) (node (node (lf 11208351879) (lf 26941055115281) (lf 1007723) (lf 105564391079976)) (node (lf 84672462880915) (lf 9150449853405433495704) (lf 3350935) (lf 125358687682646)) (node (lf 846764701413228684) (lf 117111478853765) (lf 3408193) (lf 846764701413228684)) (node (lf 88859811120685952352403462) (lf 118761551593620) (lf 3441021) (lf 88859811120685952352403462))) (node (node (lf 40134926016521) (lf 11879653521) (lf 9372022478413690945710) (lf 15772057652)) (node (lf 117108257235077) (lf 103916399665309) (lf 3293463) (lf 17047576702)) (node (lf 10805813393) (lf 40136939708425) (lf 3244363) (lf 10805813393)) (node (lf 792726454291169416) (lf 1117012018962432152) (lf 16644177936) (lf 792726454291169416)))) (node (node (node (lf 1597575) (lf 7315234853) (lf 59930430971941) (lf 12886179904)) (node (lf 86321394720901) (lf 1499191) (lf 1892535) (lf 125357211287616)) (node (lf 14429659287) (lf 12819325111) (lf 3162411) (lf 14429659287)) (node (lf 55528088969221) (lf 5436465223) (lf 3424613) (lf 55528088969221))) (node (node (lf 11074183301) (lf 4228243471) (lf 13208364209916567371846) (lf 1736867)) (node (lf 82209907429036952849072140) (lf 136901614297241) (lf 2040001) (lf 17047249022)) (node (lf 7969822190145161576596) (lf 581699) (lf 3408183) (lf 7969822190145161576596)) (node (lf 8412526037914533249156) (lf 114912858284177) (lf 3342703) (lf 8412526037914533249156))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 7315693613) (lf 117659019165736)) (node (lf 1243006692703223812) (lf 12819341499) (lf 3547567) (lf 16644751446)) (node (lf 12819062927) (lf 8412634141899923931268) (lf 3522881) (lf 12819062927)) (node (lf 100616656707719) (lf 1540282755446358038) (lf 3383707) (lf 100616656707719))) (node (node (lf 92918464454791) (lf 3557187603) (lf 130857723101360) (lf 12214362166)) (node (lf 117110136348821) (lf 864795044787683500) (lf 3473689) (lf 117110136348821)) (node (lf 12953329809) (lf 12101532530700077023240) (lf 3359063) (lf 12953329809)) (node (lf 385069) (lf 6376054863) (lf 92369177608216) (lf 385069)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 13134568224772871192612) (lf 15436316774)) (node (lf 112711552966797) (lf 1396149973036711958) (lf 1040507) (lf 16644571200)) (node (lf 14429642899) (lf 17114325175) (lf 3309867) (lf 14429642899)) (node (lf 88255274414894044026257412) (lf 7449731143) (lf 3408231) (lf 88255274414894044026257412))) (node (node (lf 1543577607) (lf 11745419407) (lf 57731273498697) (lf 15436374118)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 3195139) (lf 139651399532616)) (node (lf 18924920850) (lf 1630403) (lf 3522871) (lf 18924920850)) (node (lf 56628003282983) (lf 14027432081) (lf 3506547) (lf 56628003282983))) (node (node (lf 40134925950983) (lf 12953460911) (lf 1067481769849749676) (lf 16644374568)) (node (lf 117108257235091) (lf 35738222026805) (lf 3326223) (lf 139653278580836)) (node (lf 999903581619568782) (lf 56630687899719) (lf 3375433) (lf 999903581619568782)) (node (lf 1384489) (lf 119311441764553) (lf 3539327) (lf 1384489))) (node (node (lf 110512261111943) (lf 1482805) (lf 811091) (lf 117659958689846)) (node (lf 47830433718291) (lf 69823350956091) (lf 3326235) (lf 47830433718291)) (node (lf 303139) (lf 972888033719779464) (lf 3490135) (lf 303139)) (node (lf 10994736881380318609442) (lf 14967070935) (lf 13087473688) (lf 10994736881380318609442)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 15369535652) (lf 12080930868)) (node (lf 9731956871) (lf 106115288719541) (lf 208915397443644) (lf 1736899)) (node (lf 1253401) (lf 1441187619047702560) (lf 3309875) (lf 1253401)) (node (lf 125906229469349) (lf 13893165199) (lf 3539303) (lf 125906229469349))) (node (node (lf 4764917767) (lf 35737416622121) (lf 1925227) (lf 17046683683)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 3260675) (lf 1736811)) (node (lf 120409073885339) (lf 1459221259480481796) (lf 3277119) (lf 120409073885339)) (node (lf 56628540203047) (lf 14497259716) (lf 3219847) (lf 56628540203047))) (node (node (lf 40133852209157) (lf 12953460909) (lf 13503516619794991923246) (lf 13087703092)) (node (lf 86321931657349) (lf 4362575925) (lf 3277077) (lf 139653412798566)) (node (lf 2214797329) (lf 127007486189767) (lf 3490121) (lf 2214797329)) (node (lf 10920940892388331929608) (lf 119311307448473) (lf 100065222246416) (lf 10920940892388331929608))) (node (node (lf 92919001325701) (lf 11363464594523139899412) (lf 2089209) (lf 15772074038)) (node (lf 47832446984211) (lf 69823216705591) (lf 3227943) (lf 47832446984211)) (node (lf 1351843) (lf 1794253) (lf 3408225) (lf 1351843)) (node (lf 1532079) (lf 17114587343) (lf 125354526933016) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf32375c3570799 0x1602376c35b07de 0xa32377c4ed0b76 0x3ae07581a305da) (w 0x129a0d1c497094d 0x17142c646f188e6 0x13442b783d28b1b 0x1bd609386f389d2)) (q (w 0x15ba37bc3870131 0x11e414c46f98b9e 0x13342cd85350866 0xf4c2ba85770996) (w 0x132e1ab843b0376 0x13a437dc5cf0a59 0x9ac09182970dfb 0x1c062e285c28dff))) (q (q (w 0x7dc18081b50529 0x12f427c8513032a 0x1425984bb096a 0x1c1637c84e88e07) (w 0x11d414b4707879e 0x13342e98535094e 0x1c262b985770992 0x1732385c47b079d)) (q (w 0x42c00a470d8b9e 0xb04323470f820e 0xc3410147118d2e 0x5b409943098612) (w 0x1a241ee868a8e27 0xf8c35847158d2e 0xf7c361471787c2 0x17ea38bc7170d6a)))) (q (q (q (w 0x1c5c30285f907ba 0x1c6e07483c08e33 0x1c4238ec5c50a8d 0x16fc2b242bf857e) (w 0xafc15d86568e3f 0x173c2be42bf8e22 0x1c8620385cd0e23 0x16ce26885b308f9)) (q (w 0xad615a82b90cad 0x15d2292c5bb0a49 0x1482391c59b0b62 0x1c442b747258df6) (w 0x160e2c285828adf 0x1c7429147118a9a 0x17d415e86048e4f 0x128a15ec2bf0bde))) (q (q (w 0xb04334472988e6 0xf5215ac2b50c86 0xbec253464386c2 0x1cb62e785448e57) (w 0x40a27ac5bf09e9 0x1bec2a244e389c6 0x1cc60b281508e5f 0x182e30580e90c25)) (q (w 0x54a399c341078d 0x14b414a473582ca 0x1ce624186d08e6f 0x3a4361473b88fe) (w 0x130c273473d8cd2 0x19ac07486c48987 0x145c2bd856889cf 0x5239fc1f706fa))))) (q (q (q (q (w 0x131c28c436186c2 0x1bc41e6451983ee 0x1d0e23c84148e83 0x1982272c5b909c9) (w 0x182c3a2c0e101c6 0xddc1c283788c17 0x1d1e2e28522870b 0x1aae31e86ab0029)) (q (w 0xc8a396c72d0b99 0xcdc1b047498e4e 0x5fc0c081e886c3 0x16562e785948e97) (w 0x7da3a6c4330b16 0x1bc41e745178a2e 0x1a7c317870e8e9f 0x1d4624886228e1f))) (q (q (w 0xc7a3a9c26503d5 0x14b414c472f8e5e 0x14942e3475589a2 0x171e2dd85c68a4b) (w 0x1a323abc4ab0da1 0x12ac3624759895e 0x17ec15c86608eb7 0x17c415285f28ebb)) (q (w 0xabc15c865a8ebf 0xbec14a475f8ebe 0x1d8e257868a8ec3 0x1cbe17d872f0529) (w 0x14122e1c71d0b85 0x4d238ec5230b8a 0x16ec2a4476581be 0xfa420047678a0e)))) (q (q (q (w 0x5640a8839d07d3 0x1da61a2841e873b 0xd061a083b306f5 0x169a3b5c347077d) (w 0x1c7e22f837d0e3e 0x13342e985770e81 0xa5429885350992 0x15ca264c2fb07e2)) (q (w 0xf342e984cd8b76 0x132423a847b0e56 0x16ec2ad44c987e2 0xdbc2b9c5810ab7) (w 0x16ec2984581880e 0x129c14a85318ba6 0x1db62dc84ba8e83 0x141a3b7c0050a26))) (q (q (w 0x15941be45078b76 0x1db42b344b98972 0xdf22b2c37d000a 0x9ac13c45678ace) (w 0x1dc61f883cc8edb 0x10523b9c26b0529 0x131c2624775831a 0x131e2c28576898b)) (q (w 0x6340ed45778a6a 0x1de617d87728eef 0xc7a3bdc2fb0e81 0x1dfe13d877d8e4e) (w 0xc8c3c0c5c3093d 0x15dc14c478385be 0x3f413583d30aef 0x157e2c2855e8f0b)))))) (q (q (q (q (q (w 0x1e1e0ef836f0a16 0x12279c4cf09e5 0x1cda25dc4bd0976 0x4ec0aa44bd89a2) (w 0x1e2603181268e6f 0x14da286c4cf0a19 0x4ec0a34537899e 0x1e36257866c8f17)) (q (w 0x7da267c4cf0a55 0xa94144452b8ede 0x1e3e25786988edf 0x7da3c8c4ab0d31) (w 0x11e414a45138a26 0x104623884108f27 0x80a3cac06906d9 0x1b9a3cbc2ed05ce))) (q (q (w 0x4f41f547998956 0x171427543eb87f2 0x85c14345238a46 0x15762d8855c8f37) (w 0x11d4395479d89de 0x14b42e6876108eb 0x101c2be84d189a2 0x1bf4093452d82c2)) (q (w 0x12d425980048b9b 0x12d62d885088967 0x15dc1e8450989de 0x1d8607c81268aef) (w 0x1524276c5bb09d9 0x1e8613582988f3f 0x49a3d1c0c90781 0x59c0a447058e0a)))) (q (q (q (w 0x1e9e1a6841e8f4b 0x49a3d4c3d90781 0x49a3cfc3230f3e 0x33409447ab80d2) (w 0x1ebe09c81448f5b 0x1a0a3d8c0910175 0x15bc20347b38956 0x1e74093456f87a6)) (q (w 0x1ed613080ba8f3b 0x1ede32783f10cb1 0x36c3dcc139018d 0x1ef603c80b68f77) (w 0x9e23dfc13d0289 0x23c3de477d8efa 0xb4616882ee8f7b 0xc8a054c2370151))) (q (q (w 0x1c9413d42ef8496 0x1f0e19c83c68f83 0x2f23e2c5090251 0x16ec2e947c78146) (w 0x1f2e04881488f93 0x163e24f85c70b1d 0xb9617282eb0405 0x1cfa2e3c2190291)) (q (w 0x10ca3e6c45b08ba 0x1f242cc47cf88ee 0x166e2d8859a8f93 0x16423b2c0810ec9) (w 0x4ec16945918b62 0x1f4e09d81448fa3 0xdc2262c4c50009 0x28c0ac47d580ce))))) (q (q (q (q (w 0x1f6604f80bc8faf 0xa223edc1ff05e1 0x102421847dd834e 0x1e6e3cd82888fbf) (w 0x5222a7c5510a9d 0x102421945518056 0x16ec2cc47e186ae 0x114c1a1841a8b33)) (q (w 0x16ee086812e8687 0x6b23f1c4970949 0x1bda015c02b0432 0x11c05446f7805a) (w 0xae0bf802a808f 0xd8a054c44b08cd 0xcd41a84337866e 0xd3e19a834e86a3))) (q (q (w 0x115a0eac18103a9 0x5fc0d643638892 0x6a60bf81a8835b 0x6c20d7c17f035d) (w 0x5fc0d541b182fe 0x112622084508357 0x71a0e1c1790385 0x5e40e241c782f2)) (q (w 0x9d60bd8274838b 0x118219fc32d067d 0xcb419e444b8886 0xcf6221845e865b) (w 0x652205c4450815 0x5dc0cb419582ee 0x11460b887bc832f 0x1f3222bc4370fc1)))) (q (q (q (w 0x5dc381445f8886 0x119e260800488c3 0x1225bc4b70009 0x143c0fb4005897e) (w 0x130628881f6897f 0x9d20fbc51503ed 0x14e416642758a3e 0xb3629d82cc8a1f)) (q (w 0xdf2288c56306f9 0x15ac1be45158ad2 0x102e2c4840a86fb 0x11f228fc5b508f9) (w 0x173c287447d8b6e 0xb362e282cc8a1f 0x136228fc5c50a3d 0x161427844d98b62))) (q (q (w 0x12fe2de84be89e3 0x12da288c5bd0a21 0x16fc26044b78b7e 0x13562dc84d48983) (w 0x13fa26ec5b909b9 0x16e42a944ff8b72 0x162d580048a73 0x119a0fbc5ab03ed)) (q (w 0x15ec28a44678af6 0x135e2a184d68a2b 0x138227bc54309ed 0xcd400a44e18a86) (w 0x14ee3258014866b 0x522a1c69b0029 0x1a1c00a45538d3e 0x15a635780148ac7))))))) (q (q (q (q (q (q (w 0x522b5c6a30029 0x1a9400a457b8ce2 0x16262fb80148b0b 0x522d5c65f0029) (w 0x4c1c140158bc2 0x16c631583828027 0xe0a005c00b0705 0x18e42d8400f801e)) (q (w 0x5f60be840a8707 0x150a205c61d0a75 0x18bc2a9453b8c5a 0x154e31385628a87) (w 0x15aa2b1c6410ad1 0x188c2bd45698c66 0x15ee31b85848ad7 0x16aa2c2c5ed0b11))) (q (q (w 0x177400a45898c3e 0x6343a18278802b 0x9bc136852a8b57 0x1e6c01381ac8b63) (w 0x16342d545b58512 0x4c35545ab8e8e 0x16de371800b001e 0x42608881090d55)) (q (w 0x4462eb8537052d 0x104c220820b0e7d 0xeec1ac84ba8b73 0x9e22dec3cf07a6) (w 0xac0a445bf8e92 0x6dc0de852a8b8b 0x97412a8202836f 0x177607a84ba8b9f)))) (q (q (q (w 0x1f7a062c0c5026d 0xa4c0ef45e18376 0x5dc0ed45f7824e 0x45c063417782f2) (w 0x179a063c0d90272 0x187e31e86e30b9e 0x17de28684f30bed 0x188e02e80530989)) (q (w 0x131413880f5052d 0x6240dc81b50a32 0x18ae0f081df031e 0x3d4317c273052d) (w 0x18e4311862a8c73 0x3240c1828a8c47 0x1600284de8c57 0x18e400f80d101f2))) (q (q (w 0x17dc094812703c2 0x137e28684f30a6e 0x188a2fbc1bb0865 0xf02311c5370a1a) (w 0xfdc2db464b81de 0x6e414c465f87f6 0x23c03e80be8ce3 0x1a6e03887d88d0f)) (q (w 0x177234fc0910169 0x46c32145dd81f2 0x1104223849e8c87 0xe1c016834e8d47) (w 0xe1e0778149078a 0x1aaa352c3d70781 0x1a92357c6870d36 0x46c35546a581de))))) (q (q (q (q (w 0x8a4252411b822e 0xf40ee4703844e 0x14342798053024e 0x93c25f851a8e87) (w 0x10660108418849f 0xeae1d585110ad9 0x4a214fc29f050d 0x111420945118042)) (q (w 0x1600280d08a37 0x1f7a01fc03f0865 0x10ba068c229044a 0xcb2112c3950732) (w 0x142aa812900d2 0x1742884395898a 0xfe01e803e8a23 0x128a20cc18f0831))) (q (q (w 0x129a2aac4470886 0xfa2b6c2f70936 0x130c08247498812 0x105420481c70a02) (w 0x101c1c984a2820b 0x110428d41c787e6 0x146e17b831e8987 0xdba208c411093d)) (q (w 0x30400247bd874a 0x144408281dc8f9b 0xc7a000c00100ba 0x4a2082c293093a) (w 0x13cc02987430c56 0x127602987608527 0x782288c01f03b9 0x1f323a1c18f00ba)))) (q (q (q (w 0x77c0938129007a 0x13c4091417782ee 0x4a428481e08ec3 0x1f6623881c68a13) (w 0x18ae094862b03c1 0xa2a3f0c0ef0789 0x1d0c0bb45c58b8a 0x13cc286862a82ef)) (q (w 0x16a62d4833c8c57 0x1d0e05283b10175 0x1f9628a85a30891 0x146a3f3c5af0679) (w 0x91428b451b85b2 0x60c00047e9847e 0xa4c145823f000a 0x163428682770c56))) (q (q (w 0x49c09480c10ab2 0x179a000c56109e6 0x41b883a902ce 0x1aa431d81d70b8a) (w 0x1f8419c86970daa 0xf041eb86b500d2 0x1b0c367861901de 0x101c2b983708003)) (q (w 0x4740b387d6800b 0xc5412585e707fa 0x13b428381768527 0x1ba20bbc3230a92) (w 0x186434086970526 0x153c28d42938d9e 0xfcc1b8873f0ac2 0x1c3425343158806)))))) (q (q (q (q (q (w 0xbdc28d83fd8a8a 0xc5400283a50e7e 0x5dc1228293092e 0x416a87970446) (w 0xce41eb86b500d2 0x186407787e10782 0x18ec31e82770d86 0x1b5435486e30dc2)) (q (w 0x1aba000c6970d9e 0x14fc182422382ce 0xc843b381de8527 0x106408281dc862b) (w 0x49c09487cd031e 0x13cc286858d093a 0xdc42b085590a9e 0x1f8435a833900d2))) (q (q (w 0x100c36186190d4a 0x416354863b04ee 0x10660da82f90629 0x1a5c36a81050d9d) (w 0x3d409b41058002 0x152428784ed024e 0xbd4138831f0a8a 0x145a24ec2d90932)) (q (w 0x1fa420c817705c2 0x14541be84f7093a 0xce40348005074a 0x3bc35283c50d6a) (w 0x18ec13b86c30c32 0x1b5408286a90dc2 0x600086970d9e 0x158424e87e90c45)))) (q (q (q (w 0x14541be837109ee 0x1a417d83f30806 0x145428d87e8820b 0x175c1d2854f09be) (w 0x1a4082872b000a 0x1b0c3528618800b 0x5de25084b0820b 0x10e420cc48d0db9)) (q (w 0x636780010daa 0x1cfa1fec3fd063d 0x11d414b449d8ada 0x1ba223ac6fb0e1a) (w 0x5a41c344df895a 0xe1e361861905d2 0x2283c33b06d9 0x3bc14f4001870e))) (q (q (w 0x6ec0ee429f85d2 0x14fe2e6829a8a1f 0x600081050d9d 0x10e42f083970865) (w 0x2e2082c1bb0812 0x16da0a5c0bf0296 0x1aba1d6c3ad0766 0x31c13483870772)) (q (w 0x57c30c86970bce 0x1b3c000815b02c2 0xe1e06e83c08003 0x21d9c6fd0c71) (w 0x2c1a745738906 0x173629b859e8b8b 0x1452311c781063d 0xfcc2b3462b87e6))))) (q (q (q (q (w 0x14b41d285668d4b 0x14fc19d85dd0d4a 0xecc093452d85f6 0xe521d9c5dd0976) (w 0x175c29b84f30c72 0xe5c1d28580872b 0x1a941ca84a90ace 0xbec21e833b0766)) (q (w 0xece25586ac872b 0xefa25ec4bd0a05 0x1c340d146af87b2 0x97c12b82028dfb) (w 0x151437d829684bf 0x170e2e183228f03 0xdda3f0c4ab0001 0x11d21a8c38506a2))) (q (q (w 0xee41bc437785f6 0x1514190407180e2 0x15121bbc2fb06ee 0x6ec18a43858dfa) (w 0x11d624b84a2862b 0xa1a37ec0930291 0x23f5c0ef0f2e 0x125c00247ed890a)) (q (w 0xe52002c161087a 0x19dc002852d0372 0x1a8431882770fda 0x1acc03481610d96) (w 0x1a343f086d10d8e 0x121433b40058ae6 0x14b604f80b4872b 0x1400083dd0c95)))) (q (q (q (w 0x15cc35c85730c2a 0x101a000c001095e 0x70414c4005844a 0x144c23385dd044b) (w 0xe3c21745738a2e 0x1600287e18726 0x2ea2d3c5a70895 0xc8a012c0bd004a)) (q (w 0xb7c24f47ed8492 0x1fc61a281ac8fdf 0x1fce0af83a9080d 0x4d23fac473079d) (w 0x28c0a847f780f2 0x1fee08581328ff3 0x1ff609780430269 0x2fa3f8c3470fe1))) (q (q (w 0x1f3c37547ff8122 0x37c03c812a8f9f 0x20061ab83d281bf 0x16f407b80fb0989) (w 0x10ba401c56706fa 0x10ca402c3d30e46 0x155c1b748078e46 0x202e3e484a49013)) (q (w 0x9ea406c0fd07a1 0x1d84294480f84d6 0xefc01883c08ec3 0xfc417d87088063) (w 0x3b41a383c69023 0x205610d81a89027 0x164a40bc3450785 0x99c0f54819899e)))))))) (q (q (q (q (q (q (q (w 0x20763c0831e9037 0x1caa40fc24b0641 0x12bc342872b892e 0xfc43b884c70baa) (w 0xece1d98331065e 0x1322410c065024d 0xfc439544c98376 0x209617d82969047)) (q (w 0x1ea22dac08b0b69 0x24c05f482781c6 0x19ba415c3b71053 0x120c35043b38766) (w 0x106a1d9c6a90766 0x1154211466f902a 0x1aa424283b2902b 0x20be0748288905b))) (q (q (w 0xc7a2dac5b50261 0x1f41b9483185be 0xdce385829880fb 0x1e5c3e8c3110fa1) (w 0x20ce13082590406 0x1d0241ac0930285 0xbec24b872f080a 0xbfc180873e8e5f)) (q (w 0x10cc11681c2906f 0x1c2c14b41c3885e 0x20e637c86fb01fa 0x159241dc2cf0405) (w 0x159613c827b003e 0xf922d8c5b104f5 0x20f6095812f010e 0xf4a41fc5450639)))) (q (q (q (w 0x21061ab84570e46 0x1892421c35307a5 0x121431d4625895e 0x1ca639483ce908b) (w 0xa62423c0630251 0x14c425248498a6e 0x128a426c2fb1097 0x1dea427c49707e2)) (q (w 0x12ac31f849707e2 0x2114310817b02f2 0x18ec31284830c62 0x5ee1a283c482f3) (w 0x1dc2310c0c90f85 0x71e0e3838f08e6 0x20ba0bec33302f9 0x10e42f046258572))) (q (q (w 0x195c04485e68bc3 0x195c03b86aa8113 0x18ee20487748c63 0xb24060803f0a55) (w 0x76c13e8279044e 0x143426787730532 0x5e40dd826b0a6e 0x76c10482788a57)) (q (w 0x9ac28684cf0a56 0x12f40ed42098376 0x6ec21c80d10462 0x30423340d18bc2) (w 0x105414c8021007e 0x1d1c2c686fb04fa 0xecc13585050a06 0x10e40c68409051e))))) (q (q (q (q (w 0x9f225ec1790376 0x9ac26782090032 0x16e2104c28f0766 0x7740ed82090b26) (w 0xa3c1d98517097a 0x10240dd8439020a 0x110c0c6826b01a2 0xcb2068c1790bc2)) (q (w 0x10541b385670a72 0xa3c1d982090b26 0x7742f08443020a 0x10240dd84390866) (w 0x8260c9827c820b 0xd9e0de805303b9 0xdce37d86f906e5 0x12f613e88190829))) (q (q (w 0xb2e16482cb0529 0x10ba218c7930861 0x16e6204852b86ae 0xf422f0c0fd0249) (w 0x9cc14c463f86ae 0x81c0cb427381fe 0x1dd607287f6832f 0x1cbe13582df0e5d)) (q (w 0xc723bdc15d0fd9 0x1e0617d826b0f02 0x51411c821d1075 0x8760aa87350286) (w 0x1cfa03ec34700f9 0x117a11cc17907ea 0x5e40db445f82f2 0x12ce0bc84b2836f)))) (q (q (q (w 0x131225bc179096d 0x5e425d44c582f2 0x119e0bc84668977 0x146228bc1790a2d) (w 0x5e4289451982f2 0x12fe0bc84be8a27 0x7da260c1790981 0x5e42de41f782f2)) (q (w 0x12760bc849c8b7b 0x1fa239ac1790e7d 0x5e4127473f82f2 0x1e4e0bc87cc849f) (w 0x15ca2eec1790bb9 0x5e4401457382f2 0x1f360bc88368f87 0x15922d8c1790b61))) (q (q (w 0xf6c367417982f2 0xf842fe45658c0a 0x7aa2b2c56507b2 0x120433d47e9839e) (w 0x14040e247ed890a 0x119c28b450188ce 0xeac12487348fef 0x65423384fa9007)) (q (w 0x13ee24086de832b 0x13141be481988fe 0xc8c17a873e905f 0x212c3b94837863e) (w 0x20ee0df845d0602 0x522422c18d04f9 0x65210fc221043e 0x65613c827b003e)))))) (q (q (q (q (q (w 0xa4a271c4b709c5 0xa8414241f783ee 0x212e1f785668527 0x39607282a30fb9) (w 0xd1c07383df078d 0x9ac07e829690a3 0x21560dd877290a7 0x34242bc4af0dc5)) (q (w 0x215413c82ff0422 0x165437d874704d6 0x14142c684130a06 0x84621c8409031a) (w 0x1c7413c41db83b6 0x1c760c6826b03c2 0xf4a42cc0fd06e5 0x14643f3485b81fa))) (q (q (w 0xa6423d880c8fcf 0x217e1dd851e90bb 0x4ba430c0ff079d 0x3f41bb486381ae) (w 0xf4a1bbc3f102c2 0x1b8a432c3f11022 0x1bc437548678956 0x19fa434c6f90e1a)) (q (w 0x180c1bb886b890a 0x1b041ec83e10d9a 0x1b8c42b8695047a 0xc72436c8670dce) (w 0xddc36647278e4e 0x8f4242867f0906 0x1b8c43386e70d2a 0xfd40bc437790ae)))) (q (q (q (w 0x9ac353843f0e56 0x3fc080870d0e8e 0xc743c085450a8e 0xbec38d866705be) (w 0x120c24286cd0cfe 0x5e642b8695047a 0xa1414480e105e1 0x180c0bc86c085e3)) (q (w 0x1b9c371886d06ee 0x6340ed417990ce 0x1cd20edc4390376 0x1f3a1bbc2d905c2) (w 0x584190443f86ae 0x1be42ca843e8d4f 0x1c2c08884a8887f 0xfc407e82fb1022))) (q (q (w 0x1c6e1f0871a8953 0x60c0f246c18d82 0x6ec267865504f2 0x9ac39785d70366) (w 0x21ac16f81790e56 0x1a5424186cd07e2 0x1b9c24086db095e 0x5e636086670956)) (q (w 0x199c0dd872f0f31 0xb0415c867f0caa 0x120436d8179055e 0x1d020bcc4af0d2a) (w 0x2044432870b085a 0x3f417d84a907e2 0x1b6c33f86cd0953 0x125c24084850906))))) (q (q (q (q (w 0x12bc34a84ab0dce 0x14aa0bcc1790c06 0x13342cc86eb08ee 0x180e1f8884f0ba6) (w 0x44232ac0e3025d 0x1cac088c7090e16 0x9e2333c2fb01fa 0x19fe13588550e4a)) (q (w 0xc5234ac18d04f1 0x1d9c0f0431585f6 0x1772366c3230d83 0x177428946db80be) (w 0x1c261f8885a8dcf 0x9e2392c0cb105d 0x9c414a476784da 0xfcc22d84a2852b))) (q (q (w 0x12fe25f85a08f33 0x6260c4824503c1 0x12ea2d0c1150f75 0x13123ddc5130372) (w 0x127a3e7c0f701f6 0x144a42bc49905b6 0x20c226ac06b09aa 0xe442e485b82c2)) (q (w 0x13f201dc0fd0076 0x145a42ec1c50982 0x10fa432c2fd05ee 0x40425d48678376) (w 0xc740ec877290d7 0x19560b9865483b3 0x1b8a40fc163103d 0x404262417982f2)))) (q (q (q (w 0x21b6227849e8dc7 0x77a437c499093d 0x9d20cbc1dd032e 0x64414041df88ce) (w 0xb84436427585ba 0x159c272810290db 0x139616c886e8207 0x16ca288c0190a21)) (q (w 0xa022d9c447088a 0x782437c18505ba 0x20b427141e18416 0x9ac0c2846089c7) (w 0xb242534461831a 0x14540be42c98936 0x1d9a0bec35506ae 0x304271476785b6))) (q (q (w 0x276117809c89c7 0x80a117c0ff0c5d 0x5e4184420382f2 0x18be0bc87968613) (w 0x2a172c17905c9 0x5e42e7400b82f2 0x3e0bc800e8b9f 0x1712009c1790025)) (q (w 0x5e43f545c582f2 0x97e0bc825e8f2f 0x8723f5c1791065 0xbe428b417982f2) (w 0x20ce079812e843b 0xdba0cdc19b1029 0x10242094037806e 0x70e01f81c2902b))))))) (q (q (q (q (q (q (w 0x9e40ca82070639 0xb5c16e8516832b 0x5940b585da90e3 0x21ce05180b48bb7) (w 0xa4a43ac051024d 0xc3c1014293833e 0x4e40bc430f8626 0xb740c8827882f3)) (q (w 0x8bc11581c490ef 0x41c0bc41c584e6 0x8c419e41798022 0x21e61078278867b) (w 0x21ee18787370405 0x1aaa18ec7030639 0x18fa08ac119022a 0x12bc33441198e46))) (q (q (w 0xab415086688e07 0x41c08586aa8543 0x1c8e3e88202855b 0x20323e8c4ad0d2d) (w 0x72c0f54807900e 0xfe42db480d84a6 0x21fe083856a90fb 0xa32440c4af0d11)) (q (w 0x212a070c0e10c5e 0xd6c2b7428d8976 0x221611684a49107 0x21f2443c4350db9) (w 0xbf418e487d87fe 0x222602a8124863b 0x2012445c4590869 0xdf21fac3f506b6)))) (q (q (q (w 0x42c43f48058f9e 0x42c083856290ff 0x1f7e40587de911b 0x512119c23303a9) (w 0x12fc224414d829a 0xc461888736897f 0x79239bc13d0285 0x20ba0c0c17f0302)) (q (w 0x222a405c35d06b6 0x6c1b6488b86a6 0x22461358824911f 0x41210ec2f50439) (w 0x62c23048938b2a 0x2256024833688c3 0x224a3eac3a90fa9 0x104c2c9858b0a1a))) (q (q (w 0x1e22449c409031a 0x57c423478982be 0x225e2318434908f 0x80a230c46104f9) (w 0x10f436a4899814e 0x227603a86aa9137 0x18b6316808b0e95 0x225a3a5c5230501)) (q (w 0x92c360435f86be 0x225e12c87c68d83 0x52409e80970b6d 0x20444e4097828a) (w 0x205621c8814913b 0x117a445c1b31115 0x227e25384a305ee 0x101a264c3570991))))) (q (q (q (q (w 0xabc2dd48a1874e 0x228e02981268b77 0xe2a452c26d0e69 0x61413c438b8126) (w 0x22a603686aa914f 0x18ea43fc10d10fd 0x18bc391463b8872 0x5f6199817c8c5f)) (q (w 0x712199c32f1015 0x10e444941c58006 0x4160c681048e47 0x5f22dcc4370b71) (w 0x34c0bc417d888a 0x178603485e082f3 0x202e0ae80650251 0x224e2ca84b50209))) (q (q (w 0x1f5e18787d710f5 0x13a243dc5cd0865 0x4f40aa47558eaa 0x22b60c5827c9157) (w 0x3f440384790aed 0x21fe43f812e900f 0x9f2383c7070245 0x1d8613780f70ec2)) (q (w 0x1c1e1dd80f70e0d 0x16c2379c6f30245 0x64e13a82810326 0xf1a13ac865063d) (w 0x3b40a445b1805e 0x2940ac48af811e 0x5641cd80bc9163 0x8d410148b3814a)))) (q (q (q (w 0xcde19b8434846b 0x9ea353c2430d4d 0xeec28048b584da 0x222e4458728916f) (w 0x1eba45cc70906e6 0xc0445b47af81b6 0x1be441c8373079e 0x22de07e828f0766)) (q (w 0xb7414082070645 0x1be438688b8840f 0x118216ec3f101fa 0xfc417f83cf0776) (w 0xa640dc828f0766 0x1041e941b984d6 0x3c00983348083 0xe0e1a683490706))) (q (q (w 0xf32230c5c50789 0x16a2197c32f0662 0xf4c39485bd072e 0x1541ac86f48663) (w 0x171607d88a28b53 0x1bc22d4c0fb0b51 0xcc439483cf0462 0xdcc02088b68663)) (q (w 0x1d3a020c6f901fa 0xbec44888110a62 0x1c3419846f187e2 0xbdc39f43318df2) (w 0x2da3a7c323063e 0xa61a7802d0052 0x20b425984db019d 0xd3e1dd8860805b)))))) (q (q (q (q (q (w 0xb427183bb079d 0xc040da877289b7 0x2de04f80b689c7 0xa02338c1010ce1) (w 0x1a522d5c5ab0c42 0x9ac34a46218e4e 0x48c291880e8e4f 0x1be4385827a90c3)) (q (w 0x48c27584e90e8e 0x228e23b83cc8e17 0x22cc0a883e902b1 0x3f43c443e98146) (w 0x179c03286b49167 0x133c2888844916f 0x1c8c40a85930a1a 0x6ec1358439031a))) (q (q (w 0x205623d87708e47 0x1bec37c81b91071 0x6e627584e90e8e 0xdba3a5c74b0251) (w 0x11dc43d479d8f3a 0x17822bbc5770532 0x6e607e83f10372 0x1786403847b0aed)) (q (w 0x1052403c1bb08ad 0x63e21e818f0676 0x178243dc0fd10c1 0x6ec1ab85e181fa) (w 0x1f063e088529173 0x22e214bc7cd052d 0x145439f48538876 0x22f611f83209177)))) (q (q (q (w 0xf7c1e048bf85f2 0x22f617e88bc9183 0xb2461c2590405 0xf7c1df48c5869e) (w 0x1b409548c7868a 0x232e02e87ce9193 0x1b8e197834f0dc5 0x101a02ec05d0f59)) (q (w 0x71e38686f9038e 0xfa219ec33d0945 0x1e429d43e984b2 0x14ee00f802c8947) (w 0x1b62435c0ff10d5 0x169a466c4430b72 0x16e422b84b9045a 0x7419f422d919a))) (q (q (w 0x212a19fc36f06d2 0x13122d3c33f0a72 0x158a467c0cd0196 0x10a41e948d1813e) (w 0x1e52214c6f906e6 0x38c1e0479586ae 0x235607e889091a7 0x144c233886b0449)) (q (w 0x141a112c2f5043a 0xd741e9450780be 0x46421948d781f6 0x10ce3e4852a8233) (w 0xb2169c30705a5 0x3f4378402d8182 0x12a440887f48183 0x129a183c3f101fa))))) (q (q (q (q (w 0x1fba295c49b05fe 0x63426185910b92 0x1f72261c4470882 0x12bc349459181e2) (w 0x1eee0da87ba8b93 0x148438684050e55 0x1f841c888a28f93 0x1f860b184068fbb)) (q (w 0x6fe18081bf0fbd 0x1f7e09380190245 0x58412282e10d99 0x49c05684068d9b) (w 0x3f441c84e90afa 0x2b41f7837c815b 0xb8416c82430a32 0x20ba056c31f0642))) (q (q (w 0xfbc3ef81270072 0x20e427686390536 0x2b42a285490df6 0x41c00a403981fa) (w 0x128a00ac0870102 0x1ff400a85e3020e 0x229a00ac135025e 0x231426d40ad85c6)) (q (w 0x69e0d387a68537 0x1602190c2430755 0x165411643ab8752 0x49c3ce84e90722) (w 0xd5c21b84250dea 0x128e0ae82ee8723 0x1df226dc26b0f81 0x63416f86950f92)))) (q (q (q (w 0xbc2276c2fb04d6 0x7ee100817f03f6 0x7ea178c2fb0cfd 0x173440341fb8572) (w 0xb7c41f454990aa 0x60411e83f110d2 0xbec2a4861d0582 0x44242856a8303)) (q (w 0x102a2f1c00d0012 0x24008862d09da 0x166c06844ed801a 0xbc4299824505ae) (w 0x102c0c6885503b6 0x440c084ed0582 0x178c17d800d0012 0x120c31985530c82))) (q (q (w 0x2400681fb0b12 0x18f20c0c4ab0022 0x18f40c086370902 0x21540e081948303) (w 0x14dc2678779045e 0x9ac24f85cb0a9e 0x19042f182fb092e 0xb7c240857b08fe)) (q (w 0x60431a841d089a 0x18cc2a9862902fe 0x18f40fd85890906 0x17b40088009001a) (w 0x656134832a8303 0x4a20bfc17f0ed1 0x8be09181fb8db6 0x149a16bc35507a5))))))))) (q (q (q (q (q (q (q (q (w 0x1fda178c5211126 0xb7c40e440b8196 0x28c172444d84d6 0x108410b85c689db) (w 0xf841df421f843e 0xf4623983d08843 0x1a0a2c4c0cb096d 0x121439d88191172)) (q (w 0xbbe0b182ee8b8f 0xf02182c2270609 0x139e27385ed87c2 0x3bc30d461d8d8a) (w 0x17a2316c3c10c53 0xe4402780651036 0x1e3c0b085e10366 0xadc30386ad01fa))) (q (q (w 0xd5c36b84370cd6 0xf7435b83d90da2 0x121434146338d8a 0x1ba2319c6330c6b) (w 0x18cc40c46378f1e 0x19ac362819f0c5a 0x1ba2316c6e90c3a 0x10ec2e346338902)) (q (w 0x19641e187f10d6e 0x124c10b82830c0e 0xa0e37486330dbe 0x171e1f783550de9) (w 0x1ada31cc43b0d6d 0x18a4143464190a6 0xa0c24a866b0d8a 0x1ba4335861d0c5a)))) (q (q (q (w 0x214c34142838d8a 0x120c36884851032 0x18761a281ae892b 0x1872314c1bb0f41) (w 0x16c230ec3bf0062 0x125435b45b18066 0x181c32c82770c3a 0x86c20d44958dd2)) (q (w 0xef433781ae8c3b 0x128a1dec277005e 0x59c2b085e90a9e 0x1adc303843b0f2a) (w 0x186c34c82df09f6 0x86430e83390292 0x1b4413b81a9042e 0xf7430d83bd07b2))) (q (q (w 0x1b04251461d8cb2 0xd361a683c48c5b 0x17a230ec3bd0c3a 0x85c16f862d0f4a) (w 0x1b5c01581ab087a 0x60c34c861b0c3a 0xf7435b806904ee 0x12bc1de86590c0e)) (q (w 0x1db429181268057 0xac24a41ab81fa 0xf842d8402b8dd2 0x125640b86b6877b) (w 0x141416f87470ed9 0x13c31a81bb03ba 0x1b7c0c1888d0262 0x12bc34c83bd0902))))) (q (q (q (q (w 0x186a30ec3e10cb2 0x10ec30e462d81c6 0x120436f862d092a 0x9dc32c83bd035e) (w 0x35c46841af87c2 0x2d60b5812d016a 0x13c043863903b9 0xbbc07985e9016a)) (q (w 0x1bec25a85470532 0x1db429085270e8e 0xf8432c81bb05be 0x86427d826b0d32) (w 0x9dc0c181a90426 0x6bc1578683095e 0x6ec1ab8576810f 0xf842d88086816b))) (q (q (w 0xf02015c6e90056 0x1cc013856301ae 0xcc446402787c2 0x872019c1310786) (w 0x18b401940878492 0x1ba401382c107c2 0xe942b740278056 0x1d54093403387de)) (q (w 0x18fa06bc0550382 0x82c03587ef08e6 0x12dc11284d30ef6 0x1f7c065803b0a02) (w 0x3f414c8123024e 0x148437c86fb04d6 0x133c2e5852909e2 0x151c18f8323044e)))) (q (q (q (w 0x1ab4372876d0e8e 0x75c0c187390c0e 0x9c31b860702c2 0xa0c01584850d06) (w 0x18dc16f86e90d8a 0x1a428740278506 0xee16d87ba8057 0x147407d88750499)) (q (w 0x89c28b84c108ce 0x50a035c323063e 0x5940bc41af8272 0x50c168814882f3) (w 0x8961fb83828427 0x102431d81bb0e99 0xcec17842838872 0xa0e13586950506))) (q (q (w 0xf02157c3bb105d 0x166421842d18c16 0x12942eb85d30a6e 0x44608881a2877b) (w 0x4421e1c13d02ad 0x12ea1fbc3f101fa 0x55a02ac05f00aa 0x54a0abc32b09da)) (q (w 0x58401c4153813e 0x10c622a841a8073 0x129a22ac6ed0e69 0x1b405b433d867a) (w 0x11bc25680a8816f 0xd1406d83c48153 0x116c15786ea88e7 0xf6c168449587e2)))))) (q (q (q (q (q (w 0x1cd41708302896f 0x129c23a82310592 0xb2628a8541092e 0x2082253c4830cd1) (w 0xb9419544d382be 0x2ee04f80ba89db 0x9542e782e50f15 0x13ee17d881e84ab)) (q (w 0x10462c687010821 0x1f72280c0cd0b11 0xfc40e3438f871e 0xb3c10a8234838f) (w 0x8b6212822c842b 0xf4c19d87490929 0x16342668599082a 0x10241f885d10ba6))) (q (q (w 0x8d621b860306ae 0xf424a833b111d 0x10dc22b85b907a6 0x13341f88357046a) (w 0x23342e985990ab6 0x166441684250e32 0x74196403d8ba6 0xf3423b81c2846b)) (q (w 0x70e2ca86f907a6 0x2322167c7190029 0xcec1b4432d8216 0x110c28a83930892) (w 0xe4c01b84ba8677 0xf341dd87350676 0x8e42d2847507a6 0x1be428b85190a26)))) (q (q (q (w 0x8c423a40378e1a 0x10ec3ca42318346 0xcee22187e68473 0x1f5a1b4c45b07e9) (w 0xd54019439382ce 0xae21d802a8067 0x16f212ac17504a9 0x32c3b0432f865e)) (q (w 0x7ce0f98320879b 0xb3a05ac43b0169 0x3e406b42cf823e 0x7ce0f9880281af) (w 0x1cca164c5550591 0x4fc169432181b6 0xb843bd413f85ca 0x77c2d9837c85a7))) (q (q (w 0x3ec07b80fd0f9e 0x110422381f50fde 0x1f6a0efc7cf06fa 0x2440a341f583f2) (w 0xc3418482e503f3 0x7400c84bc87eb 0x8443b681dd05e2 0x634204826b0376)) (q (w 0x105606d83c08033 0xfe61fc81651155 0x1d1c42280cd0209 0x14cc2cd84b50a5e) (w 0x1ca2223c299020b 0x153c0ec4457885a 0x161c0e341d98a6e 0xe7223bc4e909e6))))) (q (q (q (q (w 0x5ac196404b8096 0x48c4658128865b 0x8841c48362892b 0xd8e1f882308443) (w 0x199a1c4c3550f79 0x12ac33584bd87e2 0x143e381865b0cba 0x14ce16c82711039)) (q (w 0x230a2a0c34b078d 0x153c27d457784c2 0x143c33144fb8bae 0x21b2253c485094e) (w 0x143e17082450b86 0x71a2c4c72d1179 0x16962a2854d0b06 0x208a0c3c1870d99))) (q (q (w 0xb4433044fb89f6 0x1982253c4a70be2 0x1602253c4a707c2 0x1e722d8c3a506aa) (w 0x12a42f845b38806 0x19943318497094e 0x1204241865b0cd6 0x1c0c32e848508fe)) (q (w 0x12a604887b4894f 0x16e613483b90d35 0x752253c4a70cd1 0x3e444441d5808a) (w 0x9c417f82cc8b7b 0x954439449b8936 0x1fe417245c385ca 0x1db22e7c1670282)))) (q (q (q (w 0xb920ecc4cf03b2 0x1d43fd45f1861a 0x10b6216870880eb 0x111a30ec063049d) (w 0xb2c30e44478376 0x774220820b09c6 0x76c10881050032 0x9ac0c684390e46)) (q (w 0x177435241058376 0xcee22f833a8597 0xa6a223c26b088d 0xe840a8429b803e) (w 0x9bc42f43a182aa 0x114021829c8c3b 0xa7e14f84a68087 0x2860e880a10475))) (q (q (w 0x1f4a0e8c20f0501 0x5a412b825f05ca 0x18de066872484af 0x133c266881504f1) (w 0x18e642785d70ba6 0x196e45e88710e9d 0x146232ec5250fdd 0x1d1c2d542e185c2)) (q (w 0x425345ab831a 0xe161c2885a8003 0x18b4303466187e2 0x198e10e881c8c5b) (w 0x2a16bc2d70f85 0xb7c40745418a82 0xbd617a85328ccb 0x14ce080835907a5))))))) (q (q (q (q (q (q (w 0x9e413d81010535 0x14dc26784cd1122 0xfc441185d70ba6 0x40400f84668537) (w 0x9e413d8877043a 0x133c3b9829904e6 0x9ac14783b30a6e 0x19a60b7815884e7)) (q (w 0x7bc11f86210891 0xe6428a871f0b46 0x1a8c24f872b094a 0x125c0ec85cb0bae) (w 0xb7c135828f0766 0xecc171803a83b3 0x5ac05b403b851e 0x76617d81d8816f))) (q (q (w 0x1a2a0f7c0e30c11 0x12f435c423f897a 0xf6435943998906 0x148c104444987ba) (w 0x1296066805f0f5a 0x22422d1c4bd0c1d 0x2172310c497109a 0x13a437d82990456)) (q (w 0xc06586ff0246 0xe3419b400384d6 0x127a115c1b308b2 0x129a19bc2e310f2) (w 0x125c3c142b7856e 0x113617d844c8cd7 0x19be13582fb0efd 0x1cca174c2e9094d)))) (q (q (q (w 0x9a4414467f81c6 0xf5c190469b82ea 0x1a8e19b87348643 0x2621ffc3ff1161) (w 0x5a43df873705d6 0x1cdc230437f86fe 0x23c1e2834d0696 0x3bc253434b82ce)) (q (w 0x191c30482df08c3 0x129c07786088d5b 0x1826242864481df 0x11ec00d86ed03bd) (w 0x1d1c380827b0502 0xb7c2a285470df2 0x9b4113845483bf 0x81c42d832308f6))) (q (q (w 0x1d1c37c854d04f6 0xb7c27584e909e2 0x7bc326445582c2 0x192422a80ee83df) (w 0x191c24086510ca6 0x12bc064864d0c9e 0x82c32e82068c8b 0xd6c00d86388cbb)) (q (w 0x219439a845f08ce 0xbf40ef83230cba 0x125c077866105ee 0x3ec07b84ab0cb2) (w 0x1ab432281230252 0x194c324864f0c9a 0x58406484810ca2 0x17bc24184af0c8e))))) (q (q (q (q (w 0x1ea432640ef83de 0x115409441df81de 0x229413d41ef82c2 0xc7c1918227040e) (w 0x1edc3338608840f 0x193c25786470cb2 0x77c2f684ab0bde 0xf02077c64d01de)) (q (w 0xacc25341df87ba 0x1ec40a783f48567 0x129a0a7c30904ba 0x664253425d85da) (w 0xae615c84a68333 0x129a144c289094d 0xa1c25340eb81d6 0xa9615284a6850f))) (q (q (w 0x129a074c0e9094d 0x364253428b8516 0x35606a84a681b3 0x129a06ec0dd094d) (w 0xac425340f181e2 0x6760ce84a68563 0x129a151c2a3094d 0x67c25342e785ce)) (q (w 0x6960d284a6833f 0xb0a162c2770589 0x9dc0d442c384ee 0x6c613b81b08353) (w 0x129a176c76f094d 0x31c25343f58f36 0xe1e1c384a6818f 0x129a2f6c797094d)))) (q (q (q (w 0x1fac25345b58b6a 0x182631284a68bdf 0x129a312c775094d 0x3942534285850a) (w 0x18be31784a681cb 0x129a149c293094d 0x69c25340e181c2 0x191638d84a6834f)) (q (w 0x129a109c2770425 0x192c25342778b22 0x1b0c24086bc894f 0x191e0c282808b23) (w 0x9ac14c84e30dcd 0x192e06688ac8c93 0x6143b982ff0c91 0x12d401586498316))) (q (q (w 0x193629085270df6 0xb82173c2e70515 0x222c1e942e185b2 0x193e38686f906e6) (w 0x7f42f3861f0d3d 0x6160c281e08c3f 0x1b3a0f0c1bb0e5d 0x18ea328c6c90902)) (q (w 0xef200ec1dd003a 0x1ae21dec1bb05f6 0x1b3c249861511a6 0xefe1a283be8c77) (w 0xa04329c0c902f5 0x1c2422b80408cb3 0x1be41f880fd10b2 0x118430c40418e1a)))))) (q (q (q (q (q (w 0x115e1df83dd02f6 0x1b3c32ec3f109bd 0x6cc0dd88868cc3 0x216c18283228ccf) (w 0x1962182c2df02c2 0xb7c2a386598e8e 0xd941df871508ae 0x139429287668d3f)) (q (w 0x1a7c3bd83050fca 0x14f42d082230bce 0x10341f783f10972 0xa3c16f86e10d52) (w 0x115c1b287150e32 0xefc1ee83d70d9e 0x13941d387e4860b 0x133c2c185cb080e))) (q (q (w 0x14960f887670a52 0x151c20381f30645 0x7ce29487470b06 0x13141e780510e09) (w 0xa0423d80cd0f9e 0xb7c1be81f304f2 0x1aa0f9c161079a 0x128c3bd8281019a)) (q (w 0x161c2a784f3099e 0x14940f983a7080e 0x1ae0b083cd05be 0x179c0bd80db0445) (w 0x1aa4206830500d6 0x1c641eb86cf0dc2 0xefc38a845707ba 0x212c203406b86ca)))) (q (q (q (w 0x14402c85830976 0x324140874b0a52 0xe8c1dc85e702f6 0xf3416f86e10d52) (w 0xd9438c871502c2 0xefc1eb83dd0d9e 0x194c43041f388ae 0xf5c367868101fa)) (q (w 0xb7c1ee871902c2 0xd941df871508ae 0xa0632c845684f3 0xc8c11e806b0c31) (w 0x7cc13c82810a8e 0x1c540b0845705be 0xefc1ee83650e32 0x18c43f4406b8306))) (q (q (w 0x7ce15381d70d56 0x9e6132880d09d9 0x4ec0a383430131 0x11a402583748133) (w 0x26410180a70476 0x16e413c81e30652 0x1a041fb82f302d2 0x11cc355863103e6)) (q (w 0x99425686e90c32 0x5fc0eb819b0342 0xf5c36783650e32 0xefc1ee834500d6) (w 0x12c21881a88097 0x5ea025c457068a 0xbe3b4804b005e 0x233a025c48b0d01))))) (q (q (q (q (w 0x1ca2035c4950b8a 0x26638686f907e2 0x1f82053c1a50515 0x23c3a141478752) (w 0x3bc32b417b8bde 0x1b4089812a81df 0x1ad440086ce8227 0x66e15d80ee82ff)) (q (w 0x11420d0c0fd0de5 0x4e420086ab0736 0x6960a88159027a 0x1bec38688850ee5) (w 0x12bc34841e38602 0x196a11dc48103e7 0xd2a02ec05d08ce 0xa4c077427981da))) (q (q (w 0x3d407c84b28503 0xe8402387308527 0xd9c02e404782ca 0x1762a784f30a1a) (w 0xaee03487c50055 0x3ba0f6c1ed01dd 0x67c077426584ca 0x35606a8288833f)) (q (w 0x1862182c5cd0bed 0x1ffc317434385d2 0xa1a1a2c8970bde 0xace25783430566) (w 0x1d21a1c4850d85 0x12bc39e407582da 0x1cc07742b38566 0xd2e0dd878680e7)))) (q (q (q (w 0xd9e3a387a3101d 0xdd633c88c70ce5 0x3ba0f4c1e901dd 0x44c355439b8ea6) (w 0x43c06f8745018e 0xb600f802c821f 0x44e02183f5061d 0x6921dfc4850c31)) (q (w 0x179c08983130146 0x47c0c083db0bda 0x4bc09581630632 0x434305848502b6) (w 0x44e1df848b0546 0x44c2f3810f1079 0x58c3058485077e 0x43e08682a302b6))) (q (q (w 0x43c0b084850c09 0x4e406c8144821f 0x44e04f815081b3 0x18f20d2c4af0d55) (w 0xefe19a85690906 0x60619a81a50301 0x15ec2b183070bc5 0x189c31e84810956)) (q (w 0xefc0c08335034a 0x15ac18385628303 0x4fe100813e866b 0x16e206fc17101bd) (w 0x3b42a0420182de 0xf3e1db869a877f 0x6fa1edc441097d 0x10ec43341bf88ba)))))))) (q (q (q (q (q (q (q (w 0x1146221871e8863 0x16c2220c4410fc9 0x17c42e7445787de 0x6621c801888d3) (w 0x170a18ec4970639 0x240bd447382de 0x55e0b7815682f7 0x3ba160c2c101dd)) (q (w 0x664077425b84b6 0x98e13180ee8333 0x3ba153c2a701dd 0x99c07742b18562) (w 0x94e12980ee84cf 0x3ba128c25101dd 0x22c0774085810a 0x1fe03f80ee8117))) (q (q (w 0x3ba03dc07b01dd 0x1dc077406f80de 0x6760ce80ee80ef 0x3ba155c2ab01dd) (w 0x72407742a18542 0x72e0e580ee8393 0x3ba0e6c1cd01dd 0x73c07740838106)) (q (w 0xade15b80ee839f 0x3ba0f2c1e501dd 0x79c07741eb83d6 0x6b60eb81ac81df) (w 0xb1a0d4c1d70351 0x75c16241e783ae 0x75e0eb82c2858b 0x6a2001c0f50005)))) (q (q (q (w 0x3d620d841f0436 0x1a3c34488c70d15 0x60421085428353 0x6942a9421b8d56) (w 0x150c0c086ae834b 0xcac0e482e48303 0x4741858751053a 0x1aaa08ec28f054e)) (q (w 0xb4c13a41818302 0x121419a427582ba 0x15ec10d85850956 0x6042b481a50902) (w 0x6c13e41a58d56 0xe6a00dc0cd024a 0x120436c421b854e 0x75c04542c38dc2))) (q (q (w 0xde2163c12f025a 0x2c0d243358116 0x108a005c013001e 0x2ea007c4530692) (w 0x41c0d2401384aa 0x1dc0d240bb8216 0x3f4223410b8106 0xc16182885484ab)) (q (w 0x10721a4c19f0c11 0x6c21bcc1ed08d6 0x13407780b90432 0xee403882670092) (w 0x8cc0f44007800e 0x22640d2404983da 0x5540ac81390276 0x167c28687768173))))) (q (q (q (q (w 0x152440382830636 0x3be1ab843b0376 0x22d20d8c19f0511 0x87414a421985b6) (w 0x14b2119c2450e7e 0x11743f1424580de 0x644209428385fa 0xb8c227858f089e)) (q (w 0x1dc0e7821a8323 0x80c0cc81ec80ef 0x7940e5c1cb008a 0xc6e03f81a4852b) (w 0x20ac005407380e6 0xa5418d81ec8737 0x1d1407082e704a6 0x3560cf82b501aa))) (q (q (w 0xb32070c0a50015 0x130409b849904e2 0x4de126851d09ea 0x44004800d0349) (w 0x11cc03d81808013 0xcac0ab8141048a 0x2a006c17504c6 0x460b583f907fe)) (q (w 0x1260f4804d0091 0x13609a810700e5 0x59c048825b017d 0x94c0e681ea817f) (w 0x29e12e80a6820f 0xa4c09084f9032d 0x9ac05641218a22 0x4608680108283)))) (q (q (q (w 0x55e0bd80790735 0x6920b5c3ef1141 0x1bc03d81430272 0x5ee133882b0126) (w 0x2c0d280930489 0x3b41a6418184f2 0x7c4220885681db 0x7360b8882a832f)) (q (w 0x59c41580e10179 0x214070c267017b 0x9161d8800a83e3 0x936133882b017a) (w 0xcaa129c13b008d 0xe820cdc1730336 0x1a541ed425b8276 0x59c12640ad815a))) (q (q (w 0x81a131c04f04bb 0x13ac27887470a9a 0x4a413185e6840f 0x1f6400242639016) (w 0x162c3859f0bae 0xe8c1d481f10bcd 0x22407085e683e3 0x148c13140e1875a)) (q (w 0x122437442638cca 0xb362b288d28527 0x11341c280cd0595 0x58416f82fb0cde) (w 0xb9e2d081a48597 0xc6e18c81770525 0xd9c2e8439b8906 0xfe6248868086cf)))))) (q (q (q (q (q (w 0xffe30b80e30c01 0x1d6a112c3fb0449 0x16441a1867503c2 0xcb406f81a48687) (w 0x106e0dd864c8827 0x1cd432485310f31 0x6ec135821904fa 0x107e0a084971076)) (q (w 0x864210c2e30e69 0xb8c3234423901e 0x1ebc2f88154892b 0x240b481170272) (w 0x14a4278822e822f 0x35c41d88cf0846 0xbc35a848d0dba 0x1b84354837d092e))) (q (q (w 0xb8c3e6415584d6 0xa5a117c8610dfe 0x1d1c38086fb066e 0x15409384eb09d2) (w 0x12942ee822f0196 0x69214bc26b092e 0x1ad41eb88130c86 0x1a040aa86d5052e)) (q (w 0x1a940b4811d022e 0x1a5c1f6840507e6 0x1b0c35486e10736 0x1c843cc41558c32) (w 0x7ec1174499874a 0x233c211852909e2 0x20ec24c837d0ace 0x7ee135849701ae)))) (q (q (q (w 0xca4457811b0171 0x1cd41798205001a 0x1aa4370852b0346 0x36004811702d2) (w 0x133c38081970d45 0x1b8400685d70ba2 0x3613584970d52 0x46c0d2813d02a5)) (q (w 0x341c682790302 0x10340b48265022e 0x123436e883b005e 0xedc1c5400d892e) (w 0x3432f822508a6 0x1b740fd815f0bce 0x1b8401786b5091a 0xd841ea400d8d52))) (q (q (w 0x241eb8813022e 0xc84318834082a7 0x204c08d81530cbe 0xa5c2b3418187ae) (w 0x1542ee8126845f 0xcdc29580030a26 0x133c380870d03c6 0x161c2bf857d09e6)) (q (w 0x7ec11783a5080e 0xe1358497094a 0x22bc047807b08e5 0x50a03dc00902d2) (w 0x36c09c87af08d2 0xf0a0fdc00902d2 0xf3c12683090cbe 0x69404f806f0c3e))))) (q (q (q (q (w 0x179c03d811b03f6 0x60435a800302be 0x1b840b4800d0daa 0x472001c0090d52) (w 0x22dc1d5400d82d2 0x7e2037c6b50bce 0x1a0208ec2eb02ea 0x9943618003001a)) (q (w 0xe6c34b826502aa 0x138c1fc40038c32 0x1bec10c84950e6a 0x4a427584e90e8e) (w 0x6940348035119e 0xdf401780ed0d6a 0x3608b86e10d52 0x1aa4370822f07f1))) (q (q (w 0x204c08d815282ab 0x1b540aa86b507ae 0xfb420283f3001a 0x1864361839b0d2e) (w 0x192c17f840a801b 0x20ec3a08141083e 0x9ac24b81bb0836 0xedc049801282a7)) (q (w 0xfe2009c00902d2 0xd424686dd02a6 0xbc35a86a90dc2 0x45c11283c482a7) (w 0x3b40a981a501b6 0x1b7408283f881b7 0x3406d86d5091a 0xe6c34b86c30c32)))) (q (q (q (w 0x137c24186050006 0xe241839b0d2e 0xf2436182cd0c31 0x1a2a006c003023e) (w 0x12bc1cd860f104e 0x692001c003001a 0xb8c289400d83f6 0x1d0c2db40db85b6)) (q (w 0x416004820281db 0xb9208bc0090611 0x2412f41538012 0x5d600485ee82ab) (w 0x18ba0c0c009061d 0x241c941f98012 0x85600482148407 0x95a112c0090aed))) (q (q (w 0x24234422f8012 0x95e00485f0849b 0xd120a7c009029d 0x2405c425f8012) (w 0x35600480d48173 0x72a13cc0090529 0x34c03940098012 0x1aaa069c133025e)) (q (w 0x19d206fc32d01be 0x7540f64133890a 0x11c43a041cb83ca 0x76433d41d5860a) (w 0xa5e09d8104852b 0x13c4263801b05ad 0xb3629785350e8e 0xb5e2f3815f00dd))))))) (q (q (q (q (q (q (w 0xcc1be88cf0e15 0x115409142e58b52 0x15446781ee860b 0x1561f7884b06fa) (w 0x6c215861d0ae5 0x9ac14c852b066e 0xc2623a8701092e 0x86418184b90a79)) (q (w 0xe8405082968433 0x12a401281150d56 0x1cda050c3b1014a 0xcac2db8115049a) (w 0x8e4153817b00f6 0x32405083c70672 0xc2434085a10432 0x179c22c82f304d2))) (q (q (w 0xd8c23a81a30f32 0x15f42ea81690fe6 0x14dc27984cf0aba 0x15d437c84c70c32) (w 0xf9c0bf85790ae2 0x1a5c37086a907e2 0x1b3c36e84970c0a 0x12b437486b50006)) (q (w 0x1bbc3f941158d2e 0xb3414c417b89a6 0x14842de833710ba 0x6e432785c109d2) (w 0xfc424b826b084a 0x6e61fb82ff0602 0x1e1419e822b08e9 0x131c01a83590baa)))) (q (q (q (w 0x146419784bb0b5e 0x170429083370a26 0x6e406680cb0662 0xfc41fb830105fe) (w 0x137c1358425092e 0x1ad437086a90d02 0x123c00186cf0c0a 0x4563618697022a)) (q (w 0x6e60b481530655 0xa9c14e81c90c32 0x1a0418580f304ca 0x1a5c302811501fa) (w 0x1aaa10cc0030d9e 0x4e1df85b70026 0x544051813f0209 0x284009813d023a))) (q (q (w 0x1864134816f0b42 0xfc430182d708b2 0x86421d84ad0dd2 0x3cc35a86dd06ae) (w 0x45407e86810616 0xf9c34b86cf0c0a 0x3f4340848f0006 0xc3678605022a)) (q (w 0x108443d40138d86 0xe041c680e102be 0x181434086e10d52 0x1cd2051c0030d9e) (w 0x21ec09182e308ee 0xfdc17f830101fa 0xee40fd8222822b 0x1aa408a815f0bce))))) (q (q (q (q (w 0x12b437482650dc2 0x1a0430280030d9e 0x14d426388d6823b 0xcdc28b857308ce) (w 0x32c02085c10a42 0xfc424b826b019a 0x1061fb82ff0602 0x52c44b82210151)) (q (w 0x57c2f380890772 0x1040518115023a 0x1ba41fb830105fe 0x1b3c37086a9095a) (w 0x1b7430286810006 0x18640b4802f04ca 0x1b52051c6970026 0x1b0c01780a3088e))) (q (q (w 0x181434080fd0026 0x28e36e80030d9e 0x179c3d783b90445 0x203c08a82d502be) (w 0x1b0c30c86e10d52 0x1a0430280030d9e 0x4760af88748153 0xee43df889702a5)) (q (w 0x4742f380e10112 0x2a406480cb08ce 0x148400d83370a2e 0xbfc16e85c109d2) (w 0x1ba424b83f70602 0x1b843548265095a 0x18640b480fd04d6 0xc36786050d02)))) (q (q (q (w 0x179c16a81948037 0x13a429087890d2a 0x1ba41fb82dd05e6 0x1b5400d82c5095a) (w 0x1b0c30c802f02d2 0x181434080fd04d6 0x1a5c05180030d9e 0x20c10d401b8026)) (q (w 0x16840dc81a50392 0xa9c132830b0c32 0x6c009869700ee 0x116c1be40778d86) (w 0xccc37a86390f9e 0xfc40c6815f00c6 0xb6c12087348107 0x211c3a5850908ee))) (q (q (w 0xb22051c06302be 0x140c286870d000a 0x20c16d81b703ba 0x18c1e680a3019a) (w 0x6441f8818d02be 0x20e2048439092e 0x179c1dc82690445 0x168425686e90106)) (q (w 0x1aa401786d50c32 0x4c34b86050dc2 0x1b3c36e801b051e 0x4e36180770006) (w 0x118c23280970209 0xeb409d822108de 0xbc3df81450292 0x6c247801280ef)))))) (q (q (q (q (q (w 0x17c22a87ac8027 0xdf417287cf119e 0x125c1f884990b52 0xdf200dc2df02c2) (w 0x17e06b88cf0066 0xfac135826301fa 0x1ad40b0801b0dd2 0x1aa437080030d9e)) (q (w 0x1b7430c86050026 0x28e0b083048107 0x152054c48b0dd1 0x1ad436786e10d52) (w 0x47630280130006 0x6c04180a90d01 0x181400986e10d52 0x1ad400186cf0dba))) (q (q (w 0x12f424786808107 0x4c00186cf0c0a 0x1a0407e82e4827f 0x1ad436786e10d52) (w 0xc00982df02c2 0x121c37441458c0a 0x20e041813f0297 0x4fe03481610b65)) (q (w 0x4fc07d80f70239 0xc367843b06ae 0x1ad404186050026 0x16a431b81ee823b) (w 0x1b7421d8457023a 0xc36786e10d52 0x1ad4041806902c2 0x52a041c0130c0a)))) (q (q (q (w 0xc367808307e2 0x4742478144823b 0xcdc09b40838106 0x8a43a387010196) (w 0x1e04310852f09b6 0x9ac07e88d505f6 0x81a08ec49705be 0xfc4367413785be)) (q (w 0x164146413f8006 0x88c1888224828b 0x3dc0a285e702ce 0x4a409180f301f6) (w 0x21ec34085a1026e 0xb7c1f686e10d52 0xfac1d683ef02c2 0x1ba430280130d86))) (q (q (w 0xc3678619027e 0x103c21741238106 0x7dc22587ef0ece 0x8742d687cf07a2) (w 0x14541be83330486 0x153442d83230ef6 0x1d1c38086f90b2a 0xb7c27584e909e2)) (q (w 0x49a09bc40902c2 0x121c36e8137100a 0x58437086a901c2 0x4fc37483eb07de) (w 0x1b0c01786d50d9e 0x20c00186190026 0x181409180cb019a 0x1d9c45d8322828b))))) (q (q (q (q (w 0x13ac27887470a9a 0x1ac1be414b85be 0x1aa40a2818d0296 0x1b3c1f781610dc2) (w 0x4c361802f0daa 0x1ae04186050006 0x18da0a2c0510c6d 0x1ac0a280e100a6)) (q (w 0x1aa41f783eb0246 0x186430286cf0dc2 0x4fc37480030106 0xee4133822280a7) (w 0x71c436833a80d7 0x1c342c185cb08ea 0x64c2908529099e 0xe1424b82fd05ee))) (q (q (w 0x3ec37086a90dd2 0xb7c02981610e16 0xbc36a80030d9e 0x20c30280130d86) (w 0x48c43d804a8247 0x1b3c00982df02c2 0x742091c6050006 0x9242a3866b0e8e)) (q (w 0x12ec233851304ea 0x18da02cc2df00b2 0x49c37a847706ba 0x1a0424786dc827f) (w 0xe9c0a2414b897a 0x52c199813f0ade 0x32c06686e10d52 0x58400186cf0dd2)))) (q (q (q (w 0x181409180530026 0xdf42d28274827f 0x4fc07d87cf08ce 0x1b84354806b0bce) (w 0x20c0b080cb019a 0x1a0430c82df0b42 0x1b3c00986e9097a 0x181409186c30006)) (q (w 0x119c23b85c480d7 0x1ac28788650e6a 0x125c1c282fd05ee 0x4c37086a902c2) (w 0x1b5406580cd00a6 0x181409186c3005e 0xc36786e90106 0x4fe24386dc80d7))) (q (q (w 0x52e1d3856f06b6 0x5140938137027d 0x33437086a90296 0x58402984a10196) (w 0xbc36a80030d9e 0xfac04180e10026 0x1ac30281230d86 0x103c3b341378c32)) (q (w 0x1dec113851309ca 0x1c040e1885b0646 0x15fc2be854f099e 0xccc1d384070b0e) (w 0x13f424786dd06fa 0x1f3c34085010976 0x38409b80fd01f6 0x32c06686e10d52)))))))))) (q (q (q (q (q (w 0xc367816100a6 0xb7c041802f0daa 0x48c36183eb0026 0x14e03586190c0a) (w 0x16fc027823d0179 0xeb4025826b0356 0x634035861907d6 0x1b0c01786d500a6)) (q (w 0xb7c00186cf0106 0x2f6302801302c2 0x179c03181ab0095 0x1b54029818d017a) (w 0x1ac04186c3005e 0x58400186cf05be 0x2252009c0130c0a 0xab2029c39d073e))) (q (q (w 0x5b4389813501ce 0x1ae03d82ac80c7 0x33c19f84270c39 0x83c270853904fe) (w 0x1f341be8567089e 0x127c0d184750f32 0x133c380855d0baa 0x15e42b88575098e)) (q (w 0x1b84354835702fe 0xfc435a8013023e 0x9ac24b80030d9e 0x7b40a9855080f7) (w 0xea403d86dd020e 0x1ba435a806b0bce 0x43434082ad002e 0x12b430c80e30256)))) (q (q (q (w 0x5e009816d04ca 0xf140a182eb0ded 0x1cc04281390f5e 0x5b4071801700d7) (w 0x5e36180130c32 0x1ee361871700c5 0xafc00b83650116 0x1f2a00bc6970026)) (q (w 0x195430c4083864a 0x2f600986c30e2e 0x170429080ad093d 0xf4c1cb8450815b) (w 0xbfc05686f90132 0x9ac24b81110602 0x1aa4070c4df019b 0x1a0413580b50cba))) (q (q (w 0x1b3c35a80130552 0xc33040e78006 0x33626580cc820f 0x38c095810d0d02) (w 0x1aa437486190d86 0xc36786b50026 0x41c009816d095a 0x10fc404412381ce)) (q (w 0x74c36e83570876 0x4ec1d481550372 0x37c0d980470bce 0x11e18585a1053a) (w 0x38c0668681021a 0x1aa437486190d86 0x41c091804f0026 0x1ad400186cf01ce))))) (w 0xcd895a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026867997530464281),(1,1761333),(2,15938558894019246153760),(3,564565947324636809682494070824),(4,56221839806624734437081128),(5,14631420108),(6,64382421044839070041161860),(7,125908377247908),(8,77076548127799228436258961),(9,16644243509),(10,65288783381669163500634128),(11,9149873323924995244054),(12,38387195256940211869229097),(13,2576128494085140561804167282597913),(14,59156649663194098976360092661241380869),(18,7674638256168252850309),(19,17047003262),(20,564563529583925776382690467982),(21,89464311009554755215458329),(22,166646381895917574),(23,15369674953),(24,14497259653),(25,391856603189739542),(27,37728668508698045875800071332526925299485801562156),(28,262469584900340222257155743761),(29,262461726476630302804435681284),(30,115762653687042517727109144),(31,13208337187768711176199),(32,21103644623545471223995775153265123349),(33,855785096552194183),(35,185595090294548086476463736483340250395858479113117704),(36,69520577260744911948415016),(37,17114791990),(38,65288783381669163702583336),(41,76774685652821839914991766),(42,144296839311967975279410287457618765168646),(44,95042365650165023189997560695529073164699057898201094),(46,39553304301884672546131437626621137573016617820178),(47,1182079706314129686635076539828441804494258197),(49,74961370768919687209361544),(53,527420793310033655815832936488),(55,614078711089660067080042709017),(56,972888033719361671),(57,84122438541352),(58,7969898769482849132679),(59,5030609574386480443196054214779028),(61,9150454356453358633032),(62,65289853509024612403519621),(63,84121834528808),(65,477902588198117902633690890385),(66,84122371432488),(67,122105418783589787157012497),(68,1117003217700716560),(69,110511187370024),(75,74961001721437225607209108),(76,1860056472475066390),(78,1216014784571498502),(80,41210895595382668150459099492113334417),(81,2150190459931741692874066581700628),(83,1031419432960950324),(84,16644497534),(86,1020099466822522119470654537769),(90,31133049917338539434254358),(91,936832844864520327),(92,67102393526067036201074820),(93,10268893316),(94,9150454356453156782133),(95,7674624743720103247912),(96,4685864843627626668057),(98,18924920855),(99,118208037281844),(102,74960780382964209640874006),(104,886396201694690895436865437737),(105,65288783381671362860073000),(106,1031410636598706216),(107,31132533327436932286980103),(108,846764701413171252),(109,1783483730649063470),(110,117107988783156),(111,614073875866217661653094383761),(112,337592177680007805447529266734075975376918),(114,1031424930250530868),(116,117108257234996),(117,828757449729155124),(118,74961444515354237941719180),(119,255046176679795873351960272937),(120,117107988668468),(122,1031432075666169897),(129,262466864817196528852743110662),(130,12483674284),(131,136352394633269),(132,1116993323170717828),(133,110510717607976),(135,100609676443681),(136,4685896380920115945494),(137,7010483408622471749767),(138,2576128489248662439022612449533972),(139,12953575596),(140,2109625644049759195789689912344598),(141,136353871487108),(142,2576128489248625545534465567301648),(144,402911604426740729721984663035303086448661),(153,16711843894),(159,17114792038),(160,1387138925357015081),(163,1585318750780399633),(166,7047503000858461921428),(167,7674714834405355135121),(170,12953534641),(171,5172554243986944112202939708252212),(181,1585314902892085265),(186,1148515222295814196),(187,16644571263),(188,122056328028307),(189,423378498825142289),(190,450414394401693767),(192,12819292332),(194,89464532510094128935411720),(195,31434469589394465681899525),(196,89464348029149190027550728),(199,13134536697924534214661),(200,4501473983878291431469),(203,14019975898867379429429),(204,95118829191208),(205,58337681405927364815429672),(206,90718635196456),(207,125905154768936),(208,28412966809694823700963348),(209,210015244501054),(210,9798992004),(211,125908376657972),(212,864775247806136384),(214,1026915284114505769),(215,720662261975376012),(216,1031425479670136872),(220,7121298997547969659037),(223,38387896246749454301323311),(226,93702598165064096694992915),(229,69520023849412203543560232),(230,7563957790077264994440),(231,100616522227752),(234,172880724449102886407739242473640274763814),(235,9150449853405432553513),(236,4685932397622037225513),(237,38387195256937462955900969),(239,136903493492884),(240,4685936901221664596009),(241,15237582629110666403887),(242,828759099600830504),(243,9150449853405433364521),(244,828753601908244520),(245,828759099600601128),(246,828759099466383400),(247,2150190459931741692874066581684232),(248,74961444303672405769396264),(249,136904633532480),(250,105565801275548),(252,1148513574035103796),(253,7859182256450081808529),(256,110513871790215),(257,8191178622027387027601),(260,11363649242107861958661),(264,89767428043307229095829545),(265,58034785742125818446970933),(266,12819341489),(271,8449491586404433764500),(278,886403153092134328227299139650),(279,106114751635604),(280,210015244501039),(281,1000349247404609903721594560550),(282,178125716103177),(285,16710942784),(287,7822284248206132305945),(290,119860794851473),(295,32038895664264827462058000),(296,97318524297256),(297,57430876266165912873386128),(298,31133566489222998286213145),(299,106115691421853),(301,7637807833260030664854),(302,981871040161447976),(303,77076695566629534834950196),(306,12953460776),(307,11879456808),(313,8782545832198088765692615363829798),(315,1031441425005322292),(316,56221839806623085169639464),(320,1031427681042202664),(321,1720444883556638767),(322,103366442385460),(323,103366442254388),(324,101166076821556),(325,103365100077108),(329,16644759678),(330,69519949814697239953973289),(333,314463066513410183808938295320),(335,959372835784204340),(336,101717106917416),(337,101717107744820),(338,136901614297140),(341,101717107744808),(342,136349710737540),(343,32039744327098153046163460),(344,106115287646248),(345,12953264180),(346,101715093651496),(347,136901613223976),(348,136901614051380),(349,255037713018322819097787834388),(350,101709120864280),(351,101715093749800),(352,136901614051368),(353,876646),(355,41210449367516711768229467078165430325),(357,38387305779781415947640857),(359,6789122479188066500624),(360,118761551241268),(361,1441187617906565137),(368,1842030526073380910),(371,959367336481046660),(372,106115556941876),(374,1121496923536261172),(375,1441187618913329169),(376,93393320049403090404974596),(378,292766415063351318),(387,4685936913316963606553),(388,20942753274434087012288504979585880071083604470539485184204822),(394,2576123542324171682469133957726216),(397,16644759617),(398,14094753694018206924847),(406,828746454008995975),(410,7969930299079226761256),(411,14020912671778255814701),(414,115465919361883271307444302),(417,1121512859810308137),(420,9187509990130280988712),(421,2109625638609076444636702149255176),(422,125908376780933),(423,1540282755446136851),(424,68916741666347340694356100),(431,127007486189734),(433,210015244443695),(435,14131178855083043905589),(436,38387232159456451411697686),(441,15237433991081509568534),(442,7859132714651801419830),(443,3911061060685606133806),(444,1031425480744566824),(446,224307486244930),(447,8080543185334462185604),(449,1031444175731146949),(450,4685896368825488023577),(451,118761551192116),(452,12101532534548770398216),(455,108211478896886720404004943),(456,20937430271891785886033951411335774216),(458,136903559659574),(460,9187433381651710140441),(464,932349587209011350),(470,136354073288905),(473,1491011),(478,314473646274736963220765335593),(486,3209972179399069605907),(493,490947338857463852),(500,628938224498873528225019076744),(501,17114554525),(506,101166680801332),(507,572004985593061401),(510,38387896201692564689485856),(511,1035945022283628568),(520,15385071003414905258044),(521,55616380669045303128768657),(522,118761551274131),(524,16644759654),(532,124825465155388385798840342),(534,846789374361613975464884625433),(536,124825391327875845084078121),(537,115758705980227952252215369),(543,124825428261900238379884582),(544,490947340199804972),(547,31133566345106709893292054),(548,1121515618521759816),(550,4685765758938131988502),(552,499955638966173742),(555,3837314623934776475656),(559,4685972950910142726188),(560,117108525670452),(570,210015244632158),(574,1927607717301207090),(588,38387896242240905395380256),(589,15385156547615750807578),(590,7748194937404919147528264075296812),(595,118761551274036),(596,7674624745370176069774),(602,3481897),(603,118211795427380),(605,1787965337157812228),(606,572004985794387993),(609,3948071661664790290473),(611,3514711),(612,38387195193896964582727721),(614,3449175),(615,3547445),(616,15237582613718174720038),(617,1261048029516054545),(618,17613731421256547063769279142847102980),(619,3350799),(620,3481873),(622,3252501),(623,16644579454),(625,11437553313092724973609),(627,9372067502859924521012),(632,3514649),(633,3547417),(635,3350811),(637,4685864843627626569745),(639,3252519),(643,99135754586070623149301765),(646,3547433),(647,4501460453284643151904),(650,222658218803266),(652,1842030525603495980),(653,1441221704109482016),(655,1878068121400131634),(661,1720444882952609847),(664,3137847),(665,12617996332615961337863),(667,3547447),(668,3252549),(669,166646381761675270),(671,18740379517029239962648584),(679,3547457),(682,210015244607582),(685,3449161),(686,3481929),(687,3514697),(691,217710416478274),(694,1720444882952659003),(704,31435539658194323000000520),(705,3514721),(708,14130777953351474946080),(710,3416421),(712,1736806),(716,3449191),(717,3481959),(720,117110270566547),(721,7084252355671164903449),(723,54500498020121292688243721946276610114),(725,1032507282617047744532183425065),(730,564565947324812459414817767476),(731,136354073264332),(733,9187451426842921345172),(739,26297051490962197321007112),(740,16710983744),(742,2941239),(749,10805780496),(752,31435871731111196889497625),(763,108202698242201285109932073),(769,4685968447862754435145),(772,1121513416210718772),(773,10268876852),(785,4501491978483175751712),(786,65288783381669163299807284),(788,11437445226701668032534),(789,1824027675187732546),(790,1144031413340717080),(793,17047543934),(794,139654687866934),(796,38387453448312346913447972),(797,14362550358),(799,12618036865013211799574),(800,628933990896997336276363714585),(802,136903493099572),(808,14362132566),(815,136354408882380),(817,8194355942810861777645007618179094),(818,1387144423049437204),(819,9150657026126594252839),(820,8191223667918795579534),(824,11437373169107428777991),(831,7969952819276588228761),(835,62871559003799854209179781),(842,11363649245956354228265),(851,11806208975237906898961),(853,136349240836228),(881,123625283051928447866822660),(888,4685864843627626668054),(890,28412966809682178847457288),(892,3383639),(893,3383607),(894,7564011834922329342097),(896,3416445),(899,3468379716618840866835),(900,12618144951403463237657),(902,3383679),(903,116558501437572),(904,2892097),(907,14563876936),(908,14563213336),(910,257522055762161382530610438152),(913,3984960646211910934569),(915,11363649245956488470569),(917,1720444882952658999),(920,7010469897823791005838),(922,3911061060685136248876),(923,986376289861664908),(926,136349710721076),(928,38387896201690914952200230),(930,86321931657268),(931,3416373),(939,136903559987286),(940,136903559659584),(941,16711843966),(942,1121512867863363608),(943,1121498015665127448),(945,16711843904),(946,65289410679057909577621637),(949,118761551634565),(950,1387141674270367780),(952,1540300897388216390),(966,136901411995702),(967,139654687866944),(968,136902083592256),(969,2435204417556077133828),(975,19647258394216945212899336),(977,14497259541),(981,10330505466592283009046),(985,136901412503606),(988,86321730322579),(991,986391683225854100),(995,7674638264415596716168),(998,38387305833825161768788012),(999,15089828501747556081668),(1000,17114792000),(1002,12101532526851450544145),(1014,16710942774),(1015,1711434935858372661),(1022,7969822190145161560199),(1027,108202661339699891323461673),(1028,15200585535083281694728),(1033,972894630990553221),(1036,16711139430),(1042,11437553318590417354774),(1045,7563957791726800871560),(1046,67),(1047,3911061060682451566596),(1048,1441187619047645216),(1049,7969822190145161560087),(1050,7563885732483294199953),(1051,1000352269719158943043713048608),(1053,4686022490505305563183),(1056,31133566520765789206003734),(1057,1540340480276619286),(1060,1950088878576943126),(1061,1783483732931043394),(1064,117111478493317),(1065,3800421132487614603289),(1073,65289853400915678338400403),(1074,14905541226988472623148),(1076,124826276812127629019258942),(1077,14647106643980540108804),(1078,1711434935388610605),(1079,11363487112520941248532),(1085,26296350433634148407255060),(1086,140204377366732),(1087,65288783381669163501125686),(1088,136902620020800),(1089,31133308234819711992594454),(1101,1117018058960478249),(1102,1117003218775326857),(1103,945824577910272770927453806636),(1108,9150274191577006022788),(1112,8191286718314249896081),(1113,10330568524684251570193),(1119,11806208971389616332832),(1120,117111478493332),(1123,125908377215129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731451,get4 s2731451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c9c36a802f0d85 0x1a04314852f0e8e 0x1b7406680130552 0x1a0421280e081cf) (w 0x1b3c35482a901ce 0x38608380130006 0x1ec04082ad0179 0x33407083650026)) (q (w 0xab443186aa80f7 0x5b403180750102 0x1a5c03d801680c7 0x1ce039812a802f) (w 0x1864071806b0255 0x1ae009816d0d86 0x5c0798013057e 0x6ec0ea40758d2e))) (q (q (w 0x1ee13583570876 0x68c062849b0ba1 0xdf43e6873509ee 0x10ec2188808819b) (w 0x3861d4806706ae 0x147c2d685d10679 0xd541e5817d0a2a 0x127c29583da81cf)) (q (w 0x1c0438681e30282 0x15842ac8557099e 0x125c13580e706de 0x15741c480cc820f) (w 0x1c7429382470482 0xea403381070e4e 0x18e2083c3f101c2 0x1d040c5830108a2)))) (q (q (q (w 0x118c2b3866710d6 0x9ac37086a9071a 0x125c00186cf07e2 0xdfc1c141238dba) (w 0x14a09bc34d01ea 0x39c09b8123064e 0x1aa4083843d0daa 0x5b413580f30dc2)) (q (w 0x186407180ab092e 0x1ba41f880e10d86 0x4c15486810d6a 0xcf2055c0030d9e) (w 0x1c9c2d685210e1a 0x9ac1aa80e70a2a 0x27c09e873081c3 0xd3407a81a50706))) (q (q (w 0x38c07980530246 0xfc424b80e10026 0x1ba436186a90dc2 0x1a0400186cf0d6a) (w 0x20e041811681cf 0x14ac24f844f006d 0x1c340f1855d0b96 0x1c9c2908527099e)) (q (w 0x1aa407080e70daa 0xfc435a86810dc2 0x1ba424b80030d9e 0x20ec17f80ac806f) (w 0xfc4135843100f6 0x226c01b40f5892e 0x38c0fd808301ce 0x1b0c0b680f30c32))))) (q (q (q (q (w 0x1ba407a80ab0bce 0x4c15486810d6a 0x1d425680030d9e 0x1da041c697002e) (w 0x1b5400c86dd0652 0x186401780e3045e 0x5b415486810d86 0x1a5c04184df0026)) (q (w 0x3409b408380ea 0x10d436a8045069a 0x1b74079843d0246 0xfc407a849701c2) (w 0x1b0c07186a90dc2 0x4c00186cf0d6a 0x179c0fd8036801b 0x6e4232800d020e))) (q (q (w 0xa3c37086a900a6 0x4ac11780f50dba 0x1ba4361861901c6 0x1b3c0b680f30d6a) (w 0x332006c0130006 0x81404b81b5071a 0xbcc08b82570e82 0x1aa430c80e3001a)) (q (w 0x125c1f8826b0dc2 0x1ba4361801302da 0x3625680030d9e 0xde1ab843b0b01) (w 0x38c095804f008d 0xfc4361861902e6 0x1a5c00686810dd2 0x3cc03a80830d6a)))) (q (q (q (w 0xc3678013002e 0x11e21d843e801b 0x3634b84ad0019 0x5c07980bd0d2d) (w 0x3600683650106 0x16dc04a82ad0171 0x1f341c68401012e 0x1ba437086a905e6)) (q (w 0x841b540178292 0x62c13e8355074a 0x133c2ad873500c2 0x175c2e981b50076) (w 0x4440d1874101fe 0xfc437086a9002e 0xb8c16d849704d6 0x4c30c80e30f7e))) (q (q (w 0x1ba435a86c305aa 0x138a00bc0030d9e 0x2e201dc3630a62 0x5b400b4053822e) (w 0xafc1548681002f 0x1d600686970026 0x1864071814d00d5 0x4c0b6832b0d86)) (q (w 0x3416a869704ca 0x5c009406b80ea 0x5e035800d0d2e 0xcac134825302a9) (w 0x5cc185810d053a 0x5c340861900d7 0xb5434b801300ea 0x5e34b84ad001a)))))) (q (q (q (q (q (w 0x7ac17981b30e81 0xafc132808b0336 0x3430c801705aa 0x1b3c1f880130d2e) (w 0x1d613584970006 0x20e06885cd0c51 0xd7c2eb81b31091 0x9ac04186dd067a)) (q (w 0xc9c1d04095871a 0x3cc096889d0272 0x1b543df85b7012a 0xbc071867f00c6) (w 0x1ba4009817307be 0x5c16a86970d86 0x16bc24b83f10c32 0x1ba403a803b0a32))) (q (q (w 0x1b8417180030d9e 0x1aa00bc00d05b6 0xb5400b86810552 0x4c34b800d0c32) (w 0xb7c14d400d8fa2 0x34009811f04d6 0x5e00186cf0dd2 0x4340b285a100e5)) (q (w 0x1b0c031c0e30556 0x186400980170d02 0x19c1d4803680d7 0x51c38882ee806f) (w 0x25603c88a880eb 0x84c130882b01d9 0x25e00980e30e6e 0x25a055c31307d1)))) (q (q (q (w 0x1cc204bc00d0632 0x604082809f0276 0x25c04780910d56 0x1b0c2d080950156) (w 0x1d42f385db021a 0x1a0437483f10026 0xc36786b5002e 0x1ae30c800d00d6)) (q (w 0x1aa01bc163006d 0x4b2035c00d05be 0x1c5c2d080e3113a 0x59408683650d86) (w 0x1a0404fc0130c32 0xc8a00bc06b002e 0x1ae16f8831010e 0x33c1dd863f0389))) (q (q (w 0x19943b6801f10d6 0x151c37d86f90e8e 0x137427f806b0a8a 0xfbc16f884b0a2a) (w 0x1ae042825c803f 0x1db41a785330a75 0x15f426786f90cca 0x179c00f84070b0e)) (q (w 0x1aa41f581f100d6 0x5c009811f0dc2 0x1b3c16f86190d6a 0x198a00fc00d0006) (w 0x504332876d005a 0x151c37d87470ce2 0xb7c13588370a8a 0x1aa41f78514805b))))) (q (q (q (q (w 0x34340801f005a 0xc3678013023e 0x6bc06f40858dc2 0xcc2db80f30126) (w 0x14540718165071a 0xb404280750bce 0x47c37086a907d6 0x75c16f86b50026)) (q (w 0x5c3678619003e 0x3418c86810006 0xfac035401f8d86 0x179c30c80170026) (w 0xb6006801f02c6 0xce071817901bd 0x4c03c808f012d 0x340b185e702b6))) (q (q (w 0x20d443e406b8c32 0xab435580330272 0x4c071832d00d6 0x179c0ad8619002e) (w 0xb40eb801f02c6 0x7e361800d0632 0xb6009861900c6 0x56426c809b0161)) (q (w 0x1d417783ed0a96 0xce03383a90496 0x4404a8093012d 0x4342d080330bce) (w 0x1ad40098165062e 0x5c30c801f05be 0xb6361800d005a 0x24c05b806b05cd)))) (q (q (q (w 0x5c18b8011076e 0x58c2f38619003e 0x1b0c009800d005a 0x2041a3837a8023) (w 0xfac16383ad055a 0xc6430c80e302ca 0x441ef8017001a 0x42006c6c30026)) (q (w 0xab2006c00d013e 0xd2a008c12f00fe 0x17f2009c43b06ae 0xebc00540178c76) (w 0x59402680d2803f 0xce0b285ba805b 0x9ac07e805f0341 0x35c0658054809b))) (q (q (w 0x58416f826b10f6 0x17e160802c80ab 0x120430083ff07c2 0x17e071805e80c7) (w 0x11fc303862d0059 0xdd42f9406b8582 0x34001875880eb 0x1fe32086de80f3)) (q (w 0x3f4226815d0239 0x34c3b2870e8103 0x1262042c1650582 0xb2c1ca408787e6) (w 0x1a84365800d00f2 0x3400187570006 0x264216837280f3 0xc22049c3f10df2))))))) (q (q (q (q (q (q (w 0x13a429085370baa 0x24c2bc8571098e 0xfc441d80fd0e12 0x12143364095892e) (w 0x1a141ab8095012f 0x3424086910d26 0x135204cc0790d32 0x57c19b81250412)) (q (w 0xd742e084e90a42 0x20ec04982ff022a 0x3f41fb8041012a 0x1214347866d04d6) (w 0x125c04c8689005e 0x1a2c34886930d32 0x120425584af0d0a 0x132020c079001a))) (q (q (w 0x1b941ab805502c2 0x162026c3b30dbe 0x20433d40558e0e 0x1e402084810db2) (w 0x3f42264059801a 0xbf402a81ee8103 0x1e8c1f8838505ee 0x69401a80070bbe)) (q (w 0xbc40984150216 0x6c306867307ba 0xecc04086750cfa 0x164020800d00f2) (w 0x77a003c04102c2 0x13405186b70192 0x1a0c36f86e501fa 0x12041d980070d8a)))) (q (q (q (w 0x1e400684ab0082 0x32003c00d090a 0x214c3c640358476 0x1e4003800d006a) (w 0x1a2c017868e806b 0x1a4433680fd088e 0x120401a84af0d12 0xd60038079001a)) (q (w 0x30433d867d0035 0x1e400684810766 0x120414a401b806a 0xbf424e4041801a) (w 0xe140c885d7000a 0x10241e6805d092e 0xbc33c818d0872 0xc1c33e86730cea))) (q (q (w 0x1e41d9816107e2 0x1c01a801b0082 0x1440c800c800b 0x6c42987b28037) (w 0x1c03c8005001a 0x1adc01786d6806b 0x1eca026c4ab0083 0x1403c804d04aa)) (q (w 0x6c003800d006a 0x34002875a800f 0x160068485000e 0x110c22284330aa9) (w 0x61417b83da800f 0x17543f7831d0346 0x131c2a7850d0e02 0x10ec1e985790ae2))))) (q (q (q (q (w 0x6e24b82df06ae 0xee403e80710349 0x18c30b403586a6 0x3400284810d7a) (w 0xb6071802c809b 0x12bc2fa83e10c1e 0x15600282bd001a 0x1db202cc00d0ec6)) (q (w 0x176135827b0a76 0x21a407f81010a42 0xfc416f82fb0de2 0x18e0018005002e) (w 0x17cc30683e100bd 0x17e002800d00c6 0xf84035c06b0c35 0x164006805f0c0e))) (q (q (w 0x342428005009a 0x1b14031813280bf 0x34026805900be 0xb6016860c809b) (w 0x50403d82ff08bd 0x19b421885210c06 0x10ec41684af090a 0x343c783f10476)) (q (w 0x1340018005002e 0x1484386849c80b3 0x5c1f8882d0d2a 0x17e16f8003000a) (w 0x64402f826d08bd 0x117424b882d0812 0x30c437405f88b6 0x65c22084bb015a)))) (q (q (q (w 0x133c380849f0ace 0x1842bc85710df2 0x20b400d83d300ae 0x117424b82df07e2) (w 0xd5c301805f08b6 0x10ec0018005002e 0x15e41681028037 0x11c2e081970159)) (q (w 0x1dc41dd8057037a 0xb7c26483f1105a 0x17c22d845d092e 0x1400b83570c06) (w 0x11e00d843b0006 0x131c05685d50ad9 0xb7c1f880470df2 0x5c301845d092e))) (q (q (w 0x11e21d8003000a 0x132402bc4850be5 0x13400684810c02 0xc002801700b2) (w 0x185c1ff803280c7 0x1640268481052a 0x3403183e1000a 0x166c01f81028067)) (q (w 0x9bc22d87710aea 0x11c301847908f6 0xd5c26480070036 0x13441680330876) (w 0x1400b83f100b2 0x132409940078006 0x1c00dc4810d7a 0x5c02c804d001a)))))) (q (q (q (q (q (w 0x169a003c003000a 0x149c2ae84310806 0x3fc080805d0a42 0x20b413580ef016a) (w 0x1b7c1ab843b0dca 0x1400b800d0902 0x13400382df0006 0x34003863500b2)) (q (w 0xd9a003c00d0956 0x181a019c72b05be 0x1c6400683f100d6 0xc0028017000e) (w 0x175c267805c807f 0x1bc439580ff0202 0xc00280170c0e 0x11b419a404785be))) (q (q (w 0x1adc04581ed0092 0x11c1608033004e 0x1540068481051e 0x1c0028719007e) (w 0xb04242802c8067 0x3438c803300ae 0x184a016c005000e 0xb435885fb010a)) (q (w 0x140038719001a 0x181a016c00d0956 0x120430085f503c2 0x21aa019c005001a) (w 0x36c127808300b6 0x1c8c10581dd05b6 0xec00c818d0872 0x6a40dd81db0422)))) (q (q (q (w 0x20b42e4823b0f1e 0xcc0018005002e 0x1b7a00cc00d095e 0xce006848103b2) (w 0xbc42c985050039 0x10e439382730b56 0x7843728041031a 0x6416f80330376)) (q (w 0x1438c8003002e 0x7625780968033 0x1d2019c05f08e9 0xfc4019403b890a) (w 0x130c0018005002e 0x16ac2e886350872 0xb7c3f6803b0872 0x1c640068019003a))) (q (q (w 0x12ac0168005000e 0xd0c3454003801a 0x34257802d0006 0x17a413381e48007) (w 0xfec45840058366 0x361da801e800f 0x69200cc2510f8d 0x5bc13482010d0e)) (q (w 0xe3c203401d8772 0x41200fc73507de 0xec4254818104b6 0x1bf4005402d814a) (w 0x44c0d2400b8f7e 0x1cdc048808f0302 0x80a019c5a1027a 0xcc2008383043e))))) (q (q (q (q (w 0x562ed80148067 0xa2201dc0030691 0xfe0cf80e9056a 0xa2a020c2b30c09) (w 0xba400540478306 0x1040bb400b8006 0xc01f40418006 0x97c0e68244807f)) (q (w 0x2ec3dc81a500da 0x594074817502ae 0x5a024c00307d6 0x4a026c003096e) (w 0x4e1d480670496 0x4c2f380490c31 0xc15986970dd2 0x231c37486b5027e))) (q (q (w 0x1814020803f009a 0x13606e8288807f 0x15341418377063d 0x21c27484f10e1a) (w 0xc642584055892e 0x19a404640598942 0x2411b811b0cbe 0x69c0f681ff061a)) (q (w 0xac413281cb03ca 0x47c14780590d2e 0x67c007802f007e 0x1b3c1498003091a) (w 0xf9c25386188013 0x3e001811f0792 0x26017803f0012 0x8ca026c0030099)))) (q (q (q (w 0x140c37d84d10c56 0x15429f81290242 0xecc0dd843b062a 0xbec0b08069051e) (w 0x53c00340558006 0xdc42f383a30016 0x142c010855f0faa 0xa3c1d981210f26)) (q (w 0x118421d81bb00d2 0x3e4079861902d2 0x11c15d40218006 0x12a408b40598006) (w 0x2c05283b1000e 0x8402c815f0bce 0x5a4174846101e6 0xaa003c0030c32))) (q (q (w 0xc27784b5008e 0x9408d80528043 0x197c05283b10952 0x179c13486fd0016) (w 0x5a4003802109a6 0xc30c82e908c2 0x103418d86970832 0xbc01f86b50012)) (q (w 0xf9c1e040078d9e 0xfc08f80070792 0x18640018461005e 0x69c02281a4800f) (w 0x10a004c1ed03ca 0xa840f281e9042a 0x22010c003039e 0xc0cf804d04ca)))))))) (q (q (q (q (q (q (q (w 0x179c3dc84128013 0x1ad41f880370c32 0x42424786dd005e 0x1ba415181b101ca) (w 0x3a424584910d9e 0x1c34082b30d2e 0x1aaa012c6050006 0xa0402682770042)) (q (w 0x1c340819f0542 0x124436740218006 0x282015c0070d02 0xcc0c0802d04b2) (w 0x59c23080a70f72 0x1bc22c861901e6 0x12841f886030dea 0xd5c08783c90876))) (q (q (w 0x1c340848f0dba 0x1ad401080690056 0x860018025005e 0x8437480070095) (w 0x1a5c14f86188043 0xc00386810042 0x5a010c483000f 0x129a012c0070906)) (q (w 0x110c1de402b8006 0xb624b843b00aa 0x72a019c02b0c19 0x107423081f508d6) (w 0x67c15b82850512 0xfe00180070902 0x12ac359802d0da1 0x1204364840d005e)))) (q (q (q (w 0x19dc18c803f000e 0x183a010c0250042 0x1c1ec84af0056 0x8400387590042) (w 0x9618c803e8043 0xae4016c5db059d 0x10e00184c90bf2 0xae40b888330221)) (q (w 0x118402186010bca 0xfc427d82fb0902 0x132430840438006 0x10e24080430c2e) (w 0x1c012802f07ee 0x1802022c2fb0042 0xfdc023c7190992 0x1c240804507c2))) (q (q (w 0x11617d80250042 0x1c25584e70c0d 0x11ec08c404b8006 0xd5c0dd80b508f2) (w 0x14e022804a809b 0x14c01784ab00fd 0x12040108025008a 0x176c43f4045800e)) (q (w 0x12c0d383f1006e 0x103403a80e90ebe 0x17cc1f084810cf6 0x940108003000e) (w 0x61c4324053808a 0xdf43e782e107fa 0x21c37a845d0a2a 0x1a40b083f10c06))))) (q (q (q (q (w 0x15624b843b06ae 0x120433d867d0766 0x8401786730f66 0x14c0038045004a) (w 0xadc00485f4804b 0xee00180070076 0x1840ee802306d9 0x116c41785570a06)) (q (w 0xd5c1f886030862 0x3fc080843b0376 0xec21d804d0096 0x841d9802f1102) (w 0x1c012823b0b92 0xadc004803e8047 0x7ca004c003000e 0xbc004888110a6))) (q (q (w 0x8c01280070902 0x1e3400340098042 0x1a004c0250012 0x1812003c009090a) (w 0x1b0a004c003056a 0x59c12f4021800e 0x22c1bc40238006 0xb2012c003033e)) (q (w 0x1b1401284fb0c16 0x1d7424184ab0c76 0x1c3b181330bf6 0x96010800306ca) (w 0x1b1400d80d50c25 0x18ec00387630d62 0x9400184ab0906 0x9600385fb0042)))) (q (q (q (w 0x5c43fe86250349 0xe62016c0030e8a 0x1c345875b000e 0x940038675095e) (w 0xc14440078042 0xbe00180ea804b 0x118201dc003050d 0xc078403f8006)) (q (w 0x12e001873c808b 0xbb2026c0030ebd 0xc1fa40538006 0x16e00180c680b3) (w 0x202ec003070d 0xc2da40018006 0x186001817480bf 0x7e2031c0030c11))) (q (q (w 0xc32240678006 0x1b600182d080d7 0xa92037c003053d 0xc15c40718006) (w 0x1e6001874480eb 0xba203dc00301d1 0xc15b407d8006 0x20e00182b28103)) (q (w 0xac2042c0030569 0xc0ce40878006 0x23e00180d8811b 0x9e2048c0030331) (w 0x31441240038006 0x9c416c849b09ee 0x1a04ac73506fa 0x92003c021090a)))))) (q (q (q (q (q (w 0x272010c045011a 0x11605980af00a2 0x1f40b481170655 0x1f401f803a80a3) (w 0xbc00181a48133 0x14402d81fd0122 0x430c8265010e 0x5dc04186050d9e)) (q (w 0x1c35d4003800e 0x113c37d8094805f 0xc7c31185450a8e 0x1460df837d05c2) (w 0xea02dc4830005 0x58404083fd05aa 0x18ec2fe82fb092e 0x112421b80508123))) (q (q (w 0xfc04883f30056 0x125c0b086cb0d42 0x17f417d86c70ca2 0xc35c80070c76) (w 0xc02d868d072a 0x14402d861480a3 0x144257800280a3 0x18ec00085fc8007)) (q (w 0xe003805b0006 0x17aa028c0070da9 0x180202dc02b00da 0x16c1f085ff007a) (w 0x120400183f10e56 0x1ac2fa403d800e 0xaa01ec177007a 0xabc23e405b87ba)))) (q (q (q (w 0x175428381a30522 0x7042ba84c70aba 0xd5c42083690e12 0x168c02d8689086e) (w 0x1a3c34986910812 0xfc401e80fd097a 0x125c0bb84810006 0xf6003828f0766)) (q (w 0x234079884306a1 0x22c03c802500be 0x17e04083e3000e 0xb6424d84f70189) (w 0x116c22f83d306fa 0x10dc301835710da 0x1ac42c886bb0d7e 0x13342fd861300be))) (q (q (w 0x1cac2e885d30e02 0xa3c1d9849707e2 0x17e001868b000e 0xf402f823f0005) (w 0x124c015403d82ee 0x17c242860c80bf 0xf4099803d02ee 0x1624118403d82ee)) (q (w 0x1b602c81ac80bf 0x6b201dc0750075 0x18c01d82170ed6 0xee003807b07ba) (w 0x17da046c4850be6 0x10e401f87b9006a 0x18042f585d90812 0xf74240803b0bfe))))) (q (q (q (q (w 0x4442cc800701e6 0x13ec39582fb0ba6 0xf400183f1011a 0xf84023403582ee) (w 0x10e24080030086 0x19ec01680370bbd 0x174242860d0ce6 0x6b2016c48107c2)) (q (w 0xb402b40378062 0xfc401a8043009a 0xb60bb803d0006 0xf7424284bd0065) (w 0x15433d40338006 0x12f41d986730cfa 0x14c02c8036806b 0xd201bc00700e2))) (q (q (w 0xc0168033090a 0xb60bb8481007a 0x131c0c786e306f9 0x6ec2ce858b1082) (w 0x10241f888070862 0xcc01b866c8067 0xec344860308b6 0x1a4c34283e100f6)) (q (w 0x1a3c24086910872 0xac2d14033800e 0x17d41ee84850cda 0x214c04b402b8066) (w 0xcc2fa802b0d12 0xf4001802d0d22 0x52015c1770902 0x184c03a83e300f2)))) (q (q (q (w 0x4cc1b284fb0bf6 0xc01e81770056 0x160c28d801e802b 0x17542a784cd0b32) (w 0x10e444f85d70ba6 0x17c35f869d0b22 0xfc40b0802f0a1e 0x1ac200fc4970006)) (q (w 0xc00f80150036 0x1a2c0158177007a 0x26430c40158056 0x13a200dc015010e) (w 0x179c36e88b30126 0x23c117801d00ee 0xfc03e816901fa 0xa41e3401d8c32))) (q (q (w 0x2c37e80a50762 0xf9c35a817b0bce 0x5a403e803f003a 0xf2402080fd0c32) (w 0xc00a808307e2 0x1862001c0070036 0x54001868100de 0xe00a84af0d86)) (q (w 0x2e003806d0049 0x22008c0110269 0x214415640098102 0x21404583df0262) (w 0x122436740158096 0x1a9a00dc0030dd2 0x54302401d85f2 0x1ee403940158d86))))))) (q (q (q (q (q (w 0xab200fc16500f2 0x24302801f0042 0xf240b2801107ca 0x1e400d80150012) (w 0xdda004c6190c0a 0xe9c441401185f2 0x8d4208401587de 0x92429c85470f3e)) (q (w 0x1cd42b3844f05a6 0x7e17c81610022 0x100c022820d082d 0x10a42c684d9046a) (w 0x15142a3854b0f3e 0x113c16982490a72 0xdf439a856709ae 0x5401c82f90812))) (q (q (w 0x7c00880fd02c2 0x58407e8039002a 0x2fc00c80668023 0x179c0448167001a) (w 0x58417a83eb0022 0x1ba437080510766 0x6c340800901fa 0x3630c800306ca)) (q (w 0xc0ae80650721 0x3400786c28023 0xc054801b0012 0x2600186e9027e) (w 0x1b14001802700c5 0x12ac00186070012 0x16c30d400d8012 0xc00486c50d6e)))) (q (q (q (w 0x17840088004801f 0x3f4007843706ae 0xecc04084830da2 0x1b5c00484810dbe) (w 0xc013800d0d06 0x121400484ab000e 0xc37440058012 0x2400287d08013)) (q (w 0xc00287910013 0x142578008800b 0x1b1401d86e8800b 0x1400186070d6e) (w 0x3625586c28013 0x3435a803f1181 0x12ac00486190c0a 0x12ac30240098012))) (q (q (w 0x3600686c4801f 0xc35b805b0dd1 0x1ba2008c0030c36 0x1c0004015890a) (w 0x13c0114019800a 0x3f445981270bce 0x5ac39a401b800a 0x58417a801d05a6)) (q (w 0x161c278854d01fa 0x1a1c005401d89e6 0x742f3806102ce 0xfc1f583ad0036) (w 0x1425581610dc2 0x47c18c81e70c32 0x4400c84ab0766 0x1f42004c0050012))))) (q (q (q (q (w 0x2400880198956 0x2600884ab0d02 0x26004848b0021 0x4400484ab0d69) (w 0x12004c003001a 0x1ac3744011917e 0x1fa00dc0030c0e 0xd9400d80010c66)) (q (w 0x1c00280030d06 0x6c00180148037 0x4c09f40158012 0x12242f38681002e) (w 0x3c00280490956 0x3c2558618801f 0x5424580150012 0xc40058004801f))) (q (q (w 0x141f381e7007e 0x62400887348017 0x13c421e84b50a9a 0xbd416186d309de) (w 0x3f442987ab0b8e 0x140b0800100d2 0x16340c74011800e 0x159c11684bb0b2e)) (q (w 0xe4422b80f701f6 0x19e433d843d0812 0x2c24080110cfa 0xd9400081610792) (w 0xecc034811f0632 0x3c0038003000a 0x4430640018012 0x41d986190902)))) (w 0x54245800f0012 0x400c80148003 0x4001800c8003 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h46 h48 h58 h59 h62 h64 h79 h116 h120 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2341 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2731451 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1069 85),(R Z2429 u112 112),Z3933⟩,⟨Z182,(R (R Z1314 u28 28) u58 58),(R u123 (R u121 Z3027 121) 123),(R Z4062 u60 60)⟩,⟨Z532,Z1571,Z3505,Z532⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z3760,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R (R Z2592 u113 113) u122 122),Z3985⟩,⟨Z332,Z1422,Z3211,Z4083⟩,⟨Z567,(R (R Z1631 u28 28) u64 64),Z3563,Z567⟩,⟨Z925,(R u101 Z1999 101),Z3810,Z925⟩⟩,⟨⟨(R u1 Z104 1),Z1188,(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨(R u1 Z408 1),Z1440,Z3325,(R Z4119 u42 42)⟩,⟨Z705,Z1749,Z3611,Z705⟩,⟨Z956,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3873,Z956⟩⟩,⟨⟨Z157,(R u120 Z1224 120),(R Z2830 u56 56),(R Z4039 u42 42)⟩,⟨Z497,(R u62 Z1515 62),Z3420,(R Z4156 u60 60)⟩,⟨(R u48 Z796 48),Z1800,Z3660,(R u48 Z796 48)⟩,⟨(R Z1015 u28 28),Z2265,Z3905,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R u57 Z2490 57),(R Z3943 u14 14)⟩,⟨Z186,(R (R Z1338 u89 89) u122 122),(R u123 (R u121 Z3037 121) 123),Z4067⟩,⟨Z541,(R u79 Z1582 79),Z3512,Z541⟩,⟨Z896,(R u101 Z1941 101),Z3773,Z896⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),Z2604,Z3991⟩,⟨(R Z349 u69 69),Z1426,(R (R Z3236 u59 59) u64 64),(R Z4097 u60 60)⟩,⟨(R (R Z591 u28 28) u44 44),(R u128 Z1645 128),Z3569,(R (R Z591 u28 28) u44 44)⟩,⟨Z930,(R u48 Z2029 48),Z3821,Z930⟩⟩,⟨⟨(R u65 Z127 65),Z1196,(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z459,(R u21 Z1449 21),Z3333,Z4126⟩,⟨(R Z723 u110 110),Z1755,Z3616,(R Z723 u110 110)⟩,⟨Z967,Z2170,Z3877,Z967⟩⟩,⟨⟨Z161,(R u120 Z1228 120),(R u128 (R u120 Z2893 120) 128),(R Z4047 u60 60)⟩,⟨Z501,Z1538,Z3432,(R Z4166 u60 60)⟩,⟨(R u79 Z806 79),(R Z1839 u44 44),Z3668,(R u79 Z806 79)⟩,⟨(R Z1039 u116 116),(R u101 Z2317 101),Z3917,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1085 21),(R Z2562 u58 58),(R Z3949 u14 14)⟩,⟨Z287,Z1352,(R u123 (R u121 Z3041 121) 123),Z4072⟩,⟨Z546,(R u79 Z1595 79),Z3519,Z546⟩,⟨Z901,(R u37 Z1960 37),Z3780,Z901⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),(R Z2616 u59 59),Z3997⟩,⟨Z378,Z1431,(R u128 (R (R Z3313 u112 112) u126 126) 128),(R Z4103 u42 42)⟩,⟨Z615,(R u37 (R u1 Z1677 1) 37),Z3575,Z615⟩,⟨Z934,(R u120 Z2047 120),Z3830,Z934⟩⟩,⟨⟨Z146,Z1214,(R (R Z2776 u38 38) u56 56),Z4027⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1481 85),Z3341,Z4132⟩,⟨(R u79 Z771 79),Z1763,Z3620,(R u79 Z771 79)⟩,⟨Z979,(R (R Z2194 u44 44) u59 59),Z3882,Z979⟩⟩,⟨⟨Z174,(R u57 Z1248 57),(R u57 Z2923 57),Z4052⟩,⟨Z505,(R Z1550 u126 126),Z3437,Z505⟩,⟨Z814,(R Z1844 u44 44),Z3718,Z814⟩,⟨(R u21 Z1046 21),(R u48 Z2388 48),Z3923,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R Z2567 u58 58),(R (R Z3958 u14 14) u60 60)⟩,⟨(R Z296 u69 69),(R (R Z1365 u28 28) u59 59),(R u62 (R u57 Z3112 57) 62),Z4078⟩,⟨(R u79 Z555 79),Z1606,Z3525,(R u79 Z555 79)⟩,⟨Z920,(R u37 Z1972 37),Z3787,Z920⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),Z2651,Z4008⟩,⟨Z402,Z1436,Z3320,(R Z4114 u42 42)⟩,⟨(R u79 Z645 79),Z1712,Z3589,(R u79 Z645 79)⟩,⟨Z944,(R u120 Z2056 120),Z3854,Z944⟩⟩,⟨⟨Z152,(R u120 Z1218 120),Z2806,Z4033⟩,⟨Z491,(R u62 Z1504 62),Z3395,Z4148⟩,⟨(R u79 Z775 79),Z1774,Z3653,(R u79 Z775 79)⟩,⟨Z990,Z2252,Z3895,Z990⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),(R u57 Z2927 57),Z4057⟩,⟨Z520,Z1558,Z3488,Z520⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1869 u116 116),Z3724,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1060 85),(R u79 Z2424 79),Z3928,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R u48 (R u46 Z2437 46) 48),Z3935⟩,⟨Z183,Z1331,(R u123 (R u121 Z3028 121) 123),Z4064⟩,⟨(R Z533 u15 15),(R Z1574 u15 15),Z3508,(R Z533 u15 15)⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z3762,Z883⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R (R Z2593 u116 116) u122 122),Z3986⟩,⟨(R u79 Z334 79),Z1423,(R (R Z3232 u59 59) u64 64),Z4084⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),Z3564,(R (R Z588 u28 28) u44 44)⟩,⟨Z926,Z2011,Z3816,Z926⟩⟩,⟨⟨(R u65 Z116 65),Z1190,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨(R u1 Z414 1),Z1442,Z3326,(R (R Z4121 u42 42) u60 60)⟩,⟨(R Z719 u110 110),Z1750,Z3613,(R Z719 u110 110)⟩,⟨Z957,(R (R Z2167 u105 105) u122 122),Z3874,Z957⟩⟩,⟨⟨Z158,Z1225,(R u120 Z2838 120),Z4040⟩,⟨Z498,(R u62 Z1518 62),Z3424,(R Z4157 u60 60)⟩,⟨(R u48 Z797 48),Z1813,Z3661,(R u48 Z797 48)⟩,⟨Z1017,Z2269,Z3906,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),Z2511,(R Z3944 u14 14)⟩,⟨Z187,(R (R Z1339 u89 89) u122 122),(R u123 (R u121 Z3038 121) 123),(R Z4068 u42 42)⟩,⟨(R u79 Z543 79),(R u79 Z1585 79),Z3514,(R u79 Z543 79)⟩,⟨Z897,(R Z1957 u110 110),Z3775,Z897⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),Z2607,Z3992⟩,⟨Z353,Z1428,(R u128 (R u120 Z3295 120) 128),(R Z4098 u60 60)⟩,⟨Z612,Z1653,Z3570,Z612⟩,⟨Z931,(R (R Z2034 u38 38) u56 56),Z3823,Z931⟩⟩,⟨⟨(R u65 Z129 65),Z1199,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z462,(R u21 Z1452 21),Z3335,Z4127⟩,⟨(R u79 Z755 79),Z1756,Z3617,(R u79 Z755 79)⟩,⟨Z968,Z2185,Z3879,Z968⟩⟩,⟨⟨Z164,(R u57 Z1239 57),(R u128 (R u120 Z2900 120) 128),Z4049⟩,⟨Z502,Z1540,Z3433,Z502⟩,⟨(R u79 Z808 79),(R Z1840 u44 44),Z3670,(R u79 Z808 79)⟩,⟨(R Z1040 u116 116),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3918 u14 14),(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),(R Z2563 u58 58),(R (R Z3950 u14 14) u42 42)⟩,⟨Z288,Z1358,(R u128 (R u123 Z3084 123) 128),Z4073⟩,⟨Z547,(R u79 Z1596 79),Z3521,Z547⟩,⟨Z903,(R u37 Z1961 37),Z3783,Z903⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),(R Z2618 u59 59),Z3998⟩,⟨Z379,Z1432,Z3317,Z4104⟩,⟨Z616,(R u37 (R u1 Z1678 1) 37),Z3577,Z616⟩,⟨Z936,(R u120 Z2049 120),Z3833,Z936⟩⟩,⟨⟨Z149,(R u120 Z1215 120),(R u120 Z2791 120),Z4028⟩,⟨Z486,(R (R Z1496 u89 89) u125 125),Z3352,Z4141⟩,⟨(R u79 Z772 79),Z1765,Z3635,(R u79 Z772 79)⟩,⟨Z980,(R (R Z2195 u44 44) u59 59),Z3883,Z980⟩⟩,⟨⟨Z175,(R u57 Z1251 57),(R u57 Z2924 57),Z4053⟩,⟨Z512,Z1553,Z3439,Z512⟩,⟨Z815,Z1866,Z3719,Z815⟩,⟨(R u21 Z1052 21),(R u48 Z2390 48),Z3924,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z3960 u14 14)⟩,⟨Z300,(R (R Z1366 u28 28) u59 59),(R u57 Z3118 57),Z4080⟩,⟨(R u79 Z556 79),Z1608,Z3545,(R u79 Z556 79)⟩,⟨Z922,(R u101 Z1986 101),Z3789,Z922⟩⟩,⟨⟨(R u1 Z92 1),Z1180,Z2657,(R Z4011 u60 60)⟩,⟨Z403,Z1437,Z3321,(R Z4116 u42 42)⟩,⟨(R u79 Z647 79),Z1728,Z3591,(R u79 Z647 79)⟩,⟨Z945,(R u57 Z2080 57),Z3861,Z945⟩⟩,⟨⟨Z153,Z1220,Z2823,Z4034⟩,⟨Z492,(R u62 Z1507 62),Z3412,Z4149⟩,⟨Z777,Z1782,Z3654,Z777⟩,⟨(R Z1011 u28 28),Z2253,(R Z3896 u14 14),(R Z1011 u28 28)⟩⟩,⟨⟨Z179,(R (R Z1311 u28 28) u58 58),(R u57 Z2928 57),Z4058⟩,⟨Z521,Z1560,Z3495,Z521⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1870 u116 116),Z3756,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1061 85),(R u79 Z2426 79),(R Z3929 u42 42),(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u48 (R u46 Z2439 46) 48),(R Z3937 u60 60)⟩,⟨Z184,(R (R Z1336 u89 89) u122 122),(R u123 (R u121 Z3029 121) 123),Z4065⟩,⟨(R Z538 u15 15),(R Z1579 u15 15),Z3509,(R Z538 u15 15)⟩,⟨Z894,(R u101 Z1932 101),Z3763,Z894⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),Z2594,Z3987⟩,⟨(R u79 Z335 79),Z1424,(R (R Z3233 u59 59) u64 64),Z4090⟩,⟨(R (R Z589 u28 28) u44 44),Z1633,Z3566,(R (R Z589 u28 28) u44 44)⟩,⟨Z927,(R u48 Z2016 48),Z3817,Z927⟩⟩,⟨⟨(R u65 Z117 65),Z1193,(R u37 (R u21 Z2719 21) 37),Z4018⟩,⟨(R u1 Z417 1),Z1444,Z3327,(R Z4123 u42 42)⟩,⟨(R Z720 u110 110),Z1752,Z3614,(R Z720 u110 110)⟩,⟨Z959,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3875,Z959⟩⟩,⟨⟨Z159,(R u120 Z1226 120),(R u120 Z2839 120),Z4043⟩,⟨Z499,Z1529,Z3425,Z4160⟩,⟨(R u79 Z804 79),Z1818,Z3663,(R u79 Z804 79)⟩,⟨(R Z1037 u116 116),(R Z2270 u112 112),Z3911,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1082 21),Z2541,(R Z3945 u14 14)⟩,⟨Z189,(R Z1340 u122 122),(R u123 (R u121 Z3039 121) 123),Z4069⟩,⟨(R u79 Z544 79),(R u79 Z1587 79),Z3515,(R u79 Z544 79)⟩,⟨Z898,Z1958,Z3776,Z898⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2613,Z3994⟩,⟨Z372,Z1429,(R u128 (R u120 Z3299 120) 128),Z4101⟩,⟨Z613,(R u37 (R u1 Z1666 1) 37),Z3572,Z613⟩,⟨Z932,(R u120 Z2043 120),Z3824,Z932⟩⟩,⟨⟨(R u65 Z130 65),(R Z1205 u56 56),Z2753,(R Z4023 u42 42)⟩,⟨Z473,Z1470,Z3337,Z4128⟩,⟨(R u79 Z762 79),Z1758,Z3618,(R u79 Z762 79)⟩,⟨Z969,(R (R Z2191 u44 44) u59 59),Z3880,Z969⟩⟩,⟨⟨Z172,(R u57 Z1242 57),(R u128 (R u120 Z2905 120) 128),Z4050⟩,⟨Z503,Z1543,Z3434,Z503⟩,⟨(R u79 Z809 79),(R Z1842 u44 44),Z3689,(R u79 Z809 79)⟩,⟨(R Z1041 u116 116),Z2382,Z3921,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1104 85),(R Z2565 u58 58),(R Z3951 u14 14)⟩,⟨Z291,(R (R Z1363 u28 28) u59 59),(R u128 (R u123 Z3085 123) 128),Z4074⟩,⟨(R u79 Z550 79),Z1597,Z3522,(R u79 Z550 79)⟩,⟨Z906,(R u37 Z1969 37),Z3784,Z906⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R (R Z2643 u113 113) u116 116),Z4002⟩,⟨Z400,Z1434,Z3318,(R Z4111 u60 60)⟩,⟨Z617,(R u101 (R u65 Z1692 65) 101),Z3578,Z617⟩,⟨Z941,Z2050,Z3835,Z941⟩⟩,⟨⟨Z150,Z1216,(R u120 Z2792 120),Z4029⟩,⟨Z488,Z1500,Z3353,(R Z4145 u60 60)⟩,⟨(R u79 Z773 79),Z1770,Z3641,(R u79 Z773 79)⟩,⟨Z988,(R Z2218 u105 105),Z3885,Z988⟩⟩,⟨⟨Z176,Z1256,(R u57 Z2925 57),(R Z4054 u42 42)⟩,⟨Z515,Z1554,Z3443,Z515⟩,⟨Z817,(R Z1867 u116 116),Z3721,Z817⟩,⟨(R u21 Z1057 21),Z2399,Z3925,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3982⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1388 u89 89),(R u62 (R u46 Z3178 46) 62),(R Z4081 u42 42)⟩,⟨(R u79 Z557 79),(R (R Z1628 u28 28) u64 64),Z3546,(R u79 Z557 79)⟩,⟨Z923,(R u101 Z1995 101),Z3791,Z923⟩⟩,⟨⟨(R u1 Z102 1),Z1182,Z2663,(R Z4012 u60 60)⟩,⟨Z404,Z1438,Z3322,(R Z4117 u42 42)⟩,⟨(R u79 Z648 79),(R (R Z1734 u38 38) u42 42),Z3608,(R u79 Z648 79)⟩,⟨Z946,Z2158,Z3866,Z946⟩⟩,⟨⟨Z155,Z1222,Z2824,Z4035⟩,⟨Z495,Z1511,Z3415,(R Z4151 u60 60)⟩,⟨Z794,Z1785,Z3656,Z794⟩,⟨(R Z1013 u28 28),Z2263,Z3899,(R Z1013 u28 28)⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4059⟩,⟨Z522,Z1562,Z3500,Z522⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3758,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1062 85),(R u79 Z2427 79),Z3930,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3939⟩,⟨Z185,(R (R Z1337 u89 89) u122 122),(R u123 (R u121 Z3036 121) 123),Z4066⟩,⟨(R u79 Z539 79),Z1580,Z3510,(R u79 Z539 79)⟩,⟨Z895,(R u101 Z1938 101),Z3764,Z895⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),Z2595,Z3988⟩,⟨(R u79 Z343 79),Z1425,(R (R Z3234 u59 59) u64 64),Z4092⟩,⟨(R (R Z590 u28 28) u44 44),(R u128 Z1639 128),Z3568,(R (R Z590 u28 28) u44 44)⟩,⟨Z929,(R u48 Z2020 48),Z3820,Z929⟩⟩,⟨⟨(R u65 Z126 65),Z1194,(R u37 (R u21 Z2720 21) 37),Z4019⟩,⟨(R (R Z455 u89 89) u105 105),Z1445,Z3328,Z4125⟩,⟨(R Z721 u110 110),Z1753,Z3615,(R Z721 u110 110)⟩,⟨Z962,(R (R Z2169 u110 110) u122 122),Z3876,Z962⟩⟩,⟨⟨Z160,(R u120 Z1227 120),Z2858,Z4045⟩,⟨Z500,Z1532,Z3428,Z4161⟩,⟨(R u79 Z805 79),Z1822,Z3665,(R u79 Z805 79)⟩,⟨(R Z1038 u116 116),(R Z2274 u112 112),(R Z3915 u60 60),(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1083 21),Z2554,(R Z3946 u14 14)⟩,⟨Z284,Z1341,(R u123 (R u121 Z3040 121) 123),Z4071⟩,⟨(R u79 Z545 79),(R u79 Z1591 79),Z3517,(R u79 Z545 79)⟩,⟨Z899,(R u37 Z1959 37),Z3778,Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1143 21),(R Z2615 u59 59),(R Z3996 u42 42)⟩,⟨Z377,Z1430,(R u128 (R u120 Z3308 120) 128),Z4102⟩,⟨Z614,(R u37 (R u1 Z1672 1) 37),Z3574,Z614⟩,⟨Z933,Z2044,Z3825,Z933⟩⟩,⟨⟨Z141,(R Z1206 u56 56),(R u62 Z2771 62),Z4024⟩,⟨(R (R Z481 u14 14) u42 42),(R u85 Z1475 85),Z3339,(R Z4130 u60 60)⟩,⟨(R u79 Z764 79),Z1761,Z3619,(R u79 Z764 79)⟩,⟨Z970,(R (R Z2193 u44 44) u59 59),Z3881,Z970⟩⟩,⟨⟨Z173,(R u57 Z1245 57),(R u120 (R Z2908 u116 116) 120),Z4051⟩,⟨Z504,(R Z1548 u126 126),Z3436,Z504⟩,⟨(R u79 Z811 79),(R Z1843 u44 44),Z3716,(R u79 Z811 79)⟩,⟨(R u21 Z1044 21),(R u48 Z2387 48),Z3922,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),(R Z2566 u58 58),(R Z3954 u14 14)⟩,⟨Z293,(R (R Z1364 u28 28) u59 59),(R u62 (R u57 Z3106 57) 62),(R Z4076 u60 60)⟩,⟨(R u79 Z551 79),(R u79 Z1598 79),Z3524,(R u79 Z551 79)⟩,⟨Z908,(R u37 Z1970 37),Z3786,Z908⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1167 85),Z2650,Z4004⟩,⟨Z401,Z1435,Z3319,Z4113⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),(R u101 (R u65 Z1698 65) 101),Z3579,(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z943,(R u120 Z2053 120),Z3840,Z943⟩⟩,⟨⟨Z151,(R u120 Z1217 120),(R Z2804 u126 126),(R Z4031 u60 60)⟩,⟨Z489,Z1501,Z3390,Z4147⟩,⟨(R u79 Z774 79),Z1773,Z3652,(R u79 Z774 79)⟩,⟨Z989,Z2251,Z3886,Z989⟩⟩,⟨⟨Z177,Z1288,(R u57 Z2926 57),Z4055⟩,⟨Z516,Z1557,Z3449,Z516⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1868 u116 116),Z3722,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2421 79),Z3927,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3984⟩,⟨(R u79 Z331 79),Z1421,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4082 u42 42)⟩,⟨Z565,(R (R Z1629 u28 28) u64 64),Z3560,Z565⟩,⟨Z924,(R u101 Z1997 101),Z3792,Z924⟩⟩,⟨⟨(R u1 Z103 1),Z1187,Z2700,Z4015⟩,⟨Z405,Z1439,Z3323,(R Z4118 u42 42)⟩,⟨Z654,(R (R Z1737 u38 38) u42 42),Z3610,Z654⟩,⟨Z954,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3868,Z954⟩⟩,⟨⟨Z156,(R u120 Z1223 120),(R Z2829 u56 56),Z4037⟩,⟨Z496,(R u62 Z1513 62),Z3417,Z4153⟩,⟨(R u48 Z795 48),Z1797,Z3658,(R u48 Z795 48)⟩,⟨(R Z1014 u28 28),Z2264,Z3902,(R Z1014 u28 28)⟩⟩,⟨⟨Z181,(R Z1313 u58 58),(R u123 (R u121 Z3026 121) 123),Z4060⟩,⟨Z528,Z1566,Z3501,Z528⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z3759,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1066 85),(R u79 Z2428 79),Z3932,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
