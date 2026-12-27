import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 1630279) (lf 128108608413863)) (node (node (lf 1122437) (lf 125355600674856) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 6376005711) (lf 140203773452495)) (node (node (lf 1237139) (lf 14227955796) (lf 1237139) (lf 1237139)) (lf 1499191) (lf 1098999269653250196) (lf 136905708437736)) (node (lf 15100813457) (lf 12953575611) (lf 15101321431) (lf 3277083))) (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 15637995717) (lf 136904835916005)) (node (node (lf 13892706439) (lf 15772057652) (lf 13892706439) (lf 13892706439)) (lf 35737416572945) (lf 8781650092566125265038) (lf 1153052362330144944)) (node (node (lf 10805764245) (lf 139653010145376) (lf 10805764245) (lf 10805764245)) (lf 4228341811) (lf 6376104027) (lf 8188035132)) (node (lf 29139809902597) (lf 1581121) (lf 53332622934096) (lf 3326251))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 876623) (lf 16712016041)) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (lf 11879653521) (lf 1843409) (lf 2007219)) (node (lf 4093911061) (lf 499771) (lf 6241869909) (lf 17249067257)) (node (lf 125906229436549) (lf 141300197728417) (lf 15504023779) (lf 3162439))) (node (node (node (lf 11208417415) (lf 876579) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 5704687637) (lf 15301640259) (lf 5704687637) (lf 5704687637)) (lf 1482805) (lf 14698569875) (lf 16443547829)) (node (lf 999903581619568790) (lf 105565801316524) (lf 1826911) (lf 3260675)) (node (lf 100617059377319) (lf 1859779) (lf 9003074085041039229092) (lf 3293523)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 57727112224777) (lf 12027664488512300269574) (lf 8781695141208057757862)) (node (node (lf 1384585) (lf 136350717116456) (lf 1384585) (lf 1384585)) (lf 16040452263) (lf 5302181903) (lf 17248936173)) (node (node (lf 1499287) (lf 123159664394326) (lf 1499287) (lf 1499287)) (lf 34088551858198) (lf 52232641372183) (lf 1040507)) (node (lf 303139) (lf 140200686117047) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 14027366537) (lf 1908967)) (node (node (lf 26940249612297) (lf 12214362166) (lf 26940249612297) (lf 26940249612297)) (lf 97318524493969) (lf 1513254010252525584) (lf 1153051262549885104)) (node (node (lf 10738647188) (lf 136354743648356) (lf 10738647188) (lf 10738647188)) (lf 12685107379) (lf 14967087323) (lf 69827243663423)) (node (lf 55528894275589) (lf 35738221944865) (lf 53332622835744) (lf 3326259))) (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 1679555) (lf 893035)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 1728595) (lf 2023603)) (node (lf 414364153214615564) (lf 4362575917) (lf 6510321749) (lf 17249067201)) (node (lf 8412526040113556504708) (lf 1153027620231151776) (lf 59930162520133) (lf 3293511))) (node (node (node (lf 1122313) (lf 16643981347) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 7315628109) (lf 1067481769849749676)) (node (node (lf 14295408787) (lf 876611) (lf 14295408787) (lf 14295408787)) (lf 32988906012692) (lf 50583239802948) (lf 16712130775)) (node (lf 1318945) (lf 35738356211759) (lf 69825498701911) (lf 3178761)) (node (lf 127005875314855) (lf 11953868503918561476612) (lf 9003074085041038983332) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 468400752277372936) (lf 15503909063) (lf 1908841)) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 17248936113)) (node (node (lf 14429905047) (lf 15772336214) (lf 14429905047) (lf 14429905047)) (lf 855784546461073558) (lf 51682885550102) (lf 8523833403)) (node (lf 1351843) (lf 12819325111) (lf 14967038159) (lf 3227943))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 127556637982856) (lf 15638257833)) (node (node (lf 7674566190327676371080) (lf 123157516910646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 15101206735) (lf 811091)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 16845889723) (lf 14967070875) (lf 69827176415294)) (node (lf 95119098552453) (lf 292768064666468384) (lf 1013431976714698912) (lf 3309887))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1794255) (lf 1941739)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 6107619411) (lf 1859795)) (node (lf 10805764239) (lf 4094074925) (lf 761941) (lf 141303956119745)) (node (lf 56628003282983) (lf 1597507) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 9731907719) (lf 98967321215016) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 15906513101) (lf 13503584176538450182222)) (node (node (lf 14295670933) (lf 16643981379) (lf 14295670933) (lf 14295670933)) (lf 103915996995749) (lf 50583239688212) (lf 17114783927)) (node (lf 53330676293649) (lf 69823216672815) (lf 12913153249393756520526) (lf 3326221)) (node (lf 127005875298439) (lf 13758931077) (lf 61029808365639) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 118211393151111) (lf 66527500738601)) (node (node (lf 1171471) (lf 123157382692916) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 14966972615) (lf 17248886961)) (node (node (lf 12282159239) (lf 126458870415456) (lf 12282159239) (lf 12282159239)) (lf 1107989974220062870) (lf 1108007568553951382) (lf 1144052309766652090)) (node (lf 1351717) (lf 140200551833775) (lf 1843297) (lf 3195179))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 630851) (lf 16712016101)) (node (node (lf 7674638256168252833928) (lf 15772074038) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 1712333) (lf 2023669)) (node (node (lf 14698373275) (lf 17046683755) (lf 14698373275) (lf 14698373275)) (lf 4362575931) (lf 1810525) (lf 9445881521099733975230)) (node (lf 125905424130181) (lf 106115691323553) (lf 1153045214430625952) (lf 3195205))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 5704425491) (lf 14362001475) (lf 5704425491) (lf 5704425491)) (lf 12148170899) (lf 14698586323) (lf 16712114405)) (node (lf 10403111055) (lf 106115557138605) (lf 123160135155924) (lf 3187075)) (node (lf 56628540203047) (lf 811075) (lf 486445941139210276) (lf 3178833))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 14832738445) (lf 16040911055)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 1098981675319574676) (lf 990909030104334484) (lf 2039929)) (node (lf 12953329809) (lf 11732696719620923932718) (lf 140202833862875) (lf 3211543)) (node (lf 8486322021408760414342) (lf 125908377247941) (lf 468430992672604198) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (lf 57727112241189) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 7449747535) (lf 140203773452463)) (node (node (lf 12282159251) (lf 15772319828) (lf 12282159251) (lf 12282159251)) (lf 34638307680279) (lf 1761367) (lf 140754200477928)) (node (lf 15101075617) (lf 140200686117051) (lf 140202833862863) (lf 3326235))) (node (node (node (lf 873787397950718084) (lf 13087408144) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 13356277897) (lf 15638257893)) (node (node (lf 927837190414786694) (lf 136351522422836) (lf 927837190414786694) (lf 927837190414786694)) (lf 11215841098488869093392) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 10134659209) (lf 126459138850916) (lf 10134659209) (lf 10134659209)) (lf 4228341787) (lf 6241869907) (lf 67077457805372)) (node (lf 55528894308389) (lf 35738356260913) (lf 436900847076114464) (lf 3178801))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 876635) (lf 1908905)) (node (node (lf 3422740499) (lf 116561118134336) (lf 3422740499) (lf 3422740499)) (lf 12953460881) (lf 15101206673) (lf 2056439)) (node (lf 6241394709) (lf 35738221977645) (lf 761947) (lf 141304358969569)) (node (lf 6641602578041397330052) (lf 141300197630113) (lf 8634112179769926238370) (lf 3211591))) (node (node (node (lf 13355901063) (lf 1925155) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6241755205) (lf 15906676941)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 1744981) (lf 16443416757)) (node (lf 999903581619568782) (lf 1564735) (lf 53332690034775) (lf 3293443)) (node (lf 96218610196615) (lf 1613893) (lf 8707908163813707907236) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (lf 216195324652584968) (lf 12027736546106338197510) (lf 9076843046387410583718)) (node (node (lf 1140957189) (lf 139649252048936) (lf 1140957189) (lf 1140957189)) (lf 12819226767) (lf 7449862223) (lf 16040960209)) (node (node (lf 1761431) (lf 125358687682646) (lf 1761431) (lf 1761431)) (lf 30239925518358) (lf 51682885648454) (lf 1007707)) (node (lf 319523) (lf 12953575599) (lf 14967070935) (lf 3309861))) (node (node (node (lf 4630585349) (lf 125353990062096) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 127557309087940) (lf 15638257833)) (node (node (lf 1771031555610981269512) (lf 13087719478) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702697) (lf 15101206735) (lf 1007715)) (node (node (lf 10067542152) (lf 139653278580836) (lf 10067542152) (lf 10067542152)) (lf 12685107355) (lf 14832853203) (lf 69826438225983)) (node (lf 88255274378863047984037892) (lf 292768064666468384) (lf 53332488618016) (lf 3211583))) (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 1794253) (lf 909419)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 5839167571) (lf 2056419)) (node (lf 414364153214566412) (lf 4362575917) (lf 6510321741) (lf 141304358772929)) (node (lf 1368103) (lf 9445602264933595480224) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 22541129293831) (lf 16644333688) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 7315496973) (lf 1957999)) (node (node (lf 117110136283283) (lf 1925187) (lf 117110136283283) (lf 117110136283283)) (lf 29140413874196) (lf 50583239802900) (lf 16712130743)) (node (lf 4362346513) (lf 69823350956087) (lf 69825498701903) (lf 3211529)) (node (lf 127004935774343) (lf 11953940561512599404548) (lf 1892455) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 468400752277356552) (lf 14430036103) (lf 66527500755045)) (node (node (lf 112709673787525) (lf 13087703092) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 14027448519) (lf 16040730801)) (node (node (lf 12282159251) (lf 136353804124246) (lf 12282159251) (lf 12282159251)) (lf 1107989974220161190) (lf 122609976533143) (lf 17114816731)) (node (lf 1368227) (lf 140200551866551) (lf 17114587351) (lf 3309863))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (lf 385059) (lf 127557309087880) (lf 16712016101)) (node (node (lf 7674638247921714299016) (lf 125356540198966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 123709085573265) (lf 811059)) (node (node (lf 1270064576834265106) (lf 139653412798566) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 9224227824150620029082) (lf 14698569883) (lf 69826371108926)) (node (lf 125905692598437) (lf 35738289045536) (lf 1153045214564941984) (lf 3326271))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1925327) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92484965266054652776169490) (lf 5839151123) (lf 1859763)) (node (lf 14966595735) (lf 499765) (lf 761933) (lf 17248821441)) (node (lf 30239321546759) (lf 565315) (lf 486445941139456068) (lf 3260747))) (node (node (node (lf 9731907719) (lf 100066832859176) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 117112149942421) (lf 16577781975)) (node (lf 1319057) (lf 11732417495893935570990) (lf 12913288357932669026382) (lf 3178773)) (node (lf 6715398561535624495238) (lf 15369674949) (lf 61029808136231) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 127008023044231) (lf 13282196222757368004648)) (node (node (lf 9731956871) (lf 125356405981236) (lf 9731956871) (lf 9731956871)) (lf 35737416605737) (lf 13893165199) (lf 15638077617)) (node (node (lf 14429642887) (lf 15033262176) (lf 14429642887) (lf 14429642887)) (lf 9076653868811560468630) (lf 1108003719927611542) (lf 8255283293)) (node (lf 29140078370853) (lf 17114325175) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 745549) (lf 136904835899561)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 15101206733) (lf 2056437)) (node (node (lf 119859250946194) (lf 17047576702) (lf 119859250946194) (lf 119859250946194)) (lf 4362575931) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 99517413499013) (lf 141300197744817) (lf 1859683) (lf 3227973))) (node (node (node (lf 13355786375) (lf 15302156388) (lf 13355786375) (lf 13355786375)) (lf 3984766962290204639244) (lf 1679437) (lf 7315693645)) (node (node (lf 46732801122323) (lf 14362894422) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 14295916691) (lf 16712114389)) (node (lf 12819030159) (lf 105565801365684) (lf 123160135155916) (lf 3195139)) (node (lf 56628540137479) (lf 1614019) (lf 125909316706469) (lf 3211601))) (node (node (node (lf 9731907717) (lf 116559507521576) (lf 9731907717) (lf 9731907717)) (lf 4228243471) (lf 8707854109071898083468) (lf 16040911023)) (node (node (lf 47832446984199) (lf 123159530176596) (lf 47832446984199) (lf 47832446984199)) (lf 1098977826827436180) (lf 1098999269653364884) (lf 1153058410315284712)) (node (lf 15100813457) (lf 11732696719620923899950) (lf 15101321435) (lf 3227927)) (node (lf 8486322024707295297670) (lf 125907840311429) (lf 495453140528185382) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 57727649128487) (lf 56630151012359) (lf 9076870068535266394310)) (node (node (lf 11342585993) (lf 11275165736) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 6375989319) (lf 140203773255855)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 34638307581975) (lf 52232641470535) (lf 140754200461544)) (node (lf 123708011454609) (lf 106115691372719) (lf 15101321423) (lf 3178789))) (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 15638077639) (lf 128108608659625)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 11215908654132681342992) (lf 53331750412305) (lf 1153052362329948336)) (node (node (lf 87970997764232) (lf 15301697636) (lf 87970997764232) (lf 87970997764232)) (lf 8254906427) (lf 8255168603) (lf 7248511036)) (node (lf 55528088969221) (lf 35738356260897) (lf 53332622934048) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 548899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 1712273) (lf 2023651)) (node (lf 6241624097) (lf 4362575925) (lf 53332555767885) (lf 141304358969537)) (node (lf 8412490009117514285188) (lf 869299194305052832) (lf 1876069) (lf 3227975))) (node (node (node (lf 13356032135) (lf 1335403) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 7315497029) (lf 15906676909)) (node (node (lf 10182981059645083369476) (lf 15435874371) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 33538661720085) (lf 51132995624981) (lf 17114800375)) (node (lf 999903581619536014) (lf 35738356244535) (lf 69825498701915) (lf 3326211)) (node (lf 127005338443943) (lf 55531042086981) (lf 9003056068993060733092) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 468400752277372964) (lf 14430101703) (lf 9076870068535266164902)) (node (node (lf 3020038157) (lf 100067638165556) (lf 3020038157) (lf 3020038157)) (lf 16040583343) (lf 6375989263) (lf 17248936169)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 34088551759894) (lf 51682885648406) (lf 1007675)) (node (lf 417827) (lf 140200686117039) (lf 17114587355) (lf 3326245))) (node (node (node (lf 2483200005) (lf 126453501706256) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 114362498449544) (lf 16712016103)) (node (node (lf 2951695242168969052172) (lf 116560447045686) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751783057) (lf 1712335) (lf 1007699)) (node (node (lf 10738647176) (lf 15435915366) (lf 10738647176) (lf 10738647176)) (lf 16845873339) (lf 16846135515) (lf 69827176546398)) (node (lf 88255274414894044026257412) (lf 35738289143856) (lf 141302345474257) (lf 3244351))) (node (node (node (lf 4764803079) (lf 14227767331) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 1925325) (lf 876643)) (node (node (lf 12013723795) (lf 12885778496) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 6107603027) (lf 2056403)) (node (lf 10805797015) (lf 532541) (lf 794717) (lf 17249018081)) (node (lf 30239724216359) (lf 1153027620231053472) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 17046683683) (lf 22541129293829) (lf 22541129293829)) (lf 8707709976289488437388) (lf 14027432133) (lf 69826438291535)) (node (node (lf 12147925125) (lf 1597547) (lf 12147925125) (lf 12147925125)) (lf 270245118056103956) (lf 46734747664404) (lf 17114783975)) (node (lf 6509830161) (lf 69823350956079) (lf 69825364451415) (lf 3326217)) (node (lf 100617059360903) (lf 14295867589) (lf 61029942616135) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 15503777927) (lf 57731273498665)) (node (node (lf 112161729937549) (lf 116560312827956) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622121) (lf 14966989007) (lf 17248919761)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 1107989974220161174) (lf 1108007568553951430) (lf 17114816699)) (node (lf 1466531) (lf 17114325179) (lf 17114587343) (lf 3326247))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 127557309071496) (lf 1908965)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 14027448465) (lf 679987)) (node (node (lf 12550627475) (lf 16643981419) (lf 12550627475) (lf 12550627475)) (lf 1548349) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 99517145063557) (lf 35738154827808) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 1794243) (lf 1925347)) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 102157552558725185994768402) (lf 1728691)) (node (lf 12819112079) (lf 499757) (lf 123709890978005) (lf 1157564758855778496)) (node (lf 56628540153895) (lf 581699) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 11342520455) (lf 105564391079976) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 954862087049461892) (lf 17046683715) (lf 954862087049461892) (lf 954862087049461892)) (lf 846776247694688404) (lf 121510330671253) (lf 16577781943)) (node (lf 1581217) (lf 96114251527134608856891438) (lf 12913288357382577635406) (lf 3277077)) (node (lf 8486322024707362447522) (lf 14295801989) (lf 495453140528414790) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 8486466157489704943750) (lf 1621353597059760168)) (node (node (lf 11745239183) (lf 126455917625396) (lf 11745239183) (lf 11745239183)) (lf 26941055115281) (lf 16040845519) (lf 17248690353)) (node (node (lf 14429905047) (lf 15772418144) (lf 14429905047) (lf 14429905047)) (lf 4228358203) (lf 1108007568553853078) (lf 8188166236)) (node (lf 24741763391493) (lf 17114325167) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 647235) (lf 15638241449)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 123709085556881) (lf 2007267)) (node (node (lf 4093911067) (lf 139654620758136) (lf 4093911067) (lf 4093911067)) (lf 4094124085) (lf 6510321755) (lf 9445881518900173848766)) (node (lf 125906229502117) (lf 106115557105825) (lf 6913040483) (lf 3293509))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 5436448837) (lf 7315693613)) (node (node (lf 3556941829) (lf 15033172035) (lf 3556941829) (lf 3556941829)) (lf 12282388627) (lf 14698602707) (lf 16712114357)) (node (lf 855771900466610318) (lf 105565801365676) (lf 121510666338508) (lf 3227907)) (node (lf 88858040197222780681601030) (lf 1630403) (lf 128108474179749) (lf 3293521))) (node (node (node (lf 9731907717) (lf 117659019165736) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 1695823) (lf 17114718415)) (node (node (lf 1252030384766599174) (lf 125358553464916) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 9002857884217955877012) (lf 1098995421161226388) (lf 1153058410315284712)) (node (lf 15101075617) (lf 11732696719070832541742) (lf 123710025162959) (lf 3277079)) (node (lf 1384489) (lf 125908377182341) (lf 495452590436827174) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (lf 57727649128485) (lf 56630687883271) (lf 9076870068535266394278)) (node (node (lf 1187977) (lf 15771959336) (lf 1187977) (lf 1187977)) (lf 11745419407) (lf 7449731143) (lf 9372022478413690945710)) (node (node (lf 1237127) (lf 139652204838996) (lf 1237127) (lf 1237127)) (lf 34088551858214) (lf 52232641470487) (lf 2056315)) (node (lf 1335331) (lf 12953575607) (lf 17114603743) (lf 3195173))) (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 15637995657) (lf 16712016103)) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783081) (lf 53331750395921) (lf 1153052362061512880)) (node (node (lf 87970997764232) (lf 15772450916) (lf 87970997764232) (lf 87970997764232)) (lf 12819341499) (lf 4501428942933745877018) (lf 2089087)) (node (lf 55528894341157) (lf 35738356162593) (lf 436900847076114464) (lf 3309875))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1695949) (lf 1925227)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 15101206673) (lf 2023635)) (node (lf 4093812749) (lf 4362575925) (lf 6510321749) (lf 17249067233)) (node (lf 8412526037914533249156) (lf 1153027620231151792) (lf 57731139264549) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 1925283) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 5167947789) (lf 15906480301)) (node (node (lf 12147925139) (lf 15436636262) (lf 12147925139) (lf 12147925139)) (lf 32988906012708) (lf 51132995510293) (lf 16712130791)) (node (lf 999903581216882830) (lf 69823350956091) (lf 53332690001999) (lf 3350935)) (node (lf 100616656707719) (lf 55531042021381) (lf 9003074083391570215076) (lf 3293535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468396903785332744) (lf 15503843527) (lf 9076870067985174806694)) (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 7449731087) (lf 17248936145)) (node (node (lf 14429642887) (lf 14362173526) (lf 14429642887) (lf 14429642887)) (lf 105015642742935) (lf 47834259308566) (lf 8523833435)) (node (lf 811043) (lf 17114341567) (lf 140202699579599) (lf 3211559))) (node (node (node (lf 4630683653) (lf 15771762704) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 1044949476048404616) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 14027448465) (lf 1007667)) (node (node (lf 10738630792) (lf 15772467302) (lf 10738630792) (lf 10738630792)) (lf 12819325083) (lf 14832853147) (lf 69827176546366)) (node (lf 99517413531813) (lf 35738289143840) (lf 1153045214564942032) (lf 3277119))) (node (node (node (lf 2617434119) (lf 14228414548) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 1695939) (lf 1007723)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 5704933395) (lf 2056371)) (node (lf 12819112091) (lf 4094074925) (lf 6241820749) (lf 17249018049)) (node (lf 25841275035655) (lf 1153027620096835744) (lf 59930430971973) (lf 3195211))) (node (node (node (lf 1188959098322862084) (lf 17046986878) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1433647) (lf 14832771277) (lf 69826438291503)) (node (node (lf 14295408773) (lf 1925315) (lf 14295408773) (lf 14295408773)) (lf 32988905898004) (lf 414377900465750036) (lf 17114783959)) (node (lf 6510092321) (lf 69823216705591) (lf 69825364418639) (lf 3178765)) (node (lf 127005875364007) (lf 15369609413) (lf 61029942616103) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 112161729912964) (lf 117659824472116) (lf 112161729912964) (lf 112161729912964)) (lf 26941189333009) (lf 16040730831) (lf 17248919729)) (node (node (lf 118209782145171) (lf 125359358771296) (lf 118209782145171) (lf 118209782145171)) (lf 1107986125593821334) (lf 999917328870719638) (lf 16846119099)) (node (lf 1859747) (lf 12819292335) (lf 9371954918371161194702) (lf 3162411))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 876603) (lf 647245) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 12214689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 15101206733) (lf 67076786634802)) (node (node (lf 14698111123) (lf 16644923512) (lf 14698111123) (lf 14698111123)) (lf 35738222026805) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 125906229469349) (lf 106115691421873) (lf 1153045214564843680) (lf 3178821))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 1925339) (lf 2056427)) (node (node (lf 3556941843) (lf 14228676692) (lf 3556941843) (lf 3556941843)) (lf 12550840499) (lf 14430150867) (lf 9224480056518695862450)) (node (lf 14966841505) (lf 106115557187765) (lf 123709890928845) (lf 3162371)) (node (lf 56627600613383) (lf 680003) (lf 468429893160960036) (lf 3342667))) (node (node (node (lf 1122439) (lf 11274838056) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 15906611405) (lf 17114718439)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 1098981675319574692) (lf 1098999269653364932) (lf 16577650871)) (node (lf 1843361) (lf 11732696719620923932726) (lf 123710025195735) (lf 3293461)) (node (lf 8486285992611741450374) (lf 15369543813) (lf 495453140528414758) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 105562780467216) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 14027382981) (lf 15638257893)) (node (node (lf 13892722831) (lf 12080472116) (lf 13892722831) (lf 13892722831)) (lf 35737416605713) (lf 16040714383) (lf 1153052362330144976)) (node (node (lf 118209782145159) (lf 136354475212896) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 9076798001593970114710) (lf 8188166204)) (node (lf 55528357437477) (lf 9371810785588751548590) (lf 53332689952801) (lf 3309867))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 745551) (lf 2040041)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 12953460905) (lf 14027432081) (lf 2007251)) (node (lf 4093861909) (lf 4094124085) (lf 6510321755) (lf 9408965512754617893054)) (node (lf 125905692565637) (lf 141300197728433) (lf 106993846205060452603936802) (lf 3342661))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 6241787981) (lf 7315497005)) (node (node (lf 5704425477) (lf 15033983072) (lf 5704425477) (lf 5704425477)) (lf 12550824083) (lf 14430134419) (lf 16443547861)) (node (lf 999887088542466190) (lf 103916332548268) (lf 123160135106764) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 9003074085041039229124) (lf 3277139))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (lf 4058562945784431820814) (lf 5436465223) (lf 17114718383)) (node (node (lf 1252047976952643590) (lf 126458065109076) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1098981675319459988) (lf 9003002017000365523092) (lf 140754200477940)) (node (lf 12953329809) (lf 106115691405495) (lf 140202833862871) (lf 3326231)) (node (lf 26940786663461) (lf 8412670172895966150788) (lf 131407277777063) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24fe20185670a15 0xc4618886c90631 0xbd617a86c105fd 0x1cc217fc2d50629) (w 0x132c28643198e12 0x1c7435684e89283 0xe0c1c6824a9287 0x251635687308707)) (q (w 0x251e377858f0a29 0x25262fc86b30615 0x17a24a5c54b0b49 0xc1a2f1c5e30d7a) (w 0x6ac11c8371039a 0x1d643af87850f36 0x17a600787570eba 0x181a4a6c28f0145))) (q (q (w 0x1cd24a7c6c90da6 0xc224a8c6c70d9a 0x15ec22c49538d5e 0x1ad428649558b0a) (w 0x140435f84f892af 0x1406164830889f3 0x14624acc4cb09d5 0x2576085895b8dde)) (q (w 0x257e08081070045 0x145e28b86c70a39 0xbe24b0c57d081a 0xfd427e49638d72) (w 0x1aec4b3c0f312cb 0xb6c09d49698d9a 0x5dc096496b85ba 0xe041c5824a92db)))) (q (q (q (w 0xe2e0ba812c8703 0x13ea4b7c5bd0be9 0x5f4468497181e2 0x132c2854973923e) (w 0x1c1435c870292eb 0x1c1640987ce8e07 0x5724bbc4c10b5d 0x1b6c37d4979871e)) (q (w 0x25f63a585b292f7 0x92a4bfc177024d 0xe2c4634981873a 0x1ce24c1c12d02ee) (w 0xe6c1884985871e 0x26263228702930f 0xc524c5c39b02b9 0x177a4c6c6f10736))) (q (q (w 0x104428d498f8c7a 0x264e2c085189323 0x142c4cac6ad0e59 0x25e60ba8978932f) (w 0x14724ccc3ed09ed 0x147637785930826 0x92a4b8c6e312e1 0x6440d781b7124e)) (q (w 0x267620985169337 0x92a4cfc36b0e61 0x184c48b49a183c6 0x26963bc80fc9347) (w 0x3fa4d3c63f0e05 0xacc12547798ef2 0x26ae1f684f89353 0xbaa4d6c4c10b71))))) (q (q (q (q (w 0x3c443849af8592 0x1c024d9c87b1363 0x3c448249b58dd6 0x3c448349b79146) (w 0x1fa43ea49b9914a 0x26ee11c84450f3e 0x26f6329867f0495 0x265a4dfc6eb0dfd)) (q (w 0x1c02244c489091e 0xafc1e3448f8c8a 0x27062098022932f 0xf324e1c3630629) (w 0x1e824e2c175071e 0x146a3d0c2390ece 0x104c38089c78d7e 0x1bc418a49c98dd2))) (q (q (w 0x27364a2850a9397 0xe1c4e7c1e70621 0x274e16e831493a3 0xeca4eac6b30bad) (w 0x164c4ae49d786c6 0x1dee407877a92bb 0xbe24ecc6c1062d 0x11b421949db85aa)) (q (w 0x1d9c3bf49dd8862 0x277e12e824a8eff 0x23ce43588f30045 0x18324f0c2dd0045) (w 0xc424f1c1e90dea 0xe4c12549e583c2 0x22640c1888e93cf 0x27061ee89c093d3)))) (q (q (q (w 0x27ae47d81831185 0x27b648481831189 0x8a24f7c2bf0459 0x13b24f8c1910326) (w 0x15dc4ce49f38996 0x27de2c3816493eb 0x1cc24fcc5810a2d 0x1b5418b49fb8e1e)) (q (w 0x31c0ae49fd8d8e 0x28060ba812493ff 0xc5a501c64313e1 0x1ad42764a058de2) (w 0x1e7e3cf8238940f 0x16da504c6e50dfd 0x8aa505c1770b0e 0x1a7a506c63103d6))) (q (q (w 0x278418b4a0f88ea 0x27860f486f5082a 0x1264294847308b1 0x8b2508c5b70b72) (w 0xf32509c2b3035e 0x25142864a15857e 0x214c46d895e942f 0x213c4af4a198216)) (q (w 0x1bdc18b495f91ae 0x64c0ca883f1437 0x190c15f822a943b 0x28861a282e8943f) (w 0xd4c3904a238592 0x68c1774a258a9a 0x28a616482e8944f 0x1b5a515c54d0e41)))))) (q (q (q (q (q (w 0x21c0934a2d8a5a 0x28c60b483b4945f 0x28ce0b48069025d 0x1c8251ac0870259) (w 0xff427e4a378a72 0x28ee38487209473 0xc1a51ec741120d 0x1d3c4614a3f86d6)) (q (w 0x28ea520c7210a8e 0x14c42cb4a43868e 0x291e4088796948b 0x1dba524c3f30bc9) (w 0x1dbe0478239148e 0x10d2523c7170dad 0x29361f68a4b8972 0x1c82527c35305cd))) (q (q (w 0xd8c1834a518d5e 0x29562b4850a94a7 0x295e22287051009 0x6641064a598ce6) (w 0x29763a086fa94b7 0x297e51f86af133d 0xd141da4a618ad2 0x2996407875c94c7)) (q (w 0x1f42533c00f0f36 0x2996222800f14ca 0xbea534c6cf0e7d 0xb241734a6b8376) (w 0x29be40787d094db 0x2952538c6ab0ba9 0xcd417c4a738996 0x29de164830694eb)))) (q (q (q (w 0xe7a53cc1a30bad 0x29ee0b2815f065e 0x34a3b2c7670ec9 0x1a5c116476785b2) (w 0x13c253ec1b70bc2 0x196438e4a7f81aa 0x13a435885d29503 0x2a163848a809507)) (q (w 0xbe41c882630495 0x2a1e16a82ff05f6 0x10d2544c2db0dad 0x68c1064a8b80fa) (w 0x2a3e16d824a951b 0x13aa548c36b14ed 0xc1a549c54901c2 0x151c51d4a958d5e))) (q (q (w 0x2a660e58a3e952f 0xed254dc19905d5 0xd1c3904a9d8526 0x124c3338458953f) (w 0x2a861ee86a70d42 0x98635382610d3d 0x19a2551c39b0e6d 0x92a552c69f04c2)) (q (w 0x162c28c4aa78e2a 0x2aae25185aa9553 0x1782556c7090e39 0x1b7437e4aaf9502) (w 0x1c242a38a9e9563 0x1d7c3ae800e953f 0x1d7e36c8aae8ebb 0x177a557c6b509d5))))) (q (q (q (q (w 0xa041e34ab38db2 0x2abc1754ab5850a 0x2ade1c38314955f 0xc3255cc3e309e1) (w 0x13745234abb81ee 0x2afe3d0880c957b 0x1a8a560c4650e39 0x2a3c18a4ac39556)) (q (w 0xbda562c19303de 0xb544504ac785aa 0x2b2e0f2824a9593 0x8e2566c3630e5d) (w 0x6f45634a6794ce 0x2b463a088a4959f 0xc1a3cdc79b0471 0x1ab438e4ad38d66))) (q (q (w 0x1abc38e4ad589d6 0x2b6635585d295af 0x92a3e8c7d10889 0x1d0449d4adb86ae) (w 0x2b7e356872095bb 0x15242784ae189d2 0x281e50382ea95c7 0xbe2572c03f05f1)) (q (w 0x1abc3984ae784c6 0x1d643ab800e95d3 0x1d662a484ea8eaf 0x1692575c54912b1) (w 0x3dc2884aed8a92 0x2bc61cd873e95df 0x195c5534af38ac2 0x1c4c2c6873e954f)))) (q (q (q (w 0x2bde2b085a495eb 0x241a57cc4cb0a1d 0xb241854afb9522 0x143c35a830a95fb) (w 0x2c062b4851095ff 0x1692581c3fd0bc9 0x1b0418a4b058ad2 0x2c2652882e8960f)) (q (w 0x222a585c7091449 0x1cfa586c87d0ad2 0x1b9c3804b0f872a 0x3845754b118c02) (w 0x2c5636d87009627 0x4b258bc6010e05 0x3841744b1982e6 0xb2458ec3531637))) (q (q (w 0x1b6c1a98a40963f 0x2c862a387209483 0x28ae52083471455 0x1abc3848b1d120d) (w 0x28ae58886db1456 0xed2520c4d70a31 0x1c143f14b118542 0x2c8e2ba8705888a)) (q (w 0x28a587c715161d 0x2240974b25850e 0x2ca607b850e964f 0x2632595c6ad0a15) (w 0x4241cd8a6994d2 0x28ae3a08a2a965b 0x2b42597c6dd0e01 0x2c5444a840114e6))))))) (q (q (q (q (q (q (w 0x104444b86e70c02 0xd6456d4a2b9456 0x2cce131835c9663 0x28aa59ac6590e49) (w 0x28ae30086e7165e 0xd6e1ad823f06c1 0x2c5a1b0c16d0b49 0x5a42da4a2b9456)) (q (w 0x16042d845b58a72 0x2ce61f184f8966f 0x248259dc4930b61 0x1d0458b8a2b0e9a) (w 0x42418a4b17962e 0x2cfe2a88720967b 0x15444ac4b4186a6 0x1a825a2c0e11687))) (q (q (w 0x2b6a5a3c6a708e2 0x1c02535c2f914d6 0x1ac42fa4adb8c7e 0xab45984b498a1e) (w 0x1bf25a5c3cd0792 0xabc1e64b4d8c66 0x2d4604e80b6969f 0x10b25a9c55109d5)) (q (w 0x1a0c1254b558982 0x2d662be851496af 0x2b9616a8ae5158d 0x2d6e26e85770a29) (w 0x1bdc08b84df0a35 0xf3c12e82f496bb 0x1a942ff86a896bf 0x2d8e2c3873896c3)))) (q (q (q (w 0xf3a5b2c2bb0495 0x204c3dc4b678576 0x2da631c87008f73 0x1bfa5b5c709167d) (w 0x71417b4b6d8e9a 0xc5a5b7c23f05ae 0x26ea5b8c06300ca 0x17e25b9c66d0cde)) (q (w 0x130421a4b758d62 0x2de6313870296ef 0x1c025bdc5c10c0d 0xa140fb4b7d8c5a) (w 0x1b544fe831516ff 0x2e0e02c812c9703 0xc5c18a8b7116fd 0xbea5bfc1110a36))) (q (q (w 0x2e16076812f006e 0x2cc25c3c74d0e05 0xd645b34b89855e 0x2e2e25b85b896cf) (w 0x255644988a112a9 0xf241e782bb0701 0x2e3e25885b6971b 0x28725c8c5810b6d)) (q (w 0x2dfe5bf8a1d8222 0x2e4e258857d0b6d 0x64c140810d03ed 0x183a5cac313062a) (w 0x2e663358b978802 0xc4a5cdc3630631 0x17fe1c487370bfe 0x44428d8601062d))))) (q (q (q (q (w 0x4b401a81288c03 0x2e7e07784fa973b 0x18845d0c6d90e01 0x1d345bc46218dce) (w 0xbe41938b329747 0xa041e64b3385f6 0xd645988381174b 0xf3c15c8380974f)) (q (w 0x2741484ba98792 0x2cc45d38381055a 0xc52148cba906b2 0xe145b24ba781ee) (w 0x2d961e483cf06fe 0xc4a5d5c55109d1 0x2dd42874bad83de 0x2ebe1f1842c96eb))) (q (q (w 0xc4a5d8c753079d 0x175a5d9c6f10712 0xdc17a4bb587c6 0x19ac3024bb7806a) (w 0xc3c03081f29773 0xa0c4ef430f850a 0x2eee06a8b5293bf 0x13f25dec05b0c15)) (q (w 0xefc5a84bbf81e2 0x2f0e36587369783 0x1cd25e2c383169d 0x1b4c17d4bc78cee) (w 0x1bcc3074bc98d7a 0x1b8c26b8bbe9797 0x1d963b2800e979b 0x145a5e7c6ed0c0d)))) (q (q (q (w 0x15fc28b4bd18aee 0x2f56379860a97a7 0xc5a5ebc5c10c3e 0xe145984bd983e2) (w 0x2e25edc3cf079a 0x26c05b4bdd8076 0x279e1cc89e697bf 0xbea5f0c24306b9)) (q (w 0x1cda5f1c6e10382 0xa241894be58cd6 0xbfc142831697cf 0x16f42fb4be985aa) (w 0x2fb637a8bac97d7 0x10ca5f7c6f505fd 0x2b9c17d4bf1882a 0x2fce2bf895a95cf))) (q (q (w 0x17e25fac9e705fd 0x2fa45434bf78b7a 0x2fd63788bf4950f 0xbfa5fcc75316c9) (w 0x1cda5fdc3890de2 0xfcc0e24bfd954e 0x26fa5ffc2fb09fa 0x300e36e8c018ea2)) (q (w 0x301626086290865 0x301e0be83810799 0x2d3a604c3011439 0x10045dc4c0b870a) (w 0x30360708b529773 0x1812607c6cf0e6d 0xe427e4c118b82 0x30561c383109827)))))) (q (q (q (q (q (w 0x301260bc7090e5d 0x19fc5534c19882a 0x1ce260dc73d0e72 0x1c1c1848c1d86c6) (w 0x29bc3dd4c1f8d5e 0x26323ddc3eb088a 0x306a537c2d50212 0x1bb433b8b0f1302)) (q (w 0x2f6c5c48b649303 0x1cec361873c9713 0xec13281c48e77 0x127e24f894c8e7b) (w 0xc3a4a6c05d1649 0x64439e430f8326 0x7e60c981f88e7b 0x1c620fac19303e9))) (q (q (w 0x194c34347198cae 0x10761ee841c8d0f 0xffa2e1c3e10b85 0x64c0f943ff87b6) (w 0x7ee0c981fa83e7 0x19a20fbc19303ed 0x6440e246698ca2 0x70e0c881c2838b)) (q (w 0x7220e3c191038d 0x1b7456341c98322 0x2f6e3758ab0964b 0x277a610c6e91629) (w 0x1d344d349df8322 0x198632486609847 0x7724b1c6c912c5 0x62c0ef41dd8316)))) (q (q (q (w 0xb4e0c682d283bf 0xfaa26ac3d709a9 0xf5420443eb87a6 0x102e1ea840a8813) (w 0xfa233ac64b0ce9 0x192c33843e987a6 0x19ce32586728ce3 0x6aa2dfc64d0b7d)) (q (w 0x6240d641ab8312 0x274608c89d0835b 0x283228ec11b0a39 0x1b7c5244a0d80f2) (w 0x30963758b3c9493 0x2c1a581c6df1605 0x1b8c5df4b078dd6 0x28461ed8a10977f))) (q (q (w 0x2a82562c6f51589 0x91c5b74aa18482 0x2ea60bc8ba896df 0x27825c0c6c71701) (w 0x15bc24449e187ba 0x29ae00a8a6a8913 0x17fa300c6f30c01 0x192c5b945ff8de2)) (q (w 0xa460bc829096e7 0x2dfa53ec6dd14f9 0x6242f44b7f8602 0x1d8e3b1800e8bd3) (w 0x3a3adc75b001d 0x1e5c11c400f8ec2 0x1e5e3cc82388ec3 0xb4a11cc79d0471))))) (q (q (q (q (w 0x1ea416947998f4e 0x1e763e6844485a7 0x11123d3c7cf0889 0x1f5422247a98fa6) (w 0x11163eb84448f9b 0x13523e7c7e109a9 0x1fc42df44d58fbe 0x1f563fa85be8fa7)) (q (w 0x16fa3ebc7ef0b7d 0x1fb42df47df8fe6 0x1f0640887c08b7f 0x1d823f0c8111005) (w 0x20443ce47619022 0x16fe40885be8f3b 0x1d6a3c3c8130f0d 0x204c3cb475b9026))) (q (q (w 0x1e9e40987a68f2f 0x1e223ebc8130fad 0x203c3c84789901e 0x1f1640787c48f23) (w 0x1f1a3e9c80f0fa5 0x202400747c79012 0x8e64048238801f 0x1dda3d4c8090f51)) (q (w 0x1fa43de47778fd2 0x1f263f487c88f7b 0x1f9a3eec7e90fb9 0x1fa43b147e78fd2) (w 0x1f363f487cc8ec7 0x1eca3e7c7e90f9d 0x1ed43c647b38f6a 0x1e0e3da87828f1b)))) (q (q (q (w 0x1db23cac7b50f29 0x1ed43b8476d8f6a 0xb4e3da82d28ee3 0x8a3dac8ef0045) (w 0xf7c011444f889e 0xf6e1ed802287bf 0x8a3f4c8470045 0xf4401147ed91da)) (q (w 0xf761ee802287a3 0x8a1f0c3e10045 0x115401144498892 0x1fbe43c802288ab) (w 0x8a3f8c8e30045 0x230401147f391ae 0x200e47b80228feb 0x8a404c8db0045))) (q (q (w 0x239c011480f9156 0x204e46f80229023 0x8a423c8930045 0x8422c40239046) (w 0x208e42584588043 0x116200bc01708b1 0x219c411401d803a 0x1ed643387b488b3)) (q (w 0x1fa22e1c1970b85 0x21943f647e9830e 0xf4642483d08fdb 0x2b921f0c19707c1) (w 0x63c3ea48238dba 0x1f7e0c787de8fab 0x1f5a2dfc18f0b7d 0x63c3e947d7831e)))))))) (q (q (q (q (q (q (q (w 0x1fbe41b87ee8fa7 0x1fca3f8c85b0fe1 0x210c3fa47f3909e 0x200e43788028feb) (w 0x203a404c8531011 0x217c408480f907e 0x204e42b88129023 0x8a423c83b108d)) (q (w 0x2b141884023902e 0x212e31d8a7c902f 0x179a43cc6f716fd 0x1b44449c7250cb2) (w 0x1b7c27c84fd0a72 0x23060d185d89157 0x235e0d189d505cd 0x299a46dc0771831))) (q (q (w 0x68446fc2cd0596 0x10d2471c2ef05d2 0x1304473c63507e6 0x2b9c01b81c491db) (w 0x8447948ef85f6 0x23de49b8017003a 0x18d426083f70869 0x43408183da93ab)) (q (w 0x43408188f294fb 0x2b9637a860a958b 0x19941ae4b7f83d2 0xbd417d85e105ae) (w 0x18dc0db86e11792 0x198c25d869e984f 0x15e42c1801c9853 0x8a412e81c89857)))) (q (q (q (w 0x30b60f58631141a 0xbea617c35d05f1 0x272a618c1b705b2 0x3bc3f74c3393ce) (w 0x190c2194c3581d2 0x11944dd4c378982 0x17542eb864904a6 0x29f41ee84309873)) (q (w 0xbea61dc103021a 0x79c1ef4c3d836a 0x12c42d74c3f93fa 0x136c1ed4c418b06) (w 0x52a621c4f912e2 0xe4c4ef4c458116 0x253c11582290626 0x7a437886770c56))) (q (q (w 0x43408187ee8727 0x4340818846988f 0x312e0f486069893 0xb5c626c03f05ed) (w 0x1aac38e4b6f96de 0x13345324c4f8baa 0x6642eb4a65899e 0x13a406a86b105ea)) (q (w 0x75c5334c5189e2 0x2dbc17c4c5383a2 0xab41254b6f85ae 0xd8c1e242ad8572) (w 0x31560ea85f68573 0x2faa4fdc56513f5 0x6241064c5783aa 0x10443074c598316))))) (q (q (q (q (w 0x317623284f098b7 0x2ada62fc2d10611 0x2ade37b82d5023a 0x13b2630c5c90d6d) (w 0x14ec2744c6381aa 0x319e2b285a498cb 0x8d41bd4c698a76 0xe3c45e437786ee)) (q (w 0x14fc633437b870e 0x31ae12e81c498cf 0x16f4636c1d50bf1 0x251e206894698df) (w 0x1fd2638c0f309f5 0x31ce00b801d0042 0x200a63ac1d30615 0x31de49d8017003a))) (q (q (w 0x13aa5efc07317bd 0xe3c1e54c798a72 0x63c2ea88588797 0x46c4ce4c7b8312) (w 0x31fe2a385aa98fb 0x3206324864f0e3d 0xc741bc82390f5d 0x321606a84fa9907)) (q (w 0x1ada643c64f0e39 0x164428b4c89859e 0x323638687209917 0x1bbc39f4c8f8682) (w 0x259e37189669923 0x324e08a811b11e5 0x325613982750e5d 0x325e1eb83d309d1)))) (q (q (q (w 0x1bdc64cc11d0a35 0x9c454a8c949937 0x1d241e54a9584e6 0xa943b087a28797) (w 0x12a43ce87d8854b 0x1bcc20885148f3b 0xfa43b287be8f47 0x17523ecc3d3005e)) (q (w 0xd6460d4c9d8c9a 0x327e3a48389078e 0xc32650c6b30bf1 0xc1a651c27304e2) (w 0x19246434ca584e6 0x62c0c4820e990f 0x32a61288724994f 0x32ae32d83e51505))) (q (q (w 0x1a8a656c33b1919 0x172c35b4caf8c52 0x32c62c988d28b97 0x2faa659c0510bf1) (w 0x175265ac27504e2 0x122c2fa4cb78b7a 0x13c6594cb9890a 0x32ee2c987389967)) (q (w 0x2f5265ec02f0bad 0xde25eac6290822 0x19dc3534cbf864a 0x10fc21d84a89983) (w 0x118c23485d8887f 0x330e26b84fa8bb3 0x3316327864b0e59 0x331e1b387110e61)))))) (q (q (q (q (q (w 0x1a8a664c6770e75 0x1812665c629098a 0x19dc3148ccd8822 0x33462de8cb2999f) (w 0x1cb2669c4c5085d 0x33562b585a90906 0xeba64ec6491939 0x1c6c2e54cd786ce)) (q (w 0x2b6656c871e99b3 0xf6a66dc5931179 0xb41074cdd8086 0x8400e87f099bf) (w 0x11942224ce1802e 0x32a61298ca899c7 0x2642672c6770e7d 0x1bdc17f4ce789ae))) (q (q (w 0x1bbc33b860c99d3 0x33b61b1873099d7 0x31ca66ec19119b9 0x1d2439c4c73919e) (w 0x11742308a8299df 0x33c616188329507 0x1cba679c34d0769 0x11cc2ad4cf58e22)) (q (w 0x72c18d4cf789fa 0x33ee01083dc99f3 0x33f622e84611285 0x33fe3e687ff0cc1) (w 0x20343394d0184b2 0x34161a58a669a07 0x181a683c70b0e41 0x335a684c6290cee)))) (q (q (q (w 0xa6c3cf4cd78676 0xdb41d94d0b852a 0x19ec0f786069a1b 0x327c15d8c1a9a1f) (w 0x34463a486f10712 0x8400b801d1011 0x196c3924d139222 0xdf63d7837c9a2b)) (q (w 0x19dc28f86d10c09 0x28ea68bc6290822 0xda41d94d19866a 0x3476365873e9a37) (w 0x33ac68b8605061e 0x347e20886f30cee 0x146a5ffcae717fd 0x348637b8413023e))) (q (q (w 0x23dc25c83ed0859 0x145428d858900ae 0x104c26b86ef128e 0x348e66389ba928f) (w 0x13a209fc13f0a4d 0xe0c60d4d25899a 0xe0c5fe4d278e92 0x2ff63a482bb055e)) (q (w 0x19ca694c5bd0bad 0x18a468f480b9016 0x34ae4a885149a3f 0x17e2696c4610e39) (w 0x16f430a8c57090e 0x19dc5a34d2f83aa 0x19dc5fe8d318c52 0x135c3d14d338e92))))) (q (q (q (q (w 0x2e40a880b28f47 0x18a4208843282a3 0x12b425c88f69a6b 0x34e61b583189a6f) (w 0x181a69dc54d0b49 0x1d0433b87350d96 0x1b2c3024d3d8c4e 0x19dc5158d3f8e6a)) (q (w 0x34f63a086271a7a 0x15346a0c34d0e41 0x15ac2b287cc9a87 0x346a6a3c7311a8b) (w 0x1abc51f4d49852a 0x353629c85aa9a97 0xc1a632c4cd18c9 0x8463b4d4f859e))) (q (q (w 0x164c4834c779276 0x354e2c988f49aa3 0x35562c5859118e5 0x2cc26abc11d1319) (w 0x2ea41488b4b051a 0x129c2d5429182f2 0xaec157824a9697 0x6540c882f69753)) (q (w 0x3dc200851e9ab3 0x314419a8ae09ab7 0x10342098cfa98a3 0x35761a683ae99f7) (w 0x259a6afc0eb07b9 0xfc421a4d6189ae 0x3596385871c9ac7 0x10c26b3c4110a2d)))) (q (q (q (w 0x10ca6b4c9dd07fe 0x7ca6b5c4c500fa 0x35b630586050512 0x35be0c5818d147d) (w 0x1cc6b8c4c50865 0x170e32a85c29ae7 0x35d621980390855 0x13f26bbc3ff0855)) (q (w 0x313417c4d7981d6 0x35ee0ea820c989b 0x145a6bec0570859 0x47c28b4d7f9576) (w 0x137c1ef4d818826 0x36161ff842c9b07 0x1bfa6c3c7090e59 0xb546ab4d898e9e))) (q (q (w 0x2be12e80ae9aaf 0x1cda6c5c67d1549 0xe5c5d64d8d8cfe 0x363e3728a5c975b) (w 0x13a26c8c4811645 0x2afc33a4d938b9e 0x325c46a4abf83b2 0xadc155824a9b2b)) (q (w 0x1cfa6cbc6a3161e 0x32e42d44d998b26 0x365e33b8d969973 0x1ffa6cdc0530811) (w 0x367633083eb0f7a 0x367e2758259005e 0x250a6d0c5cf1a49 0xc1a6d1c65b07ca))))))) (q (q (q (q (q (q (w 0x369e1b48da583b2 0x17d26d4c1db0615 0x32e46d5c48308fe 0x365e3158d969973) (w 0x36b605b80330169 0x36be20281db0bf1 0x190c20881e919d5 0x36c62c4851499d7)) (q (w 0x36ce33b86290c09 0x17da667c6ef199d 0x1c1c355873f0cd6 0x2c5c3034db58e42) (w 0x2c5e37287270c0a 0x1bfa6dbc3470e3d 0x112c2ac4db98dd2 0x259c5ff45598abe))) (q (q (w 0x2ffe3a787028abf 0xcc04b4dbb8c7e 0x2bb2019c0b5016e 0x16145c740b582de) (w 0x57c14580a29b7b 0x36fe228857b02c2 0x10726e0c7431411 0x1b6c27e4dc38932)) (q (w 0x371e03b87ee9b8b 0x2046e4c0ed025d 0xe0c1ac8b5e9b97 0x15842854b5f8e96) (w 0x2f6637a8bd89b9b 0x2ff26e7c6eb16d9 0x28da6e8c6ed0cee 0x42c4c94a37866a)))) (q (q (q (w 0x374e32c85e29327 0x1aa25dec0591779 0xf8c5df4dd58cc6 0x1d163a28a089baf) (w 0xc5c504c0590255 0x376e08885189bb3 0x194144860303ed 0x377e03d812e9bbb)) (q (w 0x146a6f0c7410e05 0x16826f1c11113fa 0x1dc1ef4de58ac2 0x37a631c8ba09bcf) (w 0x5cc6f5c1070259 0x4043f74ded80e2 0x37c631987029bdf 0x37ce5b383830791))) (q (q (w 0x37d602185dd0389 0x37de0948057025d 0x17926fcc7491389 0x128c2174dfb9792) (w 0x1d5c3db83ea9bfb 0x38063a4873a9bff 0xbec701cae70389 0xa1c37a81f69c0b)) (q (w 0x382637182f89c0f 0x382e33281bd0bc1 0x383637386270df9 0x383e3028a2b0c0d) (w 0x1782708c3971849 0x1d045a64e138b82 0xa361468be69c2b 0x1fba5f3c4d70a35))))) (q (q (q (q (w 0x2eca70bc0f301d6 0x7bc3418c0f981e 0x386e03081f69c33 0x385637286d91c29) (w 0x2d32244c4890921 0x104421544918db2 0x387626b84f6969b 0xf126facae71be9)) (q (w 0xf1a0bcc179055a 0xfcc27b42ad855e 0x388614081f69c3f 0x2d02711c4c10d51) (w 0x47c5f34b418e12 0x14f42b185a49c4b 0xd2c65483b49c4f 0x38ae26085b69c53))) (q (q (w 0x38b60c5818d060d 0x13b2717c7090d6d 0x16ca718c3d307ae 0x1b6c5cf4e338ea2) (w 0x38de0ea830a9c6b 0x38ca71cc34d16d5 0x42c28c4e338306 0x1ba429885331c77)) (q (w 0x38fe2a38c969c7b 0xbd417c82d919b9 0x390e27688d49c83 0xf42722c74d0b5d) (w 0x31b443b4e47818e 0x1844313864111ca 0x1bf4724c3d907aa 0x38fc46a4e4b9152)))) (q (q (q (w 0x392c727c6db1c9b 0x39463a088f49c97 0x1b6c27d8e351c8d 0x2372729c52f0a66) (w 0x14bc2988e4b12ee 0x395671f88dc9c97 0x394c46a8e4b0e9a 0x395e1a68a3a9c97)) (q (w 0x235272cc5690169 0x325a729ce391ca6 0x295446e4e5b8aa2 0x23d472988bf1c66) (w 0x38f446c8e4b0dca 0x14bc29883d707aa 0x38f633f873a9c67 0xa3e39d828f02c9))) (q (q (w 0x13ec723c0ef1c8d 0xf42729c8d51c97 0x3847184e5d81da 0x1d2438488f49c63) (w 0xb241ec83d70d6e 0x39863718e4c9cbf 0x17d272fce5f1122 0x19ac33b88e50c26)) (q (w 0x1adc38488f50e6a 0x23841ec83d707aa 0x38fc46a86df1cc7 0x397c73088910592) (w 0x38fc7294e5f8d72 0x14cc298852f1cbe 0x1d4c2d94e538a6a 0x14bc29885b29cbf)))))) (q (q (q (q (q (w 0x394c46e87530306 0x394e4548e3311e2 0x2242730c3f311c1 0x15246ca4e659446) (w 0x14bc2998e4a9ccf 0x39a604089d49c97 0x398c36f8b1d11a9 0xb2435c85310a6a)) (q (w 0x1c2447a87471152 0xf641eb82c90d6e 0x14d671988f11152 0x1b8c719ce5b11a9) (w 0x16c229ac5351122 0x392c7194e5b8982 0x29c3b745358a6a 0xebc1da83690edf))) (q (q (w 0x16ac0a48cad1c52 0x23740b7854d069a 0x211472988bf0a6a 0x22a421c800711d2) (w 0x1dbc1da45358262 0xd342d581491c52 0x23a4422854d02de 0x3392003c439000e)) (q (w 0x17f447284398dda 0xf6421e83d50cea 0x1dbe3d0880d11ea 0xd941b48131000d) (w 0xf5c1ea8b289c97 0x211414f876e9ca7 0x103c302476f91d2 0x39b637686811cd7)))) (q (q (q (w 0xbd2737c6190bad 0x1bb45e34e71836e 0xf5c1ea8a54978f 0x39d60b783ae9ce7) (w 0x5bc6ae4e77868e 0x22fc4548e4b1cf3 0x39ee26b895c9c97 0x1ada73ece3f11aa)) (q (w 0xf641eb8e7f8592 0x392e72588dc9d03 0x16c259dc57d1675 0x12dc00b4e838962) (w 0x42c2c089610b62 0x3a0e2be8e829d0b 0x3a164758e8507a1 0x2cda743c6f31999))) (q (q (w 0x3a0c7428021096e 0x143a741c17711d6 0x2352742c3d707aa 0x49c06a80ef13e6) (w 0x3a1407b83d30102 0x392c74188d902ee 0x31c0944e898a6a 0x3a1407b8e8907a2)) (q (w 0x392c0bb8e8311b2 0x1bb46cb4e838a6a 0x3a262c1873a9b2f 0x5c1e84e8b8cfa) (w 0x3a3e2588e8d8042 0x282a748c8eb08de 0x14e472b4e938e8e 0x3a4474988f51d2b))))) (q (q (q (q (w 0x22fc29a8e4b1d06 0x3a0e0708a209c97 0x14e464b4e918592 0xcac09d4e9791aa) (w 0x238473788769d33 0xbd40cc81c1036a 0xf641e983d11d32 0x5d40944e999c8e)) (q (w 0x3a6474ec0cb1d37 0x394c0944e999c8e 0x392c74b8e4702ea 0x23640858b9c9d3f) (w 0x3a741e881751d3e 0x3a5e7258e971c8e 0x39ba74ec6f30a35 0x39be1ec83d30346))) (q (q (w 0x22aa74fc2670385 0xafc4e24ea187e6 0x4ba752c7491d47 0x2240954ea782ea) (w 0x39bc06588771d53 0xfcc1fa88e107a2 0x391c27c8e991122 0x5d4040812e9d33)) (q (w 0x399c46e4eab87a2 0x3aaa733c8d50306 0x2362755c1290196 0x3dc0858ead8a1e) (w 0x2642757c3d707aa 0x399c75549918de6 0x392c29a8e971d32 0xf5c74c88d518c6)))) (q (q (q (w 0x3a5c725853507a6 0x392e25d8e8e98c7 0x13f272ec0c71cb9 0x393446e4e8f87e6) (w 0x3a665fb88e49d2f 0x1cea755c5870e75 0x35da758c67d0b2a 0x1c1c35b4d779aea)) (q (w 0x3ad61a283ae9d67 0x3ade1ec83d314f1 0xf2275cc36b0759 0x126428d4ebb82ea) (w 0x1ba428c4ebd8a32 0x3b060b98a2e9d7f 0x492761c63f1b1d 0xeba762c173010a))) (q (q (w 0x11cc27e4ec786d6 0xb041154ec989f6 0x33de67b84fa9d97 0x204095814d025d) (w 0x391c67b80d107be 0xa8a068c6db1092 0x14d4068414d8f4a 0x34674b8c6311e2)) (q (w 0x292a723c2a10765 0x19ac2fa4e9787e2 0x392e4758e4a9d9b 0x3a02767c7431416) (w 0x3abc0944ed18e12 0x3b444488e5d02ee 0x1c0a72ececf11ea 0x34e447a4ecf8ea2))))))))) (q (q (q (q (q (q (q (q (w 0x14d472e88a89da7 0x3460688c6311e2 0x21da29ac55709f1 0x318e4708eb70c82) (w 0x397628a80630a31 0x145a724ce491151 0x397208dc11b0832 0x1c0275bc6e909ae)) (q (w 0x3b563748e5d0d7e 0x354e2b08d391aa5 0x16c28d4ed59daa 0x5d4380812d0d7e) (w 0x3b5445f86e9021e 0x392672480d11152 0x145c24a84dd0039 0x1ba421989dd0a36))) (q (q (w 0x1bea76ac05900c2 0x146a76bc6e90e9a 0x1b9c69e4ed980c2 0x2c5e33b8b169a7b) (w 0x1bf631386fd0d7a 0x72728ce731ca1 0x14c424a8edb8976 0x592298c5b30b72)) (q (w 0x2841978177020e 0x155c00e813b0b0a 0x14e42978c9711aa 0x28646e801911d6) (w 0x28447581770a61 0x28606888dd0e9a 0x177a298ce4f1b1d 0xb043534e4f87e6)))) (q (q (q (w 0x3b7e2b48d389dbb 0xba40cc80d51155 0x39444d348ab85ce 0x28672488d90142) (w 0x22fc739874911e9 0x153464780069c93 0x5a44108cf30532 0x3a1407b81271d82)) (q (w 0x39460788e64800f 0x4c4726800701aa 0x34403b88a91c92 0x4c636f8e8e800f) (w 0x39262cc83a10ea9 0xf12732c0f11d35 0x39947264e738702 0x22fc3848e811122))) (q (q (w 0x23d446c810f1c92 0x3a3e1a982e89c93 0x1c46c8e7d1c91 0x1e45480a101a2) (w 0x39261ff84ad0869 0x2242770c41313b9 0x23d40878e651da2 0x1dc0934e659cfa)) (q (w 0x13b473380d51cfb 0xf4c1eb8e6511aa 0x14bc00e4e65821e 0x1b8c4b884191d92) (w 0x1584448851701e2 0x23ac3848d391d02 0x23d220cc4d7021e 0x399445f84191cf6))))) (q (q (q (q (w 0x106645480d11c9a 0x2244732c2c91d1d 0x41c09380d501e2 0x6dc1a288909ccf) (w 0xc144708227075e 0x17f430886130396 0x21dc33b88e50bea 0x19ac67982930542)) (q (w 0x5cc45f873b1042 0x399c0b48175029e 0x1dc74288d507b2 0x142c2b08a5511ea) (w 0x13ea733c3d707aa 0x1692297c5330a5e 0x3b8e29c853382d2 0x106446c8e3f1ccd))) (q (q (w 0x22a405088f101a2 0x3545114007800e 0x43c2c0899c8143 0x399e06a81308833) (w 0x3544f98e5111a9 0x394620c88d907a6 0x3944772c107024d 0x1c46e817700ee)) (q (w 0x23d2728c8a901a2 0x1dc6f54ee79da2 0x10b2774c1831bd7 0x38aa775c4b707de) (w 0x3ba445f4eed8afe 0x34400388dd1ca2 0x1d1c76988be800f 0x16c42dc85610ea6)))) (q (q (q (w 0x392e00e8e4a81a3 0x13e2068c4c101a1 0x3b4e0788e5187e6 0x346454817701a1) (w 0xfd409580631885 0x137c0694c4381e2 0x3ba608280e705b2 0x8b411482ab03f5)) (q (w 0x25844fa801c9ddf 0x3bc6044843493eb 0x747464ef38c86 0x89414283cc9d1b) (w 0x5ac1da4ef58556 0x12c44758e4a9def 0x14e42aa8d949c97 0x392e2378e4a9df3))) (q (q (w 0x14e43a38e5711e9 0x142c6a988d89df7 0x16dc2b083d707aa 0x354e77c8e4b1df6) (w 0x142c46c8b931d19 0x155c72585b70ac2 0x22fc3a98d950aaa 0x23ac1ea81771aa6)) (q (w 0x34429c88a907ae 0x354e4758e8c81a3 0x43c2098eeb13e9 0x136c09849f580ee) (w 0x392e2c285b09b2b 0x38ba746c64310ed 0x1832717c3d907ae 0x16da775c6f30822)))))) (q (q (q (q (q (w 0xdac1844ef98306 0x3bf607483d09df7 0xb9a77fc62f0e01 0xd8c0b04f01868e) (w 0x3c1626f89909e07 0x1ba46b68ed50c15 0x3bf276ac62d0822 0x18fc5974efd81de)) (q (w 0x3b9a784c6e91e0f 0x23d2773c8a91b1e 0x3b9c35f8ed112ba 0x18fc4548f091122) (w 0x23be04488ee9da3 0x23742988edf11e9 0x3b4446c863f01a2 0x2ffc45f45319152))) (q (q (w 0x3952298c63f0a62 0x12b43534e5581a2 0x3b9e06a8a289da3 0x12b431a83f30855) (w 0x5bc5314f0b881a 0xe3c73a88be9e1b 0x1dc2274f0f86c6 0x43c08283d09e23)) (q (w 0x34c20983d09e27 0x3c560038f130a36 0x2fdc2fa81a7157d 0x38bc35b85d70e1a) (w 0xf5c21e83d50c26 0xf641e988e9108a 0x22a4164853111e2 0x23a673b88be887b)))) (q (q (q (w 0x398c39f874906c6 0xb2406888dd0ac2 0x19dc37685c50e0e 0x1c2447a843d11ca) (w 0x22a429888f11d02 0x142c73d88d8957f 0xf5c1ea8abf1cc7 0x22a4740870911ea)) (q (w 0xf5c1ea8e629e2f 0x3c4c0778a389cc7 0x1b7c26b86ef0a32 0xd8c1c788e89473) (w 0x17f2474c0d111ba 0x22fc4728e77060a 0x1cfc3a4866b0cee 0x23741ec83d50e72))) (q (q (w 0x39de2b088a901a2 0xd4c3638e6705d1 0x236474288e91cee 0xb2473185611472) (w 0x3a0438488f50e0e 0x23a678b88e11152 0x49a51cc0f10261 0x1dc1e84e638216)) (q (w 0x2f3473180391ccf 0x169446c81691dd2 0x1c1eb83d50a16 0x398e07880d111ba) (w 0x259c789899d07a1 0x158400384d71dd2 0xc143b7499d9cc6 0xebc1da870706d2))))) (q (q (q (q (w 0x323c1a687211e1e 0x5cc0ba8821117e 0x295447a8e8502d2 0xf5c1ea80d111ba) (w 0x136c3b3476f9152 0x49c02a808107a2 0x3a1407b876f02be 0x3c4003899d11b2)) (q (w 0x23a44488e630ac2 0x1fc1e840078a72 0x13a446a476f80ea 0xf4c1eb8539000e) (w 0x8b4618876e800f 0x354a474c1b70dc2 0x13643028433092e 0x310c1f686c70da2))) (q (q (w 0x239404484f912e2 0x14c447888490c26 0x26760788611000e 0xb5c11489a107a1) (w 0xbec12f876f1606 0x39c44748c311792 0x1b8c4ce88e1036e 0x212471f88d501e2)) (q (w 0x184406888dd11d6 0x238476988d491d3 0x23a443b86191c7e 0x14c447880d111ba) (w 0x7cc3034531800e 0x26760038ed291d3 0x25c24d0c54709d1 0x1c621c2fb0daa)))) (q (q (q (w 0x175c0cc86e301e2 0x267447083d307b2 0x14c62988e5511aa 0x13ec1fa86c11e29) (w 0x267626b800709f2 0x224472ac0d51cc9 0x142a731c8a90a62 0x1bb44ce88d9157e)) (q (w 0xfcc470843d11ca 0x38bc47a83d707aa 0x398c00384f90592 0x14c44488e3f11aa) (w 0x1e06888dd1152 0x330a068c2c91635 0xfcc70e443d81e2 0x2d7478884308a63))) (q (q (w 0x23ac4248cfb1aa6 0x137455448a9800e 0x44437b88a9133b 0xd8c18d48a9800e) (w 0x22a652588a89553 0xb7426f899110f1 0x22a4044807707a2 0x1462454c0070222)) (q (w 0x1bdc4ce4abf89ba 0x12e46a94b1b800e 0x10d421884931636 0x22a400381110102) (w 0x2c6e0788e429153 0x1642f2803707a1 0xc4436086d305ba 0xc5a6a9c007062a))))))) (q (q (q (q (q (q (w 0x3a7c2ef4e2f85ba 0x390e35f86d10bca 0x6642f186590e45 0x14e417482ef0d5e) (w 0x35454d4e63868a 0x1b04369812b0bca 0xe6c4c68d53058e 0x295407b88f50de2)) (q (w 0x1c1eb83d50a1e 0x23d254dc8a911b2 0x142c003856914de 0xf5c1ea8a9b1122) (w 0x156a54dc8a911b2 0x23726a9c5df08ee 0x394c4b64a9b9536 0x22a654d88a911b2))) (q (q (w 0x1dbc7218e6309ed 0x13b446a86df01d2 0x5dc0948b9d01aa 0xf5c54d83d305c2) (w 0x35458d476f9152 0x208258dc3d307ae 0x6041da88770542 0x4a419a81b702d2)) (q (w 0x1b8458d82f905f6 0x1c3b7889105aa 0x3a4733476f9536 0x2e7406a84ed11aa) (w 0x1dbc45f81830252 0x22a454d83d307ae 0x40c04083d08edf 0x1c454876f00ae)))) (q (q (q (w 0x22a60748d948edf 0x43454dc0770259 0x2e863758ba09b2b 0x1dba6ecc10d1bb1) (w 0x444756476f8c6a 0x394e1eb83d501ee 0xc6a731c3630759 0x9e433a4e678dee)) (q (w 0x39de3788af09ce3 0x17e2740ca7311e9 0x7a474c4e9f8396 0x19dc5964e998396) (w 0x1bd42b0856911ea 0xf54472850b000e 0x72c4c34b2d87ae 0x2fdc756c8f501ee))) (q (q (w 0xf5c1ea8a550a1e 0x2cb65968613000e 0x17e2774c6db0dfd 0xf5452a850f1d5a) (w 0x3ab600383d907ae 0x23544c487411d01 0x184430a8b1510ee 0x1c37583d51d5a)) (q (w 0x189c58a8e4c9d03 0x23c43758e8111ca 0x1dbc4708007165a 0x3ab673788769d03) (w 0x158409481691a75 0x1bdc08884d70a32 0x3c3e74088d9000e 0x1b040968ee309ed))))) (q (q (q (q (w 0x3c3c77e8b7100b6 0x135c28c851b0ac2 0x236400381110dee 0xe241884e819d02) (w 0x3ab60448eac9dc7 0x186447281e910ed 0x3932787c0070c26 0x373c46e4e819d02)) (q (w 0x318a6e7c0071d02 0x22443b78c638c22 0x23745c38dcf0dba 0x13047784dcf9d02) (w 0x1dbc470861910ee 0x373c4788e8111ba 0x373c75688f09e23 0x4b26e7c76f11c2))) (q (q (w 0x373c5bb4ead9d5e 0xc52789ce8111ba 0xa847464f158daa 0x60445f882114c6) (w 0x373c75681690306 0x373e7898e8111ba 0xc5a740c6111e21 0x1b8c17d4e8d83d2)) (q (w 0x6647198ead81e2 0x23841ec83d30bae 0x373c44882d50ede 0x4a23b7ce81000e) (w 0x10c53e88e182ee 0x1dbc42480f11d5a 0x4aa53ec00705aa 0x378a6e7c0390082)))) (q (q (q (w 0x378e37b805900b6 0x2c52719c6eb1629 0x39bc47886eb18c6 0x2c52631c5c5000e) (w 0x3c463758e818c82 0x3a6600383d51d31 0x3c4e1b182930759 0x66474c8311044a)) (q (w 0x1c1ec83d30bae 0x2dfc36983169d33 0x23941fa89e10dea 0x190c74c8f0f0c26) (w 0x318c43b8f1111e2 0x23963b780071092 0x23645968a7d11b9 0x2a1c78886f711e2))) (q (q (w 0x3ab45738043038a 0x224416a80f10dc6 0x23ac42488bf11ca 0x23962e2876f000e) (w 0x3aa400389d11df9 0x29f637b8a4093a3 0x2cb42d288d90ac2 0x23742a68169000e)) (q (w 0x3ba2631c8e50306 0x3ba63758e998e9e 0x4a409680771df9 0x1c77488f118c6) (w 0x108c09548e591ca 0x3c4737889098c7 0x1dbc4e8887718c6 0x135c00386f70a36)))))) (q (q (q (q (q (w 0x21240c18bf893a3 0x23625fcc00711d6 0x23744788b2d13a2 0xd3445f8bf91dd2) (w 0x398400388e5066a 0x1dbe0038e530ede 0xbea472c6eb1bd1 0x2cb616a89d18dc2)) (q (w 0xbea5fcc76f1c99 0x318e37081b701ce 0x4aa726c0890259 0xa8467948ef91de) (w 0x60c43b8821117e 0x4a4044808702d2 0x2fe446e8b1b0256 0x38c446a48219d5e))) (q (q (w 0x1dbe41088910ede 0x70a410c57f0e69 0x72c2fe4b1b84ca 0x33ce33285e097f3) (w 0x10b2718c1b71659 0x11d41ff407d80fa 0x362a729c42b1aea 0x362e3a384470962)) (q (w 0x1fca730c9570615 0x240c00e80170042 0x39c07687f29cdf 0x146420d8d829d5f) (w 0x299a6c1c6f30a2e 0x369c1858365017a 0x28cc1da4ee9860e 0xb5c17b4a338422)))) (q (q (q (w 0xa9c4d44efd836e 0x26a637a8312854f 0x3c3e02084f507fd 0x1112788c6ed0c09) (w 0x339a78bc4690a42 0x1bd45444ce78de6 0x19dc376860c9513 0xdbc1b889ba9e33)) (q (w 0x3c7602181c29e37 0x1d9278fc17d0795 0x2b82790c0db01c6 0x3ac3b34f238a8e) (w 0x12ac76d476789b6 0x3c96193824a9db7 0x1c7c01687651e2d 0x3c5e173872105d2))) (q (q (w 0x2534793c1090621 0x237e46f82e8929b 0x36c2298c6df0a61 0x1c826d8c6ef09ba) (w 0x3b45734f2986a2 0x3cb608885169e57 0x6aa797c5571331 0x1d8c3c480fb18ea)) (q (w 0x1c92798c79f0f36 0x3cce1a882e704ae 0x3ec18580530a1d 0x3cde23f840a9e6b) (w 0x285e1b58569142d 0x49279cca3f10d9 0x15a44a04f3b82e6 0x3cfe26586b69e7b))))) (q (q (q (q (w 0x1d403f8c310fd1 0xbe406287e89863 0x3d0e0768be29e83 0x88a7a2c3871081) (w 0xd8c1d74f4784be 0x1bac36e8b6c9e93 0x3c1e3758f0696db 0x21644268dd70bad)) (q (w 0x1adc31a8dd78996 0x63436386f710a2 0x1844384818f0312 0x1b8c078855e9e97) (w 0x61c265884d0c86 0x1c2435b84c905aa 0x21422afc18d031e 0x17e4200855f1932))) (q (q (w 0x1adc2648f4b0316 0x6340c787090c22 0x187c6eb88508abf 0x13242af885d0c02) (w 0x63c0c4818d0d6e 0x157e308870905aa 0x30f2300c5391475 0xc4a64cc6e301e6)) (q (w 0xbec573821913ce 0x1bc416a8863030e 0x375e08c83168433 0x1bc46eb4f4b83ce) (w 0x375c030898c9baf 0x40c5fa4dd785aa 0x375c3f480eb15ce 0x21b416a8863030e)))) (q (q (q (w 0x375e42686e30abe 0xa347a6c7490e6d 0x2b9c4f386f114d6 0x61c16a86e301e6) (w 0x1ee43b54a6b90c6 0x175c32d806f07d2 0x28cc62782a1041e 0x25a429c8a6b1082)) (q (w 0x2c002818b09f2 0x20d4308818f0312 0xfd42af886d0432 0x21643718c4d066a) (w 0x213407982d517c6 0x5bc69d42199bae 0x19d43f0876887d3 0x17e4150848700de))) (q (q (w 0x1dae62c820f0bee 0x140c5862910ba 0x8cc0c781890016 0x3cb23f0c55f0c22) (w 0x190c41a4a338afe 0x31347a047e18fc2 0x60c2d2885494d7 0x1d245c4856102d2)) (q (w 0x2cc41408551193e 0x8643788863030e 0x1f8442082d51766 0x7da10cc55f10da) (w 0x1d245d98ab50bfe 0x18410c8a6b0d76 0x21045fd82d51766 0x8662af886d0fc2)))))))) (q (q (q (q (q (q (q (w 0x8745988749078d 0xe245d9821903c2 0x157c43687e11082 0x86616a8863030e) (w 0x1fa22afc11d062d 0x277a3f0c10d0206 0xc4411582290722 0x3b43f481e700ea)) (q (w 0x29ae10c886301ce 0x38c435c82d511dd 0x3b461e4a6b94d6 0xb5435c8a6b0fc2) (w 0x8b412f8f2494d7 0x61c0da807f05ea 0x2241164ab590c6 0xc9c1ae825f187b))) (q (q (w 0x218c0c382f51662 0x42417f8be90432 0x1afc0694c9f94d6 0x6bc125832f150e) (w 0x61c55a87e9193e 0xbfc5f4821910c6 0xb54084831703ce 0x3b43f44ab594d6)) (q (w 0x79c55a8c9f81ce 0xb545358109062e 0x7841cb831094d7 0x28ec29c8970956b) (w 0x1b1c5b5884d1baf 0xbe419a86f110da 0x2fa2792c2d50d72 0x1a8a792cf250212)))) (q (q (q (w 0x7bc5bd4f418982 0xb5437a8bac96f7 0x1a42008066975b 0xc44145820f0bf2) (w 0x39c07687e10fd2 0x3c940c781890316 0x21a45d6885d0c2e 0xa2e53588351e0e)) (q (w 0x3c9414581ed193d 0xa2e2088bd683db 0x13242b0811d0a3d 0x19ac38486b70e5a) (w 0x1044667860510da 0x170437a818f031a 0x185c42e861910b2 0x177c29c8a808fc3))) (q (q (w 0x132c42683f31c3e 0x21b438486b70992 0x17040c7818d0cee 0x92c38b8020975b) (w 0x7040de86630fd2 0x21341f98a490bbe 0x63438386b70996 0x7b40c78863030e)) (q (w 0x103c30381f10dc2 0x186442c85c10c0a 0x185c42e86f50432 0x29ac41a8f0710d2) (w 0x1584578886c97af 0x132435b850b0e12 0x18142008bd70dae 0x1bd40c7818d175a))))) (q (q (q (q (w 0x214430b885d0b82 0x186442c86e10fc2 0x21a410c8a6b106a 0x2da3f0c2d51e0e) (w 0x1e72578c4c70302 0x13c42d584cd08ba 0x21542a4816f09d6 0x2104150881515e2)) (q (w 0x17e42fb8487070e 0x7c402e884d10ba 0x63c06a8c9f01e2 0x31641498861108a) (w 0x6240c5820f00d2 0xc5c53588350fc2 0x21025d6c2ff05aa 0x2f5e0b4817f1aba))) (q (q (w 0x2f5c40a82a11e89 0xbfc1b18bad024a 0x62c107806918b2 0x29ac41a87e10312) (w 0x3c45a1884c975b 0x2cc44ed8bd781aa 0x1ae40f68863030e 0x7b65d686f710a2)) (q (w 0x21041508d711029 0x21742fc840103da 0x8640c78bad0dea 0x62c107806918b2) (w 0x29ac41a87e10312 0x265428641ed8212 0x1f862e08cce8433 0x25b240ac6d505f5)))) (q (q (q (w 0x62c185499581ee 0x327c0944a6b831a 0x3dc4ca807502ee 0x7b4535883c932b) (w 0x843f44995932a 0x4c23f4c017003a 0x185c3b54bad89ae 0x62400580050316)) (q (w 0x3332002c233031e 0x6bc112476b8b82 0x333636e8db898b3 0x147a52ec64114b9) (w 0x36e639f8d718d9a 0x20f479c87411999 0x3c960c5818d03da 0x218c2c585910fd1))) (q (q (w 0x1ba436e8d888fd3 0xf326c4cf251082 0x63479f4f258306 0x1b247564f39831e) (w 0x15a43964f45962a 0x3b7c4364f4f8e12 0x1b740f6883d1b1e 0x215431f8d8910a2)) (q (w 0x2ffc4204d899846 0x21326c4c63f1b12 0x3d4606a80f115d6 0x15842838eb30e7d) (w 0x2172283c18f031a 0x141c33586770bfa 0xc2c0c78d3b0a12 0x35bc436818d0316)))))) (q (q (q (q (q (w 0x7b441e8e2d06c6 0x1442e450782de 0x35bc43685070dda 0x7b441e8d8910d2) (w 0xbec0db88ee8bfb 0x62c0c6830b01ee 0x20d428386c90d72 0x3d440f6883d0bfa)) (q (w 0x141c4ca88548a0f 0x1d1c664885c8bfb 0x21b41b180050b0e 0x17f441a8d6f1c5a) (w 0x7b441e8d8910d2 0x21b2002c50710aa 0x20f42b0857f1a72 0x141e002885103da))) (q (q (w 0x104c28b89dd0fd1 0x8b415581fb021e 0x21640db80890452 0x184430b8613106a) (w 0x21446c4886903da 0x36e22fec85d000a 0x19ac20086ef0b26 0x17e443680f706c6)) (q (w 0x35bc1858e2d0bee 0x6340c5885d0bfa 0x21440f6883d031e 0x12042ba45fd800a) (w 0x13341d285a50b56 0x339438386b70e42 0x1dfc42687eb0a8e 0xd8c07f8e7b0b26)))) (q (q (q (w 0x35bc1858e2d10da 0x2c0c6818b10aa 0x7b441e818f001a 0x1442885fd0de6) (w 0x42c5ce8d82801b 0x17f40c387e982ee 0x34283800510a2 0x3664f8c30800b)) (q (w 0x72283c10b1321 0x1dc28b89dd093a 0x2cc417c8c9f021e 0x61c302860b0512) (w 0x1442086f310c6 0x137436886d50d7e 0x17f631484110a0e 0x21b60c180f1164d))) (q (q (w 0x3dc0ba8bd70251 0x20f40c6818b0616 0x2144002884103da 0x5d473945fd8bfa) (w 0x1b841ab8efc932b 0x1b8403a800c9863 0x30c41538637045a 0x21044318187036e)) (q (w 0x2f5c500400d800a 0x1607b80051082 0x185c65380690255 0x362443485fd10ba) (w 0x21060b48af6830f 0x27d4096851710aa 0x3c464f884d0aa2 0x10040028851030e))))) (q (q (q (q (w 0x3dc65385f900d2 0x63c431818b14d6 0x20d430b81ed107a 0x21a42fe885d001a) (w 0x2f1459840059b12 0x1ada006cdf316ce 0x1f0c3d3870b099a 0x140c5e6884d0812)) (q (w 0x2184422800b031a 0x175c1f18c7b0cb6 0x17e42fb84870312 0x1442c8613031e) (w 0x362443485fd10ba 0x295c33a400b8316 0x211411987090e16 0x121c63d865b10c2))) (q (q (w 0x184c0c785f90bee 0x17f442e800510b2 0x61e0c58d8910d2 0x3ce42648bbf1099) (w 0x2c42881870d6e 0x216430985d707c6 0x21a42fe885d000a 0x63c0c4818d1b12)) (q (w 0x141a98838800b 0x20e40c4818d05ce 0xe2450a4005800a 0x61e35e86068017) (w 0x2ca20c4c67d1da1 0x189c58a418b8802 0x224092418d8dce 0x7b606a8b38831f)))) (q (q (q (w 0x16a2119c6f516f5 0x1d0437e45fd8946 0x20d63138b168dfb 0x20e635f86c110f1) (w 0x3c1241ec07f025d 0x3540944845820a 0x60426385b6909b 0x1f7e1ec87de90a3)) (q (w 0x1f523e9c3d90fa5 0xf642df47d587b2 0xf661ec87d68b7f 0x330a3ebc4731e1d) (w 0x135c75f48558db6 0x21760788eae90b3 0x1bf221ec6e30879 0x1d1c62046fd8dda))) (q (q (w 0x218e3098bf690c3 0x3342434c61317d5 0x1b9c7074a6b8c26 0x2c5e3738b7c95ef) (w 0x3892594c6df1c3d 0x1b8c6384b398dee 0x2df63778d1696f7 0x362a5e2c54f1b45)) (q (w 0x446164bcd88a6 0x2fde3768d3297af 0x3862006c7490019 0x37c6224c2d8dea) (w 0x311630a8c569883 0x182630486c50c19 0x2f5a306c2d918c5 0x11345fb407980f2))))))) (q (q (q (q (q (q (w 0x2fde2a78caa97af 0x30b222fc45f1505 0x153c67e43998732 0x10c40208d689507) (w 0x185c30c8922985b 0x318e0d189ae98af 0x31c629d85450889 0x184c53cc5bd14f1)) (q (w 0x2f46598a6698f7 0xbac1738273063a 0xb2453b830b041a 0xb9a533c00503aa) (w 0xb24533820d04a2 0x9c1754a6783aa 0xc0400382c914ce 0x16f40ea8615041e))) (q (q (w 0x31143258a678346 0x329e0d482ea993f 0x1b5a655c0051bfd 0x1f743ff4cc38b86) (w 0x2efc6fa8eac8fff 0x3c437f86c70d92 0xc7418f83068dff 0x2b4e56985f6863f)) (q (w 0x3382672c27504e6 0x15fc4284ce1924e 0x1d40f3822899fb 0x34ce31484309a2f) (w 0x35be08781051005 0x3d26c4c6191115 0x15ca6c5c0190022 0x357a6d1c7a70fc6)))) (q (q (q (w 0x59a6afc4fb01e6 0x15042744df38276 0x143b28cab088a 0x3e4168830a9beb) (w 0x153c56084e89bff 0x1c840178d049c1f 0x341600284eb09d2 0x6b270cc24f0359)) (q (w 0x3b46ef4e258f0a 0x41407381289bbf 0x1b8c7018eac9c5b 0x4ba739c0f11c07) (w 0x153451d4eaf8306 0x326436a89669d67 0xf6c2ad84fe9d7f 0x2802768c44908aa))) (q (q (w 0x33b41e24efd81e2 0x78e0f1822299db 0x204a782c1031025 0x4ba787c1070202) (w 0x8aa79cc3bd043e 0x3ce60788f390112 0x1d415381e30495 0xb6467b8ed108ae)) (q (w 0xd641ab81950daa 0x3c437182f505f6 0x85c75341e39d7e 0x287a10bc1e301e2) (w 0x13f41ed8ed180ea 0x1b8c17c86d505b2 0x78c0c88ebf01e2 0x8847534ebf842e))))) (q (q (q (q (w 0x78c10b8ebf1e72 0x194c5ab41e381e2 0x886376860f042f 0x7400b80210045) (w 0x151c2d04b57905e 0x1bbc2bf851e9d4f 0x3ce61a587209d7f 0xc24183804f01fd)) (q (w 0x15c02d85169ea3 0x1bcc2088b5a9ea7 0x1f61fa807c9eab 0x361600880731b09) (w 0x3d5e387856d0e59 0x102a7acc9530e5d 0x31e42d84f5b8f96 0x15b42b789ba98f3))) (q (q (w 0x145b94f5d800a 0x238e00288e296e7 0x30e2629c00518a5 0x143ab4c39800a) (w 0x3e002800e8eaf 0x29923adc0050eb5 0x143b24a65800a 0x1d76002875c8ecb)) (q (w 0x1e7a3b1c0050ec5 0x143d0479f800a 0x1e6e002879a8f43 0x1e5a3b0c0050ec1) (w 0x1411c4797800a 0x348e0028d228473 0x342a4ddc0051375 0x141524d0b800a)))) (q (q (q (w 0x1f6600287d8854b 0x3ba2641c0051905 0x1478d4ee9800a 0x237e00288de9e37) (w 0x3c8278bc0051e2d 0x147984f21800a 0x1d8c3c981de800b 0x22cc30988b48f27)) (q (w 0x1dae311876a9e63 0x1e7a7afc6351491 0x1d744034f618ec6 0x26ea7b1c673100f) (w 0x252c7b2c79d053e 0x191461e4f678b52 0x3da634386a2987b 0x3dae133825d0d45))) (q (q (w 0x1e2a3b4c7570ed1 0x24ca7b6c1ab0ec6 0x204a7b7c6e50dce 0x24740108017003a) (w 0x3dce3b284449ee3 0xd946854f7588fe 0x17da7bbc3af076a 0x29da7bcc30b0d66)) (q (w 0x14627bdc1d906e2 0x3df626f86f7022e 0x26ea7bfc1a305d5 0x1c94386870b0cb6) (w 0xdc1124f818e42 0x64c5654f838456 0x1b1c08883149597 0x44453e4f858daa)))))) (q (q (q (q (q (w 0xba40168f6c94fb 0xba44524f6d85ce 0x3e1e39086af0e12 0xdf24d2c75b1349) (w 0x69c173437d8472 0x7ac20d860a9f13 0x158c3e84f8b8de6 0x9d43394f8d8ace)) (q (w 0x2a3e0f08a8e9f1f 0x3e463758311062a 0x2a3e1888a8f1865 0x15447c9c0e11611) (w 0x3e5e4f3873e9f2b 0x13e2746c6f51d19 0x10b27ccc3f501de 0x3e6e1fa84f9006a))) (q (q (w 0x221a7cec1e90c1d 0x3e8630c8f9f857e 0x194432984c10d3d 0x3e961c4893a9f47) (w 0x194436f86231c9d 0x39540944e4f8caa 0x22e4164830901ee 0x3e9e1dc8363070e)) (q (w 0x17842ef82bf1e39 0x195432882410dbe 0x3ea67d089270c22 0x181a625c6f51895) (w 0x3eb64938fab8c3e 0x2efa7d7c6250bc1 0xbe47208fb18daa 0x390637180f11bee)))) (q (q (q (w 0x194c30380650c09 0x1f142054fb38caa 0x3545a14fb58fa2 0x37265db8dc89f6f) (w 0x3ee635c86c91899 0x3540788b431205 0x3ef60ea83069f77 0xbd4097821f0389)) (q (w 0xedc6e482411f76 0x3343da4fbf8772 0x3eec6fb812905f2 0xedc6e48fbf0dc2) (w 0x75410840cd8772 0x2a6e0878a9a9f7f 0x3346898e2d0f6a 0x115c229844d1b92))) (q (q (w 0x3ef2066c3b70772 0x3e9c45043b78592 0x31409740cd819a 0x41c3da43b9825a) (w 0x40c08687b49b93 0x3ef628088b89f4f 0x177a7cfc6171f3d 0x195432883f30dbe)) (q (w 0x3f0e3a78df09f83 0x3dc463fc16d18fd 0x240c22b844d08a6 0x1a7c2518fa31f82) (w 0xb0c5ab86510ca6 0x18d4226845708a6 0x3f166bd88b896af 0x151c27880d513b6))))) (q (q (q (q (w 0x66478e83f31206 0x3dc42ef85e107c6 0x2d5c3a98699077e 0x195432882410526) (w 0x113422b8453110e 0x2d5e7e189371f3e 0x15842b48e3b1a25 0x128c7b885470b42)) (q (w 0x194c31a869f1f46 0x194422b8453089a 0x3e8e18988b89c77 0x24ea7e3c1cb03aa) (w 0x194c32b87371c76 0xb9455c85e29c77 0x28ec7e3820d0332 0x1a647b8893b0a8e))) (q (q (w 0x240c71d87530e92 0x1b0437086df1142 0x3e7c5ab86b90d7e 0x11341498fc3126e) (w 0x334328845708a6 0x43c3da4ab9910e 0x37a25abc3b9025a 0x2ae44934e3b8dd2)) (q (w 0x3e7e3298eaa9573 0x22847e3cfbb05f5 0xa4c10681990346 0x3f2e07487b49f93) (w 0x22e41888de303ed 0x17ac12280691f7e 0x334149838b110e 0x221c55c86150216)))) (q (q (q (w 0x113422984571a26 0x37f62008dfc9bc7 0xc527e6c1d51519 0x3f1a7e7c3131c36) (w 0x386c1894fc785aa 0x372270dc2d505fe 0x5d409683b91b96 0xa4c30a8fbf00d2)) (q (w 0x372644388b91572 0x2e127e8c9671ce5 0x3f1c0e28fb9077a 0x386c16a86b90482) (w 0x17ac06682451b92 0x37266f18ab90b8a 0xa4c10681cb1e4d 0x2ae40d18615019a))) (q (q (w 0x378e6e488a1110e 0x3f1270dc0ef1d5d 0x372445081a31bc6 0x221c55c86150526) (w 0x21b643681e29573 0x1cda55cc2bf1571 0x1d947ad4dc98dda 0x3d6e3d08d029bc7)) (q (w 0x2bbe18d840115dd 0x3ee67678af71ee1 0x181c49386b90bc1 0x84c0e581990346) (w 0x195432886530422 0x178478e85de9f8b 0x3c7632a86510482 0x8044d780d5025d)))))))))) (q (q (q (q (q (q (w 0x3f2403482bf110e 0x22e40ba8f1d19c2 0x181c4a786b90dea 0x3f14743891105c2) (w 0x113422984570caa 0x24bc15f88870ca6 0xc52100c2931572 0x3ecc3da81f30206)) (q (w 0x178c35c86c107ee 0x6640d189270bc2 0xa4c10081cb041a 0x221c0668651048a) (w 0x195455c892f057e 0x7cc5d38af88403 0x181c3028fb30802 0x240c78e86b90d82))) (q (q (w 0x8047d08fa9124e 0x91415f8e871222 0x3ee449b82e1019a 0x115c32a8ab9125e) (w 0x806329844d08a6 0x24ba5d3c0db1205 0x274a670cab90c52 0x8024e9c7b51f4e)) (q (w 0x3e4286420199c2 0x1bd408482fe99c3 0x2ae449780cd1e3b 0x1ed27d0c2011142) (w 0x2c9c7d4c0e701da 0x17c6f94fb9882a 0x4a27e2c01900c6 0x3f260738fc78202)))) (q (q (q (w 0x64030805d1be5 0x372c7e483dc9fa7 0x3f560ba8fc990ce 0x4a27ebc0e70275) (w 0x8044504fd981d2 0x15847e24fd59faa 0x33422b824912ea 0x3f5420d89110802)) (q (w 0x2282066cab9125e 0x18c02d82011dfa 0x33606689031faa 0x282277ec06103e5) (w 0x181410e81f300c2 0x195412286530c1e 0x3e840668ab9125e 0x282610088a101e2))) (q (q (w 0xbe449d83351bad 0x282436386c90dda 0x80445086e301e2 0x2daa504cab9125e) (w 0x3edc17c4dd7866a 0x1bcc49d89111bae 0x3f5635c86c90dda 0x2d4c48884c91321)) (q (w 0x9140f980611f76 0x183c302821d1f42 0x24bc50489031faa 0x33432a86531572) (w 0x3f6e10088a101aa 0x3f6c09283bd05e9 0x1844443820d0332 0x8740f9806100b2))))) (q (q (q (q (w 0x3f5430786050396 0x194c1008fa11142 0x24bc1498655048a 0x282448180cd1572) (w 0x8060308b82819b 0x282608280e90255 0x24743a684c70d3d 0x1954328865315ee)) (q (w 0x1b5c37189029573 0x195432b84c90996 0x240c3608c849707 0x1324265831505d2) (w 0x144428580f70d6a 0xd8c29c85b10ac2 0x22841a383ad0e42 0x1044488817b1f92))) (q (q (w 0x19543038fb303e6 0x24ec46787090526 0x1944263869f0e8e 0x90406682c50ca6) (w 0xeb2642c401048a 0x3f261b58fa1869a 0xa4c64286f51172 0x1a7c3a3893b119e)) (q (w 0xb143298651098e 0x32161228241019a 0xecc2b0816914f5 0xdac69c806100ba) (w 0x182437a88b903e6 0x233c14986550c0a 0x131c34f87471276 0x33416286530ca2)))) (q (q (q (w 0x29ea7eac2450482 0x3f527edc06300be 0x195c5794c85990a 0xb545c14af38ca6) (w 0x165c7e94b839142 0x1bd4379839f03e6 0x194c30286091e22 0x195422b84530492)) (q (w 0x3f4e0668245190a 0x9241cf84571f89 0x31c1ee4fd5848a 0x3dc0b08ec10082) (w 0x5cc04384351602 0x140c2cb8fd5098a 0x247422b845310ce 0x100412082c5190a))) (q (q (w 0x9241cf893b1fa6 0x23a2580c0cd048a 0x2c0448886f30836 0x3f4c32a82450ca6) (w 0x21c0848b1891d3 0x9140668241058a 0x68c5c148e991d2 0x393c4938619041a)) (q (w 0x2bcc28584cb1206 0x72c2008ab9126e 0x194c32a86ed0c0e 0x2ae420889109573) (w 0x1bb43038fb303e6 0x19543298fd311d2 0x90416288870526 0x39ca474c245019a)))))) (q (q (q (w 0x18a44744ab985aa 0x20ba580c62b11d3 0x32160b88b838582 0x914493899b0bc1) (w 0x266e32a86510492 0x312e32a86531895 0xc1a739c16f0765 0xd8c7d04fd395d2)) (q (w 0x194c32b86ed0e7e 0x3f5606688cf0526 0xbd40b080c70275 0xc3419a816901ee) (w 0xe7c1b58eb90766 0x72c10a8fd51276 0xa4c22b8249048a 0x334467830111d2))) (w 0x1fab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,9445881489759424290976),(6,9408893426019696132256),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(25,62871669684270893737582734),(60,1040456870329131143),(62,959381083127947397),(80,81917978796085),(87,52292129844532700460974216),(90,53332622876737),(102,15772164273),(104,46733271162933),(141,122060220784775),(152,125908377288852),(159,36875705900513246224818197),(166,14462468055461750177808),(168,7674638251220450508936),(188,70729281746455554384216209),(195,9076901597031260020902),(196,1153061707910340784),(197,109411541114962),(198,16711999701),(199,92919471194260),(213,10773348923201055662084),(214,10773348927599370608644),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(238,10846928735012546469894),(239,10847144907794660253702),(241,1008923427472842921),(246,120960573808661),(249,819750800968704134),(250,1035927981531660455),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(256,11208491143),(267,9408915964908889538722),(268,572017632124526614),(272,631419243840446821342454792354),(281,8781695141208258961583),(284,1806001728584532012),(304,1153052362061512877),(325,127008962699430),(326,1108016912255041711),(327,77380661294717441678770326),(328,9445786914167115235473),(338,32038895664264827462058000),(339,8633945523490613698722),(342,1153027620231151791),(348,869298093987987519),(361,15089697890763104739346),(378,103366241058964),(383,1107989974220185750),(391,105014636109975),(392,104465886920854),(396,8523595838),(399,33539064520742),(429,12886450356),(432,53332622934033),(443,1432213955031851062),(445,106115690905654),(446,38085074311363111413989420),(448,1053948428495978658),(449,9408893426020367302818),(453,12953239688),(457,9408893446910551335048),(460,9445881510650816422063),(475,463904850171043881),(476,10738622600),(485,1148524020469465248),(488,80273342496835),(492,216060880781411),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,6510329921),(501,1459221259950268420),(511,1026937276964839556),(516,1468220762757849094),(517,1468229558850871302),(524,15101255815),(526,1035945575865442438),(540,1148555359436914878),(542,120960709206197),(543,184724061036560),(546,15053020595190753755202),(548,923326993851793540),(551,932334193106534532),(554,986377388634980484),(556,119860593524899),(559,468429892288651341),(580,38387453479846891496267846),(583,136905708437673),(584,140754200477925),(591,131401304367238),(618,14757800630218742456338),(636,120960574849172),(640,34088551882774),(643,15503909074),(651,122060220711062),(654,17114521735),(663,1098998719897100436),(664,125908847091925),(665,88517196365916),(666,1013427027905642644),(684,15034196180),(687,1108003718115508390),(730,9445746397715198877729),(735,213861857525859),(737,15436906723),(741,4501496501875354517541),(748,468429892825489444),(753,1062977070777794724),(756,1416241616446957777358985134688689933623803908),(766,114905475432480),(767,633902378359536635932738773170),(768,14832099388),(772,1071984270166769830),(774,125906229469331),(784,16711999717),(816,1639370194458083372),(820,130307430383788),(824,1648386740300070990),(825,1648378493358686254),(826,1648386740299874350),(835,1144045712428351662),(894,17114800359),(895,77380440032891391016607912),(897,17181909224),(898,12950091770787864870978),(908,139654822838458),(925,1153061708313116862),(926,125355601207437),(930,140204444647617),(939,1751936540138848260),(940,53332018872340),(941,1769950938648330244),(942,1787965337157812228),(943,75264192591709437846044764),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,959366236768223379),(948,1193490186344906756),(949,1108016365720871127),(950,3350793),(951,67),(952,3350797),(955,3318037),(956,1765458334472880134),(957,3252503),(959,3350807),(961,3350811),(963,3219749),(964,3252517),(966,3350821),(968,3252519),(969,252559716987521837668862312452),(970,3350823),(971,1769972931565568044),(972,14905230450026009223186),(973,1783483730447679532),(974,32039854998555396720312336),(975,1819512527466643500),(976,1842030525603495980),(977,127008492937429),(979,14499618272979467206722),(980,14794766178158820032578),(985,3350847),(986,129202415255684),(988,3219781),(989,262473514794756239832709087236),(990,3318085),(992,3187015),(994,3252551),(995,3285319),(996,3318087),(998,14942340130748496445506),(999,14942268070955837972498),(1000,14610298737421724516418),(1001,218259904036963),(1002,224307217989731),(1003,125359158239381),(1004,3099395315889445421062),(1006,3318097),(1007,222108194734179),(1008,140203236565207),(1011,3318111),(1012,1040455223880638626),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,954843394345042004),(1018,864771401797632064),(1023,2990417),(1025,1143994578694602878),(1027,1652857348336697348),(1028,963850593599782998),(1029,1819515279198765102),(1031,819735405523927094),(1032,1035908187637710950),(1033,1008886589873487968),(1034,1098994319703179412),(1035,8634116662475879710870),(1040,77380661420849021799112919),(1041,1121499673590669445),(1050,140204444541154),(1052,1103508366972870824),(1054,92919471177861),(1056,122606351818844),(1058,15503909011),(1059,810728206269186100),(1061,77682671420237203461447816),(1062,10738647061),(1064,140752589668497),(1066,1121517267924459668),(1068,1121518367436087446),(1070,99515802632276),(1072,140202833838287),(1073,544992186539229222),(1076,544996034964398118),(1078,117110941851817),(1084,8486470663287281696936),(1097,73752924623199417563578428),(1108,15369674899),(1109,8449568160235771043890),(1120,3984965149812410720297),(1131,3837377668281373466665),(1133,15503990919),(1135,2150098844208105591415719610859524),(1136,15100723348),(1137,2150098844208105591415721020260358),(1138,16711983287),(1139,125908377272456),(1140,129208119861416),(1142,125909182619784),(1143,9003038028203050582164),(1145,1116972980930379896),(1147,1117012568181407864),(1183,463924093772251215),(1184,51682885672982),(1185,59379802611780),(1186,69825297276990),(1187,9408956488511254487160),(1188,3837386676579804168214),(1189,53332622811168),(1190,927845989125062799),(1191,1071984270166614182),(1192,1153061708313116883),(1193,67624126308374),(1194,1013432525396541492),(1195,51682885394454),(1196,50583374045204),(1197,1148539965200285846),(1198,17114521810),(1199,116558367064148),(1200,123709488226454),(1201,135802303979668),(1202,1098995421160833157),(1203,117112082702469),(1204,138003004956805),(1205,119859049816219),(1206,15100723336),(1207,495453140528439366),(1208,120960574963893),(1209,1116981226327769152),(1210,51682885673030),(1211,140752589668572),(1212,1148524018187550862),(1213,1153058410315186389),(1214,9408852909568585900192),(1215,123705125666952),(1216,77380661348783180349800610),(1217,82472499675200),(1218,9445881521099733975233),(1219,140200014823574),(1220,17181909161),(1221,9408663724294946341006),(1222,140200014921878),(1223,9003074083391570215081),(1224,127008023134358),(1225,135255031472338),(1226,8633945524590058242210),(1227,1153027620231151785),(1228,1098999269653364941),(1229,9003069581438190166116),(1230,135254628819094),(1231,572024229194113079),(1232,53332018872388),(1233,8412724170455587283040),(1234,2435213424755130548228),(1235,2097401),(1236,1040435979809603750),(1237,120960574922900),(1238,140752589652128),(1239,30240126828564),(1240,959359089606295592),(1241,756686656652083240),(1242,136905574121655),(1243,1116974629257904180),(1244,1143996227424780340),(1245,262470492037476332793191841836),(1246,1148549309102653602),(1247,140754200461495),(1248,968383332164452484),(1249,1107986125593690175),(1250,140754602696880),(1251,1108020212937572502),(1252,1121523864993710215),(1253,1148522370866495638),(1254,572008835561603134),(1255,855784545856962695),(1256,1031423832416878740),(1257,9076856534643418120324),(1258,125909181988997),(1259,105007722922016),(1260,1108020210789826710),(1261,1098981675453816980),(1262,127557107761288),(1263,1053947328648847525),(1264,69822808711137822655037572),(1265,8781695141206178586793),(1266,855784546259771542),(1267,9408893424920318804130),(1268,810736450055700532),(1269,954851638131720256),(1270,963858837386477632),(1271,1044941227764777096),(1272,127554691555464),(1273,47834460618772),(1274,1053968221987332231),(1275,9408852891972372971662),(1276,123709488152726),(1277,69825498669118),(1278,116010759012502),(1279,7010483406423381401742),(1280,106112939622536),(1281,11342733448),(1282,1148518522240155798),(1283,382843355278901268),(1284,118211795378312),(1285,140754602959056),(1286,127005405552775),(1287,9445804950007913750725),(1288,77379886544987041975279776),(1289,8560158544446727987336),(1290,1153027620230996128),(1291,4685909891719199383574),(1292,10134519894),(1293,968374537145335958),(1294,118209782243382),(1295,106114214838408),(1296,35737685082132),(1297,35737819324436),(1298,8188076085),(1299,454896551270359060),(1300,32989040254996),(1301,1121523314164293729),(1302,74357940935342691024781490),(1303,87970997764241),(1304,88515048603696),(1305,1148541614467629239),(1306,10738647185),(1307,14832607354),(1308,125908377288885),(1309,8523579452),(1310,1157562007659987028),(1311,571992890495352870),(1312,1108007568553975958),(1313,69825162911797),(1314,9371954918370892693659),(1315,74357940935341590908985522),(1316,1044961022799683748),(1317,127557107744904),(1318,127557644689544),(1319,3557179428),(1320,6174507059),(1321,105007051849766),(1322,572010484829143110),(1323,13540387581146570522690),(1324,274854729019115366590001463342),(1325,743151116342337574),(1326,1148554810687914153),(1327,572008834085085222),(1328,4685909891719199383590),(1329,35737685065760),(1330,262468981064678267941168398340),(1331,3911173669917072728105),(1332,77078097870495644843958422),(1333,544992186538844167),(1334,32989040255012),(1335,17114259637),(1336,554002134774620196),(1337,572010484829167686),(1338,1098977826827305021),(1339,34088551882790),(1340,3837386693623106936873),(1341,628940642424331266672850813070),(1342,122060220833975),(1343,81919790981188),(1344,15905800284),(1345,5704917069),(1346,15905841244),(1347,609140252437304072374580330644),(1348,75566866777478066511241399),(1349,1044949475913769093),(1350,3837377660034230853670),(1351,631420149206578397316054794390),(1352,571992890495377446),(1353,53332018872373),(1354,69822679752751),(1355,69825498619964),(1356,752170961121763378),(1357,14429716615),(1358,97311141625888),(1359,572010484694786101),(1360,77380034150470326601253037),(1361,9445881521099734106295),(1362,77380034159485224383807692),(1363,1148555905367113890),(1364,9076622340864584368191),(1365,114905475416096),(1366,8523710556),(1367,414377898519330836),(1368,1153058410315186357),(1369,9187541525778134745284),(1370,100617059377302),(1371,118210453495989),(1372,8412674664949647474820),(1373,83017289097254),(1374,74357940935341591244529842),(1375,1108007568822427798),(1376,67076383940677),(1377,71939794175205103886893088),(1378,1116993323036344440),(1379,1098981675453816996),(1380,129204898652212),(1381,8634116660276118233255),(1382,105011884277870),(1383,9003042535651304448173),(1384,1157562005512503348),(1385,4058752127206357917734),(1386,59379802611732),(1387,7248511027),(1388,486445941139210300),(1389,16712122612),(1390,141303956201598),(1391,6174695484),(1392,50583239688252),(1393,53332018757652),(1394,8560329705973257527462),(1395,1098977826827509908),(1396,69825297104947),(1397,53332153114644),(1398,53332622876704),(1399,609126650398519927660924878935),(1400,1013406682913554568),(1401,1148553160681775199),(1402,1148553160883396798),(1403,9187550532977523703905),(1404,47834460635158),(1405,76774611343354311962173478),(1406,30240126844950),(1407,391851654179504150),(1408,129208254521521),(1409,8560320698775009263749),(1410,572010485164728352),(1411,1121531010141839510),(1412,50581561843732),(1413,8523620405),(1414,9371909852130196578344),(1415,1148553160883421371),(1416,292766963879641105),(1417,53332153114677),(1418,136905708339413),(1419,16712106215),(1420,10067517576),(1421,810740302977540228),(1422,5704687666),(1423,5704704053),(1424,67076719550524),(1425,311992929939422362203222278210),(1426,1121499673590669476),(1427,11342708884),(1428,125908847075538),(1429,67626274054214),(1430,1031424932129833108),(1431,136905708339381),(1432,8633945525140149616802),(1433,9002875904114224939156),(1434,15905554492),(1435,1013430876867526816),(1436,968391031162069127),(1437,8302025743298712887456),(1438,135252682399922),(1439,8187977788),(1440,8523522101),(1441,5839167508),(1442,5839167541),(1443,1153052362061488304),(1444,4058752127208035762198),(1445,436899746557460497),(1446,1044962121573073092),(1447,1153027620231045280),(1448,7674638264415596716168),(1449,5704925204),(1450,123708347285640),(1451,1058464120670584964),(1452,9076811512392852299974),(1453,1108009218089869510),(1454,118210789040275),(1455,5172593872878760172897590335242388),(1456,9445795942258902958247),(1457,9445881521099733999806),(1458,77379886400860857709117600),(1459,1153027619627049120),(1460,136905708437733),(1461,8523522108),(1462,136904298651829),(1463,9003038032051945513128),(1464,1107994922022486151),(1465,314470321470415540720478142508),(1466,3837386685926659637270),(1467,127558449922184),(1468,17181909223),(1469,990909030104211589),(1470,1148544913472413846),(1471,8560329705973257527465),(1472,69521019978091384634785926),(1473,129204495917072),(1474,1098977826827403397),(1475,16712007905),(1476,77379886400858108795830432),(1477,1153045214430601376),(1478,9445786914167584997536),(1479,1153045214564835488),(1480,1153045214095081632),(1481,1153045214095073440),(1482,74357424264358147099336872),(1483,9076870067985174544455),(1484,9076838540034976899143),(1485,12818833502),(1486,10738647173),(1487,1098999269653364869),(1488,136904768790711),(1489,16711999713),(1490,9445602264932722991264),(1491,1058462464221552659),(1492,1053948428160475298),(1493,5704925252),(1494,125908511531156),(1495,114362497957957),(1496,1013416031648350368),(1497,1148524020133937318),(1498,887266307975430180),(1499,103366240837765),(1500,9076843046387409870919),(1501,9999917138),(1502,9076843046387410083975),(1503,117112082825397),(1504,636364051456599911014700556424),(1505,9445881518900173889726),(1506,6778691661),(1507,1153061709118496990),(1508,124806717800596),(1509,8781690634858913120422),(1510,1148545463630962895),(1511,9408911461862038323366),(1512,1013430327111630998),(1513,1148541614467629206),(1514,127008761372838),(1515,1148544912331382946),(1516,1040432131183132807),(1517,1153058409375260853),(1518,62870636617056572025143429),(1519,936845490254913671),(1520,105565801275564),(1521,1031423832416747653),(1522,9445881521099733713007),(1523,1108003720128938134),(1524,1107986125795221654),(1525,495453140528439334),(1526,1040435979809603759),(1527,1040435979809628310),(1528,1044962121102721159),(1529,1148541614467727510),(1530,77077654900917355112841366),(1531,57181383336013),(1532,752161617823416390),(1533,1148524020133961878),(1534,77078097870502242115002530),(1535,16712007873),(1536,1121530462734917815),(1537,1121520015226888373),(1538,127008694124680),(1539,77379886544978794094362786),(1540,14429905059),(1541,1153027619761283232),(1542,5704925237),(1543,633902378211985180450276958374),(1544,9076870068535266418886),(1545,9002970490149545255045),(1546,106115154362518),(1547,8523726910),(1548,127008693616775),(1549,77380661402821425928437922),(1550,9445881521099733975103),(1551,77380661402821421431185430),(1552,136904768676053),(1553,2040033),(1554,136901949841586),(1555,1031429879932199060),(1556,9445804950009323200717),(1557,9408893443614701092999),(1558,8560316187477793742984),(1559,73751559383985732564910228),(1560,1031430430090764457),(1561,77077654900915705845399702),(1562,959359089606967336),(1563,123708347064456),(1564,17282012711237326575327518455906025508),(1565,8560113498003617153156),(1566,136901010202788),(1567,63777589254200074196631684),(1568,3394583748518380445701),(1569,9003002016998419103892),(1570,495452590638030889),(1571,824251100920053800),(1572,824257697989820468),(1573,1058473471284535465),(1574,1098981675319574661),(1575,486445941139406884),(1576,6678189784575616131140),(1577,2150190453584585897409895756611588),(1578,4058752127208773836841),(1579,1035953266741813289),(1580,8560104498502420471974),(1581,9076870067985174945958),(1582,490942942623146004),(1583,34088551628819),(1584,4501496501875354673202),(1585,454893802491289620),(1586,53332421550148),(1587,69825498669088),(1588,572010485097603104),(1589,1026918033095172228),(1590,3837386691973973729321),(1591,3837386693623241170985),(1592,123314344747336099095494722),(1593,981897982156210240),(1594,247725470047715335),(1595,1144034165945630846),(1596,68010268644528307246350356),(1597,4464575992129231691817),(1598,14899929223),(1599,53332018855953),(1600,876604),(1601,38085074315869460290191404),(1602,8670766944692776476705),(1603,876636),(1604,549493036112371767),(1605,118211393142934),(1606,6174507067),(1607,753723),(1608,9408965508355497582782),(1609,1117010915222388856),(1610,69827176046639),(1611,6174711875),(1612,959366238378991749),(1613,118211594469559),(1614,58830852235300),(1615,463926290647785513),(1616,468430990793400358),(1617,30239858483222),(1618,247725470584791078),(1619,454892702778163205),(1620,6174416941),(1621,30225949706249592599789572),(1622,6174548027),(1623,1071986469190107312),(1624,1004420927289540672),(1625,468430992672219143),(1626,468430992873758767),(1627,486445941273698340),(1628,3837386691975785865248),(1629,9445881521099733917886),(1630,3837377684772437008389),(1631,11732696752056584101934),(1632,9445881511203122577584),(1633,75566940623003356736667826),(1634,8523702366),(1635,69825297129531),(1636,1153061707843354814),(1637,1071986469189845137),(1638,140754200223925),(1639,140203236540631),(1640,468430992873545735),(1641,1044943978355630216),(1642,572024229395554336),(1643,69823350923296),(1644,4021845122763840700453),(1645,1004420926618452022),(1646,108312969494662),(1647,3837107435808439205893),(1648,423386199232012307),(1649,123314455468331288261861442),(1650,3837386668333064380454),(1651,127008023158934),(1652,968378385771700374),(1653,1148544913002389673),(1654,58337607564899076342235230),(1655,9408965512753543913662),(1656,1144020420103487504),(1657,9003056068993060544676),(1658,69826370846779),(1659,9003020034147855515796),(1660,9076653868811560337447),(1661,70730204196258027511496836),(1662,1153061707440644241),(1663,269902968788186869195566759980),(1664,269902968788186869195566759997),(1665,1837529677708247086),(1666,166075409194554278433489542603624016920582),(1667,6174761020),(1668,1148553160413692070),(1669,14905446628855839596585),(1670,571992890025566240),(1671,9076843046387410460847),(1672,9408839382824302059682),(1673,981902380337037398),(1674,55531511849020),(1675,1044935730206638215),(1676,12684615772),(1677,292764215570456608),(1678,9408947493957323702462),(1679,1148544913472413864),(1680,118211594346631),(1681,21103644601263457654040081686669410348),(1682,50583642480708),(1683,77078097852481246535712930),(1684,468430992873914404),(1685,77380661402830224169296070),(1686,67076383973453),(1687,463926292258414633),(1688,1153061707843215536),(1689,127006882168968),(1690,127008023117960),(1691,136354073288824),(1692,69825297129527),(1693,6510329888),(1694,1148554809681100897),(1695,633902378211985201893505482950),(1696,8188035137),(1697,8188076097),(1698,122408425186410819356295234),(1699,1002769819717413776021634170942),(1700,292764215503298592),(1701,572024777003687974),(1702,121502545084448),(1703,34088820334630),(1704,1004420928631717972),(1705,604184865318429945077801107652),(1706,1004420928095387712),(1707,140202162446517),(1708,134153036538019),(1709,9076798001593969074199),(1710,4362584096),(1711,604181237950603219490953248902),(1712,118211795656837),(1713,1044949476517675141),(1714,7248511067),(1715,127008492937366),(1716,8560316187477793636484),(1717,127556637565061),(1718,609136625549358428175966994566),(1719,1144032512986611838),(1720,9261373532570748764310),(1721,127556637565063),(1722,127557309087877),(1723,8560316187478465282246),(1724,9002970490152766840979),(1725,3837386668332997222436),(1726,936857587298787463),(1727,8191322751502737924134),(1728,122060220588167),(1729,8523395679379461947524),(1730,68916594074382001775976583),(1731,8523726942),(1732,9371702663459204046949),(1733,116560313360519),(1734,9445881521099733713071),(1735,140204444647656),(1736,311992929939422362203423604802),(1737,4021863141561068068946),(1738,12282232967),(1739,631420755293017883389604470946),(1740,9408965512754617835710),(1741,1468220762757849127),(1742,4021840609817492029444),(1743,269901155104287026273338302525),(1744,4021863141561068118101),(1745,311992929976338370547801489474),(1746,463904850171019311),(1747,463906499438460975),(1748,463901001544548359),(1749,468430992672694351),(1750,7674638256168252850309),(1751,3837386691974577709063),(1752,140202431144134),(1753,1148553160413692102),(1754,5172623582532897584992720542728230),(1755,67077457584181),(1756,631423777755100336306609701014),(1757,2040001),(1758,140752589545632),(1759,68010157747887788702957702),(1760,140204444647649),(1761,1035950524204638342),(1762,1121513419298078868),(1763,756685010942066728),(1764,9445881521099197178046),(1765,12148015237),(1766,122601385640006),(1767,13221675141),(1768,9408893446911222489250),(1769,1044961020786016365),(1770,9445777926760882086064),(1771,12684615765),(1772,1107986125593673863),(1773,1108007568553951415),(1774,131404995559591),(1775,99516540919941),(1776,17114800360),(1777,30830486412040401280090116),(1778,122602056810576),(1779,950348591616041092),(1780,16712122597),(1781,1310855),(1782,1187975),(1783,756687759519809576),(1784,17181909221),(1785,67103426624814250410000526),(1786,17614299395585093018868970260237697028),(1787,10738630791),(1788,17114341552),(1789,73753035317174659844440212),(1790,1044942874816946247),(1791,47832447107091),(1792,1148548761762930878),(1793,68916630846258663591673988),(1794,73752887527039391577047172),(1795,9113515823514512384134),(1796,959370086871089300),(1797,9003056068993060610221),(1798,140754200461543),(1799,67075914219597),(1800,136901480038575),(1801,9003074085041173471396),(1802,17114800357),(1803,7859128219301800099880),(1804,10773348927599706152964),(1805,1013427027099844741),(1806,1098999269787607236),(1807,1099004217925476562),(1808,1035925232349929606),(1809,1153051262550024368),(1810,14315123789751604518916),(1811,53332421566496),(1812,50581897322528),(1813,140752589668512),(1814,118209648001171),(1815,1107986124788383891),(1816,1031424932129874068),(1817,136904768659639),(1818,1121517267790217349),(1819,463901001544704022),(1820,8523522113),(1821,16711983319),(1822,1153061707239112879),(1823,6510256195),(1824,117110606307488),(1825,70126147096801536703266948),(1826,1121520017173348560),(1827,292768063391268881),(1828,70126110207823037835837572),(1829,1013430876397756576),(1830,11342708886),(1831,129208120287445),(1832,125908847075476),(1833,8744801651410431770822),(1834,9999671349),(1835,8523579457),(1836,572010484829167681),(1837,123709958095008),(1838,1108007568553951367),(1839,1013431976714576032),(1840,423386197419933718),(1841,105007723020336),(1842,3691421716),(1843,7932955736241568268438),(1844,15369773189),(1845,9076870068535266394319),(1846,1148545463832297679),(1847,981901280825409620),(1848,1648386740299874343),(1849,53330676531248),(1850,53330676531260),(1851,1148555359906676919),(1852,6510092350),(1853,17114521813),(1854,87970997764231),(1855,549493036112338997),(1856,136905708183721),(1857,46733606690866),(1858,5839020054),(1859,1071984270166999255),(1860,9445881514501254799550),(1861,1153061707440578750),(1862,1040432131183288470),(1863,3557179412),(1864,46733606707253),(1865,17114603728),(1866,14832099393),(1867,127557107253381),(1868,136905708183745),(1869,12953239700),(1870,1040449725517054102),(1871,752158319288533062),(1872,1031441423663267900),(1873,140754602696873),(1874,17114341545),(1875,53332622876752),(1876,11342626964),(1877,1153061708313141438),(1878,117110136520868),(1879,123708011348104),(1880,140754602811582),(1881,8523620412),(1882,35738289086496),(1883,1121518367436087431),(1884,571992890830938160),(1885,140750441922748),(1886,1108003719927685270),(1887,9408852905719624155286),(1888,10067542161),(1889,17114800372),(1890,92918800089233),(1891,571992890830938144),(1892,1098995421161300116),(1893,1044928033423761544),(1894,1076417492459208774),(1895,136904768757953),(1896,106114214838407),(1897,125908847075509),(1898,75264266387692935362035880),(1899,1121530463204942039),(1900,9076766473646993891463),(1901,1053966022494265479),(1902,9445804950007913455761),(1903,572010484829003831),(1904,1044953324808372359),(1905,1148524020133838998),(1906,87970863448199),(1907,81917643251765),(1908,144296838723723621971026709771024144056324),(1909,1071984270166909094),(1910,1153061707440644256),(1911,70126183859670450447646854),(1912,127557309071529),(1913,13960249513),(1914,77379812613877415105822880),(1915,35738154827793),(1916,1153045214564843713),(1917,571992890495352854),(1918,819750800968704151),(1919,1121531563521925289),(1920,35737685082148),(1921,999887088542466111),(1922,8264965586775809491040),(1923,16711606453),(1924,16711868597),(1925,125908511531215),(1926,53330676457520),(1927,123155436830816),(1928,9408911461862038323398),(1929,105015239254076),(1930,1108001519562055830),(1931,20272877106370138091793196425368715270),(1932,1148545463832068262),(1933,2576128490155799620174094440783916),(1934,127006345191605),(1935,1148541612991152304),(1936,15089819494550180372486),(1937,53332018757692),(1938,1153045212618539184),(1939,12752183462),(1940,67076383744045),(1941,1098977826827509893),(1942,122060220711095),(1943,1099002018432434381),(1944,8486529194685113376822),(1945,50581092057133),(1946,391858251249369095),(1947,1468229559052197894),(1948,67076383842349),(1949,82473305383048),(1950,572010484829167638),(1951,549493036448129074),(1952,1071986469257355440),(1953,125906229543045),(1954,1121523864859746468),(1955,6973648475517619568776),(1956,105007723020320),(1957,1107986125593845895),(1958,9408965512754617655486),(1959,69826371133527),(1960,10256777048639016419346),(1961,122060220211335),(1962,127008694296791),(1963,69826371084375),(1964,572017629976780822),(1965,33551602663459632861003820),(1966,2576128491667288936085707345477676),(1967,125909249728676),(1968,262463237744553761983627837444),(1969,274853519207743932435632537604),(1970,17614096561584327188230061121174118446),(1971,144295842370696156140246925981062556663840),(1972,628944875140655635248625090734),(1973,1071984268623061157),(1974,2028404386586195586886435954900998),(1975,136905774579814),(1976,1008926177124515936),(1977,262470492037476332790507159556),(1978,2150158271677700505475193753354244),(1979,122105418783588137889505312),(1980,4058752127205888016406),(1981,572013781216305199),(1982,122060220588179),(1983,454892702778335252),(1984,262473817099998114286678687788),(1985,1044931881915957381),(1986,118211661512887),(1987,1144013267573112852),(1988,454896551270432813),(1989,8560329705974398263431),(1990,119687567288493311217205314),(1991,1648378493358686257),(1992,616564868735153834017265303702),(1993,50583239622709),(1994,5704745013),(1995,5172633493308538258687149508755618),(1996,14765695109),(1997,990909029970133125),(1998,74357719596934552016576681),(1999,1153061708111814846),(2000,4362584112),(2001,9076856534643082838070),(2002,1058452028123439230),(2003,129204898422916),(2004,129204764188806),(2005,9076870067985376362662),(2006,74357719614951701184036964),(2007,73753182900152593737392292),(2008,117111143178419),(2009,1108014716520554631),(2010,262474119257666047147430658054),(2011,9999933525),(2012,8671010155570966896800),(2013,129204764188759),(2014,1058445972151377942),(2015,3837386668332997222408),(2016,129208187396309),(2017,16711983297),(2018,8191336262859966857351),(2019,10738630803),(2020,69823350890544),(2021,1058463020420743300),(2022,31435871794153345201340457),(2023,74357424264358147099312296),(2024,8412674679793054531752),(2025,572008833883758630),(2026,71032915298020152785035319),(2027,981886985496125589),(2028,117108727005331),(2029,628940642682630724100044357767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac1d981691f71 0x181c30486ed1276 0xa4c32a86531faa 0x3ee606688cf11d2) (w 0xa4c7eac3450759 0x1cfa7eec0cd119e 0xd8c1b5893b0dda 0x22827efc6530cae)) (q (w 0x233c7ef8fb91fba 0x3ee6474862b019a 0x312a7eec9fd0a31 0x23a47dc88b90c56) (w 0x24ec1b589cc9f73 0x297c49d49cd8dda 0x194c37a8f9c94bf 0x2c043044f9d8caa))) (q (q (w 0x3c4452f4b018ca6 0x22e458081cb043a 0x233c32a86531f3a 0x3ee42b088e9019a) (w 0x2c060778fca94bf 0x25d407b89030256 0x244420085611cc2 0x104420a81cb0436)) (q (w 0x18a462588b91f72 0x181a7cec8e914be 0x244445c8f9d139a 0x100431484111896) (w 0x23a47dc856114be 0x33446786550ca6 0x2736084896c91d3 0x5ac4174a5f8112)))) (q (q (q (w 0xa4c1b583b30582 0xeca7cec0cd119e 0x334467829302d6 0xd8c7934b839706) (w 0x3e7445c8b831f73 0x3341a688ce9707 0xf8c34e842e9f3b 0x1cec11481990bae)) (q (w 0x143420085610112 0x16f430986530a1e 0x13fa7e5c8e9125e 0x3ab40788199176a) (w 0x132c56f89030a72 0x3e742de86c71f96 0x266c30983630d92 0x2e0c49d86ef1222))) (q (q (w 0x2ed6474892f0d72 0x5a45da80f71c99 0x233c1498f9d076a 0x233c1498fa1019a) (w 0x16747c04bb5819a 0x1adc20185250ae6 0x1d74269850f0a1a 0x16f4475830b03b6)) (q (w 0x191c3cb87e30f36 0x3ec1828ee89f97 0xd940d381a91f96 0xeb41da82e705d2) (w 0x369c14988eb0c8e 0x233c474892f0592 0x233c1a28fcb819a 0x6647804fe1819a))))) (q (q (q (q (w 0xb247f089270bc2 0x244445c8bb51142 0x2e0c49d86ef0de2 0x233c32a86510d72) (w 0xb247d14b83819a 0x2ed60cc82e7058e 0x1b7c7d1cf951205 0xeb41b18bb50bc2)) (q (w 0xa4c32a8651068a 0x2ed606688cf1706 0x3f860668345119d 0x3f8e1b58d991275) (w 0x194c32b8f271172 0x3c9c45c4fe586c6 0x3f847f283ac9fcf 0x3344678b830526))) (q (q (w 0x233c1b58fe69fcb 0x1cda7f4c363019a 0x3fa449d8feb8e8e 0x3f54329865706c6) (w 0x3fb606688cf0526 0x233c1498c850765 0x3fb67f6891d019a 0x3fa47f08fcb1fcd)) (q (w 0x3f944888fed06c6 0x2ed65c18bb5124e 0x3f2e08081b50f69 0xa4c7f2c16f0769) (w 0x161c48e80cd119e 0x2e0c32986570e7e 0x33446782931cc6 0x33478988ce9cc7)))) (q (q (q (w 0x3f9e16a83129e27 0x24ec7898eb91172 0x33446782931cc6 0x2e0e5da88a11706) (w 0x266e49386e11335 0x2e0a5dac5090619 0xd8c7f14b839f3a 0x1752731c6530cae)) (q (w 0x24ea12ac25504b2 0x398e731836b0dde 0x3c4e3098fc1124d 0x194c32b86ef1041) (w 0x22841b18fd49043 0x194c32b8ab10e6e 0x33446786e50526 0x3e765c189370e82))) (q (q (w 0xc427f1c39b1e4d 0x1d3448e4fe9823a 0x3f567ea88a09fdb 0x92412080f1185d) (w 0x2c5436486db019a 0x26d445c836b1faa 0x33446782930db6 0x3fbe1a38eb89fab)) (q (w 0x1b047f8c109062d 0x22827f9c6eb136a 0x233c14986dd1fde 0xa4c7f74ff5819a) (w 0x3fcc45c893b119e 0x3345c189371f3a 0x3fe61ae82f69fef 0x9241208bbb185d)))))) (q (q (q (q (q (w 0x3fdc45084cb019a 0x1c0436486e91222 0x240c7f988b91fea 0x24ec5c189371faa) (w 0x1b041894b839f3a 0x3e7630a8fcc985f 0x24427e6c0870865 0x1d34374891d14c2)) (q (w 0x33446787030e02 0x3e7445086dd14c3 0x24bc0ea8293124e 0x29827eac88711d2) (w 0x24bc0ea8fd50db2 0x22e2530c88711d2 0x29865c18a611fe6 0x34e41b183111171))) (q (q (w 0x3f5606688cf0632 0x15847f9ce950b61 0x233c0b984c71faa 0x91412080cd058a) (w 0x7546508a3e9fab 0x135c37b89929feb 0x10243b287ca9fef 0xb4428484871ff7)) (q (w 0xc3439780490052 0x3efc51f8ff5041a 0x1c240ea836b1a72 0x35cc1ed4ffd8c2e) (w 0x35ae2158d6b16ba 0x3b027ffc5811ef9 0x9041628041023a 0x24dc7fe88b9048a)))) (q (q (q (w 0x233c474892f110e 0x1ed44758293019a 0x3ffc3da8a8b0826 0x22e44338d6b0826) (w 0x90416284c71ffa 0x298449b891d048a 0x23a44978b83110e 0x23ac14980cd119e)) (q (w 0x35ae043842e9517 0x23a4229841d1f99 0x400655c88a09fff 0x2a2c7ff81191fa9) (w 0x24742638ffd1172 0x904162829311d6 0x24bc5c18887048a 0x233c530893711d2))) (q (q (w 0x134c6294a8b819a 0x23ac3238a5510c6 0x46450b88b89fab 0x1cc04d806701ee) (w 0x2fac337879a80e7 0x1ed405d8c530eba 0x3f542008073080e 0x16f42eb819f034a)) (q (w 0x191c7e083f5124e 0x91412082c511d6 0x221c30b8569198e 0x24dc5c188e9125e) (w 0x3344678a8b14c2 0x3964481407387c6 0x3344678a8b00e6 0xb142628d6a80e7))))) (q (q (q (q (w 0x3345c182450482 0x37ca039c91100e6 0x6404d894506c6 0x100420e806314aa) (w 0x24442cb856900e6 0xb1422b84530492 0x2e0c39382450482 0x2a2c2cc80cd11d2)) (q (w 0x298c5648e6680e7 0xa4c0b783b306c6 0x22e408e80cd119e 0x24bc44386171fea) (w 0x233c530893711d2 0x1cc0668b831516 0x1cc2008fcc80e7 0x91412082c5098a))) (q (q (w 0x1de2039c0cd1706 0x3dc18d47798eb6 0x1d1c34f4a1786c6 0x194432984c714c3) (w 0xa4c7318e729517 0x1ba564c0cd119e 0x3ec5ba47698ed2 0x37fc3b48b75880e)) (q (w 0x2944758ac91222 0x29601488e9125e 0x294564cfe31171 0x185c149820d0422) (w 0x2474474892f110e 0xb14039893b1516 0x33412282411706 0x35ac0ea8ac89ad7)))) (q (q (q (w 0x24ec44388e9125e 0x1cd2564cb8300e6 0x194c32b86e51bca 0x1b944bd89030a8e) (w 0x19443a0869f0946 0x247456489370ca6 0xb14039893b1516 0x33412282411706)) (q (w 0x3efc052820c80e7 0x1bc4052c8b903aa 0x91412082c50526 0x3340fe88e9125e) (w 0x1cdc1cd80a492f7 0x9040fe82c512f6 0xa4c12286530cae 0x1844474892f019a))) (q (q (w 0x190c03940a580e6 0x1cc34c80a5110e 0x25ee2a0871c814b 0xd8c7f54a8b8e16) (w 0x2e0e34c80729593 0x2d8e378839b16c5 0x32860ea8ca1060d 0x2e0c039869b1415)) (q (w 0x145a039c0a5123a 0x1b2417b40a58216 0x15847e9469b8d72 0x2e0e37b8fdc9417) (w 0x35ae17480d5145d 0x33446782931f41 0x42418883631bcb 0x3f0606d89a49be7))))))) (q (q (q (q (q (q (w 0x37cc45c836b1bc9 0x33446780731276 0x3fd45da8fd280e7 0x249a5dac1d506d6) (w 0x379617381a30c6a 0x4b4100811103f5 0x3f56032841c9be7 0x7da410c7471041)) (q (w 0x2ce210dc0590436 0x2ce60fb81f500ca 0x178276cc0651db1 0x1954328821d042a) (w 0x3ff636f8fdd80e6 0xfcc4938c7b2001 0x7d410d842d07c6 0x4412082c5098a))) (q (q (w 0x1cc12281f700ca 0x23a44978887019a 0x218c2008c3683eb 0x1cc122821b0396) (w 0x3ff449388e9125e 0x1e844064fff83ea 0x95413e86752003 0x5c41da83b3063a)) (q (w 0x16f41498647105e 0x24744318beb090e 0x3c4c06688cf1ffe 0x7d47fe8927043a) (w 0x1cc0e588e9125e 0xec27ffc1f50582 0x11a43958b730676 0x16ac2d482570a42)))) (q (q (q (w 0xf8c25185d70ba6 0x23ac0b884310866 0x16f4122821b0526 0xb0441788630802) (w 0x3c4c06688cf17d6 0x249c03981cb043a 0x23a44978fff1ffa 0x30dc48e45d383ea)) (q (w 0x249c43184010ba6 0x86c0e581f51ffa 0x23a4497824500e6 0xb146c281f683eb) (w 0x17144318401186e 0x24bc066844d0482 0x23a4039821b0396 0x113626081f5048a))) (q (q (w 0x266c27680e11141 0x1942fc81f70d62 0x2ddc21983e30802 0x130422689270c6a) (w 0x914039821b0396 0x7d448188e9125e 0x87410a85e2889b 0x45c4e183ac8ba7)) (q (w 0x7ec20e87b5068e 0x275435c86c100ca 0x266c7ee88a1186e 0x185c3098887124e) (w 0xa4c229844d0c22 0x24bc12280730436 0x247406688cf11d2 0x270e0cc82e6889b))))) (q (q (q (q (w 0x32ac2fc84050f75 0x36c23286ab0e16 0x3c8c3908725005e 0x23ac32383471612) (w 0x23a449780730396 0x151c06688cf0b8a 0x101622681f51206 0x1b844438a5b0bc1)) (q (w 0xa4c32a86511336 0x296e2e280730396 0x18d452d84051141 0xf8c1a38f22880b) (w 0x221c4cd85d31142 0x171431a84050c2e 0x23a449780730ca2 0x233c22681f51206))) (q (q (w 0x32141da4405819a 0x233c22682931fc2 0xa4c5468887019a 0x249c30980730396) (w 0x174e474892f080a 0x7d4122821b1859 0x101449388630802 0x8740e588e9125e)) (q (w 0x8542e988a105ea 0xcd47f245d380e6 0x233c22682930ba6 0x5bc46745d3819a) (w 0x1cac2d2499b819a 0x1e844068c710cea 0xed41d9827d063a 0x221c106819f1336)))) (q (q (q (w 0xa4c47586470ba6 0x2fac24381f51206 0x233c226861310c6 0x24bc2028927019a) (w 0x7d603981cb11d2 0x9040fd835d1649 0x23a40668249048a 0x1cc0fa8937042a)) (q (w 0x33454e88ce880b 0x334467816f066a 0x7d43818936889b 0x24dc3a68073043a) (w 0x2a6445c45d383ea 0x334467840503ce 0x113436e82f7058e 0x1cc10a85d3123a))) (q (q (w 0x2ac456e81f5126e 0x174c48e844d0d36 0x24dc039821d042a 0xa4c531421583ea) (w 0x802202c0cd119e 0xc040fd840502d2 0x228403988e9048a 0x3edc0974405842a)) (q (w 0x914474821b1222 0x22e43758b151206 0x24dc039821d080a 0x5a46f9816903ea) (w 0x1cc12288e90436 0x2c1c1b183b0889b 0x26d41a3844d0526 0x101445c8073043a)))))) (q (q (q (q (q (w 0x85445081f5126e 0x22e408480cd119e 0x37b416241f5880a 0x9140fa824103ee) (w 0x1ce06688e900e6 0x1a82066c7090e3d 0x7d603986510ca6 0x7d210ac6e90e01)) (q (w 0x1d040fa421d8e9e 0x38cc69c88b8858b 0x24442b4821d119e 0xb1449d86dd042a) (w 0x10147538902880b 0x194c03986a30946 0x85448885690ca2 0x1016162893b0dba))) (q (q (w 0x15a469c89b51171 0x87446782151222 0x240a10ac2c51276 0xd1c10a86db152e) (w 0xb1449d821d119e 0x7d47f684051142 0x8560d182e683eb 0x377c3da807116ad)) (q (w 0x7d2038c17f1c5a 0xd7c1e341f58c7e 0x87603982490482 0xf143cf83631a8d) (w 0x1682162c335067e 0x132c274435f8ad2 0x11362ad84f6880b 0x179a2e9c3870799)))) (q (q (q (w 0x2adc48848e98332 0x296e19a8eb29337 0x166c29e8b730e59 0xb2c173459b8e12) (w 0x15ac336872c953b 0x2c963778d9895bb 0x84a5abc7610ff5 0x175a642c19f0536)) (q (w 0x218a6a3c1a507ce 0x1e926c2c1d7080e 0x9e43d047a58eb6 0x3a9e72789269be7) (w 0x1d727eec4c30b61 0x3faa7f0c79b03a6 0x7544974feb8736 0x1c2c290871c9fdb))) (q (q (w 0x194c32b8fea9ffb 0x195c5514feb8de2 0x2a8e49d86f10ca6 0x15a449d86f115e5) (w 0x23ac3238da295e7 0x12142458b489fff 0x15847ef8fff125e 0xdb41b3879e9693)) (q (w 0x36547d481289fff 0x40160b583aea007 0x400e08481772005 0x84407d80290eb9) (w 0x9e41868dff041a 0x1e9c40286731f1e 0x401e47586470fa2 0x28a804c4cb1c1d))))) (q (q (q (q (w 0x3c40938055010e 0x91453d8453048a 0x947b1405582ee 0x1ed416881cd03a6) (w 0x4040838309061a 0x4024481805501ee 0x1c9c4758bb5200e 0x1c24397848b0ac2)) (q (w 0x22e41b58d390ada 0x28a02ac8cf2006 0x914762812500ea 0x29ec0b08fd708a6) (w 0x914124839f08ae 0x1fc0da82229ec7 0x41c18687b50396 0x221c7b180f70202))) (q (q (w 0x1c9c039817700aa 0x22e469c856106d6 0x360a02ac8cf2006 0x28c497812700f6) (w 0x10047ed8ff51f52 0x29ec7b18517110e 0x914433810b02ee 0x34e42b0872708a6)) (q (w 0x244446790031172 0xcd417a405580aa 0x1d4c26086a488a7 0x15403986510ca6) (w 0x6840cd8c5280ab 0x23ac32382130422 0x3d8e0748fa294f7 0x24bc7d1c6f50635)))) (q (q (q (w 0xd9c1088a7b0396 0x20ba53dc3ad06c6 0x1a453d82a11d82 0x2ec16e8f63024e) (w 0x5dc08483470f6a 0x29ee44380551142 0x191c177819b11c5 0xdb40a188e391d6)) (q (w 0x3f5e02383b5075a 0x238a01cc03909f1 0x3540238fd7192a 0x221c5ce812914f6) (w 0x4240bb8a3b0e12 0x233c02a88a1068e 0x3d8c3da48e3923a 0x4b45ce812900ea))) (q (q (w 0xd1c084817711c6 0x247402a88a1119e 0x28a40a183ae91c7 0x28ec47188b906d6) (w 0x15445088cf068e 0x1afc4c948e3923a 0xe1c3a9821c94f7 0xdbc1db421d80aa)) (q (w 0x3cd43b185e90fbe 0x191c26580db0d6e 0x68c01682c911d6 0x17a472889028bd3) (w 0x14e438481a3124e 0x1fc3da45e981aa 0x3a6c6fb812f0202 0x35412b85e9110e)))))))) (q (q (q (q (q (q (q (w 0x1c84514871f05ce 0x228416487090306 0xd4c10e88b900aa 0x397a10ec0551142) (w 0xd4c0c187210a72 0x1c2410e89110b02 0x247402a88a111c6 0x1d1c2638b6080ab)) (q (w 0x8440fb82a1105e 0x1944122806900b2 0x87644381cb00e6 0x24bc11084270c0d) (w 0x21c41782a11f7e 0x92443386530482 0x24ba110c0690caa 0x1bb415082419f7e))) (q (q (w 0x8740438221105e 0x221c45c88cf00d2 0x8765378fbb12fe 0xc3c186860f1fd9) (w 0x194c32b873f06c6 0x88607b88870caa 0x341480485411691 0xc2c1b283690d5e)) (q (w 0x7542038dff061a 0x100411086ed125e 0x132c4a08af90ac2 0x15449d88eb0c8e) (w 0x181a110c0f7110e 0x1954329830f8c52 0x754564830c884f 0x194c32b8427125e)))) (q (q (q (w 0xd34528442781ee 0x24bc29c81d50616 0x109c36386ed09f6 0x88448186e31dfa) (w 0x914443821d01ee 0x29bc45c88cf1f76 0x2c9c48e80551276 0x87648e8fbb02ee)) (q (w 0x1cc10e874b1389 0x87602a893b123a 0x8863a5838f1f3d 0x1a92213c089186d) (w 0xa844178747098e 0x17a603986510ca6 0xeb40348fdf0481 0x233c44385e9025e))) (q (q (w 0x228445c8a2901aa 0x1d1c32186a08483 0x90403986510ca6 0x233c1a381770b0e) (w 0x24ec10e8feb1142 0x2474110891d00aa 0x244210ec0551276 0x15449d821d1042)) (q (w 0x194c7a04055923a 0x184448e80730ca2 0x5c4417405580aa 0x15425184c50b52) (w 0x1542cc8754843b 0x1a92110c3a103ea 0x19443298221043a 0x15449d856900e6))))) (q (q (q (q (w 0xc6452d82b88443 0x233c0ba805500e6 0x15449d85690442 0x90610e86a28443) (w 0x298a2f4c16915d9 0x1aac2fb48218542 0x194c321824091c7 0xc52120c0730ca2)) (q (w 0x1740fb86f512d6 0x4240b281610622 0x5d422b8245070e 0x147278ba6923b) (w 0xb40d1819b124e 0x23ac3238a2905ce 0x7546ff496b8592 0x66c564c92f000a))) (q (q (w 0xb9c4b5802d0346 0xb2447586471452 0x255c01789a492d7 0x31ec17382ef059a) (w 0x24bc4938d850346 0x87435186290c6a 0x1cc47586510ca6 0x24dc02a8af30602)) (q (w 0x2284443834703ea 0x904467822114de 0x1d2402a8af3119e 0x2a8e11087271546) (w 0x32ba5a4c16f0b55 0x1cc3288653043a 0x2e9e1f4805496c3 0x1c9401482571ec1)))) (q (q (q (w 0xe9c2ce8fbf041a 0xd9402a88eb0c8e 0x3f7c49781d506d2 0x11843924c7b8ac2) (w 0x3ddc3e6854b0b56 0x7545ba8dff18f6 0x159c2b18fdf125e 0x23ac3238ba70ac2)) (q (w 0x2e9e02a8aa31172 0x2e9c63dce7500a9 0x194c6654ba7910e 0x2e9a657c0730ca2) (w 0x18ac0fd4ba7869a 0x1ed40da822d0446 0x5bc02a4ccb820e 0x3b140808cca9a0b))) (q (q (w 0x332e0398245010a 0x26ea5a5c54b1695 0xebc139829f06ca 0x22e44758647076a) (w 0xa6468d4e4f9546 0x393c19d834b0f42 0x159c2b18b4b088a 0x3414665882f0482)) (q (w 0x191c4678ba71f76 0x2a8c45c805511d6 0x1cc6fc4ba79142 0x2e9e1108ba71997) (w 0xeb41b2836912d5 0x25ae5d38aa31172 0x398468dc0fb0eb9 0xd943cd4e4f9bfe)))))) (q (q (q (q (q (w 0xa540ff8e4f14ee 0xb9c4b581a10336 0x22e416488eb0c8e 0x233c1a28ba71546) (w 0x37924b5cba7110e 0x1d241e586a1066a 0x1cc328865302ea 0x22e45d388870592)) (q (w 0x2b221e5c2211546 0x191c1b283691fbe 0x7fc53b4ac991d6 0x68c0cd8ac9075a) (w 0xd1c16482e70342 0xf2c467896b0ac2 0x2e9c55188b9110e 0x233a120c2410797))) (q (q (w 0x90611082411996 0x6aa4b5c1db16e9 0x1e6c2a587891f02 0x15447586471376) (w 0x3ccc2ce83b49593 0xd941b48ac9049e 0xa8a564c0550592 0x5c407d80f90f4a)) (q (w 0x29dc1848271049e 0xb456483ad075e 0xb2447582e905ce 0x7f45d38aa31172) (w 0x9042b185670796 0x233c1a38055119e 0x9f42fb42a3974e 0xe3c70043cb84ee)))) (q (q (q (w 0x88412085610546 0xd8c63d42218ca6 0x244437b811105fe 0xb1c67c42418442) (w 0x1e96173820d0547 0x1a82551c0ef0255 0x1cc32886530eaa 0x18d402a859903ea)) (q (w 0x90445081a3124e 0x12a2564c8cf110e 0x33542d4894b0fba 0x1abc1d382a11a16) (w 0x331c56482e70f4a 0x1bdc08886471276 0x1541b182211222 0x221c46782411142))) (q (q (w 0x1bdc32986571b32 0x191e1b182211222 0x3543d2c07f0255 0xb740f382e90f6a) (w 0x2b2618a8311058e 0x244437b81110c8e 0xd8c12088a10442 0x195c6cc4647919e)) (q (w 0x2ba46b54ba78ca6 0x4445d38ccb9276 0x5a411089110dee 0x1541d78171105e) (w 0x233c12088a10c8e 0x2e9c1cd8cca974f 0xebc0b48171105e 0x884488811100aa))))) (q (q (q (q (w 0x191c46782411142 0x191e592893a8483 0x8844888e6318f5 0x90646782411172) (w 0xeb453b81ff05cd 0x3c3be41ff8592 0x2f4016877d9ea2 0x140453b82e7009e)) (q (w 0x146a592c2c91452 0x249c2f385e10842 0x194417381990346 0x1b0411089110caa) (w 0x33a418a88a1058e 0x244408886f71f0a 0x1525d3c8870442 0x151c4814c7b82da))) (q (q (w 0x332e2d28539087a 0x191a63dc05518f6 0x20bc0bf83c514b6 0x1cc329865718f6) (w 0x884488864780aa 0x28bc0b6882e98f7 0x335606a816900aa 0x1d2449d836f0b35)) (q (w 0x1a8c30f86a5125e 0x1cc47586510ca6 0x16a44a584a300aa 0x249c02a8cd50b4a) (w 0x42c17381a30336 0x31ec45082c91452 0x9041b18ba71172 0x166e44382211222)))) (q (q (q (w 0x88448883630c8d 0x1bdc56445a98482 0x88448883630222 0x191e2d488a10b36) (w 0x88a564c0d51d51 0xc2c3da81cb00fe 0x1cc07b810f020a 0x28a417381991592)) (q (w 0x244432388b90592 0x16a4450859b0442 0x249c20088628b37 0x7d449b863d0a36) (w 0x191e0b68aec8b53 0x20bc74d80f11206 0x884488805500e2 0x2444085824100e3))) (q (q (w 0x1bcc7d647b58442 0xb9c0e5892f0346 0x194c1648a77076e 0x31ee11089110caa) (w 0x2e9c1c483191275 0x166c1208c7b1172 0x2e9e3da88a1110e 0xb1c5748fa50629)) (q (w 0x1fc2d4822c98f7 0x79c0f489d3125e 0x1cc1888f850396 0xbb40cc83870dee) (w 0x16a637b8c7b1592 0x23ac2d48b251171 0x22842cd82211222 0x9061208ba70f6a))))))) (q (q (q (q (q (q (w 0x90407b81111f79 0x22842cd82211222 0x341457642418f6a 0x166e02a80f11206) (w 0x75449786f318b5 0x16a632a86530396 0x5a40b88a2f105d 0x166c02a8ccb00aa)) (q (w 0x42c11089111142 0x9022cdc2211222 0x1c4467859b068a 0x1c611089110216) (w 0x1c445083530481 0x36045c0851880e3 0x1c42b08867195e 0x20bc11089110dee))) (q (q (w 0xd8c68283b30542 0x88448886f705fe 0x17e44974241910e 0xc1c20084110d66) (w 0x88448885a90a2e 0x398c2cdc0710ac2 0x244445082411172 0x90646788870442)) (q (w 0x2a4a2d4c1711c8d 0x9043dace830d6a 0x266a120c055119e 0x195c64848678442) (w 0x158411089110ca6 0x5d41e2465780e2 0x1cc32b893b1bae 0x195c1b1859a8caf)))) (q (q (q (w 0x90444388671172 0x195e2b0891c8b37 0x228432b8b1f1171 0x90603882410b36) (w 0x29f445c8ff5119d 0x100411089110ac2 0x166e038893b125e 0x1ae427e8423024d)) (q (w 0x1464379859b02ea 0x135c4ad88870a2e 0x24442b082411206 0x57a32bc0710442) (w 0x3a4580813b00be 0x1bcc2cd81750cae 0x135c28b851912b6 0x92444382411206))) (q (q (w 0x1584110891108ae 0x104c216424180e2 0x3ea4278807507c6 0x3aa4110891101aa) (w 0x5bc12085ab0946 0x166e02a8549119e 0x233c2cd87b51141 0x72c53b459b80aa)) (q (w 0x3934120465786c6 0x39322cdc59b02ea 0x2c04754486782ea 0x3f141c5839e91d7) (w 0x145c4ad88eb00ea 0x166c48184d714fa 0x115c12482450482 0x1c42b082211222))))) (q (q (q (q (w 0x1c611089110216 0x15845798fdf1171 0x5c415083b3043a 0x32bc743882f1222) (w 0x221c30b892f0d46 0x1cc32a86510ca6 0x7d449b80710c22 0x1bb47d9421d80aa)) (q (w 0x2b0a110c0710c22 0x1944329816f0a92 0x154038861100e6 0x916071875c8483) (w 0x1d2449d854706bd 0x194c35186a10946 0x1c430880730ca2 0x233c488824980aa))) (q (q (w 0x3a1c497439f8482 0x24dc32a86530c2e 0x115e038861103ea 0xe7c22b8867110d) (w 0x233a120c241119e 0x3f2a10ec21d0492 0x1cc115822d00c2 0x87412080710c22)) (q (w 0x6e430989268493 0x24dc6258fa7125e 0xe7e038861103ea 0x22841cf8afd1171) (w 0x8ac11681cb0492 0x3dc038861100e6 0x874044821d0482 0x8740858910843b)))) (q (q (q (w 0x1864753421d8482 0x8744818f13125e 0x1c430881f5126e 0x107c58084f88483) (w 0x16ac78882210a72 0x20bc2b481711276 0x1a8c6578b610946 0x1cc32a86510ca6)) (q (w 0x8744818f13125e 0x24dc02a80710c22 0x2c9a02ac91103ea 0x1cc5068b0102ea) (w 0x7d449b8f13125e 0x15446780710c22 0x8744818241110e 0x240c789892f1d0e))) (q (q (w 0x24dc0388611043a 0x156329865503ea 0x102c02680530421 0x1ce018821280e3) (w 0x7d61d981410759 0x143a10ec4850a1d 0x14846924221880e 0x9063df844507d6)) (q (w 0x142c124c4871b0d 0x26c20e439f8ade 0x107e21780b70936 0x222a22bcf370a15) (w 0x3e3c67a449b8e8e 0x166e3cd8fff0ade 0x16aa328c5411a0d 0x197438f445f88be)))))) (q (q (q (q (q (w 0x37fc3258f728ca7 0x83a32ac1d5188a 0x344449c47bf80a6 0xde2417c865116e) (w 0x8c43cc48678f56 0x1c3438f4887835a 0x22e622e85aa9143 0x378a467c36b0e5d)) (q (w 0xdac5da830d03a6 0x132c28784851d0a 0x3efc70c820e91d7 0x1d8c6f1878b03aa) (w 0x83c70c82109207 0x24760158caa9223 0x24ca493c98d1149 0x24be18b86f50de2))) (q (q (w 0x193c49bcdb71199 0xd14177493b8c92 0x1e624e9c1a31337 0x40242224a0d8ec6) (w 0x2b0e2b6856f0e12 0x69e1a181a705dd 0x9f422287b306e5 0x102c3e4880a9593)) (q (w 0x194e1a586529017 0x2482579c19f0419 0x10aa580c8b114de 0x2d863148b258982) (w 0x1e7a5c0c6290855 0x1f243ef4ba7859e 0x316e0d6820c9897 0xfaa63dc33b1141)))) (q (q (q (w 0x1e6a657c78b0f7a 0xc07e4af395e6 0x1dbc63887bb0efe 0x1ca001c53b08c6) (w 0xe2418a40738056 0x33560f8860a9997 0xdfc1c281930495 0x33d602a8315062e)) (q (w 0x269266fc02719bd 0xb41094cf981be 0xb545024d05804e 0x2f43b78cf89ad7) (w 0x132c285805119f3 0x193435b4d999282 0x18a478c4de58c9e 0x393e14b879a9c03))) (q (q (w 0xbba72fc6491559 0x3f02730c19b0686 0x2692731c76f01c6 0x18d421549a58ede) (w 0x2b43b44e858982 0x1c4418e8730815b 0x19dc2e08f109d4f 0x1bc46654efd8c3e)) (q (w 0x3c4e3e687de9997 0x1f4278cc6f10635 0x393a7a0c54f0a82 0x1da41074e4f853a) (w 0x1d743cd8e4f04e2 0xcfc54e4f638ede 0x3e06578881a953b 0x3e7e38683410e45))))) (q (q (q (q (w 0x3e964638b611195 0x832056c0ad0421 0x3e9e3b78c531ec6 0x1444d2c0bd1349) (w 0x36645a14fa98a16 0x2b63b780ac9b33 0x3eb610681cd0f35 0x13ac27684631955)) (q (w 0x38c0d089ae9f67 0x132c6318fb29f77 0x11943924fb39f76 0x1d747a08df509d2) (w 0x1dbc0708fb29e83 0x1ada7d9c0fb01f2 0x1c8a192c307064a 0x83438585d1027e))) (q (q (w 0x142c6f181d50caa 0x7347cf879a8cab 0x84c108819f0ba2 0x3ef40348a009f7b) (w 0x195422084031f4a 0x354285840101ee 0x250407d80f90eba 0x13a41f18bf70ede)) (q (w 0x522220c4cb0aa2 0xb3c18f83070646 0x7543b480a91c9e 0x10dc2338de31206) (w 0x1dbc3ae84e71956 0x1944385813e8153 0x316a09fc5510996 0x1c47a081d506aa)))) (q (q (q (w 0x321c65580a9086e 0x3ecc5a1855109d2 0x1d943e584cb0a16 0x1dbc07c87630f16) (w 0x2a66cc894101f6 0xc141b4836515e5 0x321c3ae844103ea 0x3e43b780fb0aa2)) (q (w 0x2b5c18343239282 0x73413985d10883 0x393c68582a51ec6 0x321c64783231952) (w 0x1d8c054855109d2 0x3ec07c876f0eba 0x36644a084cb1686 0x2c4c054cb4301be))) (q (q (w 0x119e2a480a88647 0x1956028802f1349 0x240c2d1816d0ed1 0x1dbc655843708ba) (w 0x142c01780510caa 0x132c4a080bd09d2 0x119c1918b430152 0x119e79b85a08647)) (q (w 0x16841f3813f1ee9 0x151c5e28c8709d2 0x250405e850b00a2 0xc8c054876f0996) (w 0x1740fb40a99686 0x1b3c33f86771e32 0x59437887390e76 0x1efa09fc1090736))))))))) (q (q (q (q (q (q (q (q (w 0x1241074323809a 0xc8e191850f009e 0xc4a2d1c03b1635 0x84232ac1950326) (w 0x19dc6e447bf80d2 0x280623286609207 0x19dc7d54af38e4a 0x1ce258dc6ed0b82)) (q (w 0x1ff262dc6f10712 0x1f4e35b86610fa6 0x17ea6ccc74918b5 0x1e2c4434de383aa) (w 0x393e0868812910f 0x24427a0c2a11ded 0x143c024804f195e 0x1eec7bac001090a))) (q (q (w 0x17470340018002 0x3e963b787ba9c0f 0x6641914fab805e 0x249405f8a0d165a) (w 0x3543b782371bca 0x3ece08488e0846f 0x24e27deca6f11a5 0x3f0649689251636)) (q (w 0x317a7e2c61f0bbd 0xac1074c5f81f2 0x3f2e6ff87650062 0x226c4528b1b1139) (w 0x60c5af83c89faf 0x1344884b5f80aa 0x143a7efc1d31fb7 0x1d6c07d81d31fb6)))) (q (q (q (w 0x7542054fdb8f0e 0x1edc7ef8fcb0f82 0x110c12083eb0f1a 0x294c39d42418876) (w 0x378c2fc866b0d66 0x317c47547c183aa 0x193c39748eb86d6 0xa5414d8f8f0b36)) (q (w 0x3ec3ae876303ea 0xbc7ed880511d6 0x317c2b7876f0996 0x15ca2cdcbb506d6) (w 0x17047e248eb8482 0xe0e02a83829f8b 0x2842125c0550495 0x1541c04a1180aa))) (q (q (w 0x205e02a88168703 0x2cc2543c055150d 0x1545524b3180aa 0x2e3602a8b8c954b) (w 0x2e224c0c0551301 0x1544ef4b8980aa 0x279e02a89e693bf 0x301a5b2c05516c9)) (q (w 0x1545fa4c0780aa 0x30ce02a8c3297eb 0x5a1c9c0550725 0x15400e401780aa) (w 0x8602a8020803b 0x2ff2615c0551855 0x1546934bfd80aa 0x365e02a8d969a4f))))) (q (q (q (q (w 0x2ea2148c0550521 0x1540064ba980aa 0x374602a8dd0801b 0x27d267dc05519f5) (w 0x1540bc49f580aa 0x3b5602a8ed482f3 0x3b6a153c055054d 0x1544ca4edb80aa)) (q (w 0x3e4602a8f90932b 0x2b2a7cbc0551f2d 0x1545474acb80aa 0xc96167832480ab) (w 0xc1a547ccbf0d6d 0x17e433a86b304fa 0x111265fc1d51bc6 0x1dbc3b2816f1172))) (q (q (w 0x2a3c62f48b9805e 0x3f2c3b281cd017e 0x16aa3d9c7b3005e 0x117423287250282) (w 0x158c2b38c871f56 0x6b2547c4e70152 0x2a3c4d04fcb84ae 0x40c7274a8f8996)) (q (w 0x16fc44386b69c9f 0xbc1f587b70f7a 0x3eaa004c3230012 0x3dd4004864f0a4a) (w 0x265a280a90996 0x2fc3db85bf0d6d 0x3eac2928df507d6 0xbc3b780a90996)))) (q (q (q (w 0x8dc45b45bf8012 0x269410e4237913e 0x8dc05480090b7e 0x262658b45005e) (w 0x13c10ec0491221 0xc8c70c80710a1e 0x2694205850e8b7f 0x1f943c387c70b7e)) (q (w 0x119455685730fc6 0x132c00484370876 0xbc2738b450152 0x21bc58d885e8013) (w 0x223dec19310b6 0x262658bab151e 0x3ec00082410a1d 0x1dbc5a280a90996))) (q (q (w 0x194412c86608483 0x111405485250e3a 0x1dbc12087651002 0x9047ba8caa8483) (w 0x1dbc5a284cb01b2 0xbc27380090152 0x1eca120c4e7190e 0x1e1c1ec87c70b7e)) (q (w 0x15cc3f187e50fd6 0x10ec2328aad005e 0x2a42658241086e 0x24547876f168a) (w 0x2c6c48c400989ce 0xb1c3708a748483 0x227c6f289250e46 0x2eaa2dfc6490c9e)))))) (q (q (q (q (q (w 0x3222004c4cb0012 0xa4c10647b38e1a 0xbd41e287e58332 0x221e7de88a68fd7) (w 0xdec3f583350ca1 0x75c65547eb82ea 0x1dbc0548da30fd6 0x13a406f80d901aa)) (q (w 0x143a3f5c4cb0aa2 0x1d6c20381d7043a 0x10ec3f5421d8f0e 0x8743f180a90ae6) (w 0x2d143b780d901be 0x2694287421d8996 0x1e1e21b84851eea 0x2a3c004821d110d))) (q (q (w 0x37c2a884e90f0e 0x87626580a9168a 0x27a4452874b027d 0x87444c888d111e) (w 0x7f40548561168a 0x40247d5421d951e 0x8742b6856f0e12 0x2a4265855109d2)) (q (w 0x1e1e3a98b88843b 0x1fae6f1848b197d 0x2a3c3f5848511d5 0x2b0c7ed88050fc6) (w 0x154427480a90eca 0x2dd45a2876f19be 0x87400481d51bfe 0x15442df40098996)))) (q (q (q (w 0x3545a284cb0012 0x2c0444c40099686 0x16fe00b8846843b 0xc4418a8e0702c9) (w 0x1fae16a8109070e 0x1c9423280011955 0xd3411b84e90ca2 0x132c06c80df0aa2)) (q (w 0x243b78b450152 0x7d4182820c8003 0x143c3c28d0b1f96 0x3cd424287570ec6) (w 0x1c943f186af0ae6 0xd347ed86510e42 0x36406f8551191e 0x1dbc5a280a90996))) (q (q (w 0x8de0008a8f0012 0x8dc182c551190d 0x42cd8baa846f 0x2d1405484cb046e) (w 0x1ee41f540018012 0xda43cf40098f56 0x60008b42846f 0x143a2b9c2970f39)) (q (w 0x15cc03882110092 0x1c940e781410b56 0xc8c0cf85d11376 0x3e343e2875d1b0a) (w 0x323c3b785670ac6 0xc8c50686b680e3 0x14947fe85d10b92 0xbd44f48128839f))))) (q (q (q (q (w 0x6642e88725066a 0x143c07b89a50646 0x1c40e78da3090a 0x354054876f168a) (w 0x45fb80df01b2 0x1c664784cb09d2 0x2b0c55682d318c1 0x13a464780710e12)) (q (w 0x1dbc5a280a90996 0x38aa038c0d90002 0x2fc35b41cf93d2 0x132c03884ea85a7) (w 0x15ce38d8c6080e3 0x20ba038c55100e1 0x227c46685511cbe 0x2a42b08b4500e2))) (q (q (w 0x83413b879a80e3 0xc8c7b1875d03ea 0x36406f85d10cba 0x323c5a184e90e4a) (w 0x1dbc2658551069a 0x1c618280710002 0x3eb22cdc6af0e3d 0x19743d987c59ec6)) (q (w 0x20be3b7875d0b92 0x1f163b7875d0f89 0x1f1435583550e45 0xc8c4178f9f0baa) (w 0x17447fe87d08f8b 0x1dbc3ae80a917ee 0x2d4c06c80df0f8a 0x4265855109d2)))) (q (q (q (w 0x1544392482f80e2 0x2b4139844091d7 0x12344758141028e 0x1e6c0e6882f0902) (w 0x67c054876f0eba 0x1f142e885cd0f66 0x13a45a980d901be 0x403885510996)) (q (w 0x2a456b8f348153 0x36406f87c50ba2 0x132c2a88b5309d2 0x114a038c00100e2) (w 0x15445a9872301aa 0x193c44f8c9d0332 0x2d1426580710c92 0x39c3fa40018002))) (q (q (w 0x5c010880e80e3 0x8400e88108153 0x19fc59840ad802e 0x123659883c888a7) (w 0x37c06c84070eb9 0x2fdc27587d10a1e 0x100428745cd8996 0x1c8e0ba800c8cff)) (q (w 0x3a943e2c001106e 0x24460708870905f 0xb2479a4a0d8002 0x20bc7528a0c94eb) (w 0x3ec287482f92b2 0x364217875d0802 0x132c0b485ab0946 0x443a80890ede))))))) (q (q (q (q (q (q (w 0x12e42628094941b 0x11421782f504d2 0x143c3fa8401036a 0x63c07b8101020e) (w 0x3542658887141a 0x443a86430112 0x2a3e070888e941b 0xf9c1f28f8d141a)) (q (w 0x132c4d08aeb07c6 0x2c9c43a4a0d8ede 0x231c06a81770002 0x20bc50684eb1587) (w 0x29d4790482f8996 0xafc5b38c06941b 0x3545934b018ea6 0x5d427580011116))) (q (q (w 0x20be265882f11a6 0x2dda229c453078d 0x4aa5bac0890c86 0x62e0448c370316) (w 0x6dc31b86e11bf5 0x31860f08b30986f 0x3226010801d0b7d 0x32fe31b81b319e5)) (q (w 0x222c27587c51221 0x216a3e2c0010996 0x24460ca819113a2 0x22924e8cea50f89) (w 0xf8c61b8df581c2 0x24ac06a84cb1342 0x6dc77a8b309bf7 0x60c3a983cf1bea)))) (q (q (q (w 0xafc31b8dfb1242 0x224a6fdc86f1256 0x37ea449cbc9066a 0x13ac3e2882f13a2) (w 0x224c17a47c58996 0x152449c1b70dc2 0x224c54740558736 0x21d446480d507c6)) (q (w 0x2634367873893a3 0x2a3e37881090736 0x426589d11341 0x2746265818a9343) (w 0x1f1441789a11585 0x1fba3e2c4cb09d6 0xf32417c0170042 0xe7412549a1854e))) (q (q (w 0xb5c4de873e9587 0x132c50649bd8d9e 0x1d7407d8ca2941b 0x37ee1b48c5f0766) (w 0x381e6568e290f3d 0x196435789c30bc5 0x37ec70349c38e42 0x365a70cc8731bf7)) (q (w 0xd3445a87250cb2 0x100428789a514d6 0x2243218a03085e 0xbc1f184cb1166) (w 0x2f407d88b8934b 0x190c21784010a1e 0x386461b89a50112 0xbc1f180d50996))))) (q (q (q (q (w 0x167c7c687cd14de 0x158400084a308ba 0x325c4ac85630ace 0x1c924d2c4cb09d2) (w 0x26945a44a038cba 0x17440d549a58f8a 0x3e341738f330f12 0x1c9439084650d5e)) (q (w 0xeba3c4c871068e 0x30de70383b504e6 0x37ec4468d97868e 0x132c274802f192e) (w 0x36d444e4e0792b2 0x261c1a681cb03d2 0x261e37881090736 0x3e343e68e070f6a))) (q (q (w 0x159c2b0845d0b3e 0x256401787890ac6 0x426584e9192e 0x381e1a387248b3f) (w 0x1f144d2859f1691 0x26960b78dfa8b3f 0x26925a4c6af05cd 0x158c2b38f8d0f9a)) (q (w 0x224c49549a5805e 0x325c06a89a507ca 0x222c26584e907c6 0x28346718e069127) (w 0x167c45e8893114a 0x132c27489590002 0x1f142b38563192e 0x173453588b89127)))) (q (q (q (w 0x24ac746893301b2 0x167c4458e310212 0x256406a800105aa 0x158c64b84cb09d2) (w 0x22e644987c50ace 0x365c76281711065 0x3542cf88a50212 0xbc45c87891126)) (q (w 0x132c2748c9712b2 0x381a3c4c0010f8a 0x1e2445287cd08ca 0x13a464b88b90b3e) (w 0x1f1426585670ac6 0x1e2633b8aa48b3f 0x4439818b1161 0x224e265895901aa))) (q (q (w 0x22e600088e110fd 0x22e4470c169031d 0x3ec1a68763186e 0x121428780f7017a) (w 0x132c274802f01aa 0x1e843ea48b992b2 0x368c1a68650934b 0x167c3e288931172)) (q (w 0x5dc5934893800e 0x11941a687249173 0x1f1444984cb09d2 0x3db412783ac9127) (w 0xd0c3cf4a6b85ce 0x29bc4454c37866e 0x2462671c8930002 0x325c04483930b9a)))))) (q (q (q (q (q (w 0x167c242850913a2 0x224c4ac80d519c6 0x218c0c589188727 0x3dc7468a050396) (w 0xb542cf83930a1e 0x35444984cb19c6 0x62c490439392b2 0x3542cf84cb0726)) (q (w 0x24aa1c9cce312b2 0x338c718839314de 0xe4e449895901aa 0x1f141c985251a81) (w 0x14965a487208727 0x381c1a385cd8ba2 0x2262671c87113a3 0x338c4e884cb0316))) (q (q (w 0x178c31188828317 0x121424581990bea 0x1abc3558da305ce 0x196423287210ca2) (w 0x21c44408e07068e 0xe4c0c583e3192e 0x256406a84cb09d2 0x274600087c50b3e)) (q (w 0xe4c2b089871149 0x224e44989d10f8a 0x3ccc1738caf0355 0xd1c23287210d5e) (w 0xe4c0c588931c0e 0x256406a84e9005e 0x167c3e280010996 0x25bc73888628317)))) (q (q (q (w 0x167e044896c8727 0x1f160ca819105f5 0x13aa147c39d051d 0x190c71148939bea) (w 0x27460c7887e930f 0x273a0c5c5510315 0xadc12549cf821a 0x325e32182270556)) (q (w 0x6aa657ccb51375 0x6dc56341ab8f0a 0xe441254cb58dc2 0x167c4904391872e) (w 0x338e07b8940872f 0x16926a0c1690019 0x23864ac80d511c2 0x5d4517816d1031))) (q (q (w 0x13ac06a88750b4a 0x250407b85490996 0x23826cbc18b0002 0x23862a4894101ee) (w 0x25ba6cbc18b1b2e 0x16546394da38cd6 0x131440d4dfb8b1a 0x388e21781711c33)) (q (w 0x365a718c0511cc5 0x12326cbc18b016a 0x3dc2c3838f051e 0x21c44a081830e96) (w 0x441b887f10ea 0x256406a818e851f 0x167c463448d82ea 0x15444a080f7091a))))) (q (q (q (q (w 0xa3e0c58d97051e 0x13aa246c70b0a4d 0xc1a67cc4cb19f2 0x33e41b481f504e2) (w 0x1abc655865d0f36 0x1d74392872108ca 0x32b405e80df069a 0x1443b784eb09d2)) (q (w 0x7d64a084cb0a16 0x275a67cc0f71d51 0x15440fa49d78526 0x130432186a683eb) (w 0x62c0fa828e8d4f 0xd0c7c441f5968a 0x365e16e8e8c851f 0x20ba72fcce31c99))) (q (q (w 0x74054482f803a 0x398e1bf824a8153 0x222c0c588e11241 0x2c02738c1f50002) (w 0x22947388ef58306 0x234c000888b10de 0x2c4c4904e7183ea 0x2dfa738c1f51ce2)) (q (w 0x3d8e74686d30c56 0x234c73881831cbd 0x7d4000888b0316 0x222c05a83969ce3) (w 0x39c44a080f70002 0x20620c5c1f50316 0x3dc0ba8a2f0c8e 0x35400085691282)))) (q (q (q (w 0x372c6fb8dee83eb 0x21fc0c183978252 0x443880d503ea 0x9dc0ef41f59686) (w 0x40fa88748c8f 0x17c43ef41f58316 0x228419085730d6e 0xc86384872d1d4e)) (q (w 0x15ce35b85f11f69 0x1cb424383d31591 0x15ca3efc4cb0a16 0x1f3419087df0606) (w 0x1cb41e98051090e 0x153c2a084ed0a16 0x1c2418c89591282 0x2742190c18b0996))) (q (q (w 0xbd40da8ef51e1e 0x15a46eb81750002 0x375c17a45738316 0x3540c585730322) (w 0xa9c11645739686 0x1f7e0db8c310c7a 0x3b922b9c57303e9 0x22e446348a180ea)) (q (w 0x393245cc18b0ad2 0x39c07687f5020e 0x15cc46381771172 0x15ce0c5856903ea) (w 0x15a44f48b2703e9 0xe022b9c5730316 0xace75d83cf0566 0x398a2b9cfb70ae5)))))))) (q (q (q (q (q (q (w 0x87c1e248b9870a 0x3dc0928dd705ea 0x62c18c894106c6 0x87e0fa857302ea) (w 0x87c190c0d50641 0x2384463421f8ae6 0x87c2b981f502ee 0x87e2b981f51cbe)) (q (w 0x63a470c8e113d1 0x7d42b988e119c6 0x7d62b98321043e 0x21fc10fc177072d) (w 0xc86000818b0ad2 0x1fba1cbc1771b29 0xc8407380ed1bd6 0x62c2b4887f02ee))) (q (q (w 0x1e5468143218002 0x9e4029857383be 0x143c7ac830d0be6 0x62c1b5856f0996) (w 0x39640fa40538002 0x9e42b948e18316 0x1ccc7e984870be6 0x142c028800106d6)) (q (w 0x15ce0c589410996 0x39c07683970fdd 0x21fc2b98873043e 0x7d4000832111c2) (w 0x1adc05f8798843f 0x1eec6568aad0b92 0x1f34384802f09ce 0xc8612783b4817f)))) (q (q (q (w 0x1c2480484cb017d 0x15bc2b684cb1756 0x2d0c0c581f50ede 0x7ac3128228817f) (w 0x17ce2cf8812872f 0x14c07b8ea9043d 0x3a7a312c0bf03ea 0x179411489190b76)) (q (w 0x1b840db863d072e 0x17cc03a896d122e 0x11143b283e707c6 0x3b44ac84ed08c6) (w 0x3ec31280d501ce 0x14c62f80f70a12 0x15bc3b780bf06d6 0x7d426585690ada))) (q (q (w 0x19ca1cbc21f0316 0x9541d845f384fa 0x1ccc3378b731ece 0x7745f546258b7a) (w 0x1adc312836d0e52 0x3f400180c30b7a 0x2502001c53b08c6 0x3edc10f839719f2)) (q (w 0x7760848ea881fb 0x3dc0008ea910e1 0x2504276821f81aa 0xe5e07e80bf0996) (w 0xa10fc21f1281 0x14466386431c46 0x31c43bf87950112 0x100c1f184271132))))) (q (q (q (q (w 0x3dc2008f63113a 0x87c4ac88911282 0x21c444684cb0a16 0x3f405f83970002) (w 0x31e2001c18b03ea 0x5dc0c780d50982 0x15a4029889901ee 0x21c400185730ac2)) (q (w 0x426581f501fa 0x3e3c1d640018316 0x32541d640038e5e 0x65a2800080a7) (w 0x205fc9e11ec5 0x4245434001860a 0x62e06a81dc81fb 0x77625b83f10859))) (q (q (w 0x206a0fac7431311 0x151c582421f86c2 0x6bc7a3869a860b 0x62e0c58b4286c3) (w 0x23ca1cbc9731601 0x2342276c101020e 0x3cf448f8e39072e 0xe5e000886b01ee)) (q (w 0x3bd229dc67b0c0d 0x2eec0c7457390d6 0xe5c71c88d102ea 0x13b21cbc0010996) (w 0x167c00081771b96 0x18962a88c508b3f 0xf8c555867f085d 0x154426586430c4a)))) (q (q (q (w 0x167c48f808902de 0xf9c31246738002 0x1c9432d8f8d0eba 0x5bc576834d0aa2) (w 0x3e4003859f123e 0x445d867301f6 0x21ac6a046258316 0xafc229873a8ce7)) (q (w 0x19cc2d285610e92 0x448f855110d6 0x167c31288d1071e 0xe5e0008397127a) (w 0x36fa229c58511ed 0x163447b459f826e 0x19ce2c6873a8c4b 0xe842658bbb184d))) (q (q (w 0x23ca33dc0011252 0x19fe450812500fe 0x1c8a33dc3970cf5 0x247c79e893d10d6) (w 0x433d88d10ae6 0x1a6e31b822c8ae7 0x19fc07688f300ea 0x15cc07b81750c1a)) (q (w 0x19ec4688c31054e 0xe5c49481b710d6 0x3bec46843978002 0x19ee080880e8ae7) (w 0x314233fc641170d 0x1b9452e47298a8e 0x1e6603a88028f2b 0x10743ddc4471c91)))))) (q (q (q (q (q (w 0x30b403281fa9143 0x30f411482fb0502 0x1b9c36480890c8a 0x3dba470c6dd091e) (w 0x175c2de891914aa 0x5dc34e843507c6 0x24aa4acc6e70996 0x1b944ac88c91c72)) (q (w 0x18c115812d0786 0x10043dd841d00ca 0x23840cc81b51ad2 0x1b1437387031096) (w 0x138c322848f0112 0xe5c36e818b0a06 0xe5e0b588288317 0x211a1e1c6e71dfd))) (q (q (w 0x98c1e748e18202 0x3d721e7c17d180e 0x38e444749598cba 0x19140fa8ecf114a) (w 0x3dc299812c83eb 0x14ce2a385691e7a 0x228c3228ad10e05 0x7d444c85330002)) (q (w 0x62c00088a30112 0x7d61a58a028317 0x14ce37287430df5 0x1bee33183ef0bc5) (w 0x3bea312c5950c49 0xdb402949738592 0x10d4249841c80a7 0x19ac30449d18862)))) (q (q (q (w 0x280e1c88f9093c3 0x297635c86c50bc9 0x200a33dc1070cf5 0x25d2564c1070202) (w 0xf72233cf8d08ce 0xa040fd497596e2 0x2c060e5830a95a3 0x309e2a785411375)) (q (w 0x320a15cc3350571 0x2d5c3304c5184ee 0x31c625888f696af 0x24f263ccb450315) (w 0x115c2d04a97952e 0x325625c86a888af 0x892663c39b1849 0x3cfa671c1910326))) (q (q (w 0x100c7b94d038592 0x76c7b04d41880e 0x278620089e083b7 0x26a416d8217129d) (w 0x36fe04f80b6842f 0xaa615a82a90495 0x268211bc365046d 0x14ec12542b58702)) (q (w 0x40408387f49343 0x49414987be9bdf 0x88607d82208f7f 0x17562de81a30ba9) (w 0x4b4094807700e1 0x1822038cdcb1bde 0x308c44c4e238cf2 0x396607d850c9c93))))) (q (q (w 0x20c272fc0891425 0x7042f24e63945e 0x1843054e7187ee 0x21fc30c89169d3f) (w 0x36266c4892a9dcb 0x181a4f8c08913e1 0x18644384ef58d06 0x40c40b4eff9136)) (w 0x5d46054f3f9172 0x1817 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,906210496653136089734894305340),(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,1436703261813415940),(5,9445881489759424290976),(6,1148524019999588512),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(25,62871669684270893737582734),(28,990909025943101573),(41,572024227247915055),(42,9408663730893022838934),(56,105565264281664),(57,468412297619251205),(60,1040456870329131143),(62,959381083127947397),(80,81917978796085),(82,14899929286),(84,981897982156128310),(86,1035947774888738918),(87,52292129844532700460974216),(90,53332622876737),(95,8523220013705227059332),(102,8523710524),(104,46733271162933),(126,9076897063191639769236),(141,122060220784775),(152,125908377288852),(159,9445881505702342885536),(166,14462468055461750177808),(168,7674638251220450508936),(188,7121298999747663904913),(195,9076901597031260020902),(196,1153061707910340784),(197,6235476935654773530676),(198,16711999701),(199,92919471194260),(211,454899300049461268),(213,14315123785353289572356),(214,10773348927599370608644),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(231,77379554490067516245147700),(237,17614360195764928077432756408097587204),(238,1013422629388877957),(239,10847144907794660253702),(241,1008923427472842921),(246,120960573808661),(249,819750800968704134),(250,55531511750701),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(255,2398355985748178935849),(256,11208491143),(266,454896551270432809),(267,631419546256333135290557579426),(268,572017632124526614),(269,1035925232752582793),(270,1008875592206434356),(271,6641476438214402867252),(272,463918595878346759),(281,8781695141208258961583),(283,14905446628856175190060),(284,1806001728584532012),(288,9408870925062982385760),(290,119989023840511190087385094),(292,69825297244231),(293,102266259734690),(298,468429893160902701),(304,1153052362061512877),(325,127008962699430),(326,1108016912255041711),(327,454899300049502253),(328,1153027619626958993),(337,9076653868809680478247),(338,32038895664264827462058000),(339,869296994543542434),(340,837766848812695697),(342,1153027620231151791),(345,9445602263832808669344),(346,77378373736312819101745312),(348,869291495843684413),(354,17631326183683305944218549846977874038744496324652),(361,549493036112060435),(378,103366241058964),(383,1107989974220185750),(386,572010484829167648),(391,1108016365720846502),(392,104465886920854),(396,8523595838),(399,33539064520742),(400,292766964148117536),(401,3837314625581896466439),(402,441397847418920998),(429,12886450356),(431,572010485164728400),(432,9113506819064171118728),(443,1432213955031851062),(445,106115690905654),(446,38085074311363111413989420),(448,106115691282594),(449,1148524020670759074),(453,12953239688),(456,105015642783906),(457,906210194384796718875747663942),(459,1008885487811174433),(460,9445881510650816422063),(463,69824827506767),(475,463904850171043881),(476,10738622600),(481,136905574113449),(485,468430992672546863),(487,9445746381770133381282),(488,80273342496835),(492,216060880781411),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,6510329921),(501,1459221259950268420),(511,1026937276964839556),(514,50583374045252),(516,1468220762757849094),(517,1468229558850871302),(524,15101255815),(526,1035945575865442438),(527,4706088545150464891001834642219144),(531,15101116585),(540,1148555359436914878),(542,120960709206197),(543,184724061036560),(544,486439341452091430),(546,15053020595190753755202),(548,923326993851793540),(550,73752740119739232385859780),(551,932334193106534532),(553,9150598493086273863800),(554,986377388634980484),(555,807167736801559851526183862278),(556,119860593524899),(559,31435797989182994966487072),(563,539061437393782748522743209248337298997254),(580,38387453479846891496267846),(582,423388948615282714),(583,136905708437673),(584,140754200477925),(589,1157548810567663656),(591,131401304367238),(618,14757800630218742456338),(630,136349576364152),(636,120960574849172),(640,34088551882774),(643,15503909074),(651,122060220711062),(654,17114521735),(658,50581561843748),(663,1098998719897100436),(664,125908847091925),(665,1148554810553598177),(666,1013427027905642644),(669,9076843046387410395302),(684,15034196180),(687,1108003718115508390),(697,74960484937854440364720150),(717,7248248883),(719,68010157747885589478375558),(721,98967322140813),(724,436884902143926289),(730,9445746397715198877729),(735,65894058146388948185825332),(737,15436906723),(741,4501496501875354517541),(742,4021845122213212553269),(745,1153027619761291424),(746,3984965150914136940585),(748,468429892825489444),(753,1062977070777794724),(756,88517196365909),(761,1648378493358686271),(766,114905475432480),(767,633902378359536635932738773170),(768,14832099388),(772,1071984270166769830),(774,125906229469331),(784,16711999717),(786,1148554259388268664),(803,10847144917140509089798),(808,6107603004),(809,67076987822125),(810,135252682399907),(811,105014568083509),(816,1639370194458083372),(820,130307430383788),(824,1648386740300070990),(825,1153061708313092286),(826,1648386740299874350),(829,100065692647478),(831,16711950505),(835,1144045712428351662),(845,1031421083033829512),(851,1153052361591488681),(893,127558718431396),(894,17114800359),(895,77380440032891391016607912),(897,17181909224),(898,12950091770787864870978),(908,139654822838458),(913,140200686035106),(916,6678189784575951675460),(925,1153061708313116862),(926,125355601207437),(930,140204444647617),(939,1751936540138848260),(940,53332018872340),(941,1769950938648330244),(942,1787965337157812228),(943,75264192591709437846044764),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,959366236768223379),(948,2435051291319650533380),(949,1108016365720871127),(950,3350793),(951,67),(952,3350797),(955,3318037),(956,3173137230899041058820),(957,3252503),(958,212945636320753039272520499204),(959,3350807),(961,3350811),(963,8301904128514842706080),(964,77380661339775981498007756),(966,3350821),(968,3252519),(969,252559716987521837668862312452),(970,140204444647593),(971,1769972931565568044),(972,9371707178055021658238),(973,1783483730447679532),(974,32039854998555396720312336),(975,1819512527466643500),(976,1842030525603495980),(977,127008492937429),(978,92918800089221),(979,14499618272979467206722),(980,14794766178158820032578),(985,53881573171255),(986,53332018733109),(988,3219781),(989,8560316187478397616260),(990,89618654216292),(991,53500871151672242982952998),(992,633902377325937933076073472041),(994,134152566628500),(995,3285319),(996,3318087),(998,14942340130748496445506),(999,14942268070955837972498),(1000,14610298737421724516418),(1001,302090316577803481804960055340),(1002,224307217989731),(1003,125359158239381),(1004,3099395315889445421062),(1006,3318097),(1007,8449478080004202184840),(1008,140203236565207),(1010,797227850733527078),(1011,3318111),(1012,1040455223880638626),(1013,8191223664072585445536),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,954843394345042004),(1018,864771401797632064),(1023,2990417),(1025,1143994578694602878),(1027,1652857348336697348),(1028,963850593599782998),(1029,4095636594411230838790),(1031,819735405523927094),(1032,1035908187637710950),(1033,1008886589873487968),(1034,1098994319703179412),(1035,1040435979809554582),(1040,292763115588943889),(1041,1121499673590669445),(1047,981897982156013608),(1050,140204444541154),(1052,1103508366972870824),(1054,92919471177861),(1056,122606351818844),(1058,15503909011),(1059,810728206269186100),(1061,77682671420237203461447816),(1062,10738647061),(1064,140752589668497),(1066,1121517267924459668),(1068,1121518367436087446),(1070,99515802632276),(1072,140202833838287),(1073,544992186539229222),(1075,14462814842529937571886),(1076,544996034964398118),(1078,117110941851817),(1084,8486470663287281696936),(1091,864790642713690166),(1097,9371756706652786171986),(1104,4706088549381926692652158079254660),(1108,15369674899),(1109,8449568160235771043890),(1116,869299743725289634),(1120,3984965149812410720297),(1127,572024230267854903),(1131,3837377668281373466665),(1133,15503990919),(1135,2150098844208105591415719610859524),(1136,810730955048255540),(1137,554003234286264358),(1138,16711983287),(1139,125908377272456),(1140,9003074083391570214949),(1141,7248453692),(1142,125909182619784),(1143,9003038028203050582164),(1145,1116972980930379896),(1147,1117012568181407864),(1153,1153061709118496958),(1160,99516742271076),(1166,30225949706249592599814150),(1171,6752319076777224814644),(1175,6752310062980900307046),(1179,864758205913063477),(1181,12885778485),(1183,463924093772251215),(1184,51682885672982),(1185,59379802611780),(1186,69825297276990),(1187,9408956488511254487160),(1188,3837386676579804168214),(1189,53332622811168),(1190,927845989125062799),(1191,1071984270166614182),(1192,1153061708313116883),(1193,67624126308374),(1194,1013432525396541492),(1195,51682885394454),(1196,21103705478206154725143263955883868206),(1197,1148539965200285846),(1198,17114521810),(1199,116558367064148),(1200,123709488226454),(1201,135802303979668),(1202,1098995421160833157),(1203,117112082702469),(1204,138003004956805),(1205,468430991934283783),(1206,15100723336),(1207,495453140528439366),(1208,120960574963893),(1209,571992890495377430),(1210,74356280534697629862477956),(1211,140752589668572),(1212,1148524018187550862),(1213,67077457797205),(1214,9408852909568585900192),(1215,123705125666952),(1216,9445881510652762488994),(1217,82472499675200),(1218,9445881521099733975233),(1219,1153051262079860905),(1220,17181909161),(1221,9408663724294946341006),(1222,140200014921878),(1223,9003074083391570215081),(1224,127008023134358),(1225,135255031472338),(1226,869298093988085922),(1227,1153027620231151785),(1228,1098999269653364941),(1229,35737684967444),(1230,135254628819094),(1231,572024229194113079),(1232,609136625549358421578226122914),(1233,8412724170455587283040),(1234,32040297805993102333558828),(1235,2097401),(1236,1040435979809603750),(1237,120960574922900),(1238,140752589652128),(1239,30240126828564),(1240,959359089606295592),(1241,756686656652083240),(1242,136905574121655),(1243,1116974629257904180),(1244,1143996227424780340),(1245,262470492037476332793191841836),(1246,631423777164660392066855305378),(1247,140754200461495),(1248,968383332164452484),(1249,70126147029199707630436405),(1250,140754602696880),(1251,1108020212937572502),(1252,1121523864993710215),(1253,1148522370866495638),(1254,15100993672),(1255,104465886945415),(1256,8560325195776425787526),(1257,454899300049428500),(1258,125909181988997),(1259,105015239254048),(1260,1108020210789826710),(1261,1098981675453816980),(1262,127557107761288),(1263,105015844151461),(1264,1044962118283944007),(1265,8781695141206178586793),(1266,855784546259771542),(1267,1148522920622260386),(1268,810736450055700532),(1269,954851638131720256),(1270,963858837386477632),(1271,1044941227764777096),(1272,15570641059),(1273,47834460618772),(1274,125909182636167),(1275,9408852891972372971662),(1276,123709488152726),(1277,69825498669118),(1278,116010759012502),(1279,7010483406423381401742),(1280,1639370194458026028),(1281,9187302802008508219542),(1282,1148518522240155798),(1283,382843355278901268),(1284,118211795378312),(1285,1004372540053184550),(1286,123615875171906914477318165),(1287,9445804950007913750725),(1288,9445746390018014355616),(1289,8560158544446727987336),(1290,1153027620230996128),(1291,9076622340864583655447),(1292,10134519894),(1293,968374537145335958),(1294,118209782243382),(1295,106114214838408),(1296,35737685082132),(1297,35737819324436),(1298,8188076085),(1299,454896551270359060),(1300,32989040254996),(1301,1121523314164293729),(1302,74357940935342691024781490),(1303,87970997764241),(1304,88515048603696),(1305,1148541614467629239),(1306,10738647185),(1307,14832607354),(1308,125908377288885),(1309,8523579452),(1310,1157562007659987028),(1311,571992890495352870),(1312,1108007568553975958),(1313,69825162911797),(1314,9371954918370892693659),(1315,74357940935341590908985522),(1316,1044961022799683748),(1317,127557107744904),(1318,127557644689544),(1319,3557179428),(1320,6174507059),(1321,105007051849766),(1322,572010484829143110),(1323,13540387581146570522690),(1324,274854729019115366590001463342),(1325,12684615777),(1326,1112516666678870180),(1327,15100993705),(1328,9408911464061128679632),(1329,35737685065760),(1330,262468981064678267941168398340),(1331,3911173669917072728105),(1332,77078097870495644843958422),(1333,16616688747296235092697038377055305734),(1334,32989040255012),(1335,17114259637),(1336,554002134774620196),(1337,572010484829167686),(1338,391858251249393671),(1339,34088551882790),(1340,3837386693623106936873),(1341,135256373731543),(1342,122060220833975),(1343,81919790981188),(1344,15905800284),(1345,5704917069),(1346,15905841244),(1347,74357940741665912989597844),(1348,75566866777478066511241399),(1349,7248502869),(1350,3837377660034230853670),(1351,140754602934455),(1352,571992890495377446),(1353,53332018872373),(1354,69822679752751),(1355,9372062948129248026684),(1356,752170961121763378),(1357,14429716615),(1358,3959857188),(1359,572010484694786101),(1360,77380034150470326601253037),(1361,117108055801989),(1362,9445804950009255952588),(1363,1148555905367113890),(1364,9076622340864584368191),(1365,114905475416096),(1366,8523710556),(1367,414377898519330836),(1368,1153058410315186357),(1369,9187541525778134745284),(1370,100617059377302),(1371,118210453495989),(1372,8412674664949647474820),(1373,83017289097254),(1374,74357940935341591244529842),(1375,1108007568822427798),(1376,67076383940677),(1377,1148522920823586978),(1378,1116993323036344440),(1379,1098981675453816996),(1380,139648111247486),(1381,1040433780048076967),(1382,105011884277870),(1383,9003042535651304448173),(1384,1035927981732978822),(1385,4058752127206357917734),(1386,59379802611732),(1387,7248511027),(1388,486445941139210300),(1389,16712122612),(1390,572024229798355023),(1391,6174695484),(1392,50583239688252),(1393,53332018757652),(1394,8560329705973257527462),(1395,1098977826827509908),(1396,69825297104947),(1397,53332153114644),(1398,53332622876704),(1399,609126650398519927660924878935),(1400,1013406682913554568),(1401,13429680096205456506924),(1402,1148553160883396798),(1403,9187550532977523703905),(1404,47834460635158),(1405,76774611343354311962173478),(1406,30240126844950),(1407,391851654179504150),(1408,91812912316438),(1409,8560320698775009263749),(1410,572010485164728352),(1411,1121531010141839510),(1412,50581561843732),(1413,8523620405),(1414,9371909852130196578344),(1415,1148553160883421371),(1416,292766963879641105),(1417,53332153114677),(1418,136905708339413),(1419,16712106215),(1420,10067517576),(1421,140203236565158),(1422,5704687666),(1423,5704704053),(1424,67076719550524),(1425,311992929939422362203222278210),(1426,127558449938628),(1427,11342708884),(1428,125908847075538),(1429,67626274054214),(1430,1031424932129833108),(1431,136905708339381),(1432,869298644079460514),(1433,9002875904114224939156),(1434,15905554492),(1435,1013430876867526816),(1436,8486470664935945076903),(1437,8302025743298712887456),(1438,135252682399922),(1439,8187977788),(1440,8523522101),(1441,5839167508),(1442,5839167541),(1443,1153052362061488304),(1444,67623992074276),(1445,53331481591825),(1446,1044962121573073092),(1447,1153027620231045280),(1448,7674638264415596716168),(1449,5704925204),(1450,123708347285640),(1451,32947139744644019507281964),(1452,9076811512392852299974),(1453,1108009218089869510),(1454,118210789040275),(1455,633902377437019264621860896916),(1456,127008694124740),(1457,1153061709118447799),(1458,9445602263833748193440),(1459,1153027619627049120),(1460,136905708437733),(1461,8523522108),(1462,136904298651829),(1463,9003038032051945513128),(1464,1107994922022486151),(1465,314470321470415540720478142508),(1466,15101100201),(1467,127558449922184),(1468,17181909223),(1469,990909030104211589),(1470,1148544913472413846),(1471,8560329705973257527465),(1472,127007553274052),(1473,999917327058518166),(1474,1098977826827403397),(1475,16712007905),(1476,9445602261084834906272),(1477,1153045214430601376),(1478,1153027620096721056),(1479,1153045214564835488),(1480,1153045214095081632),(1481,1153045214095073440),(1482,74357424264358147099336872),(1483,9076870067985174544455),(1484,9076838540034976899143),(1485,12818833502),(1486,10738647173),(1487,1098999269653364869),(1488,136904768790711),(1489,16711999713),(1490,9445602264932722991264),(1491,14905446623357811671084),(1492,106115355779234),(1493,5704925252),(1494,125908511531156),(1495,114362497957957),(1496,1013416031648350368),(1497,1148524020133937318),(1498,38387232159450402621153321),(1499,103366240837765),(1500,9076843046387409870919),(1501,9999917138),(1502,9076843046387410083975),(1503,117112082825397),(1504,636364051456599911014700556424),(1505,9445881518900173889726),(1506,6778691661),(1507,1153061709118496990),(1508,124806717800596),(1509,8781690634858913120422),(1510,1148545463630962895),(1511,9408911461862038323366),(1512,1013430327111630998),(1513,1148541614467629206),(1514,127008761372838),(1515,1148544912331382946),(1516,1040432131183132807),(1517,1153058409375260853),(1518,62870636617056572025143429),(1519,936845490254913671),(1520,105565801275564),(1521,1031423832416747653),(1522,9445881521099733713007),(1523,1108003720128938134),(1524,1107986125795221654),(1525,495453140528439334),(1526,1040435979809603759),(1527,1040435979809628310),(1528,1044962121102721159),(1529,1148541614467727510),(1530,9408663735841026490518),(1531,57181383336013),(1532,752161617823416390),(1533,1148524020133961878),(1534,9408947493955041632418),(1535,16712007873),(1536,1121530462734917815),(1537,1121520015226888373),(1538,127008694124680),(1539,9445746381770133438626),(1540,14429905059),(1541,140750441865391),(1542,5704925237),(1543,633902378211985180450276958374),(1544,9076870068535266418886),(1545,9002970490149545255045),(1546,106115154362518),(1547,8523726910),(1548,127008693616775),(1549,77380661402821425928437922),(1550,9445881521099733975103),(1551,77380661402821421431185430),(1552,136904768676053),(1553,2040033),(1554,136901949841586),(1555,262471398990104467996261335084),(1556,9445804950009323200717),(1557,1148541615004549255),(1558,8560316187477793742984),(1559,1108020211259728038),(1560,1031430430090764457),(1561,9408663734191759048854),(1562,959359089606967336),(1563,14905446628856040955950),(1564,17282012711237326575327518455906025508),(1565,8560113498003617153156),(1566,136901010202788),(1567,63777589254200074196631684),(1568,3394583748518380445701),(1569,9003002016998419103892),(1570,495452590638030889),(1571,824251100920053800),(1572,824257697989820468),(1573,179776997064803),(1574,1098981675319574661),(1575,486445941139406884),(1576,38085074315869460290175015),(1577,2150190453584585897409895756611588),(1578,4058752127208773836841),(1579,1035953266741813289),(1580,8560104498502420471974),(1581,9445881521098123124919),(1582,490942942623146004),(1583,47832917008403),(1584,58337644489923968843964578),(1585,454893802491289620),(1586,53332421550148),(1587,69825498669088),(1588,572010485097603104),(1589,1026918033095172228),(1590,3837386691973973729321),(1591,3837386693623241170985),(1592,9150598490336890814584),(1593,981897982156210240),(1594,247725470047715335),(1595,1144034165945630846),(1596,761166618121920597),(1597,7248289851),(1598,14899929223),(1599,53332018855953),(1600,876604),(1601,38085074315869460290191404),(1602,3837377666631099293704),(1603,876636),(1604,981897982156111924),(1605,118211393142934),(1606,6174507067),(1607,753723),(1608,9408965508355497582782),(1609,1117010915222388856),(1610,1153051262549860528),(1611,6862949995027451101320),(1612,959366238378991749),(1613,118211594469559),(1614,58830852235300),(1615,463926290647785513),(1616,3837386676580274069545),(1617,30239858483222),(1618,247725470584791078),(1619,454892702778163205),(1620,6174416941),(1621,30225949706249592599789572),(1622,6174548027),(1623,144297005627761392682585259239464449220652),(1624,1004420927289540672),(1625,468430992672219143),(1626,1031427681043259561),(1627,486445941273698340),(1628,3837386691975785865248),(1629,9445881521099733917886),(1630,3837377684772437008389),(1631,1099004218327802025),(1632,9445881511203122577584),(1633,75566940623003356736667826),(1634,8523702366),(1635,140204444147890),(1636,1153061707843354814),(1637,1148524020133937302),(1638,140754200223925),(1639,140203236540631),(1640,468430992873545735),(1641,1044943978355630216),(1642,74357498236005667501957255),(1643,69823350923296),(1644,4021845122763840700453),(1645,1004420926618452022),(1646,108312969494662),(1647,468396903785209861),(1648,423386199232012307),(1649,127555161366691),(1650,3837386668333064380454),(1651,127008023158934),(1652,968378385771700374),(1653,1148544913002389673),(1654,58337607564899076342235230),(1655,9408965512753543913662),(1656,1144020420103487504),(1657,9003056068993060544676),(1658,9076667379610442629270),(1659,9003020034147855515796),(1660,11342610455),(1661,8043748802220791185540),(1662,1153061707440644241),(1663,269902968788186869195566759980),(1664,269902968788186869195566759997),(1665,4501446954583073415221),(1666,468400752277233669),(1667,6174761020),(1668,1148553160413692070),(1669,14905446628855839596585),(1670,571992890025566240),(1671,9076843046387410460847),(1672,9408839382824302059682),(1673,981902380337037398),(1674,55531511849020),(1675,1044935730206638215),(1676,12684615772),(1677,119989097627488584571437060),(1678,9408947493957323702462),(1679,1148544913472413864),(1680,118211594346631),(1681,21103644601263457654040081686669410348),(1682,50583642480708),(1683,9408947485158948569250),(1684,468430992873914404),(1685,77380661402830224169296070),(1686,67076383973453),(1687,463926292258414633),(1688,1153061707843215536),(1689,127006882168968),(1690,127008023117960),(1691,136354073288824),(1692,69825297129527),(1693,6510329888),(1694,1148554809681100897),(1695,633902378211985201893505482950),(1696,2150190460839210870385628521054212),(1697,8188076097),(1698,122408425186410819356295234),(1699,3837377684775725506565),(1700,292764215503298592),(1701,572024777003687974),(1702,121502545084448),(1703,34088820334630),(1704,1004420928631717972),(1705,604184865318429945077801107652),(1706,1004420928095387712),(1707,140202162446517),(1708,134153036538019),(1709,9076798001593969074199),(1710,4362584096),(1711,604181237950603219490953248902),(1712,118211795656837),(1713,1044949476517675141),(1714,7248511067),(1715,127008492937366),(1716,8560316187477793636484),(1717,1148518522441482390),(1718,609136625549358428175966994566),(1719,1144032512986611838),(1720,9261373532570748764310),(1721,127556637565063),(1722,127557309087877),(1723,8560316187478465282246),(1724,9002970490152766840979),(1725,3837386668332997222436),(1726,936857587298787463),(1727,8191322751502737924134),(1728,122060220588167),(1729,8523395679379461947524),(1730,4464575992130506661895),(1731,8523726942),(1732,9371972902526926135401),(1733,116560313360519),(1734,9445881521099733713071),(1735,140204444647656),(1736,311992929939422362203423604802),(1737,4021863141561068068946),(1738,12282232967),(1739,1040432130579153043),(1740,1148555358832697527),(1741,1468220762757849127),(1742,4021840609817492029444),(1743,269901155104287026273338302525),(1744,4021863141561068118101),(1745,1076417492459233350),(1746,463904850171019311),(1747,463906499438460975),(1748,463901001544548359),(1749,468430992672694351),(1750,7674638256168252850309),(1751,3837386691974577709063),(1752,140202431144134),(1753,1148553160413692102),(1754,5172623582532897584992720542728230),(1755,67077457584181),(1756,631423777755100336306609701014),(1757,2040001),(1758,140752589545632),(1759,7674777876553801015432),(1760,140204444647649),(1761,1035950524204638342),(1762,1121513419298078868),(1763,756685010942066728),(1764,9445881521099197178046),(1765,12148015237),(1766,122601385640006),(1767,13221675141),(1768,1148544911525945506),(1769,1044961020786016365),(1770,9445777926760882086064),(1771,12684615765),(1772,1107986125593673863),(1773,1108007568553951415),(1774,131404995559591),(1775,99516540919941),(1776,17114800360),(1777,4058752127206894788649),(1778,7181320242),(1779,950348591616041092),(1780,16712122597),(1781,1310855),(1782,1187975),(1783,105563250786368),(1784,17181909221),(1785,15089936610131060293671),(1786,1144013269855019029),(1787,10738630791),(1788,17114341552),(1789,1148540514217754688),(1790,1044942874816946247),(1791,47832447107091),(1792,140203236311206),(1793,68916630846258663591673988),(1794,73752887527039391577047172),(1795,59379802447925),(1796,959370086871089300),(1797,9003056068993060610221),(1798,140754200461543),(1799,67075914219597),(1800,136901480038575),(1801,9003074085041173471396),(1802,17114800357),(1803,7859128219301800099880),(1804,114911045124112),(1805,1013427027099844741),(1806,1098999269787607236),(1807,1099004217925476562),(1808,1035925232349929606),(1809,1044962121036120230),(1810,14315123789751604518916),(1811,53332421566496),(1812,50581897322528),(1813,140752589668512),(1814,118209648001171),(1815,1107986124788383891),(1816,3136266277794537988117),(1817,136904768659639),(1818,1121517267790217349),(1819,463901001544704022),(1820,8523522113),(1821,16711983319),(1822,1153061707239112879),(1823,6510256195),(1824,117110606307488),(1825,70126147096801536703266948),(1826,1121520017173348560),(1827,292768063391268881),(1828,136901278040116),(1829,1013430876397756576),(1830,11342708886),(1831,1008906931979452512),(1832,125908847075476),(1833,8744801651410431770822),(1834,9999671349),(1835,8523579457),(1836,423386199232012295),(1837,123709958095008),(1838,1108007568553951367),(1839,1044941228570157225),(1840,292763115857453076),(1841,9150305718973622059024),(1842,3691421716),(1843,7932955736241568268438),(1844,15369773189),(1845,9076870068535266394319),(1846,1148545463832297679),(1847,981901280825409620),(1848,9003056068993060610181),(1849,53330676531248),(1850,53330676531260),(1851,1148555359906676919),(1852,6510092350),(1853,17114521813),(1854,87970997764231),(1855,549493036112338997),(1856,136905708183721),(1857,46733606690866),(1858,125909182496964),(1859,1071984270166999255),(1860,9445881514501254799550),(1861,1153061707440578750),(1862,1040432131183288470),(1863,3557179412),(1864,46733606707253),(1865,17114603728),(1866,14832099393),(1867,127557107253381),(1868,136905708183745),(1869,12953239700),(1870,1040449725517054102),(1871,74357498236005667501695111),(1872,1031441423663267900),(1873,140754602696873),(1874,17114341545),(1875,69825297096763),(1876,11342626964),(1877,1153061708313141438),(1878,117110136520868),(1879,123708011348104),(1880,140754602811582),(1881,8523620412),(1882,35738289086496),(1883,1121518367436087431),(1884,571992890830938160),(1885,140750441922748),(1886,1108003719927685270),(1887,9408852905719624155286),(1888,10067542161),(1889,17114800372),(1890,92918800089233),(1891,571992890830938144),(1892,1098995421161300116),(1893,1044928033423761544),(1894,1076417492459208774),(1895,136904768757953),(1896,106114214838407),(1897,125908847075509),(1898,9187519004480523124904),(1899,1121530463204942039),(1900,1108003719927357575),(1901,123709689569415),(1902,9445804950007913455761),(1903,572010484829003831),(1904,1044953324808372359),(1905,1148524020133838998),(1906,8412724196295184293984),(1907,81917643251765),(1908,144296838723723621971026709771024144056324),(1909,1071984270166909094),(1910,1153061707440644256),(1911,70126183859670450447646854),(1912,127557309071529),(1913,13960249513),(1914,77078097843478997297914022),(1915,35738154827793),(1916,1153045214564843713),(1917,571992890495352854),(1918,140203236565190),(1919,8412526037911579992116),(1920,35737685082148),(1921,999887088542466111),(1922,8264965586775809491040),(1923,16711606453),(1924,16711868597),(1925,125908511531215),(1926,53330676457520),(1927,123155436830816),(1928,9408911461862038323398),(1929,262474119626695511910847709250),(1930,1108001519562055830),(1931,20272877106370138091793196425368715270),(1932,9408695262138332397718),(1933,2576128490155799620174094440783916),(1934,127006345191605),(1935,1148541612991152304),(1936,15089819494550180372486),(1937,53332018757692),(1938,1153045212618539184),(1939,12752183462),(1940,67076383744045),(1941,1098977826827509893),(1942,122060220711095),(1943,1099002018432434381),(1944,8486529194685113376822),(1945,50581092057133),(1946,391858251249369095),(1947,1468229559052197894),(1948,67076383842349),(1949,82473305383048),(1950,572010484829167638),(1951,8523265057398753345683),(1952,35738154770449),(1953,125906229543045),(1954,1121523864859746468),(1956,105007723020320),(1957,1107986125593845895),(1958,9408965512754617655486),(1959,69826371133527),(1960,10256777048639016419346),(1961,122060220211335),(1962,127008694296791),(1963,69826371084375),(1965,33551602663459632861003820),(1966,2576128491667288936085707345477676),(1967,125909249728676),(1970,17614096561584327188230061121174118446),(1972,628944875140655635248625090734),(1973,1071984268623061157),(1974,2028404386586195586886435954900998),(1976,1008926177124515936),(1979,122105418783588137889505312),(1980,4058752127205888016406),(1981,572013781216305199),(1982,122060220588179),(1983,454892702778335252),(1984,68008718973901035385815056),(1985,1044931881915957381),(1986,118211661512887),(1987,1144013267573112852),(1989,8560329705974398263431),(1990,119687567288493311217205314),(1991,1648378493358686257),(1993,50583239622709),(1994,5704745013),(1995,631424986976139917556459077794),(1996,14765695109),(1997,990909029970133125),(1998,3800484172986658979881),(2000,4362584112),(2001,8523251546600273920150),(2002,32040223973969267557703684),(2003,17614380569782094230370428678681182212),(2004,28412966863737468869582852),(2005,32040223973969267557703701),(2007,73753182900152593737392292),(2008,117111143178419),(2009,15100993684),(2010,262474119257666047147430658054),(2011,9999933525),(2012,12282282047),(2013,382836208453361669),(2015,3837386668332997222408),(2016,747666814557536356),(2017,16711983297),(2018,1099008066954502340),(2019,10738630803),(2020,69823350890544),(2022,127557309087889),(2023,74357424264358147099312296),(2024,8412674679793054531752),(2025,572008833883758630),(2026,1035945575865442471),(2027,6641575533349660557364),(2028,117108727005331),(2030,1013431976714305681),(2032,17613609726801645310645872814238875652),(2033,17114259622),(2034,53330676514864),(2035,1107989974220185766),(2036,118210252169382),(2039,571992890495377456),(2040,135252212596902),(2041,8302034746646522224705),(2042,38387232159441056772317225),(2043,123709488275639),(2044,73751559383985732564910244),(2045,25994783133581884581265412),(2047,14905541226988472623148),(2048,1652879341253935148),(2050,35738289143825),(2052,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a27a3c9f1106d 0x103c7114a27944e 0x92c5658ef49c47 0x943ad4acb8dda) (w 0x10162a484049deb 0x19e463b4f5987c6 0xac45a84f618cee 0x2d462bd80168563)) (q (w 0x1752735c6791cd5 0x185465b45d58c2a 0x3d8e1b583b6996f 0x1ba7b3c0e105dd) (w 0x72c4f0406f82e2 0x30961b18c2493c3 0x384a1cac3951585 0xe4440b4ac38c3e))) (q (q (w 0x3dbe084812c9c27 0x3ffa7b9c58d105d 0xb2c4dd4f758f9a 0x8ce34182329f13) (w 0x1792341c19b05cd 0x2041fb8127007e 0xe961d285a49f23 0x86a731c0f71cc5)) (q (w 0x1bcc3b5421b8502 0x3d0e16a8f428ed7 0x1bea33dc1090cf5 0x18a471146fb8c6a) (w 0x29e630a8a789c47 0x3f7267ec74719f9 0x1b847384f9f8302 0x343e37a8d0e9ce3)))) (q (q (q (w 0x2992735c6291cd5 0xf4c6554a6587ae 0x1bfe36d86fe87a7 0x3e5a655c6171f7d) (w 0x1dbc3b44f978de2 0x24761ea891c8ed3 0x167a005c7490015 0x6441e7459f8032)) (q (w 0x3cfe00f8f3e879f 0x357a3e2c7c5150d 0x18641064a878dc6 0x1fa62c087e89abf) (w 0x2d7a7d6c3d51f69 0x1b244de4b5f8e96 0xace0ba82b2937b 0x33921eac3d51a81))) (q (q (w 0x13448e41d983b2 0x33961a98f94923b 0x1faa4dec1951379 0x5dc6de47eb82ea) (w 0x3ed631c892a9a83 0x23ca229c57b08a5 0x1f5c2164fbd808e 0x5bc76347d7825e)) (q (w 0x3f2e08487c49f7f 0x15e461580210b7d 0x184c44145bf8b06 0x24627edcc571102) (w 0x24ca7efc87f0c2e 0x1cca7f5c88b0c2e 0x15a452a8fd313c2 0x392e2558e4a93c3))))) (q (q (q (q (w 0x3f4e36286d30629 0x14da7f6cb131149 0x184c4994ffd8272 0x184c44e4fff9256) (w 0x268c48c50039136 0xc6c1b187329347 0x182c30486d30cd6 0x2954286840101ee)) (q (w 0x142a52ac5690dea 0x184c42f45ed8bda 0x19dc5e7500790b6 0x2f3e0c9819710de) (w 0x402e36982db1595 0x24a2470c10711c1 0x6a446f500d93a6 0x16c20d3c1a705de))) (q (q (w 0xfc27c48df8966 0x6540c98316a01f 0x343614a8d0ca023 0x404e37a90111c25) (w 0x161480ac09f02c9 0x17043118a48a02f 0xa0e141824aa033 0x2bba7d7c5c11f5d)) (q (w 0xd8c3358609129e 0x295435689450e5a 0x2dfa4a7c6f50ad2 0x1e7a52ac3e107ba) (w 0x149a577c3390692 0x149e2b684d10e1e 0x1c3e19e834f0f3d 0x26a25bfc2cb05d1)))) (q (q (q (w 0x19ac1b1860f0da6 0x144410c89450802 0xbba10cc6f50a1a 0x2782190c3430642) (w 0xf6a4f0c569128a 0xfe422c801d0042 0x66c002501b87fa 0xd9c68540058346)) (q (w 0x1280ec3b5075e 0x1618080070592 0x3382268c4d10a19 0x73453b4ce189a6) (w 0x2e64285501f86e2 0x365e0818d969733 0x2e664a28b990e65 0x408607480ef1025))) (q (q (w 0x125e23684970039 0xbba63ac0fb18e9 0x7b60d188d703da 0x1c3c06b80dd0ec5) (w 0x408e16482148e1f 0x3f4636386c91fa1 0x329a37fc6ff0e05 0xb343ec502581ba)) (q (w 0xb2471b47d985de 0x40a63148bcea04f 0xc4a50fc089143d 0x142a189c6c70daa) (w 0x29140b2502b8d62 0x136436b4a4582ba 0x40b60ca819708b2 0x2f1a817c345114d)))))) (q (q (q (q (q (w 0x3c417c50318af2 0x3ac61c78eb0a067 0x1a16342838d1d11 0xf7a744c6e51241) (w 0x9844f3503588b2 0x40e61b7879ea06f 0x35266a48aef1eed 0x13ec09384db1bcd)) (q (w 0x27c0194f779f32 0x41c08083da8067 0x3dde7cc8f7709f2 0x39d281dcf991571) (w 0x19ac339503d86c6 0x40fe043842c8ce7 0xf32820c0870869 0x42460a504382fe))) (q (q (w 0x3ec67d89032982b 0x20ea4d4c1f11351 0x7547bc4d599ab2 0x8e611c87aea067) (w 0xbba07ec0f101f9 0x235a822c1450286 0x1f660d182150fb2 0x24e20bcc23f02f1)) (q (w 0xa6c1da5047998a 0x390c27b50498692 0x17cc396504b9f32 0x14340288fac8be7) (w 0x5e440b4fad8a16 0x14fc2d24179870e 0x19e0f880668a7f 0x28a240bc193143d)))) (q (q (q (w 0x211a0a2c1450286 0xfcc778504d81de 0x3e468d4ef18c6e 0x1e5c253814c9a37) (w 0x12bc6df414d9eca 0x1ac428285f4895f 0x36fe20085fa8a0b 0x177a7b2c63d1491)) (q (w 0x2782827c47108da 0x184c46449e186d6 0x5c1ef50519196 0x415621184fca0a7) (w 0x415e1b6866f0e5d 0x26b282cc17d10e9 0x346c6d4505b82fa 0xd9411b879b0ec6))) (q (q (w 0x1e660748798a0bb 0x417e25684b9002d 0x3f9e0f486f51fcd 0x41867bf870f0429) (w 0x418e445836b10e5 0x1c46388836f0e61 0x6a43cb833705cd 0xa3c0ef87930f1e)) (q (w 0x29dc62f830901f6 0x33ac48741df8592 0x221445b8939125a 0x33ae08889908f1f) (w 0x92a832c57f0a29 0x1c5468786051542 0x37446e486cb0e26 0x419e1c487490cee))))) (q (q (q (q (w 0x151c44f843d1201 0x19246438db70a72 0x10f6466890f0c9e 0x1d1c5e386cb199d) (w 0x24e42bf892d20d3 0x41ac21e891aa0d7 0x243c49c8bfb087b 0x10f621e890ea0d7)) (q (w 0x327649281a31939 0x219421e90670c3e 0x243c49c892d0dee 0x271c4da443d916e) (w 0x36c482f49c78dee 0x41be37e8938a0db 0x2492835c11d20d5 0x243c49c892d0fc2))) (q (q (w 0x21943159066a0e3 0x22dc48789390dee 0x10f44428937125a 0x1e3a21ec64f0c92) (w 0x24b483789350c32 0x41ac44f478fa0e2 0x243c45b878f087a 0x1e3e0408aa2887b)) (q (w 0x17d249bc0f317c5 0x10045fc4aa38c2e 0x193432585171706 0x24e421e85930222) (w 0x146221ec90f116e 0x158428c4b839e2a 0x44437b83150daa 0x2b34393904717c7)))) (q (q (q (w 0x2c425fcc64b0c9e 0x2fe445b4f1582e2 0x1cce2b08732916f 0x193432586170bed) (w 0x2fe633c8c108c9b 0xf6a608c6bf0a29 0x22dc21e506b9aea 0x13646a9443d921e)) (q (w 0xfcc09884f90da2 0x12e43438f6a916f 0x3f826a9c23b088e 0x150c3e84f6b839a) (w 0x16c27f0c76f0eba 0x237a837c57b0aaa 0x11ac04748df8b0a 0x36ac240902a811f))) (q (q (w 0xcbc15e824a88d7 0x405c04f815f15e2 0xac60c084b10562 0xe4416a8361062d) (w 0xaf64e781e71b16 0x2254197cb0b11f5 0x22409582bd10ba 0xcba1b0c109109e)) (q (w 0xaf442e889512da 0xaf642781090256 0x4244c686c10f29 0xd8215ec2bd120e) (w 0xb744c689070cfe 0xaf403f80750fe6 0x19046f042bd8212 0x181403281f2865f))))))) (q (q (q (q (q (q (w 0xd5c5d443618c0e 0x2d9c5c68c070f2b 0x2d9e1428ba495e3 0xc6a5d2c16b1041) (w 0x1ae46174c0780ca 0x15f42068514985f 0xf6c67d8b609b57 0x740108017015a)) (q (w 0x405e6048852815b 0x21f448986191215 0x41c625d8c88a057 0x4192608c6b91821) (w 0x160471550658dde 0x18f42f150738306 0x105c788507587e6 0x2d2c22246818d02))) (q (q (w 0x14ac2ad4f118ace 0x14ae37184f909fa 0x8a83bc0871035 0x37dc04380810202) (w 0x2c6a83cc12f0252 0x2fe283dcefd00ca 0x13da5fcc6f3081e 0x1a0a83ed01b0aae)) (q (w 0x1b54764468386a2 0x5b469d507f8d82 0x7045e48b02a103 0x1d9c09a835ca107) (w 0xf7c28a41358202 0x2c44011476787ba 0x421600088c49623 0x17fa843c6fd120d)))) (q (q (q (w 0x97c1258aa70652 0xe241cc83cd0792 0xe6651589d88653 0x189c5ff8d431185) (w 0x2e8c47d90870e12 0x27663358f4e8bff 0x241a515c2db1751 0x28f42b08569151e)) (q (w 0x362c6ec4a3d8ad2 0xc5418b828503ee 0x1d3433f89bf0d82 0x2e6c4834dd98dd6) (w 0x26d43818741160e 0x376447d8a3d0c7e 0x28f678385ff0212 0x17fc375883915b5))) (q (q (w 0xaf615e8a3d11f2 0x26fa2ffc3470429 0x15846c348398e9e 0x111c2368f68947b) (w 0x345c03f8a549737 0x29566cb81e90452 0x35436888e905dd 0x14e432c8e511c3e)) (q (w 0xfcc36f87210e3e 0x64c0cb860a91d3 0x214c37984111a2f 0x163c2c48c889bb3) (w 0x41aa783cd1f1c3f 0x1bcc422842b1db2 0xb242ff4ed98822 0x338e15f8ce28bff))))) (q (q (q (q (w 0x29943e183250f2d 0x17444bd43258812 0xc3410786af1e36 0xc94659804d0616) (w 0xf9c1f288651092 0x19bc4318d2f0002 0x25ee2de81d50bee 0x67c65b82530419)) (q (w 0x25ee0ea897b14cb 0x201418582cf0f2d 0x419286751966 0x1340618ffa864b) (w 0xf2c655830d060e 0x30e19281d503b2 0x75400088651092 0x25ec6978c4510c6))) (q (q (w 0x16f41f383e503aa 0x65c0c98bca92f7 0x32de35f895c9797 0x3fe27b4c63f1b1e) (w 0x6440ca823d0dba 0x1d044d34ff9848e 0x287650e880e934f 0x203c375867b2021)) (q (w 0x3fee00d8015003e 0x7c4f885ff0fdd 0x3fec31f801b002a 0x3fee7fc88470fea) (w 0x21aa835c34714d9 0x7c00a801b1ff6 0x181c3448e0c9ff7 0x18cc2f081930dce)))) (q (q (q (w 0x1a260cb86d90322 0x203c3f78f6310dd 0x7c472848f1b1e 0x1b64319801b002a) (w 0x1b94066886e9c1b 0xd1c34488111c1a 0x1b6431985e10cb2 0x65c0c88ffb10b6)) (q (w 0x21ac7fc88470fea 0x1a2600f80150036 0x3e8a706cc170f79 0xd8c1b5880f0cf6) (w 0x3fe673d88029f47 0x2562382c7050ae1 0xd9c1b6871f08d2 0x305c3848a3b1b0e))) (q (q (w 0xd3480c87f1179e 0x18a46ec80010fe6 0x64400d8015003e 0x3d1a4acc8651092) (w 0x3e8a7fdc6110c32 0x6c00a8195003e 0x3fec7064fa38326 0x2f3a706c85f12b2)) (q (w 0x25643088e0d1f46 0x6c00a801f0fea 0x18a46ec495990be 0x256633589589ff7) (w 0x295a5e5c4111795 0xeb438f8f8f0cb6 0x15bc2b690190fe2 0x418c87f3069a)))))) (q (q (q (q (q (w 0x383443288490322 0x6c384885f1f46 0x25fa706c015003e 0x27cc42b80f701aa) (w 0xf8c2118a7315f2 0x216c80c8a5d109e 0x38344f887ef0c32 0x64c0c886290c0e)) (q (w 0x6c5e58853032e 0x100442f8015003e 0x38363088e0c92ff 0x64c706897f0c11) (w 0x25fe42f8bcb10a6 0x2f2e27c85390e49 0x25fc40186ed061d 0x65c0c9885f12b2))) (q (q (w 0x6c00a801f0fea 0x25fe321883692b3 0x1abc47487f10346 0x3c442382e905de) (w 0x6c00a801f01aa 0xf5429e885691d3 0x40b42fc8dff10c2 0x203c36386cd03aa)) (q (w 0x20ec3718ab912e2 0x190c3f781a50346 0xf8c1f685bd0bae 0x14e472884f90fe2) (w 0x7c38f872108d2 0x1844432801b002a 0x6440ca8eac90c3 0x1fc410a897e9c1b)))) (q (q (q (w 0x1abc70688471d42 0x1fcc1a688e910c2 0x25640c886110002 0x6c00a801f0fea) (w 0x383410a884690c3 0x14e43f787210d5e 0x140c4e884f90112 0x64452487f1069a)) (q (w 0x25643fa85eb032e 0x25fe00a801f0036 0x20ea728c1a31e8d 0x175c7288f8f9d5a) (w 0x401c2de897f07c6 0x6440ca8a490fe2 0x7c4ac85eb032e 0x25fe430801b002a))) (q (q (w 0x47a3c6171e8d 0x25fc816c84f1f47 0xbba4bfc86112b2 0x292442387f11ca2) (w 0x3e8c3f9834d10ba 0x644430897f01aa 0x7c3fa8959032e 0x213a430c01b002a)) (q (w 0x2ae441d497f8002 0x2ed453c880f1573 0x1fc41f186430fde 0x23a429c8ea109f2) (w 0x43f9834d1476 0x7c00d81910c22 0x1f6455c48e9802a 0x1fbc5da8d85101e))))) (q (q (q (q (w 0x1c7c51d84690fe2 0xd3438485eb200e 0x5400f801b09c6 0x65c0c88a4913e2) (w 0x21bc474902d11d2 0x6c4ac87f510c2 0x21863448015003e 0x23a61f185d11795)) (q (w 0x13540078daf0f51 0x212466c85230182 0x3fe2060c5bd10ca 0x2b6432d80c11476) (w 0xb2453681a911d2 0x2024309834d0fe6 0x287400d801f002a 0x6c00f80151012))) (q (q (w 0x7c5148a1c8183 0x30226ac01b002a 0x20241a684d501aa 0x256400d801f002a) (w 0x6c00f80150fea 0x3047af885a8183 0x7c3f981970322 0x1fcc7c7801b002a)) (q (w 0x5400f8191032a 0x8f41ae40c18036 0x3d1a123cd59048e 0x257440144d58c22) (w 0x1afc2a8834d1476 0x3043fa8809048e 0x218400f801b002a 0x19b438242478d12)))) (q (q (q (w 0x541a287f48a47 0x304068801f0036 0x6c00a9017101e 0x1a244308247003e) (w 0x34606d82448183 0x91606d84cf09d5 0xf12123c4cd0919 0x35474746898586)) (q (w 0x3040ba81291093 0x65c0c88f5e90b7 0x216e164885a832f 0x21240ea8b27106d) (w 0x216c07b82c90616 0x302424c0c102ea 0x242dc63f17fe 0x216c435486189aa))) (q (q (w 0x23a63a7898890cb 0xc424acc5571715 0x212440783870cf6 0x64c00d8015003e) (w 0x218450c467b8182 0x6540c88ead109e 0xa4c5d84849802a 0x1a43f78cab1bae)) (q (w 0x203c0c1812d1c9a 0x213c43088091812 0x6540c880c11d5a 0x27c600d801f002a) (w 0x964278897b0fe1 0x2ab406a87ef0dc2 0xcd40948e4d1ab2 0x215c2a38a3b02ea)))))))) (q (q (q (q (q (q (q (w 0x3024407884913e2 0x3ab442788611012 0x5406081950322 0x20ec26a801f0036) (w 0x13ac19a8ade89ab 0x25ee06a8d591093 0x21224f8cadf09d5 0x25ec17d484981aa)) (q (w 0x32dc41d8191032a 0x202426a88030a8e 0x20ec756884f10c2 0x540ca81910cf6) (w 0x3bb24bdc01b003e 0x25ec42b81830e96 0x218440484d51006 0x20ec0608ead109e))) (q (q (w 0x540ca81910cf6 0x21aa0cac01b003e 0x65606081951b76 0x13563a5857f0b6d) (w 0x17d62fb8d9b0be9 0x188c80c897f1bb1 0x14f46b2467b8322 0x25ee23785b290c3)) (q (w 0x11624bfc5550b65 0x27e250ec5570aaa 0x164c28f49f98216 0x2ae637184f69493) (w 0x3d2a226c6db0899 0x397256cc6c10d72 0x15dc72e4b278afa 0x25f60c1897c9717)))) (q (q (q (w 0xc9c11d838d06b9 0x2ec611b83b286bb 0x2eca5e5c0ef09f9 0x2ffe16a8bfb00c2) (w 0x32de07380ed1011 0x3366081810d1011 0x20226acc0f11c11 0x35da6b2c07500fe)) (q (w 0xbb26cdc62d081e 0x294410a42ed94a2 0x12cc25e8c7694a3 0x1e8478885a4897b) (w 0x1c2c386829f0532 0x234c4198721076a 0x24e40b4817502e6 0x36be1a9854d11ea))) (q (q (w 0x29c1da8e9b11a5 0x22f40a48109011e 0x1e0c3b88a750266 0x11847c684450eba) (w 0x323c47a89390b56 0x95c390870b0d5a 0x35c06e87250a4a 0x153417083531f0e)) (q (w 0x17ac338408f8ace 0x72c04c81f704fe 0x42418881651d8a 0x29d445e837706f6) (w 0x2014137875d008e 0x1e9c4dd8f8d0f56 0x159c2b088f51272 0x101c3b4409991a6))))) (q (q (q (q (w 0x3fac62985f90422 0x24cc47a89391116 0x29c042869a814f 0x24ac67886df1586) (w 0x323c6d780990cb6 0x1c8438586ad0d56 0x196429282570332 0x3e1c06b80dd0e4a)) (q (w 0x20cc2a682e106a6 0x23c0b788d302da 0x3ffc32d8cae811f 0x24cc49f90751256) (w 0x241c64788f51272 0x1c8438586ad19ca 0x196429282570332 0x2662a683530e4a))) (q (q (w 0x222c0d18ea11255 0x23c28540a78332 0x264495865b07aa 0x1ab449c893320ea) (w 0x19640cc87210e16 0x37406b80a70e4a 0x14941708f8701aa 0x15341a98ce5120e)) (q (w 0x3e343e18456811f 0x22f479a875d0eb6 0x21bc32d862b14aa 0x17ac0cc88f51272) (w 0x24ac36f8fae8133 0x35c053808f0132 0x66432c80d501ba 0x1c947c386af0d5a)))) (q (q (q (w 0xd4c39089070a4a 0x23e170854d19ca 0x26636d896315b5 0x10c27e86c715b5) (w 0x26417886db1c0a 0x1b6c3638b688133 0x3aa204cc0990262 0x264053c1b51592)) (q (w 0x26645289071372 0x24f213fc7071a85 0xd1c29240998132 0xdde021900e85e3) (w 0x71a203c3f31c85 0x3a6222bc2e11f86 0x3bc02184fd0d8e 0xbc222bc6db08ae))) (q (q (w 0x234c0cc83770a72 0x3ed4203813085e3 0x3544cd44078b8a 0x71c0cc840711a6) (w 0xbc6170845705e2 0x4ba203c3451e29 0x19c60778457806e 0x4a2178c2f11279)) (q (w 0x19c4564812d0f32 0x10c564467182ee 0x8da3adc12b09fa 0x266c4694771853e) (w 0x3540778ac90716 0x66458a86c70eb6 0x24f432080890db6 0x135c6e242f185e2)))))) (q (q (q (q (q (w 0x241c17880988eb7 0x33d416d824a8133 0xddc29c852485e3 0x348445e47838332) (w 0x26e445489af1006 0xfc06a84d70332 0x16823ccc907175a 0x3a7c6b645758aea)) (q (w 0x1bcc20b8b589337 0x24cc7ff8d289587 0x24ac26b81991322 0x1e640218d6f07c6) (w 0x35e23ccc099120e 0xd4c1774b598dc6 0x2da60cc89b901aa 0x1b8c45283530a49))) (q (q (w 0x2da427c84fd0a72 0x241c3cc84d70332 0x96412983b48f33 0x32be1b1850096d3) (w 0x3daa5acc4db16b1 0x201c33a4cf1867e 0x169424084a8900f 0x4d44014cf58b56)) (q (w 0x26e40d781b513b6 0x1c7a09ac907114a 0xb2c357837d16d2 0x66449c81351e02) (w 0x273c1da82730742 0xd341d78363117a 0xb2e3388920826b 0x41ac45289b9014d)))) (q (q (q (w 0x1b0459e40a78332 0x29c45e81350d72 0x29e1a683af06c6 0x66406a82ef1371) (w 0x23b403b8802826b 0x2e259ec8a91cd2 0xa844198181010e 0x2cf439e83b50526)) (q (w 0x1e7239ec88b0982 0xfa42d5856708c2 0x1c84150870b0e4a 0x1cf4490854d076a) (w 0xd3444588f51272 0x241c3cc8915014e 0x97401d8096814f 0x12f404f80b70162))) (q (q (w 0xee2ab855518ee 0x168c0e1809b015d 0x49c07480f11006 0x21c01d83771592) (w 0x5ac0b788331242 0xee0538169120e 0x29c01d816f0595 0xfc41e403b920e)) (q (w 0x27e3388906812f 0x24840f1808f1149 0x241c3cc8915013e 0x27e01d88d30132) (w 0x1e6448a808f1371 0x115c564408f8132 0x5d4490808f0252 0x712047c03b11a6))))) (q (q (q (q (w 0x98c01b88031152 0x26e47208eaf1bee 0x60c483809f114a 0x26601d88d3011e) (w 0x27e0c18ac90251 0x27e04f83530f05 0x26404f83530269 0x241c01d88d3011e)) (q (w 0x23e3a985b88077 0x37c204cc34d1ded 0x15dc55f409f8e9a 0x2be2588e44814f) (w 0x2d82058c58b2035 0xfd45e541358822 0x115e82f8d748597 0x1b8c26d80eb09f5))) (q (q (w 0x19c61a68ec6897b 0x330239ec08716ed 0x2a0c2d547838e8e 0x199c64a47998a8e) (w 0x20f6082851a8f3b 0x2cf622384510ab5 0x2da667d840d002d 0x14a424a846f1911)) (q (w 0x325611d81c89797 0x267c3988c251119 0xfe429a4c258e12 0x14d62aa8c8887f3) (w 0x264a67dc5991c91 0x4144234d6f8daa 0x12c48384d79821e 0x1b945e18af69b5f)))) (q (q (q (w 0x37161678f6a9787 0x228a6bfc4011afd 0x1af43804dd79b76 0x2de26ecc6e715ee) (w 0x4745c14df18e9e 0x142a5c1c561070e 0x22625dccd871772 0x73e2b08569039e)) (q (w 0x60c5b28a371359 0xb0c1c39042946f 0x151c582816d1036 0x22943848a371132) (w 0x184441d86f520ce 0x375c0008617113a 0x121c1b8880a946f 0x142c6c3831901f6))) (q (q (w 0x132c1d081cf1282 0xe343898736839f 0x34c433b81f31912 0x1bb46e8907b1cda) (w 0x22340e788a51fae 0x185c44e85c1146e 0x430886191dfe 0x73e0fe8dd71076)) (q (w 0x20ec6e88d311e0d 0x10042de8aa29017 0x19ac3318e531136 0x375c2718b470d52) (w 0x73c44b880b113a 0x30a354c4b903fa 0x351c62285f91a5e 0x18d444d85bd14ca))))))) (q (q (q (q (q (q (w 0x227c448845b0d52 0x227430b888d03aa 0x73c44b88a51016 0x34aa354cdd703fa) (w 0x3114431866b0802 0x378a51bc1d50dde 0x32243358db10802 0x18d433281890d42)) (q (w 0x185c4468a371136 0x375c0fe880b113a 0x225c3778e1f1a4e 0x349a51bc83b039e) (w 0x20ec70f8a370576 0x28de0e788970dde 0x66443486fb1135 0xa4c5fe820d0cd6))) (q (q (w 0x75430b8a370d52 0x7f441d880b113a 0x73c44b88a50dde 0x32ea354cdd7111a) (w 0xe2408883150d9e 0x225c45286ef0d52 0x12e46ea41cf839e 0x202e25285a08d53)) (q (w 0x4d47aa83ed1911 0x14d251bc4d71586 0x1b7c2988f0b1e5e 0x14d626b8a372006) (w 0x28de36f907d1911 0x10aa551c6631f89 0x2d963d184111796 0x206c0b68d4d0a61)))) (q (q (q (w 0x21c477884a3098a 0x14c45b2889d0c2e 0x34d2298c61107e6 0x3e646bc4b658112) (w 0x32ee2c58c889797 0x1e8c5b284b9092a 0x14c629890031dfe 0x14c629885351131)) (q (w 0x70c29c803f09fd 0x179432c8665155a 0x187c2e086df1f8a 0x47437b851e807f) (w 0x10a621484f889ff 0x128c2d5816d1c31 0x2d9644c85390a6b 0x1562693c6f71bb5))) (q (q (w 0x15546d74d2b8982 0xc2a5b2cb651a56 0x34ae35a84cf1ed6 0x2afa698c749178d) (w 0x10440524d4d8216 0x35363748d4c9af3 0x375637484d70a29 0x1bac4528edf1119)) (q (w 0x19947e24ddb8dca 0x38662b080a49c13 0x1ae427b83ed1975 0x2f2c28b851b092a) (w 0x36a224ac4d716ca 0x16446444bcb9966 0x5c41d94cbb8b16 0x13a47d584ea9b53))))) (q (q (q (q (w 0x390e0858ec09c3f 0x379a722ccdd0861 0x32ec28b4de78102 0x47455f4e498216) (w 0x190c76e4e518dee 0x187c5fc4e8f898a 0x17ce2f9873097f3 0x3a6676881750401)) (q (w 0x3a7e2db8b650b65 0x387a74ec41b1d39 0x32ea70fc4cb0ac6 0x125428b842d07da) (w 0x12562098077021e 0xe2609c0ef1825 0x1ae4764403981de 0x17e4200883d1c92))) (q (q (w 0x3a40ea889b0b7a 0x21c4423889d1152 0x125404480811322 0x2234298810b09ae) (w 0x392416e88789c93 0x2240408991108e 0x1d6a724c4d7092a 0x16c42380e90846)) (q (w 0x1b6c3748c130a36 0x42c26b8e491146 0x5fc16180b88eb7 0x39261c5888e9827) (w 0x49c07484952099 0x158469c888f02ea 0x2294446810b0eb6 0xa4c7c04ea19cf6)))) (q (q (q (w 0x22641d783ad02d6 0x3b1602f8d43069a 0x13ec29781770ab5 0x3a406981271d92) (w 0x2e7a768c6c90d72 0x3b1476888471d2a 0x39241b586b90e12 0x39ec452888d0eb6)) (q (w 0x135c75085190a2e 0x12541ee4e498216 0x20ec504812b01de 0x42c37b851b0eb6) (w 0xf7224ace4909ae 0x375475b8859018a 0x5f43a98b908eb7 0x28260bd85b090b3))) (q (q (w 0x3a9c4dd834b06e5 0x1c243988d8704fa 0x25621b9c7cd0f62 0x3f4c2ef4dd58ea6) (w 0x33263a48cc89c93 0x135c71a875b10a9 0x3a861b585a88eb7 0x19e03b841500cd)) (q (w 0x35a20c7c175031d 0x3ade04484110c62 0x391642284111c89 0x11aa762c10b0715) (w 0x40c3f9446b88fe 0x97c1414ed1821a 0x1ae4684425f864e 0x9f480042838d7a)))))) (q (q (q (q (q (w 0x3d5c18c85f31d4e 0x3b2a684c7090ada 0x105466a4ecb810a 0x13845164edd8dea) (w 0x1b842e08e0a945b 0x13845234ef18c46 0xb5419382f889c3 0xc9c0678bee864f)) (q (w 0x2fba064c6e10192 0xcb419889db018a 0x170437a80c90dae 0x230a064c6e105aa) (w 0x382c12540cf869a 0x7c37085c103de 0x31418b43278192 0xcb637a832705aa))) (q (q (w 0x6f42f0826b05f9 0xcb44d083318dc2 0x1bd400f80c9064e 0x204a064c2d50b82) (w 0x1fcc404880314e6 0xcb600a801b064f 0xc9c305806117b1 0x170437a8e7112ea)) (q (w 0xc9e064832d05aa 0x20244018f4f1025 0x39c44ba860b03e2 0x32416a85c10dea) (w 0xcb42008d16865b 0xf72193c6f5064e 0x18140c981f11ce2 0x3242e086f50c0e)))) (q (q (q (w 0xf6a4d0c677065b 0xcc42f280411dba 0x1b8416a85c1037a 0x2dc457243318192) (w 0xb542e086f503e2 0xf6c742832693b7 0x19ac06489db07ba 0xc9e7a189a1065a)) (q (w 0x100460b8a1715f1 0x1ef4429884f1a2e 0xcb433583270326 0xb5437a85eb0b8a) (w 0x179458183da864f 0x18140f883dd0382 0x32437085c10c0e 0xcb637a8327032e))) (q (q (w 0xf742ef868b0855 0xcb476e8e7107e6 0x1b842e08327032e 0x106c66a43278192) (w 0x19e400b432d8dea 0x1d9a20dc3db07f6 0x3d84383872d0ac2 0x70422483df0dae)) (q (w 0x92c55e841b0bca 0x345c0f7866b0662 0xb5437a860b0c0a 0xc9c19680c90dc2) (w 0x187c19384110b82 0x22e45988ace8193 0x406c2ef43278dc2 0x23e458e88968663))))) (q (q (q (q (w 0x228c00088968837 0x1b7c19846d7912a 0x11ee2d1847a8663 0x123626685410919) (w 0xfcc36f86371c91 0x122c2908a588b47 0xeb4398872f04ea 0x1c246db84691902)) (q (w 0x34a3b3c3471476 0x20bc26d80e9026e 0x4de1fa83ed07b6 0x268607480ef089d) (w 0x276e2aa8557105d 0x2c14390870d06f9 0xa6414f89db10fe 0x20640b58099075e))) (q (q (w 0xc0427c8ec10a72 0x4da50bc34d110a 0x285c1fa83db05ba 0x253c4454137986a) (w 0x18a446d8e0110fe 0x4dc673887d082a 0x21ec673887d1c46 0x277a4a7c3a10182)) (q (w 0xc4411589df85b6 0x18c452a80891d1a 0x291e1508098942f 0xc4207ec6e301f9) (w 0x7c40338d9502aa 0x57c4c5859680cf 0xf6c051813b16c2 0x268404383dd08aa)))) (q (q (q (w 0x4a40968b9d01d2 0x8fc11d806719ce 0x53c18a413b9c26 0x136c07482dd01a6) (w 0x5cc1a38b10829f 0x3f409d8c8902d2 0x1bd422784550892 0x53c09441558f1e)) (q (w 0x19c0aa414f81d2 0x3822033c6f5029e 0x41ba0a7c6df07e6 0xf6c699415582ee) (w 0x424033415f87ba 0x22da033c3a10182 0x70c077808113aa 0x40641f985df04ce))) (q (q (w 0x22de36f85c10c46 0x222a4c5c1e9142d 0x33dc3a385391476 0x1af43688aa509f6) (w 0x39ac33c84ad0c52 0x4dc61a844708a2 0x21c443e81f1068e 0x19c4c5894f116e)) (q (w 0x138c37a8ce701fa 0x19e1d080c10212 0x4de13984611375 0x32b41da83af0e4a) (w 0x12c57f48b79c52 0x11a452b404b809a 0x1c2451d871f0006 0x122c38487210a42))))))))) (q (q (q (q (q (q (q (q (w 0x2b2a001cc170632 0xc2a38ac6cb0e2a 0x1c7a323c3090c8e 0x253e1a583ad04a6) (w 0x268618c827d1b0d 0x27562aa855711ed 0x1bd402e828703e5 0xa1e30286090942)) (q (w 0x26fa250c7491d61 0x1d2c3424a178db6 0x295e3748b2e8d0b 0x353255ec11119b1) (w 0xe144f24acb8b16 0x2b3e079908293cb 0x271a26ac18309a9 0x13745c549c78222))) (q (q (w 0x1aa631a86a895cb 0x3b2a41ec4df1079 0xe141934aff8c82 0x2c0e769903a864f) (w 0x419a588c6e31f61 0x192c7ad4b1d8de2 0x5e6084817896e3 0x2bc25c5c6171bc5)) (q (w 0x11640564af18ea6 0x11d623a8b9a815b 0x29925cdc1931db1 0x111c6cd4a658c2a) (w 0x320636f904a97df 0x34aa158c5850561 0x33141b943d787ae 0x22de64388b686e7)))) (q (q (q (w 0x24544578eb91189 0x22e41538c58998b 0x338c0f48fe706fe 0xe241938ffe86ff) (w 0x31663088ce306fe 0x381a66ac4c10f05 0xd1c1f184e71386 0x2be406a8cf89387)) (q (w 0x2dd420083e313e6 0x11ec37d49f3884e 0x60c715447b8cc6 0x321c7d54af98ea6) (w 0x154466cc4e909d6 0x345e32c8fc499f3 0x19e42c2840f050d 0xfbc55142878982))) (q (q (w 0x34ae8238fac9547 0xe7c384900919f1 0x9646844cf98996 0x33e422186511516) (w 0x17ac2e284cb073e 0x2a2c6cf8d248887 0x132c21d85410ca2 0x5c1ee8efc8ca3)) (q (w 0x33e663b8021003a 0x17040008611050e 0xa1e221902913e6 0x1a8c303828106c1) (w 0x19dc60688a49a4b 0x2a8c35c86e11a4a 0x184426582870cc6 0x27cc2e084c10002))))) (q (q (q (q (w 0x19dc53042878886 0x198c23d85391126 0x1bd47358cf907de 0x184426582870192) (w 0x27cc2e084c10002 0x40c2143c4432052 0x26b223dc7470e26 0x224e0c18af90a52)) (q (w 0x2b240bb8ec10b3d 0x167e60688a501ce 0x200a530c7531125 0x132c73488db0b3e) (w 0xa1e221828708f6 0x110e5ba83e31755 0x306a2cfc5ed1b0d 0x279a2f6c6f113ce))) (q (q (w 0x3faa5d5c38f0182 0x336470787091d26 0x2ddc03b841d08fa 0x13a41f18b751d0a) (w 0x132c28186510aa2 0xa1c2e284c10c22 0x402466c42878002 0x2a2c6d0865099f3)) (q (w 0x3f6a2a0c0010a82 0xa1c26580010886 0x19466c98aac8887 0x16c429c8d3399b2) (w 0x4024695856102ee 0x42a08709073e 0x110c2f584c10996 0x37342d74d2b8e4e)))) (q (q (q (w 0x1a7c72984770802 0x362433b8747154a 0x132c27189f31a56 0xa1c26080010c22) (w 0x283c55242878886 0x27ce6e887828887 0x1b2c55382810c0d 0x161c2f642818dda)) (q (w 0x379478986b68bdb 0x94c12880cc941f 0x29b20cec19d041a 0x9461a880cd04ae) (w 0x2fe47aa83ef0159 0x2f825fcc5eb026a 0x326c4074be18476 0x246264dc3dd07be))) (q (q (w 0x2ac2695c91714f2 0x1c82558c6410e9e 0x23126a6c70b0a42 0x364e46888c3050e) (w 0x2dc2652cca50419 0x16845b9827d0906 0x17926cdc3191b0e 0x204a6cfc62307ee)) (q (w 0xbd26d0c105021e 0x18cc76b4de581da 0x382e0b58e469c13 0x2e421fdc3fb1f89) (w 0x22d24bdc58112f6 0x15f40574b918dee 0x9262428248815f 0x384e24184811b0d)))))) (q (q (q (q (q (w 0x1b4c16d8cbf0495 0x9dc13e85fa997f 0x39dc6ee8a049c47 0x349c36686d50a2e) (w 0x25fa6eec5930212 0x18fc76b497f8af6 0x11e623c80b89c93 0x2522729ca1116ed)) (q (w 0x8924a4c61703aa 0xa9e0db8c31054e 0x3e92618c5931af1 0x39c606f8d7988ba) (w 0x3dfa73bc6d91b1d 0xb242658e591e42 0x3ac66d3905c9d1b 0x2f0a765c74f1719))) (q (q (w 0x1ce25e1c7410cee 0x107276bc7130b1a 0x1240254ed98c52 0x29b438789ae8097) (w 0x33063a48cc09e03 0x162c28f84ff1335 0x3f324cdc4dd0de6 0x12e42154f078822)) (q (w 0x17044cd442b87de 0x13642aa89709337 0x3b407389749e17 0xa4c34d497585aa) (w 0x1a4e3498e868d37 0x190c7778d75045a 0x3a1c2088eee9d0f 0x1afc40a4e878c86)))) (q (q (q (w 0x286e16a8a1a9ddf 0x3c4608284df17e5 0x1f5a789c3c10e71 0x1dfc7a847d78c6a) (w 0x133426784451e36 0x1e6470f44cf8d6a 0x1b5c30c85a50ace 0x225c44a889f1146)) (q (w 0x228c36d8ec29e43 0x120409b4f47912a 0x35341d78e290b56 0x5bc1f483b50e4a) (w 0x224444f8cad069a 0x86c4e241378a9a 0x5d41c58ee30276 0x3a4a09dc1090e92))) (q (q (w 0x4dc4474f4b8982 0x225441d888d0276 0x226209dcf4b1132 0x3d467a58137826e) (w 0x2d9421a8ed90859 0x23841fa80811f32 0x226a7abc495020e 0x10b431a840110c6)) (q (w 0x19cc6224f5b886a 0xfcc1f6889b003a 0x3302339c1d51eb6 0x19cc44e86291ba2) (w 0xe3c25087491076 0x3bc07488470a6a 0x21c40ba81270a9a 0x3d2c44c87491d46))))) (q (q (q (q (w 0x14d644a84a11eae 0x3802214cb650851 0x22740e5828320aa 0x19ce0348cab0422) (w 0x311469781a5100d 0x3d5e0ea820f1b0a 0x3d5c44e86291981 0xa4c1508297111e)) (q (w 0x1c9c24a88971122 0x3bfc214813b0ce6 0x136c07488a91136 0x41dc43888470176) (w 0x1a4044808100ee 0x223a05dc8951e8e 0x1d4c83944299ea2 0x3a7c6ea89548ce7))) (q (q (w 0x169409e8a3a9e8f 0x149e2b4853d0a4e 0x33224d0c5691341 0x37cc4064f57871e) (w 0x25642df8e9e9be7 0x1d1c4bb45bf8e8e 0x5fe0bf8a349ebf 0x206a51ac62d1699)) (q (w 0x16042d74b4d948e 0x3e062c088969ec3 0x61a704c6d91c11 0x61e31789b503d2) (w 0x33ec7c3c3e91131 0x158437c8dd7111e 0x2da474b88469f1f 0x2afc26f8de70826)))) (q (q (q (w 0x3a5e41d85190a2e 0x3e3c374863f0216 0x223c3608c249f1f 0x22642b486f91bae) (w 0x30967c7889719f6 0x223c6128ddb0e01 0x33ec44c86f91bae 0x225c4d388a50c7e)) (q (w 0x1d4c82d4c259f1e 0x32fe3608cbe99f7 0x375e20b857d1e59 0x349c6c186bf07f5) (w 0x20ec2c086630222 0x4440538dd71912 0x3f721fdc8990dea 0x291c51d881b0a72))) (q (q (w 0x375e4528177069a 0x3a436a89a9108d 0xfe451b836301de 0x25542c2857b0632) (w 0x22544528dd70ac2 0x26a661288a3050e 0xc4407481f1108d 0x4241c38fb3173a)) (q (w 0x26a444789e9146f 0xfec44b8287112a 0xfee61288a31132 0x5dc51b8067111d) (w 0x16046b349a99132 0x3bfc4d486d70222 0x3094451889907f6 0xd3459043fb83fa))))))) (q (q (q (q (q (q (w 0xfec45288950e12 0x5fc5c1821e9353 0x3bfc36b81110a8e 0x22541fd81fd0dea) (w 0x26a44478c251146 0x3a5c2158cba843f 0x87c31181110822 0xe1c522442b8dea)) (q (w 0x1664051810902ea 0x9a40bc4a37911e 0x21c60981092026 0x343c2158a37098a) (w 0xfec37a883b1cd6 0x170476e89a9111e 0x211a0bcc21f0c46 0xc4416e81f10f1e))) (q (q (w 0x1bd418c8363062a 0x12541fd88970ad2 0x5e608488a502f2 0x5e4438883b1315) (w 0x44c50241798212 0x87e0f4817905ba 0x7a40bc84151c01 0x6c40418c9684d3)) (q (w 0x8fc10f8269108e 0x225a041c1e91076 0x158428984010a22 0x3dc38a8f9713c6) (w 0x7a4318900b1e32 0x5e441d808313ce 0x1b5a041c1790cee 0x228c438861900ce)))) (q (q (q (w 0x1cfa041c083184a 0x87e36684c91b9a 0x20c44786291639 0x3222041c1791076) (w 0x19dc23d87471852 0x92c5538a88847f 0x8cc2e086df029e 0x1c1c804414f8c46)) (q (w 0x15842b3873f1c3e 0x225426585470a16 0x100444c821f029e 0x39b433b8efd047e) (w 0x1bd444f883b0c46 0x226c2e0889702f2 0x164c68f40838106 0x1bd433b8a68829f))) (q (q (w 0x87e041811d02f2 0x73e3938749039d 0x20c0bc8593043d 0x70a041c1790736) (w 0xfbc7348d5316ea 0x110a0bcc6350df6 0x3a5a10fc4011b46 0x22942c98ddd0c86)) (q (w 0x314a119c6f70212 0x32b427585bd05a6 0x226c4388f5b1e72 0x10843848547004a) (w 0x211c21286350c86 0x20ec6c08e971bce 0x20c44e8891113e 0x309445182330dee))))) (q (q (q (q (w 0x13247be81090a2e 0x309427186d71a4e 0x36bc7f9423f9132 0x42411f80a702ee) (w 0x138c36b82330dee 0x2d444c4233984a 0x1b5c11985610b02 0x3932119cc2509c6)) (q (w 0x55c74b423f82e6 0x225c37b8e4d062a 0x5c465f8927060a 0x2ad444c823f1036) (w 0x185c801887114be 0x20ec08482330c22 0x20c44e8c251146 0x168c29c8a8482af))) (q (q (w 0x185c80188711652 0x30944518083113a 0x2fac15186b68467 0x3a54594423f8b7a) (w 0x8cc282823f1136 0x1cbc1b18d87112e 0x12543848083113a 0x3fca119c157112a)) (q (w 0x8fe18c856102ee 0x2ca469186531135 0x28ec29c85430aa6 0x1c24448889f069a) (w 0x19b4260823f0e56 0x225444e82330cde 0xfa2119c08302ae 0x125444b82698ad2)))) (q (q (q (w 0x2662151c157112a 0x28ec29c82330d72 0x22541518899069a 0x255472d423382ae) (w 0x28ec29c81770466 0x4241518899069a 0x55c180813a8467 0x16aa119c233114a)) (q (w 0xa8e2a6834d116e 0xb4e13882750bf5 0x1e921fdce230766 0x20ec4388c3f01de) (w 0x55c44a823309b6 0xfd45b2842c8843 0x6045a644259f32 0x312442384f31cfa))) (q (q (w 0x379c4388425085a 0x136c41d8401084e 0x225411984d91b5e 0x8fc452442582ae) (w 0xc6c0c083630b7e 0x218c52381cb1036 0x20ec6f388ed1136 0x36bc26d86d50d8e)) (q (w 0x2274210842509b2 0x55c44a82330106 0xc6e0848c251146 0x3d4445244219f0e) (w 0x135c44b84210ad2 0x22640ab88950466 0x34b42d041578636 0x3e1469342338a96)))))) (q (q (q (q (q (w 0x5d4447431b8712 0x1d24547442182ae 0x55c4478569114a 0x13145ef44258ac2) (w 0x2c09f44278586 0x4fe0ab888f0e92 0x8cc390852706e5 0xc044488e130e12)) (q (w 0x73c09d442b8b42 0x10ac452800b10e2 0x223c180854d084a 0x4fa005c42102ae) (w 0x4f4123413b8b26 0x384c384872106e6 0x1684541813b114a 0x108418088910b4a))) (q (q (w 0x225c24a88950a8e 0x2c44b8be30016 0x2e0ab888f070e 0x25b41e6821b0621) (w 0x1d4c0be83870212 0x55c44780830277 0x383a005c00b1132 0x185c5b985f90d62)) (q (w 0x1004208889d03aa 0x27ec60b87311c32 0x228c005888d1122 0x2272041c709184a) (w 0x1cac20084111716 0x228c005888d1c32 0x384c254413f984a 0x8cc57685a102da)))) (q (q (q (w 0xdc43cb87db027e 0x96444f8c8f0106 0x151c38487210e3a 0x20e005888d112a) (w 0x229209fc14109e1 0x225444c81cf0106 0x15047d6408390e2 0x185c384839f1c1e)) (q (w 0x225c36b84cb0ad2 0x227c0e788a50106 0x228c44a88711132 0x5bc7904083984a) (w 0x309443888950a8e 0x3bfc3f0889c82af 0x21c461288a30c2e 0x86e0b48128839f))) (q (q (w 0x1443db83fb0ec1 0x1e6471483d307d6 0x227c07b80bd0436 0x223c44a8547195a) (w 0x3ce4192421b81aa 0x121c2f886af1c1e 0xc344a4830b06d2 0x13a466f821b1ef2)) (q (w 0x228c447889f09d6 0x75444a8547184a 0x17e210dc00b111a 0x1324358830b1ab6) (w 0x299406142478d6a 0x311469788630b7a 0x13a410d8cdf07ca 0x22740ea824709d6))))) (q (q (q (q (w 0x140c448889f1a3e 0x22342c986ef0a8e 0x228c44a800b10e2 0x55c45281cf184a) (w 0xda43b040c3911e 0x151c72b80c282af 0x2264041888f112a 0x228c05d85348107)) (q (w 0x138c0058c25111a 0x22942148083114a 0x29640ea8a648177 0x15341af40c39e36) (w 0x224444f80c30906 0x8cc18c8f4f1342 0x223424a88970ad2 0x2272061c7090016))) (q (q (w 0xe7c56e84c9007e 0x73e24a88970e12 0x7544b5819d0ec9 0x73c78d8a59088a) (w 0x33847a789a11122 0x1c242b482330632 0x149c061889b07e6 0x2c4468495112e)) (q (w 0x226405d8871113e 0x13245dc40c38106 0x2ec01f85690d8e 0x22741f985c1112e) (w 0x184430b8eff0a62 0x226443880830186 0x238201fcc251146 0x5d41c5822d012e)))) (q (q (q (w 0x2784447803f0112 0x125444b800b111a 0x278444782bf1132 0x125444b800b111a) (w 0x20e01f86431132 0x7ec1fa83f31929 0x3a6450f822d13a2 0x224321800b057e)) (q (w 0x3b7c447803f0106 0x223444c8495112e 0x194462540838016 0x3ec181840b0d6e) (w 0x167c286839f0632 0x4265856914e6 0x3094451800b111a 0x20c44a85470e12))) (q (q (w 0x4f424640979132 0x168424183711376 0x8cc3888d870632 0x964448889f0b4a) (w 0x1c245908547155a 0x4fa05dc00b111a 0x227c78d879908ca 0x151c55682591122)) (q (w 0x2c44687091642 0x2ee05d856b0aca 0x16ac0b4810b1c99 0x223c15f86a30946) (w 0x206a061c03f1132 0x1a8474782931b52 0x190c06183a10eaa 0x305c3358aad0cb2)))))))) (q (q (q (q (q (q (q (w 0x151c04b88970176 0x1c9c01f8083112a 0x2852041c899184a 0x3a9445240978e92) (w 0x223a01fc03f0106 0xa8a01fc03f026e 0x1204151408382de 0xd3405dcd4d0b56)) (q (w 0x4de2df803e8187 0xa1c44b857f1d3d 0x30944518137112a 0xfc0bb803f0e8e) (w 0xfc260823e826f 0x2294005888d06d6 0x3fd2005c88f026e 0xdac0ea86171afe))) (q (q (w 0x27a43a98f46826f 0xfc2cc800b0742 0x22541438f80827b 0x228c3a98e9f027a) (w 0x2c1d089e9184a 0x2022005c03f0b32 0x26c0488a2f01ce 0xe0405b80b902b6)) (q (w 0xfe42982910776 0x1cb41a784831e35 0x133422e8a29128a 0x38454984f10d5a) (w 0x2cc209ec5490b42 0x21c09fc6891782 0xfc42982910946 0x5b42518827010e)))) (q (q (q (w 0x16942d088c502d2 0x56e4848549016a 0x214c148803f027d 0xfe2628175010e) (w 0x1d3c1e487950799 0x67642982b2827f 0x2cc40ba8b67143d 0x26520cec853033a)) (q (w 0x2243218a131a32 0x1d2448a82bf10a6 0x24240f188f90a8e 0xbfa0cec19d0ea6) (w 0x32920e7cf43157a 0x160c5c7421b839a 0xa46006800a847f 0xace37d87e50d51))) (q (q (w 0x19dc2e0861f06c1 0x28ac5ca43618dda 0x2cc400543bb879a 0x130431489f287f7) (w 0xa74046825a8843 0x95632e8255033e 0x344a12dc4631581 0x1cba14ec5790b06)) (q (w 0x10961b581d51a96 0x72214c5811481 0x1f12215cae5164e 0x3712221c6bf0d8e) (w 0xb54756445d85a2 0x15a41cf8fac88c7 0x12360b68b048907 0xa4c129865b0589))))) (q (q (q (q (w 0x3e742ea90231ef6 0x280427842c58e12 0x39640688aea892b 0x402433044cd8996) (w 0x1a0c26687fd0e3a 0xb243b787090ad2 0xdbc7d344cd8a8e 0x318c3988dff01c6)) (q (w 0x13ce0d181d50c2a 0x13cc5398f3706bd 0x3a343418e590f96 0x151c265876f0592) (w 0x3232279c5690e12 0x11946ce4505867e 0x1c94298c5d10a27 0x38c2748f330a4a))) (q (q (w 0x151c5908b090d5a 0x17446ce45358592 0x26bc56a84f10062 0xc2c13b81da8a97) (w 0x2afa0edc2c90a02 0x26aa2bcc6ef0b12 0x16fe07885a38aae 0xcca2eac79919e9)) (q (w 0x17ee125838f154e 0x18c607381051d51 0xa9a328c0890fbd 0x11dc33442a798c2) (w 0x18a42088d7488ef 0x1b5e1a980cc8d13 0x77238ac2bb0f39 0x440408b771db2)))) (q (q (q (w 0x77633983f1088e 0x2d423cac55719f5 0x1d4c0be85b71b7a 0xa1c483479d8982) (w 0x7743ce47a5922a 0x213c143885283bb 0x224c2ae89ac8f3b 0x39ba3dbc75302fa)) (q (w 0x4ea3f2cd13050e 0x841ed83dd16c2 0x2a09dc459003a 0x1d4c6de44599712) (w 0x206e16a8e028ffb 0x16602c80570621 0x4ee09d817d0ff9 0x1edc09d855519f5))) (q (q (w 0x15dc4bb413b83ba 0x243414388fe8f6f 0x20ee688800a8ffb 0x1e7408c81130891) (w 0x15434341138f2a 0x2fc4f286a70e2a 0x111c3a982bf0c86 0xaec79f81f680ab)) (q (w 0x302c1e683110892 0xe1c02a87531b2a 0x1e54089879d02fa 0x1560ee813b0ce6) (w 0x42480982bb0789 0x3f400540bf870e 0x44e1948b1c81fb 0x2fea08cc25705dd)))))) (q (q (q (q (q (w 0x360068d1102a6 0x198209dc2a71969 0x54e23084a90ffe 0xd0429382331b35) (w 0x15343848a3b06aa 0xa9e42281f683bb 0x28ea0ddc1bb1bc9 0x54a194c3190572)) (q (w 0x171412c8e1302da 0x2ea45b78aad0b42 0x28ec1948335057e 0xc440c982ff0d72) (w 0x5d42d2800b070e 0x6743f543298a9a 0x2adc19485610ad2 0x6d461d43298016))) (q (q (w 0x190c40b8089045a 0x417c35243c5857e 0xca6084832888c3 0x23ec078878f1035) (w 0x23ea254cee50002 0xbfc00086c71472 0x12a406483271fbe 0x268c00044a990ae)) (q (w 0x21b41bf865111f6 0xdfe42b84a90c86 0x326a254c6431cbd 0x2adc48442a7854e) (w 0xa34230437f86fe 0xef459884d908ee 0x259c6e58f2b0782 0x1b8c6ac8b031fa2)))) (q (q (q (w 0x3d0c772800111f6 0x40c1e289091026 0xb541bf8111021a 0x2c02a832910ae) (w 0x265c6e88e20851b 0x344904329878e 0x64c006437f90ae 0x1e9c32f8796801b)) (q (w 0x17e42438675100a 0x323c355870b0bee 0x24cc2a687250e42 0x3449c88f51fd6) (w 0x22e41378bed03c2 0xb540e581931662 0x361ac833506fe 0x2ecc43788b91e4d))) (q (q (w 0x3616a8359001a 0x21bc1938c591b11 0xec3718ac686ff 0x4ec7f543bd920e) (w 0x4ee308886f1ffe 0x4ec7f380c91b11 0x2adc48a413b86fe 0x341de813b0002)) (q (w 0x1954194413b80aa 0x1d245ff83299766 0x3409d86f10712 0x2c16a8055051a) (w 0xd601a844e801b 0x407209dce4b0151 0x82146cd0d186e 0x1abc6db437f89c2))))) (q (q (q (q (w 0x11e02381a6877b 0x30021dec3bd05d1 0x14e452843c58db6 0x127430441ed83da) (w 0x68c1a38f66878f 0x38cc47d8621122e 0x231a230c8b10c4e 0x3bca230c4611be2)) (q (w 0x262466e81870d1e 0x1b9c03c8a551b2e 0x22c431082e10c4e 0x61e230887f10ae) (w 0x23ea230ce4f1161 0x3c7223bc0f3167e 0x189c5ed874f1666 0xcd423b86dd05aa))) (q (q (w 0x248438484611046 0x22c40c3800b0dfa 0xcd45b588fa88c3 0x23ea23bc82301e6) (w 0x204c075849d9c72 0x1b9c3e28bd908ee 0x118446382d50dba 0x2f6c37e874f1242)) (q (w 0x189c45881870016 0x68c1a98f66830f 0x11de2608e5288c3 0x20d433b86cb1b91) (w 0x149e08a880e89c3 0x7b20c3cba3030d 0xdb40d34651868e 0x12e405441a7875e)))) (q (q (q (w 0x15c29340a9895a 0x137c5de880e80af 0x1a2402b851b0da2 0x1b9c2c580a91a6a) (w 0x15e45784110c4e 0x104402b8c110e01 0x15e31386e7115e 0x15a46dd83e9114d)) (q (w 0x61c02b8d3d117a 0x35dc251835e8a4f 0x22b42a38a730802 0x1bf45f7859686bf) (w 0x2a40c385990c42 0x63429380570a06 0x1bf41af88bc8153 0x15c0c680a90896))) (q (q (w 0x15e0c386270c42 0x1a3c3fa83f11469 0x2bdc1968e6b18e6 0x189c37386d109ba) (w 0x2d745bc874f030e 0x3762054c0570822 0x34843fa8d750d1e 0x189c2088b5d0152)) (q (w 0x2de43a78057030e 0x37644ec88c48153 0x1d3c0c386270152 0xe644e340a996f2) (w 0x189c37389b50222 0x2a2196c057030e 0xaf436e800b153e 0x15c58b81870db6))))))) (q (q (q (q (w 0xaf47f689148153 0x1b9c597818d065a 0x2a40c3862700ae 0x2e1a02bcb790e82) (w 0x303400540a98c5e 0x18bc59789150996 0x1b7458b41878dce 0x3dfc310892a865b)) (q (w 0xcb400580570592 0xcb46fa81871116 0xd7e36e83c2830f 0x3a1a151cd4d0545) (w 0x3adc03c86bd1c8a 0x15c18083c30112 0x61c1af862d09c6 0x3b54368850680f3))) (q (q (w 0x61c02b830100f2 0x241a03cc6e71bd2 0x310a03cc079031a 0x158c26841878db6) (w 0x134636d8e1c8733 0x23ea0efc27103bd 0x2c5451d874d0a9a 0x1c0c31786e7068e)) (q (w 0x1bf403c45278c5e 0x2a293c5270b2f 0x2ac2293c52706be 0x2c2c00546218dce) (w 0x23ec37e80790c42 0x18bc29388c31d9e 0x149e31786e7162a 0x340a310cecf1211)))) (q (q (q (w 0x171c536462d8e12 0x39fa2e3c3470c5a 0x171c30d87f707b2 0x7f42f586f918f2) (w 0x1c2426580571236 0x123a1ecc6fd00f2 0x231c1ec800b0dba 0x149c37380a91212)) (q (w 0x28ec2cb40a99b76 0xd7c00588c5068e 0x3d3c03c43d98a8e 0x376433583d90dfa) (w 0x2a46dd85270c5e 0xdac39985148153 0x1af441a807887b3 0x2a6430345978786))) (w 0xf0c35e82c90dce 0x171e02b85970c5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,38387305941911552959955004),(2,17614035657403322253988199937570127876),(3,1491011),(4,1436703261813415940),(5,1474612),(6,106115153993780),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(25,62871780490838325389951121),(26,7637681711578803675270),(28,120960574365829),(29,139649050722388),(31,963876435277258838),(35,2738387770309116216105238545154068),(37,47832446869511),(41,572024227247915055),(42,123708011634809),(43,16711999542),(44,104465886683271),(51,127007888695361),(55,79792683055667943508590596),(56,105565264281664),(57,468412297619251205),(60,139654688727166),(62,959381083127947397),(65,436898647113220161),(71,1013430876397641888),(75,1148524020603625632),(76,4362469393),(79,16711983329),(80,81917978796085),(82,14899929286),(83,1108009218089869462),(84,136904701558953),(86,8302016736099391078502),(87,1121520017039089871),(88,8449613206687674122437),(90,53332622876737),(93,29319956421396216265801760),(95,1040437629412630688),(96,1573027),(97,3579096242846217805856),(100,127008962437301),(102,8523710524),(103,116561118134333),(104,14647097636781151133702),(126,1108002618603749428),(137,77380661335251488129433760),(140,490925348289355796),(141,122060220784775),(152,125908377288852),(154,127008694264004),(155,549710361891531115279700910121),(157,68010194902612204447858742),(158,314468810091798112895806922805),(159,9187347847901191880864),(162,51130982113313),(166,1182071540035946371522012016151145408788529192),(167,140203236450472),(168,7674638251220450508936),(169,4021840612566875078672),(170,123709756711120),(171,117571946960034927953240108),(173,8265105214854247661653),(175,8523125425466923597956),(188,9371981943267929989300),(191,12953239697),(195,9187469457735514620052),(196,1153061707910340784),(197,6235476935654773530676),(198,16711999701),(199,106114214707348),(202,1335399),(203,15369674915),(206,963876435277455446),(211,21103644618587364169430307100682256390),(213,14315123785353289572356),(214,10773348927599370608644),(221,103366241132677),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(231,9076829513045654282326),(236,468430989786751023),(237,17614360195764928077464281604348329988),(238,572010485298946114),(239,1182078347511094949242299233910569138758418471),(241,1008923427472842921),(246,7858781405290879688745),(249,819750800968704134),(250,55531511750701),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(255,2398355985748178935849),(256,11208491143),(266,454896551270432809),(267,631419546256333135290557579426),(268,69822218338743175975985174),(269,3837170492802037260324),(270,1008875592206434356),(271,5192871331629502504871210376814693),(272,463918595878346759),(281,67076719624269),(283,14905446628856175190060),(284,1436706559140151340),(287,1153061707440578720),(288,9408870925062982385760),(290,50583239565331),(291,609133602643964089856338354214),(292,8523472967),(293,102266259734690),(296,69822679785517),(298,3837377684773041152017),(301,8187912261),(303,105016045478050),(304,1153052362061512877),(308,69825498636353),(319,16845119553),(320,631425288912419899384035377314),(321,140204176105638),(323,123703179010133),(325,127008962699430),(326,122106193731489567057715232),(327,454899300049502253),(328,1148524018724503604),(334,9408852910117939150934),(337,29319956358345821482614816),(338,32038895664264827462058000),(339,532366811364724953549338869814),(340,837766848812695697),(342,1153027620231151791),(344,8301967167362673287304),(345,9445764402760879775782),(346,77378373736312819101745312),(348,869291495843684413),(350,136903426236500),(354,262724574399008686196840451803152201981993),(357,134154714497157),(361,468430990793383983),(374,414364154623983636),(376,74356059173766546995822742),(378,103366241058964),(383,1107989974220185750),(386,572010484829167648),(391,1108016365720846502),(392,104465886920854),(393,116011228913830),(396,8523595838),(397,1148539965200146615),(399,33539064520742),(400,292763115857379348),(401,3837314625581896466439),(402,6328060360181297961070076001270360651977022056877330660638724),(403,8449478085502700003490),(404,5192928282310922377770136589713542),(406,16711999669),(407,17114800297),(408,71335183677961896652873934),(429,12886450356),(430,140200551882927),(431,136904701288617),(432,9408879935012090527912),(441,314465183056012789434508877878),(443,120960574595205),(445,106115690905654),(446,38085074311363111413989420),(447,609140252142259762632718696595),(448,106115691282594),(449,1148524020670759074),(453,12953239688),(456,105015642783906),(457,906210194384796718875747663942),(458,140200551743650),(459,1008885487811174433),(460,53332421566486),(463,69824827506767),(466,3579091739246523310141),(475,463904850171043881),(476,10738622600),(477,5192905994554511962463921920819360),(478,486424497910882324),(481,136905574113449),(482,1121520016569147575),(483,8560329704324594188454),(485,468430992672546863),(487,1153045212618424485),(488,80273342496835),(489,3689691126247949647876),(490,262474421489161483201370275844),(491,2150145892881106406623418683408388),(492,609131486839735675079111483447),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,6510329921),(501,1459221259950268420),(508,1031448024021835924),(509,869298643609600052),(511,1026937276964839556),(514,53332153114692),(515,436884901539946513),(516,1468220762757849094),(517,1468229558850871302),(524,15101255815),(525,963886880570130482),(526,1035945575865442438),(527,4706088545150464891001834642219144),(528,1148544913673560226),(530,4685968447310448222249),(531,106113610686599),(532,1108009217821417622),(533,9076811512392852275335),(540,1148555359436914878),(542,7181353014),(543,184724061036560),(544,486439341452091430),(545,950360138837049492),(546,15053020595190753755202),(548,923326993851793540),(550,75263897394257518854242500),(551,932334193106534532),(553,1117016417612955768),(554,986377388634980484),(555,127557980176517),(556,9445602261083559821364),(558,262463237633895815541051154436),(559,31435797989182994966487072),(560,55531041890345),(561,117110270763172),(563,539061437393782748522743209248337298997254),(565,468430991934496847),(570,76775349870719781284741294),(571,9445777924561254482056),(572,66800826302577616448790664),(573,140203236532443),(577,314468810276279067181973127244),(580,38387453479846891496267846),(582,572010485164728337),(583,136905708437673),(584,140754200477925),(586,110016271425549869557055508),(587,1076480171736342663),(589,1157548810567663656),(590,1008922873287147585),(591,131401304367238),(592,17114456257),(596,106115020202153),(599,932341890627543176),(606,120960574726291),(614,314466996703037165753915056169),(615,21103644581454906052675932435790618668),(616,1121517267924459716),(618,1148541614467711169),(624,1153061709051388094),(630,136349576364152),(633,2576128493481046649939166358839337),(636,120960574849172),(639,999917328870719671),(640,34088551882774),(642,6174498869),(643,15503909074),(649,490947339595644932),(651,122060220711062),(654,17114521735),(657,21103746043025966528323443807335579714),(658,50581561843748),(659,136904701190228),(661,8265100723905849893012),(663,1098998719897100436),(664,490930295487635460),(665,1148554810553598177),(666,436895897126101045),(669,9076843046387410395302),(671,53332622925856),(672,66526561099861),(677,27808430139932813449068564),(684,15034196180),(687,1108003718115508390),(697,74960484937854440364720150),(698,866596112242166784197556568142),(700,140202431144086),(715,136904701190270),(717,7248248883),(719,4685945929314257789010),(721,123709353992340),(724,436884902143926289),(730,9445746397715198877729),(735,123709353992373),(737,15436906723),(739,9187550532423605821493),(741,4501496501875354517541),(742,4021845122213212553269),(745,1153027619761291424),(746,12396648917279913017360),(748,468429892825489444),(753,1062977070777794724),(756,88517196365909),(758,9445881507351610359970),(761,13503588686185123004494),(762,98531513050719486512644174),(765,631407757643117854173751951514),(766,114905475432480),(767,454899300183744553),(768,14832099388),(772,1071984270166769830),(774,125906229469331),(784,9187523501481603629142),(786,1148554259388268664),(792,118209648074899),(803,88859811125191751070040070),(806,544994385696464934),(808,7858781405291215233065),(809,67076987822125),(811,105014568083509),(816,1639370194458083372),(820,130307430383788),(824,69823350890528),(825,15101255873),(826,1648386740299874350),(829,1040457418943701096),(831,16711950505),(832,9408884439714182652111),(833,29140413947945),(834,1148541613930717359),(835,1144045712428351662),(836,127008023117957),(841,8560329705974398591153),(845,1031417234407358513),(852,140752857964720),(875,8523710517),(893,15369609380),(894,17114800359),(895,1153058408100176040),(897,17181909224),(898,262472306053458114634320543810),(903,32038969464754120205443078),(904,69825297080375),(908,139654822838458),(913,140200686035106),(916,6678189784575951675460),(921,122604070223934),(925,1153061708313116862),(926,127558449922193),(930,140204444647617),(939,1751936540138848260),(940,53332018872340),(941,9187478468785342161058),(942,1787965337157812228),(943,75264192591709437846044764),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,4685932398172464201781),(948,81073589989720068),(949,130857387729111),(950,3350793),(951,67),(952,122105418783589787157012497),(955,3318037),(956,3173137230899041058820),(957,3252503),(958,212945636320753039272520499204),(959,3350807),(961,9408884439714115485872),(963,8301904128514842706080),(964,77380661339775981498007756),(966,3350821),(967,14295416965),(968,3252519),(969,252559716987521837668862312452),(971,1769972931565568044),(972,53332018831392),(973,1783483730447679532),(974,1013427578130948217),(975,1819512527466643500),(976,1842030525603495980),(977,127008492937429),(978,9371959417022582866041),(979,14499618272979467206722),(980,14794766178158820032578),(985,53881573171255),(986,53332018733109),(987,1153045214430716119),(988,3219781),(989,8560316187478397616260),(990,89618654216292),(991,53500871151672242982952998),(992,633902377325937933076073472041),(994,9076897063191639670932),(995,3285319),(996,3318087),(998,14942340130748496445506),(999,14942268070955837972498),(1000,14610298737421724516418),(1001,302090316577803481804960055340),(1002,224307217989731),(1003,8597178148228798087304),(1004,257522056647699677509469937670),(1006,3318097),(1007,8449478080004202184840),(1008,140203236565207),(1010,68010121097625910757654649),(1011,3318111),(1012,127008694263970),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,954843394345042004),(1018,864771401797632064),(1022,8486515701484524347494),(1025,1143994578694602878),(1027,311994440469399473598249353220),(1028,963850593599782998),(1029,436900847076106257),(1031,819735405523927094),(1032,1035908187637710950),(1033,1008886589873487968),(1034,1098994319703179412),(1035,12953395363),(1040,292763115588943889),(1047,981897982156013608),(1050,140204444541154),(1052,136905573802167),(1053,9408839382824301903924),(1054,135254360244371),(1056,122606351818844),(1058,15503909011),(1060,103913848799317),(1061,77682671420237203461447816),(1062,10738647061),(1064,140752589668497),(1066,1121517267924459668),(1068,123709488234689),(1069,2039971),(1070,99515802632276),(1072,7248552027),(1073,544992186539229222),(1074,1335416),(1075,14462814842529937571886),(1076,544996034964398118),(1084,8486470663287281696936),(1091,864790642713690166),(1104,4706088549381926692652158079254660),(1108,15369674899),(1109,8449568160235771043890),(1120,3984965149812410720297),(1127,572024230267854903),(1131,3837377668281373466665),(1133,15503990919),(1135,1013430876330262673),(1137,554003234286264358),(1138,16711983287),(1139,125908377272456),(1140,16711688361),(1141,7248453692),(1143,9003038028203050582164),(1145,1116972980930379896),(1147,1117012568181407864),(1153,1153061709118496958),(1160,99516742271076),(1166,3689691127350883926025),(1175,6752310062980900307046),(1179,1031441424804364421),(1181,12885778485),(1183,463924093772251215),(1184,51682885672982),(1185,59379802611780),(1187,9408956488511254487160),(1188,4464575975085928947734),(1189,53332622811168),(1190,927845989125062799),(1191,67074571878445),(1192,1153061708313116883),(1193,67624126308374),(1195,51682885394454),(1196,1153045213960839328),(1197,1148539965200285846),(1198,17114521810),(1199,116558367064148),(1200,123709488226454),(1201,135802303979668),(1202,1098995421160833157),(1203,117112082702469),(1204,138003004956805),(1205,468430991934283783),(1206,15100723336),(1207,495453140528439366),(1208,120960574963893),(1209,571992890495377430),(1210,9076694401208408096917),(1211,140752589668572),(1212,1148524018187550862),(1213,1153045214095057056),(1214,1148541614937571521),(1215,1153045214363558048),(1216,9445881510652762488994),(1217,82472499675200),(1218,9445881521099733975233),(1219,1153051262079860905),(1220,17181909161),(1222,140200014921878),(1223,9003074083391570215081),(1224,127008023134358),(1225,135255031472338),(1226,869298093988085922),(1229,70126220964855271566917800),(1230,135254628819094),(1231,572024229194113079),(1232,69825498636335),(1233,8486529217774857560160),(1234,32040297805993102333558828),(1235,2089209),(1238,140752589652128),(1239,30240126828564),(1240,959359089606295592),(1241,756686656652083240),(1242,136905574121655),(1243,1116974629257904180),(1244,1143996227424780340),(1245,262470492037476332793191841836),(1246,9408839381174900383916),(1247,140754200461495),(1248,968383332164452484),(1249,70126146529278156947759125),(1250,140754602696880),(1252,1121523864993710215),(1253,1148522370866495638),(1254,15100993672),(1255,104465886945415),(1256,8560325195776425787526),(1257,454899300049428500),(1258,9150598491986426708088),(1259,105015239254048),(1261,8302030245798761267240),(1262,127557107761288),(1263,860288146155643045),(1267,1148522920622260386),(1269,954851638131720256),(1270,963858837386477632),(1271,1044941227764777096),(1272,50583239622676),(1274,125909182636167),(1275,9408852891972372971662),(1276,15101255878),(1277,69825498669118),(1278,116010759012502),(1279,7010483406423381401742),(1281,9187302802008508219542),(1283,382843355278901268),(1284,1013431976714698897),(1285,1004372540053184550),(1286,123615875171906914477318165),(1287,2474706541639984282934696663859250),(1288,9445746390018014355616),(1291,140754200207543),(1292,10134519894),(1293,968374537346662550),(1294,1013431426489106595),(1296,35737685082132),(1297,35737819324436),(1298,8188076085),(1299,74961813071869564577718292),(1300,32989040254996),(1302,74357940935342691024519315),(1303,87970997764241),(1304,88515048603696),(1305,1148541614467629239),(1309,8523579452),(1310,14966317166),(1311,571992890495352870),(1312,1108007568553975958),(1313,69825162911797),(1315,4362412049),(1316,9408947481311798935702),(1317,127557107744904),(1318,127557644689544),(1319,3557179428),(1320,454914143926263849),(1321,105007051849766),(1323,136904768676021),(1324,274854729019115366590001463342),(1325,12684615777),(1326,1112516666678870180),(1328,15101288641),(1329,35737685065760),(1330,463926289976598566),(1331,3911173669917072728105),(1333,16616688747296235092697038377055305734),(1334,32989040255012),(1335,17114259637),(1336,554002134774620196),(1337,572010484829167686),(1338,391858251249393671),(1339,34088551882790),(1340,463926291520200745),(1341,135256373731543),(1342,122060220833975),(1343,81919790981188),(1344,15905800284),(1345,5704917069),(1347,66498779337645340180627590),(1349,7248502869),(1350,3837377660034230853670),(1351,140754602934455),(1352,571992890495377446),(1353,53332018872373),(1354,69822679752751),(1355,9372062948129248026684),(1357,14429716615),(1358,3959857188),(1359,572010484694786101),(1360,77380034150470326601253037),(1361,134155922612429),(1362,9445804950009255952588),(1363,1148555905367113890),(1364,9076622340864584368191),(1365,114905475416096),(1366,8523710556),(1367,414377898519330836),(1369,9187541525778134745284),(1372,990909030104334517),(1373,83017289097254),(1374,100615448461398),(1375,1108007568822427798),(1377,1040455223410835663),(1378,1116993323036344440),(1379,1098981675453816996),(1380,139648111247486),(1381,16711901399),(1382,105011884277870),(1383,1044961021927006341),(1384,1035927981732978822),(1385,4058752127206357917734),(1386,59379802611732),(1387,7248511027),(1388,134702456709255),(1389,16712122612),(1390,572024229798355023),(1391,6174695484),(1392,50583239688252),(1393,53332018757652),(1395,1098977826827509908),(1396,69825297104947),(1397,53332153114644),(1398,53332622876704),(1399,1819512527936528430),(1400,1013416031178473632),(1401,13429680096205456506924),(1402,1148553160883396798),(1403,9187550532977523703905),(1404,15101313217),(1405,76774611343354311962173478),(1406,30240126844950),(1407,136900540416145),(1408,91812912316438),(1410,572010485164728352),(1411,1121531010141839510),(1412,50581561843732),(1413,8523620405),(1414,9371909852130196578344),(1415,1148553160883421371),(1416,117111143235765),(1417,53332153114677),(1418,136905708339413),(1419,16712106215),(1420,10067517576),(1421,140203236565158),(1422,9408884439711967797410),(1423,5704704053),(1424,67076719550524),(1425,311992929939422362203222278210),(1426,127558449938628),(1428,125908847075538),(1429,67626274054214),(1430,1031424932129833108),(1431,136905708339381),(1432,869298644079460514),(1433,9002875904114224939156),(1434,15905554492),(1435,1013430876867526816),(1436,8486470664935945076903),(1437,8302025743298712887456),(1438,15034196175),(1440,8523522101),(1441,5839167508),(1442,5839167541),(1443,1153052362061488304),(1444,67623992074276),(1445,53331481591825),(1447,1153027620231045280),(1449,5704925204),(1450,123708347285640),(1451,32947139744644019507281964),(1452,117111143178387),(1453,1108009218089869510),(1454,118210789040275),(1455,77077322904563873509294228),(1457,1153061709118447799),(1460,981902929958592674),(1461,8523522108),(1462,136904298651829),(1464,4095636594410358423596),(1465,314470321470415540720478142508),(1467,127558449922184),(1469,990909030104211589),(1470,1148544913472413846),(1471,32989308690452),(1472,127007553274052),(1474,1098977826827403397),(1478,1153027620096721056),(1479,1153045214564835488),(1480,1112515566226948150),(1481,1153045214095073440),(1483,9076870067985174544455),(1484,609136323133165828765366542398),(1485,8560329699926749085863),(1486,10738647173),(1487,1098999269653364869),(1488,136904768790711),(1489,16711999713),(1490,35737685008401),(1491,14905446623357811671084),(1492,106115355779234),(1493,140200551833772),(1494,125908511531156),(1495,114362497957957),(1496,122105418783585388640698400),(1498,38387232159450402621153321),(1499,103366240837765),(1501,9999917138),(1502,9076843046387410083975),(1503,117112082825397),(1505,9408961001457939103841),(1506,6778691661),(1507,1153061709118496990),(1508,124806717800596),(1509,3837386691972967055367),(1510,1148545463630962895),(1511,127558852305022),(1512,1013430327111630998),(1513,1148541614467629206),(1514,127008761372838),(1515,1148544912331382946),(1518,62870636617056572025143429),(1520,12886450351),(1522,9445881521099733713007),(1523,1108003720128938134),(1524,1107986125795221654),(1528,1044962121102721159),(1529,1148541614467727510),(1530,9408663735841026490518),(1531,57181383336013),(1532,127008962781399),(1533,1148524020133961878),(1534,9408947493955041632418),(1535,1148524020133961863),(1537,1121520015226888373),(1538,127008694124680),(1539,74356280566225577106915463),(1540,14429905059),(1543,633902378211985180450276958374),(1544,134705074331846),(1546,12953510054),(1547,8523726910),(1548,127008693616775),(1549,77380661402821425928437922),(1550,9445881521099733975103),(1551,77380661402821421431185430),(1552,136904768676053),(1553,2040033),(1555,262471398990104467996261335084),(1556,9445804950009323200717),(1557,1148541615004549255),(1558,8560316187477793742984),(1559,134702926586022),(1560,17114652887),(1561,9408663734191759048854),(1562,959359089606967336),(1564,17282012711237326575327518455906025508),(1565,8560113498003617153156),(1566,136901010202788),(1568,3394583748518380445701),(1570,495452590638030889),(1571,824251100920053800),(1574,1098981675319574661),(1575,486445941139406884),(1576,38085074315869460290175015),(1577,2150190453584585897409895756611588),(1578,4058752127208773836841),(1579,1035953266741813289),(1581,9445881521098123124919),(1582,490942942623146004),(1583,47832917008403),(1585,454893802491289620),(1586,53332421550148),(1587,69825498669088),(1588,572010485097603104),(1589,1026918033095172228),(1590,3837386691973973729321),(1591,3837386693623241170985),(1592,9150598490336890814584),(1593,981897982156210240),(1594,391843407506776071),(1595,1144034165945630846),(1597,7248289851),(1598,14899929223),(1599,53332018855953),(1600,70126147137343280272277672),(1601,38085074315869460290191404),(1602,3837377666631099293704),(1603,876636),(1605,118211393142934),(1607,753723),(1608,9408965508355497582782),(1609,1117010915222388856),(1612,959366238378991749),(1613,7932829615108083712054),(1614,1026879545892315177),(1615,463926290647785513),(1616,3837386676580274069545),(1617,30239858483222),(1619,454892702778163205),(1620,6174416941),(1621,4464575966839121977352),(1622,6174548027),(1623,105007051874326),(1624,1004420927289540672),(1625,468430992672219143),(1626,1031427681043259561),(1627,963869836059918422),(1628,3837386691975785865248),(1630,3837377684772437008389),(1632,9408884439712974512304),(1633,75566940623003356736667826),(1634,76774685616783690067050544),(1635,140204444147890),(1636,1148544913472233662),(1637,1148524020133937302),(1638,140754200223925),(1639,140203236540631),(1640,468430992873545735),(1641,1044943978355630216),(1642,1148545463832289456),(1643,69823350923296),(1644,30226540096645993136242764),(1645,1004420926618452022),(1646,108312969494662),(1647,468396903785209861),(1648,51682885427219),(1649,127556302217379),(1650,696373),(1651,127008023158934),(1652,968378385771700374),(1653,127008023134391),(1654,58337607564899076342235230),(1655,9408965512753543913662),(1656,17613609734229285804612571495567343620),(1657,9003056068993060544676),(1658,12396648917279309037584),(1659,9003020034147855515796),(1660,302087596125729434168235540558),(1661,15101296833),(1662,140202833797265),(1663,269902968788186869195566759980),(1664,269902968788186869195566759997),(1666,468400752277233669),(1667,6174761020),(1668,314468810276252043934337310764),(1669,14905446628855839596585),(1673,981902380337037398),(1674,55531511849020),(1675,1099005318040944749),(1677,14647106643980540108804),(1678,9408947493957323702462),(1679,1148544913472413864),(1680,118211594346631),(1681,21103644601263457654040081686669410348),(1682,4990062093292194452270971035762856),(1683,122060220809399),(1684,468430992873914404),(1685,69521647351997886754103337),(1687,463926292258414633),(1688,1148555359436914881),(1689,314468507675857754103982178380),(1690,127008023117960),(1691,136354073288824),(1692,69825297129527),(1693,6510329888),(1695,633902378211985201893505482950),(1696,17181712591),(1697,8188076097),(1698,122408425186410819356295234),(1699,3837377684775725506565),(1700,14905446628855638204448),(1703,34088820334630),(1704,1004420928631717972),(1705,9371990951015598104741),(1706,1004420928095387712),(1707,140202162446517),(1708,117110606307506),(1710,4362584096),(1711,4464566955791106752548),(1712,118211795656837),(1713,1044949476517675141),(1714,963863238788849750),(1715,127008492937366),(1716,8560316187477793636484),(1717,1148518522441482390),(1718,609136625549358428175966994566),(1719,135255031472307),(1720,9261373532570748764310),(1721,127556637565063),(1723,8560316187478465282246),(1724,32040223973970916959363076),(1725,3837386668332997222436),(1726,936857587298787463),(1728,122060220588167),(1729,8523395679379461947524),(1730,4464575992130506661895),(1731,8523726942),(1732,9371972902526926135401),(1733,116560313360519),(1734,9445881521099733713071),(1735,140204444647656),(1736,311992929939422362203423604802),(1737,9150598488138068787264),(1738,12282232967),(1740,1148555358832697527),(1743,9003051565393433100421),(1744,1008924524165496928),(1746,463904850171019311),(1747,463906499438460975),(1749,1108009217821393103),(1750,7674638256168252850309),(1752,140202431144134),(1753,1148553160413692102),(1754,5172623582532897584992720542728230),(1755,67077457584181),(1756,631423777755100336306609701014),(1757,2040001),(1758,140752589545632),(1759,896276805966422054),(1760,140204444647649),(1761,1035950524204638342),(1763,756685010942066728),(1764,9445881521099197178046),(1765,12148015237),(1767,13221675141),(1768,1148544911525945506),(1769,1044961020786016365),(1770,1013427027905618080),(1772,1121527164670107745),(1775,99516540919941),(1776,17114800360),(1777,4058752127206894788649),(1778,103366241058949),(1779,116009349562505),(1781,1310855),(1782,1187975),(1783,105563250786368),(1784,16711999681),(1785,13540410107939457957927),(1787,10738630791),(1788,17114341552),(1789,1148540514217754688),(1790,1044942874816946247),(1791,47832447107091),(1792,140203236311206),(1794,73752887527039391577047172),(1795,59379802447925),(1796,136904567431383),(1797,35738288988177),(1798,14295670947),(1799,67075914219597),(1800,136901480038575),(1801,8523489359),(1802,17114800357),(1803,7859128219301800099880),(1805,1013427027099844741),(1810,14315123789751604518916),(1811,53332421566496),(1812,50581897322528),(1813,140752589668512),(1814,118209648001171),(1815,1107986124788383891),(1816,3136266277794537988117),(1817,136904768659639),(1818,1121517267790217349),(1819,463901001544704022),(1820,8523522113),(1821,16711983319),(1822,1153061707239112879),(1823,6510256195),(1824,117110606307488),(1825,14429618321),(1827,292768063391268881),(1828,136905574064343),(1832,122060489285815),(1834,9999671349),(1837,123709958095008),(1838,1108007568553951367),(1840,292763115857453076),(1841,9150305717872230588432),(1842,3691421716),(1843,7932955736241568268438),(1844,15369773189),(1845,135255434215631),(1846,1148545463832297679),(1848,262473514794787767779483754517),(1849,53330676531248),(1850,53330676531260),(1851,140204444549349),(1852,6510092350),(1853,17114521813),(1854,87970997764231),(1855,549493036112338997),(1856,136905708183721),(1857,46733606690866),(1858,125909182496964),(1860,1121532111934701664),(1861,1153061707440578750),(1864,46733606707253),(1865,17114603728),(1869,12953239700),(1870,1040449725516660871),(1872,4685909879623900274705),(1873,140754602696873),(1875,69825297096763),(1877,1153061708313141438),(1878,117110136520868),(1879,123708011348104),(1880,144296839149656702550584573363150118862852),(1881,8523620412),(1882,35738289086496),(1884,571992890830938160),(1885,140750441922748),(1886,1108003719927685270),(1887,9408852905719624155286),(1888,10067542161),(1889,17114800372),(1890,14429986952),(1891,571992890830938144),(1892,1098995421161300116),(1893,1121502422705127584),(1894,1076417492459208774),(1896,954863736451006548),(1897,125908847075509),(1898,9187519004480523124904),(1899,1153061708849963198),(1900,1049456374747553926),(1901,123709689569415),(1903,572010484829003831),(1904,1044953324808372359),(1905,1148524020133838998),(1907,81917643251765),(1908,144296838723723621971026709771024144056324),(1909,1071984270166909094),(1910,1153061707440644256),(1911,116010624778388),(1912,127008962420909),(1914,1769987775509184518),(1915,35738154827793),(1916,1153045214564843713),(1917,571992890495352854),(1918,140203236565190),(1920,32038969437732522441342982),(1921,999887088542466111),(1922,8264965586775809491040),(1923,1044962121573073041),(1924,16711868597),(1925,123709756711093),(1926,53330676457520),(1927,123155436830816),(1928,140202833797267),(1929,631424986976067844019972448417),(1930,436884902009708561),(1931,20272877106370138091793196425368715270),(1932,9408695262138332397718),(1933,2576128490155799620174094440783916),(1935,1148541612991152304),(1937,53332018757692),(1938,1153045212618539184),(1939,12752183462),(1940,67076383744045),(1943,1099002018432434381),(1944,8486529194685113376822),(1945,50581092057133),(1946,391858251249369095),(1949,82473305383048),(1950,572010484829167638),(1952,35738154770449),(1953,125906363785349),(1954,1121523864859746468),(1956,105007723020320),(1957,2089185),(1958,9408965512754617655486),(1961,122060220211335),(1962,127008694296791),(1963,140203236507841),(1964,108308405608533),(1966,2576128491667288936085707345477676),(1967,140202833854684),(1968,1153045214430683344),(1969,4685936901221664596009),(1970,1031448573777354916),(1972,17114800343),(1973,2150098843603716459575852614696964),(1974,2028404386586195586886435954900998),(1975,12282232968),(1976,1008926177124515936),(1977,9408843893572164190248),(1978,2576128490155799620174094575067180),(1979,9003002016997144002708),(1982,122060220588179),(1983,454892702778335252),(1985,1044931881915957381),(1986,118211661512887),(1988,2150158270771006118239079124811820),(1989,8560329705974398263431),(1990,119687567288493311217205314),(1992,73753035317191151109456005),(1993,50583239622709),(1994,5704745013),(1995,77078245444448234050519202),(1996,14765695109),(1997,990909029970133125),(1998,3800484172986658979881),(1999,123709958094993),(2000,4362584112),(2004,28412966863737468869582852),(2009,15100993684),(2011,9999933525),(2012,12282282047),(2013,382836208453361669),(2014,1116972980796063751),(2015,572010483352567863),(2016,747666814557536356),(2018,1099008066954502340),(2019,10738630803),(2020,69823350890544),(2021,1108019661034135700),(2023,74357424264358147099312296),(2025,124807321936022),(2026,1035945575865442471),(2028,117108727005331),(2029,1035953269896061033),(2032,32039965665507936691077124),(2033,17114259622),(2034,53330676514864),(2036,118210252169382),(2037,9371981909726180876393),(2039,571992890495377456),(2040,135252212596902),(2042,38387232159441056772317225),(2043,123709488275639),(2045,15503482966),(2046,9224371956933029675195),(2047,9371981942711529709673),(2050,35738289143825),(2052,67076048461901),(2054,74961813071872313356787732),(2056,135252212474006),(2057,127005875339414),(2058,8191286718314249896081),(2061,1031444175731146949),(2063,571987392802971689),(2064,1008923424519667808),(2065,454896551404675113),(2066,55528894382085),(2067,463901001746030614),(2068,15503483006),(2069,9150611998933997396054),(2071,864791188107345973),(2073,4058752127205888040982),(2074,65894242622850078675615876),(2075,633902377916810261919564226722),(2076,122106193731488467680346156),(2078,105009870544956),(2079,114362498449553),(2080,127557309071505),(2081,1153027620231053457),(2082,51130847756321),(2083,17046528094),(2084,35737148137504),(2087,9003056068993060839629),(2088,8486529200182671515712),(2089,65894242622850079749456006),(2091,572024229798092847),(2092,1013402285940146216),(2095,14631444613),(2096,262473816140654823666065154054),(2097,9371765736939972976680),(2098,1148541614467727558),(2100,1148544913673797847),(2101,35737819324452),(2102,1148536116506837125),(2108,10738630672),(2109,140203236565127),(2111,117111747141780),(2112,6510329873),(2114,7896071221203576725568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7408287331b05 0x1a441ec86031f06 0x165c1b585c70cd6 0x1c0c35e86bf1f16) (w 0x1b9c1af800b0786 0x304054862f00ae 0xcd4791435f8742 0x31c24f815c87b3)) (q (w 0x2e7409480850fea 0x42c3358acd025a 0x14642b08aed02d2 0x1bf403c87090216) (w 0x1afc29386e71be2 0x37641e186bd1f16 0x2a61af862f0152 0xd7c0aecba3118d))) (q (q (w 0xc32054cdf10152 0xc04003830908ba 0x1e41b5815c86bf 0xd8c270415d80ae) (w 0x5743a08df102ba 0x7fc005415d9be2 0x21fc0ae86e7165e 0x37c446380570152)) (q (w 0x37c4463834d0c4e 0xf0e1a381fe82bb 0x41820aecba302b9 0xc04003821b18ea) (w 0x33c224fc1a30592 0x1386180800706a2 0x1b64551452785ce 0x171e196800a8b2f)))) (q (q (q (w 0x1e476a84f31189 0xc0458b86bd106a 0x63446188cd00ae 0x180e0ae80a910ea) (w 0x171c30185971191 0x230c27984cc8b2f 0x2cbc03c800b031a 0x15c37388c50dfa)) (q (w 0x2334054887502ba 0x355428a40a98c4e 0x13365658c72831b 0x1b9c368818d082e) (w 0x13320c6c0a90b2e 0x2a40c68af70cf2 0x2a60ae86270b2e 0x2a20c6c10b1915))) (q (q (w 0x38c27040a99b76 0xdac1e144cd81b6 0x13ce5de8bf089c3 0xd8c1b58bc300f1) (w 0x189c054815d00ae 0x1e65388db680af 0x165e51d854710f5 0x2c1a38e7502b9)) (q (w 0x15e0548057065a 0x58a054cea11049 0x414a0aec09d073a 0x58e25b84ab1db6) (w 0xcb620a8bbd0861 0x20521cec0172069 0xdde5bd80f306ee 0x23122e3c34d10e9))))) (q (q (q (q (w 0x122c3824603869a 0xe7600e839c8917 0x3dc216fc2df06fd 0x31c1ed437f8b16) (w 0x181e27b8b9f0a6e 0x149e16485270615 0xba230dc3471d8d 0xb243388a3b0286)) (q (w 0x45428c4627869a 0x3f546b4462d89be 0x30f411581b50f76 0x18be044864500ae) (w 0x14ce43f85331115 0x27420abc36502ad 0x162c7fe465587ea 0x36f4417465f89ba))) (q (q (w 0xe8482c897f1baa 0x1a9e80d84f68cf3 0x222a373ce410015 0x32bc00546fd8b26) (w 0x1c1635d86e30e72 0x1ce41b189530e41 0x30d467b84fb0a5a 0x1c1472e859906a6)) (q (w 0x1bbc26b851901ee 0x14b44c247158a9a 0x2c70b8cf709f6 0x39742cc87050e2a) (w 0x135c377851901ee 0x14b644586fd0e92 0x1d747b6865b0fa1 0x1c2c06b80dd1e6a)))) (q (q (q (w 0x1c8451487250d5a 0x1bf616483531e66 0x1bf439086ad127d 0x34a2382c54d06a6) (w 0x6640de88811fb6 0x2c59882fd0bf6 0x13f429783e30e0a 0x220c36386c919ee)) (q (w 0x1d245e38e3d0e72 0x166441b888510ee 0x17ee06a8dbb1112 0x1c16366871319ed) (w 0xe3c2cc80d50bf6 0x1c56391800a8bf7 0x17ee41b85fb1cca 0x17ec35c86bb19dd))) (q (q (w 0x11fc59545fb871e 0x11fe1a986fd0e42 0x16942d081690522 0x14b443e85fb0ac2) (w 0x20dc44288770a9a 0x339438a452d9116 0x42c74d45fb906e 0x14b42fd887a8e2b)) (q (w 0x37444e2452d9116 0x1a943838a808bf7 0x173c66c47238e6a 0x1cce26590090e3a) (w 0x21cc18dc5930635 0x16562ca8f728f2b 0xcd41a98c4d0015 0x1c1c6658721188e)))))) (q (q (q (q (q (w 0x1fae6cc86bb0d9e 0x1ab406e8fa90a19 0xd4c163872105d2 0x29bc084800b1996) (w 0x153443987eb0ac2 0x222c296879510fa 0x16e42c189da8a5b 0x3bb443e47958b6e)) (q (w 0x13043ca887b050e 0x14b443f874b20b2 0x36ec44483a11116 0xa1c33c887a8a5b) (w 0x36ec444875310fa 0x150469946798ce6 0x1e562a387092012 0x3baa0c6c40d0319))) (q (q (w 0x38b43f747eb8c52 0x2c0ba8dcb1bd6 0x1ffe2e884f08fef 0x21fc2968b0b0fed) (w 0x9243ca47f78cf2 0x21f40008a730996 0x222433c887f0fee 0x26ea3cac52d1b76)) (q (w 0x2c344d082331d4e 0x1c9c442887710fa 0x1c2438e872104b2 0x3c6c1b947f78a5a) (w 0xd045b943738632 0x220c7ed85bd0bea 0x1f0c1b985610f46 0x21dc67f87a70b8a)))) (q (q (q (w 0x14b46dd8889110a 0x1e5443d850304b2 0x31f461a8bac86e7 0x8cc32d85611102) (w 0x1e5443d87f706e6 0x19e443f871d0e42 0x10fa1b9c52d0e12 0x9f43cb87db02da)) (q (w 0x361c2d285a11d4e 0x964442856513f6 0x19e443f871d0e42 0x168221fc52d0e12) (w 0x10fc1b98e130ad6 0x1534296867910fe 0x2bba1b9c67910fe 0xb4e73a83b305a6))) (q (q (w 0xb4a05cc4bf0171 0x2d246db42d38e56 0x276c72d443f868e 0x220225fc87f02ee) (w 0x5e406a8c35008e 0x168c03385c70016 0x21d4831836d0b7e 0x222c41783191baa)) (q (w 0x12fc2b085870af6 0x21fc0bb888510ee 0x5e61f98c80808f 0x2daa1b6c62919a9) (w 0x333400544bf8b8e 0x1bec38c8cc28beb 0xb1c7338b390486 0xd8c17782e90332))))) (q (q (q (q (w 0x28a4439811d075e 0xd1c374844b00ae 0x3546dd88751ed2 0x5bc36d84d71d92) (w 0xd1c2cb8dbb10ea 0x3da44458dbb10ea 0x90c784800a8487 0x3f3c3a090628487)) (q (w 0x1b1c5998be11cea 0x41fc7648d59069a 0x36ec43a80570dfe 0x112e4d8800b0db6) (w 0x165e1a3854d1611 0x1d74663822110e5 0x221443b85a51f1a 0x2c1444580571106))) (q (q (w 0x19e62a680d701ba 0x35483f8ec90992 0x21d42cb86db08b6 0x112c0b7887d1b76) (w 0x112e1218dbb10ea 0x21d40b4817120f1 0x3b0c445445b9b76 0x112c43d8547160a)) (q (w 0x1b7422d824310fa 0x112c43d8ce50016 0x1bfe1ea850e88b7 0x1c6606a8aeb10f9) (w 0x116a395c3471611 0x90c225887b0e32 0x112e06a8aea8487 0x21d422585971365)))) (q (q (q (w 0x20ba225c0d51b76 0x39740878ebd0b16 0x116e43d84d7186a 0x165e565818d105d) (w 0x46a38ccdbb097d 0x222c2bc882f0b1e 0x39c3f7810f0e32 0x151c395800b01da)) (q (w 0x112c43e86e908b6 0x3541218dbb10ea 0x116e12185968897 0x222a2cbcd3910e5) (w 0xb640054719960a 0x1664294855a85b3 0x1774702455b8486 0x13e436386d50e02))) (q (q (w 0x1b6c0c3837712e2 0x3e2417441878016 0xebc1da82730642 0x36ec43a888510ee) (w 0x36ec43a83470a7e 0xc862b0894b0ac2 0x1584190894b0cf1 0x13ec264847d0daa)) (q (w 0x20bc0b7887d0db6 0x156c0c384fb09b2 0x90c6dd88750db6 0x3f2a0c3c45b0896) (w 0x222c76f88730dd6 0x1b746dd88750b2a 0x61c43d8ce50016 0x116c43e844b0486))))))) (q (q (q (q (q (q (w 0x36ec0b78874830f 0x1d0413f87348643 0x169458686e50cfa 0x1ce213fcdbb10ea) (w 0x1b943898741207a 0x20bc38c8dbb10ea 0xc842e3887d04fe 0x90c22d81870a9a)) (q (w 0x3dc4ab41879b76 0x9fe1a68c728487 0x52a190c10f19cd 0x6bc005414b8aa2) (w 0xbde17b800a835f 0x2a17dc2fb0015 0xbe400542ff85fe 0xd5e1ab800a85f3))) (q (q (w 0x2a1acc3590015 0xbf400540f181e2 0xbd617a800a85fb 0x2a07ac2e101e9) (w 0x3ac00540e781ce 0x3b6076800a81d7 0x2a079c0f30015 0x1b8c00543778dba)) (q (w 0x116e370800a8897 0x2a0dac1b50015 0xb5c00542d585aa 0x6de0db800a85af) (w 0x2a0dec1bd0015 0x25a400541c18382 0x70e17081c28a7f 0x7220e3c2e1038d)))) (q (q (q (w 0xb841ad41c985c2 0xbce179800a86b7 0x2a2adc9710015 0x1f140054595958e) (w 0x1b1e425800a8cf3 0x2a36ecb2f0015 0x2fec00546e19806 0x1c665db800a8dc7)) (q (w 0x2a3d1ca6f0015 0x2b9c00547a7977e 0x1f165fa800a8f87 0x2a3edcbe90015) (w 0x2f2400547f7970a 0x206e674800a902b 0x2a411c9670015 0x355c005482f9b96))) (q (q (w 0x211e769800a906b 0x2a425c85d0015 0x3ab4005485d9932 0x21be477800a90db) (w 0x2a438cd610015 0x1834005488d965a 0x223e4b1800a8c1b 0x2a448ca870015)) (q (w 0x78c00548939e8a 0x2256716800a83c7 0x362a44bcddf0015 0x3d0c005489985c2) (w 0x22765af800a9137 0x2a44fcd6b0015 0x26f40054887910e 0x1f7e3ef800a9147))))) (q (q (q (q (w 0x2a452ccb50015 0x244400547878f0e 0x1c6038800a916f 0x2a45ccd590015) (w 0x2b3c00548e19622 0x23be578800a91db 0x2a488ce0d0015 0x14ac005492796da)) (q (w 0x24fe52b800a8a57 0x2a25ec4bd0015 0x2d6400549459572 0x254e5ff800a9297) (w 0x2a064c0c90015 0xb8420d4327864e 0x24de49b800a8837 0x2a4aacf0b0015))) (q (q (w 0x3bbc00549579436 0x259e6f2800a92c7 0x2a4b4c9750015 0x118c00541cf839e) (w 0x56e0ad800a88c7 0x2a09fc13f0015 0x6740054971996e 0xfe01f800a833b)) (q (w 0x2a221c4430015 0x18c400541bb8376 0x12a6254800a8c63 0x2a2dfc5bf0015) (w 0x1ca400549759de2 0x2e317800a8e53 0x293a0bcc2e102f1 0x177c2f1845b0332)))) (q (q (q (w 0x4b403b897085c3 0x1f5c219462f8252 0x60c2608753135a 0xd861b0890c8faf) (w 0x106a4c2c5c11b3d 0x262e457819d0592 0x1c24397848b0631 0x265e29c8cfa8917)) (q (w 0xcd40be88531719 0x1c243a989970e42 0x26bc266820e932f 0x1e9442984209333) (w 0x22bc0ea890d132e 0x2272210c98b10fa 0xc1c35a84eb01aa 0x22bc429842114ee))) (q (q (w 0xcd44cb87a511f2 0xa42210c8f90aa2 0x265c3d2817d10a6 0x1ecc2728720913b) (w 0x1d947b587d50e1a 0x36c341902303a6 0x29dc1db8a2901c6 0x243c210889d0592)) (q (w 0x21f447c88af11b2 0x154447c44219316 0x754481890c89cb 0x1c8435787070616) (w 0x262c43e88af09ca 0xd8c4cb87a50e96 0xcd41e444e58842 0x1e943a5817d09ca)))))) (q (q (q (q (q (w 0x13962108363132e 0x22723dfc7bf0799 0x108427283030836 0x15444f84303915e) (w 0xc0c67287868837 0xc0e42988f902fa 0x2422210ca3b1229 0x118443e44e580aa)) (q (w 0xaf436c890b0c82 0xf143a889bf0dc2 0x242427289130c42 0x11862a686fc878b) (w 0x11842b3847f0b41 0x1c2a687210c9e 0x1a9a230c3530602 0x179223fc4d70dbe))) (q (q (w 0x164c05244e5902a 0x18860c1882e814b 0x326a327c57f1ebd 0x186c46546a78182) (w 0x16c4499875302d2 0x15dc260864f12ee 0x22447fb8f55116a 0x217c26b842b16b6)) (q (w 0x106430346e19eaa 0x1b8435c86c309f6 0x135c7aa857710be 0x106620c88108c0f) (w 0x3e6c35c84fb018a 0x12ac5618dab081a 0x2cda062c4d712c2 0x1b0e4b988cb02fa)))) (q (q (q (w 0x22d436180f70851 0xfb44a284b71fee 0x10a626b8f2f0d72 0x10a6214864f1265) (w 0x2b606286070159 0x2b41f681350852 0x104c6be8be6815b 0x3a40ca83dc818b)) (q (w 0x65422444299f32 0x1ae40628f9901d2 0x12dc1f684d71e5e 0x72062c0ad0b46) (w 0xfb6209896117a2 0xf6c5f3812316a9 0x31426b842b0852 0x2b40ca80e91f32))) (q (q (w 0xf6c08783ec8247 0x65409186b909ee 0x2b426b8f9901d2 0x6541ed4123818a) (w 0x10ac27c83f5015a 0x135c09184fb0d72 0x32c29b40ad818a 0x2b40108577157e)) (q (w 0x13ec35c86bb1b56 0x2b626b80c50246 0x261a062c3531611 0x2582065c753057e) (w 0x155c2aa8021022a 0x3d4c01a4115815a 0x106201ac4f5085a 0x217c01a84fd07ea))))) (q (q (q (q (w 0x2b0c2608115015a 0x135c206857d1822 0xd44b2844e8247 0x6542068c1109ae) (w 0x2b42be81230236 0x9fa01ac4c1022a 0x31dc384872110b2 0x287400b83dd20ca)) (q (w 0x4542608035003a 0x2b429c85550aae 0x150c291403589ae 0x2b651d8c170632) (w 0xd3405685531475 0x4566118904815b 0x254208dc3771c91 0x2f4c5f984011d9a))) (q (q (w 0x1462091c7470afe 0x1cd213fc6ef12a2 0xfb637787130b12 0xd4410682530199) (w 0xd445742538336 0x4442214419915a 0x60444b44299a4e 0x1ae436482fa8857)) (q (w 0x13c412d854a8887 0x152a25bc7090a8e 0x2d2a27acad518ba 0xb5443c44f782da) (w 0x1354237897c89f3 0x18d42ef45238afe 0x245229bc3ef0cc6 0x23e436d8ec31f7e)))) (q (q (q (w 0x36dc23486608a97 0x22ba303c3470e42 0x198e43e8f63136a 0x23e4485854714a1) (w 0x21f41a386db0db2 0x18cc0f6890a8d87 0x2a7c47c8611068e 0x198e43e86c30cc6)) (q (w 0x75c68282cd1fc1 0xe9c1298e610d06 0xa342ce83191a46 0x14f40298add0f9a) (w 0x185c0668a3b08d2 0x236448786631226 0x94e384834710fa 0x21f42708067115d))) (q (q (w 0x94c4868b2111f2 0x2422129c3470e12 0xa3627185470606 0x3aba166cabd0dc5) (w 0x3c430681e31aca 0xfe43428d12874f 0x3c4a29ec0f112aa 0x13ec6fb84430a52)) (q (w 0x13641fe83db0bba 0x1c141ae8d130a56 0x214c1fd853d0dbe 0x5d46fb435d81e2) (w 0x3b2449b83df0887 0x214c36f835d20fe 0x17744b1435d81e2 0x111c228852b19ee)))))))) (q (q (q (q (q (q (q (w 0x14f407886df06ba 0x38da1aec85307f6 0x1c8448680f70d5e 0x28b429786ed01a6) (w 0x21b480d88af0bb6 0x252c26d82cd167a 0x3c400984bd05b2 0x153419a83a710fa)) (q (w 0x214c1fd853d1212 0x110c40440138dbe 0x3c4009835d11da 0x92c3a482ac8027) (w 0xbe40de82d70706 0x1b7c429801305ea 0xabc4ca401381e2 0xb5c12588c510a6))) (q (q (w 0x214c17a82f9037a 0x156a069c0f10dbe 0xcd400984210a72 0x15344f68df6855b) (w 0x136c49b88090842 0x4c07882ad0daa 0x4e46280d3066a 0x1b1a069cc231225)) (q (w 0x209a156c60d1aca 0x3ad40e5817115fe 0xdac06989091522 0xab648982ad1226) (w 0x1b6415686c50e01 0x1b72156c9130c82 0x242458a88f9153e 0xb36489864101a6)))) (q (q (q (w 0x209c0b886030761 0xd7646282930582 0xab41ae84e30015 0x242448988c506d6) (w 0x2864437400b81a6 0x2c47c80f110ba 0xab416686c90d72 0x2a7c2a5400b918a)) (q (w 0x34c484800b068e 0x244c4c488c51226 0x6ae0ab81aa8017 0x244c005832f1229) (w 0xab650c81288017 0x373c15b847507fd 0xcbc0848e111406 0x2243608ad913a2))) (q (q (w 0x2394322848f1d02 0x22bc375805710a6 0x244a005c9130016 0x2af2005c00b11d2) (w 0xa8451842cd9136 0x21f4197c173104e 0x5d446286030016 0x24544d3891286bb)) (q (w 0x2c069890904a6 0xd1c4e18f2284a7 0x22ba1d3c5470e56 0x21f416382d51c6e) (w 0x18bc4178a188763 0x94e12983ff86ba 0x22bc31982c51215 0x243c3a788390e06))))) (q (q (q (q (w 0x242402b890d11b2 0xd74005887d01a6 0x1b6c3a2891507fe 0x244c12988c511f2) (w 0x3842a480c48017 0x34c48483ff0016 0x185c1b0902a8017 0x8b2069c87d0df2)) (q (w 0x9f453b42538c22 0xe3c04b427984f2 0x3dc3df42c5922a 0x28a40ea80d515fa) (w 0x374419a80d3121a 0x1d241e683c9055e 0x21f41c7830110a6 0xa4416289150016))) (q (q (w 0x4c2069c91510a6 0x3c422d82f90daa 0x3c41978128858b 0x286416283350026) (w 0x258c09840138382 0x3d92009c0f10026 0x4c43e81b7102a 0xe84301401381e2)) (q (w 0xcbe0e08a18858b 0x273c04d89f71989 0x5bc1b188271212 0xed41d6816902d6) (w 0x25c450c869b0742 0x35940db82c501da 0x359434d435d8c1a 0x88a1b0c1b70c1a)))) (q (q (q (w 0x209a154c2a91602 0x214c07b82a91dee 0x22bc3068d65058a 0xbec16b82c7111a) (w 0xd840db845b06ba 0xaa451881248553 0x3594162835d06c2 0x4450c42a98c1a)) (q (w 0x72c58d891486bb 0xc24185890d06d6 0xbec16380f70762 0xaa4457835d12e2) (w 0xcbe166832f08b6 0x2dc092809b12e1 0x209c0b984c5010e 0xb141da82930542))) (q (q (w 0x2de19782a910fa 0xaa61978169145d 0x2dc1548ded12e1 0xaa40b588268553) (w 0xfc46240b7816e 0x340439042a9816e 0x16ac2538709155a 0x15240b6856b0aca)) (q (w 0x242446c890f02b6 0xc0c47c85c502b7 0xaa4413800b0026 0xb1605b88c501a6) (w 0xb344e5815b1229 0x171442982d5064e 0x2dc462830311f2 0xaa4413800b0026)))))) (q (q (q (q (q (w 0x22bc0ba82c48027 0x4e05b88c50026 0xc3402882d101fd 0x75430b8ca1147e) (w 0xdac3cd8b710ef6 0x5d439380d280a3 0x1bc408983ba816f 0xe3c04b80b7115e)) (q (w 0x23143a4885302ea 0x2de0be88ee812f 0x171c2d285670545 0x239a069c87d10fe) (w 0x44e45481971bce 0xe720adc63502f1 0x44c0bcc46f095a 0x56e0ad88a909b2))) (q (q (w 0x10c423884930739 0xfcc36f863d131e 0x65c6f384d90da2 0x56e0ad81131152) (w 0x44c0ad8179108d 0x312089c8a909b2 0x2ca429c813101aa 0x3161f981130f4e)) (q (w 0x301a089ca3b1241 0x1b1468e406380c6 0x56e59a85e28263 0x1cda0bcc7491b19) (w 0xd1c1de42a38706 0x5bc43b80d28553 0x1534069c87f10ea 0x15a40ee42c58b32)))) (q (q (q (w 0x171c51d849a83bb 0x237c2db85390ea6 0xb36259817b0b0a 0x3dd2193c7471d15) (w 0x222c51d85530a86 0xebc14f8363064e 0x21d42e3816b0132 0xdcc23e8877110a)) (q (w 0x11a14fc2cd1032 0xb12023c29f0b32 0xdcc43a429f8742 0xb3629c8f76858b) (w 0x21fc281829f0589 0x39ec43e429f808e 0x1cba197c88b053e 0x2c2c197427984f2))) (q (q (w 0x222a197c04710fe 0x15342e38a3b1cf6 0xa7c43e804710fe 0xa7c43e80f10e2a) (w 0x12041f44047865e 0x1c8438585ab0106 0xa7e37586dc8107 0x1b6431989b50b2d)) (q (w 0x16c47be8162865f 0x29c0bb85811326 0xc6483186f70222 0x21ec41b828710fa) (w 0x58e4448727008e 0x2c842a383a50e61 0x21ec384816310fe 0x21d20b1c32f008e))))) (q (q (q (q (w 0x21ec0b1832f8f2a 0x2d443a4163808e 0x11c43d81630a5a 0x26ec6138d0686bb) (w 0x58c327888a86c3 0x12421c1c35d10fe 0x22241cec6e50e86 0x21fc1c1887d050e)) (q (w 0x21ec0b1888b06ba 0x93c5364163808e 0x645ae8d6c86bb 0x125c27940198de6) (w 0x6422b87ef065a 0x1dac37986230b82 0x188c4cd40198822 0x21ea00cc0190822))) (q (q (w 0x2062196c0470aa2 0x13c40b880d51c86 0x11943f185710f32 0x2d5c3cb84370876) (w 0x21d46568503110a 0x415c023887b06e6 0x2ab412c837310ea 0x1714384832d0e42)) (q (w 0x6600c888302c6 0xdcc02384bf10f5 0x10d48278b68865b 0x1afc2f280370862) (w 0x18d41fb84dd0da2 0x31f41ef4383906e 0x158441b84df0706 0x64445895d02c6)))) (q (q (q (w 0x151c29680d28033 0x58c143887f0ad2 0x11c43d801910fa 0x61c1ce887e8033) (w 0x222a0b1c0191112 0x22246dd8163097e 0x66023887b0032 0x13e53b804f0a01)) (q (w 0x345a0b1c6af1e65 0x18e449f438387c6 0xce454a814c873b 0x418c7df83b30692) (w 0x1c9c43b888510e6 0x21ec576856b18ce 0x15620a6c16f008e 0xce62cc8019008e))) (q (q (w 0x33e21d2ca7f05f9 0x12fc29943b18996 0x22246dd86d90c72 0x21fc023887b050e) (w 0x180400c43bb8672 0x3c4473487ee8033 0x21fc4fa80191116 0x171c1dd887d0672)) (q (w 0x66023887b0f2a 0x11c41e8dc71ad1 0x173479143398032 0xeee2a383471c0e) (w 0x222a1dec40113f1 0x33945b583771b82 0x34c1438889069a 0x21ec2a885030742))))))) (q (q (q (q (q (q (w 0x11c43d832f008e 0x13bc35a8e8281a7 0x21fc672811a87e7 0x21f4023887b030e) (w 0x1a2419c418781a6 0x18447ed86f30822 0x2224069887d0032 0x307c4394339830e)) (q (w 0x1bbc2e387210222 0x48c07b80d310fa 0x220c7ed85390b7a 0x222c2bf8d1f12ee) (w 0x644408373065a 0x61c44480d310fa 0x16ac27c814c8247 0x2574085888b1322))) (q (q (w 0x34c43e84e90992 0x5bc023887b0a92 0x222c6a282d2829b 0x220c4b7866b04fe) (w 0x42c28b84010822 0x16ac2b084a30672 0x220443b8885016a 0x1524069887d0032)) (q (w 0x21fc0b7804710f6 0x22040a683e50246 0x21fc023887b0032 0x48c43f87b50246) (w 0x21ec197804710f6 0x2dac4454123808e 0x11c43d8747069a 0x3642091c2c50246)))) (q (q (q (w 0x1c8405a85ab0e16 0x5341f2832d069a 0x21fc2a4816f0f6a 0x21dc44282c50246) (w 0x11c43d80191102 0x13c3c9401981a6 0x3c416a886e808f 0x48e1b8827881a7)) (q (w 0x384c336856f0911 0x61e4528018829b 0x1d9a13cc54715a9 0x94481c427f86d6) (w 0x151c45642c586e2 0x22b414388ae85a7 0x1be4005432d9162 0xce607083f2865f))) (q (q (w 0x24521b8c1732029 0x6748154373812e 0xfce009800b0df2 0x30e21ffc56b1015) (w 0x5b46af8c67152a 0x133c3d986b708ba 0x22bc413801907fe 0x17242e8803f033a)) (q (w 0x28ec556800d04b2 0xa34487876f0e12 0xfcc39483e717ee 0xfe009890b0016) (w 0x23e451d83350dcd 0x5d41d08373007e 0x265c484403f8a9a 0xfe1d08373007e))))) (q (q (q (q (w 0x620cec74f0be9 0x3b438a422d845a 0x2ea41e6428d807e 0x19cc44a881287cf) (w 0xfce0ba803f051a 0xbe2210c2d71751 0xbda21dc6bd0da6 0xafc00c44438332)) (q (w 0x6de0db8018888f 0xfc1f981751535 0x11460ca885e87e7 0x53e0ba8291029e) (w 0x1d6427b83ff099d 0x200c3f680231952 0x22542a680d51096 0x21c0a781750e2a))) (q (q (w 0xfc3b7808100ee 0x2f54408414f87e6 0xffe0ba889507c2 0x32ac0e5808100ee) (w 0x1a401f814f0422 0xf846b6414f8032 0x115e37988450822 0x117607382d905f5)) (q (w 0x115c7ed881108b6 0x185c308808100ee 0x7e41ff446f8032 0x185c308807708ae) (w 0x53c23780370032 0x326a0a7c03f0602 0x20441f871501ce 0xe1415341f980ee)))) (q (q (q (w 0x302408889571036 0x53c040807703f2 0xd640dd414f807e 0x57e7fd815e8377) (w 0x53e0a78ec5007d 0x35a20e0c1c112cd 0x27bc3ef81b51382 0x18c40448643102e)) (q (w 0x53c1f9859903c6 0x2254479414f807e 0x296c49e41f99536 0xe1608887da854f) (w 0xfc146817503f1 0x26c479414f829e 0xfc0ce814e8137 0x3b4040812a807f))) (q (q (w 0x676016820a829f 0x3cf40b4816d1cc5 0x33b20fcc93d060a 0x21ac45c82d71752) (w 0x1c2401f856902ea 0x39f4479428d927a 0x21f9c17509da 0xffe3f887f30c32)) (q (w 0xfcc37384579bee 0x6f40dd803f05b2 0x26540d7801902ea 0x115c45c82f50322) (w 0xfc0ba801918d6 0xafc4ca43f385ea 0x115e17a8191035e 0x6f417c84211329)))))) (q (q (q (q (q (w 0xbd40c883f308b6 0xfce0ba8fc708ae 0x23ec210c1dd120d 0x1a5c6928fdb0002) (w 0x1dbc34e86990d22 0x23840ba83c9007e 0xe044ca81250212 0x6ec0e087190086)) (q (w 0x10ec447817507e6 0x6ee17a819108ae 0xa3448281f9007d 0xa420ddc1bb123e) (w 0x7060ba82f50322 0xbd40c88ecb0375 0x64405b81750382 0x24443ce41bb85ea))) (q (q (w 0x140c6dd80b709da 0x60c0948621007e 0x7e681484508383 0xd5c0fc8ba91389) (w 0x217a146c7270376 0x213a1e4c195179e 0xa9c48f43f39222 0x22dc1c083e6854f)) (q (w 0x4fa1f3c0010c32 0x4fe02b84510702 0x184400c8ce30569 0x4fc153800107ce) (w 0x6ec1ab8359007e 0x4fe0ba828d0382 0xfcc1fd8381169d 0x6ec1ac8175027e)))) (q (q (q (w 0xa3606288fa827f 0x4fa15ac0c51251 0x296c0dd43578e92 0x1fc0da825286b3) (w 0x24e44838ac90316 0xfc0f1818f0e92 0x6ec09f83bf0382 0xf8c59a82e08317)) (q (w 0x2c8427485c10d5e 0xcd41538d891fd6 0x1d24308803f0996 0x62c0dd813f0382) (w 0x1d24153418b86b2 0x4fc0e0818b0002 0x62e0dd854d007e 0x4fc0c58749120d))) (q (q (w 0x208c564418b86b2 0x6ec09f83c10252 0xd64271803b12c6 0x4fc3a783570316) (w 0x1c2416687208317 0xf0419a87491242 0x112c0dd8857027e 0x44a0c7c1c10316)) (q (w 0x63c47d85510e92 0xcd40e0813f0316 0x65405b413f8376 0x62e0ba8dea816f) (w 0x20c449e816d0609 0x23cc0ba84270522 0x4fc07380ed123e 0xfc05b8dbb032a))))) (q (q (q (q (w 0x6ee30b8000831f 0x63e00c803f031e 0x23ec0ba82910841 0x3c401f876f031e) (w 0x2de05b8195027e 0x190c4f782f31329 0x22409f84a9057e 0x4fa05bc195016e)) (q (w 0x620c7c03f1f6e 0x1234483407580ea 0x5d42138291104a 0x23fc46d88fb0a9a) (w 0xfc0c7884b07e6 0xfe05b813f01e2 0x6205bcea30031 0x19fc00c413f8c82))) (q (q (w 0x70606288b2831f 0x78e1a9854d0e49 0x94e4078c091935 0x57a114c2290031) (w 0x34c20afc503108a 0xa462c786810d96 0x17ea153c5931ead 0x29da15fc74910ae)) (q (w 0x275c5a341df83be 0x68c03c42cd8e6e 0xb8608887c480f3 0x204a179c59106fd) (w 0xa1c412435782de 0x36521acc8271062 0xa1c47b437f82d2 0x1a9c22a892712e2)))) (q (q (q (w 0x39c4258449089e 0x3ecc060830101da 0xe5a1bfc3a106fe 0x3b4092807b02de) (w 0xe06084837f02d2 0x4240b58a2f1051 0xd5a1dfc37f02d2 0x20a41df80e71bda)) (q (w 0x5bc1c0837f02d6 0xdfe1ee89f886af 0x11421c0c4c5207d 0x140c1dfc3db1ff6) (w 0xf9e30f84508783 0x23a1f9c85b07b5 0x11b423980c102ea 0xf9c1ed408f87b6))) (q (q (w 0x28441e38a1c87cf 0x11440c185b90b6e 0x1d4c1ed819307ce 0x127c01f43c78982) (w 0x23cc30c8055101e 0x19a40658dbb0032 0x8f43f683c70fe2 0x23c1e0880907b6)) (q (w 0x2192047c3db0182 0x202404787f3050e 0x204a047c3db0782 0xefc3f9808f1eb2) (w 0x3043158ce28197 0xe7c684423d88a2 0x196c35881f90906 0x235c46085d704b2))))))))) (q (q (q (q (q (q (q (q (w 0x6447986190346 0x30411e89111b76 0xf6c1f187ed032a 0x32c3f8808f1026) (w 0x65c1ed40cb877e 0x1c243af41978196 0x23c40987f30a8e 0xefe1f08cdd0196)) (q (w 0x185c42f84051ff5 0x8f611e80188783 0x1fcc1df88f30782 0x204c1ed83e3032e) (w 0x18441e48611011e 0x19ec228408f87b6 0x32c1f988f3011e 0x1bdc554408f87b6))) (q (q (w 0x65e32180188197 0xefe377810b1491 0x197a14ec57f0539 0x160417943c18e2e) (w 0xf1e070803e85e7 0x5e20bdc17b11bd 0x5d405f4179871a 0xbc680882f0817f)) (q (w 0x13921c6c64916ad 0xfc03843c988b6 0xf6e3258a5880e3 0x26da1f3c64919fd) (w 0x184c1c943f39776 0x14e38480528727 0x120a6c4030299 0x1dbc3bc40058342)))) (q (q (q (w 0xade15b801887f7 0x620d8c1b10031 0x18ec00c41af835e 0x108631b80188807) (w 0x62213c62b0031 0xaac00c42c18582 0x21604280188557 0x62044c0890031)) (q (w 0x6d400c407f80fe 0x7860f08018836b 0x620f2c1e50031 0x7a400c41eb83d6) (w 0x6ce0d9801883d3 0x620dcc1b90031 0x89400c41e783ce 0x88e1118018844b))) (q (q (w 0x62115c22b0031 0x7f40f94019844e 0x7de0fe81f683e7 0x70a0e2c1fd0389) (w 0x7f40e341c383fa 0x1461678050838f 0x204a0fecaad1005 0x28f427f422793f2)) (q (w 0x200c335828903e6 0x3bf4379860b0c0a 0xf7c1ee83e10877 0x2af428d44578c6a) (w 0x140c1ef83dd0dee 0x1c7412c838c88db 0x151c590827d08df 0x361c18c82330e22))))) (q (q (q (q (w 0xbce384856105e6 0x151c590823308dd 0x1fd413e86731ee2 0x34e46c383190e22) (w 0x1c2422784550892 0x383c35c824688df 0x96432c83e70bbe 0x2c8456e85650e3a)) (q (w 0x11bc38485c50a8e 0x11b440781d505e6 0x20442e283e107a2 0x18d45928f7108ae) (w 0x113c22a808f07ba 0xbce06287f30892 0x177c1f3c65915ad 0x409c0ea845b0616))) (q (q (w 0x147c27f80f7101e 0xbcc40186ef0b26 0x1fcc5928f710a8e 0xf8422b8811018a) (w 0x11241ef83dd011e 0xbce31a844f08aa 0x115e22d81b70bc9 0x11b61f0808f19ca)) (q (w 0x196404781e308ad 0xf8423687f30662 0xcc631a8455089e 0xbce1ee82f3044e) (w 0x89e19883dd044d 0x89c30b843b1021 0xf7c1ee83e105e6 0x70c49f42f38c6a)))) (q (q (q (w 0x2acc2f28267044e 0xf8417988f30db2 0x70a113c635011e 0x99e2f285df04ce) (w 0x1fd2179c4470455 0x2242184331874e 0x65c0428cd28863 0x11b60cb84308877)) (q (w 0x230a237c3dd011e 0xea238c8c9018a 0x79c3fa44738de2 0x109c1124475914e) (w 0x11f60c8819308a2 0x128c4098c7f0045 0x2242178e850876 0x23c30886130fe2))) (q (q (w 0x10ee3f9847d07ba 0x11b223ec6ed1b65 0x122606287a7038e 0x10ea0e3c1c708dd) (w 0x185c1d387f5088e 0x89c31a88090002 0xf7424487f3038e 0x20220e3c08f07be)) (q (w 0x10ee11381b70376 0xefe00083bf1011 0x71c21d87f10c26 0xf7c04784890fe6) (w 0xf841ee847d1022 0xf741ef83be838f 0x185c22b87f0877f 0x23c1df86110c26)))))) (q (q (q (q (q (w 0xf841ee847d1022 0x1a5434582a2877f 0x10bc3fa86bb0cca 0xe9c2f285e314ba) (w 0x184c30b87f10112 0x11f4408808f0c22 0xefc0e383e107ba 0x1fc45338c9a838f)) (q (w 0x4404822708de 0x20443f683bf038e 0x71e1f083dd08fa 0x1fd41c487491d75) (w 0x327c19a8347101e 0x1e9c236861303da 0x71c3f980c50fe2 0xf84047847d1022))) (q (q (w 0x3aea0e3c3dd07be 0xe2460742a38712 0x1fc21dfc6f10e92 0xf74236442f818a) (w 0x10ba11ec08f047a 0xa140f9442f8c32 0x115e1a981ec8877 0x8f406287f1085e)) (q (w 0x11b616a88b8885f 0x3c406083df09f9 0x23c217844b007e 0xfc060846e885f) (w 0xfc060837e88df 0x10bc2e283ff1012 0x3a84011448988de 0x71c40186a70702)))) (q (q (q (w 0xffc40484891026 0xf74217808f0b8a 0xfc3fa846f0182 0x196477e81fc8047) (w 0x184430b85df1022 0x202440980010a8e 0x1fc422d82270fca 0x1154227846f0046)) (q (w 0xfc06083dd0892 0x10bc3f983e1011e 0x10bc19887f28047 0x1ef40e340c18046) (w 0x346c40441c79006 0x36c11385270f36 0x6440cc901f01c6 0x2fc2f1880f096e))) (q (q (w 0xcd41a8833f0cb2 0x3040e38a3b155a 0xf4430886171022 0x1fc4011808f0fda) (w 0x2fe21787f30a8e 0x1ef430f8dd31559 0x89c0c8819508a2 0x151c05f80011012)) (q (w 0x1fc421787f3011e 0x64c1458450817f 0x204c1438809044e 0x10bc3f987f1017e) (w 0x23c09a8450817f 0x2fc2e283ff1012 0xffc404837f085e 0x30621780bf0b8a))))) (q (q (q (q (w 0x149c09ac04907f5 0x36c29282531332 0x204c2a38aaf01c6 0x68c1ff88090182) (w 0x1fb405f85c50c32 0x8f4011842f0fe6 0x36ec52187f48047 0x1fcc2a387411006)) (q (w 0x23c1ef8449089a 0x204c02b845108aa 0x8c47987030e9a 0x203c76f8808811f) (w 0x200c047829f127e 0x1c0c3a687411026 0x8c4798dbb0fea 0x8e01188f30c7e))) (q (q (w 0x19dc5e783dd0c09 0x23e213880307c2 0x179a05fc5391611 0x1ad419140c18dbe) (w 0x23a0c8c2e70fb2 0x2ab4591408f8dda 0x23c401419390c2 0x6560448228811f)) (q (w 0x8a0e3c6f70abd 0xb0405c41fd83ce 0x183c0f984268173 0x2f1c33b86cb0c0a) (w 0x15c6dd88ca844f 0x94e15b822c847b 0xc8e15b82ab0495 0x1952198c5471c0d)))) (q (q (q (w 0x65c219437f8022 0x5c01143818112 0x386a00bc021003a 0x164011401d80fe) (w 0x1b4c5cc40219ede 0x3dc188831706c6 0x86637a81e90432 0xf467b780750045)) (q (w 0x8a1eec0850259 0x1942080c1070202 0x36040fb43df8c32 0x1b3c5f2886887c3) (w 0x1bc47718ccb0396 0x48467b43fb8712 0x1b3436787131996 0x1b4466743ff8d76))) (q (q (w 0x1b4429b442f99d6 0x11361a28f948893 0x19ac3598a531921 0x113e0ea8de318da) (w 0x1822228c4031ced 0x8aa20ac41503d6 0xed4810829303ce 0x215c1bf8c3b0256)) (q (w 0x4fc6f044558112 0x4340f38ee288df 0x2de3a480b68913 0x260a246c13f0e01) (w 0x2244c1448f80ea 0x70e6a981c28927 0x30ec0f390210255 0x33ac0f489fc892f))))))) (q (q (q (q (q (q (w 0xb6c191449b8222 0x292a0e3c1c70456 0x28821f7c3ef0c6a 0x282c09b44a781aa) (w 0x12a609f8702826f 0xee410081b90045 0xa4c0b4822b045a 0xee61b58fef1d6a)) (q (w 0xbd2201c4031741 0x1232259c0ed036a 0x137c4e0448d86ee 0x2cc13281c8897b) (w 0xb0402f80650032 0x17e00884c51ae6 0x7da059c44b0cf1 0xc5c18a8265850a))) (q (q (w 0x204409810305ba 0x12fe375805700ee 0x133e6dd8a23118d 0x4a409680752041) (w 0x8b4568822889b3 0xc5c4ef822a89b7 0x78412544df8622 0x30cc4f382db0622)) (q (w 0x10c08484da89cb 0x140c00889d11b9e 0x10e09f808900ae 0x79c71988a11ad1) (w 0x4fc04480570806 0x19434e84328807 0x8a4116840309b6 0x4fc381808900ae)))) (q (q (q (w 0x6dc1dc892089df 0x2246dd88c708a2 0x140c02184ef027e 0x123424e8e888773) (w 0x194115825d0392 0x15c6b487bb083a 0x4fc0448dbb118e 0x3c3c095445189de)) (q (w 0x133a27cc0f1093b 0x7ec083812b01aa 0x72411d825d0456 0x22c41dc845109f2) (w 0x13bc09f808900ae 0x137a0e4c5030086 0x7243758c3b0806 0x22409f804309de))) (q (q (w 0x23ea021c50310ae 0x2c5436e81c999ca 0x100e70588288773 0x2aec1b5812d02e6) (w 0x248445881d506d6 0x24641dc86e50dd6 0x10c6dd88c700ae 0x3f2449043b98c7e)) (q (w 0x22c441482a1134e 0x231c1dc84bf010e 0x34a021c0431b76 0x31448b83df0896) (w 0x23ec5da88b10212 0x34e021891f0002 0x13640b4834d08a9 0x17ac08488fb032e))))) (q (q (q (q (w 0x140c021891f0002 0xe5c6ae43b981a6 0x65c5268aa5098a 0x233c335828d0112) (w 0x34c1dc88b106d6 0x1c2439383a10eaa 0x10c48f800111f6 0x62c810812e81a7)) (q (w 0x247c00088fb0112 0x34c46381750086 0x8ac1bf8496872f 0x31422b89168773) (w 0x247c1cb800111f6 0x34c463803f0086 0xe5e062891681a7 0xec2228c8b1193e))) (q (q (w 0x1c242a0814d0aa2 0x268c06288fb0c26 0x17ac021891f01a6 0x5360db888c81a7) (w 0x7a446e8fb90ecd 0xb547f843b19232 0x34c48c81e90dea 0x115e0f48c1488ab)) (q (w 0x11541d888c71232 0x40c71743b181a6 0x115603a807f0046 0x125e3b38387118d) (w 0xc4418b836305aa 0x12fe48c86f511ba 0x186400080fd11f5 0x1bd442b80c9122e)))) (q (q (q (w 0x247c06989190762 0x291c41440fd8086 0x5d40b988c7099f 0x83c8108069024a) (w 0x42425f81cb03e2 0x3f40d180d31232 0xec430c800111f6 0x26121d8c043123e)) (q (w 0x1b0416e8813037e 0x7c480983b1122e 0x34c48c8109097e 0xc541b18496837f) (w 0x1bd446e8109037e 0x3f607e80d31232 0xdbc19f8c5f1e2d 0x6fe16487090e22))) (q (q (w 0xb3c3d0834d00a5 0x253c2b68a0f088a 0xfc463836b133e 0x34c2e2891b11ba) (w 0x132c1cf87092012 0x7c607e88b1051a 0x29d473f81bf1349 0xe7c0f882510246)) (q (w 0x23742e2828d0996 0x22c406987091236 0x3dc24941bf81fa 0x17ca0f8c6190c8e) (w 0x2034384865b1eba 0x245c48d86d70f42 0x1c240918251037e 0x3f445880d311ba)))))) (q (q (q (q (q (w 0x329c0d48cbc8763 0x144407d8d1b03e2 0xe7c2b782490d62 0x246c3cd87910762) (w 0xb2412881bf122e 0x237413f87090246 0x10c48f80fd1162 0x13c78b41a981a6)) (q (w 0xdbc19f856f18be 0x237416481a90e22 0x3f445887091236 0x31ec32d83da8353) (w 0x7c638488cf046a 0x253c467805316e1 0x7c41a6836b0e12 0x231c4cf856d0ade))) (q (q (w 0x6fc48b81a9007e 0x1c2406980fd1162 0x7a414140d391ba 0x448b89a30c32) (w 0x11b417c88fb08b6 0x2484021891f05aa 0x21409240fd81a6 0x328c14a882901ee)) (q (w 0xebc1d6816902d6 0x22c41b4834d0353 0x2d0c47d40fd81fa 0x8720dfc0d501e2) (w 0x6a20f8c0d30602 0xcd40f888b106d2 0x29aa07ec1bf01fa 0xeb462f8da703be)))) (q (q (q (w 0xda416481ff009e 0x7a4213822a8353 0x79c78284e483bf 0x8b411581b30372) (w 0x246443489170842 0xa64414808503be 0x215c149827504e2 0x8c03f812483e3)) (q (w 0x79c16382dd094e 0xd8c0848311131a 0x7c453183ad02d2 0x2bd47b841f1868e) (w 0x170433b86fb1cda 0x66448b82359232 0x82c30886190c2e 0x185c11a42498422))) (q (q (w 0x9c6000828c846b 0x2484021891f046a 0x4114292423581a6 0x298c48b82350332) (w 0x231c1a383ad06c6 0x9d630c8a8c846b 0x245c11a861104e1 0xa541d6827704ea)) (q (w 0x6a445886f103e2 0x237446380fd068e 0x2484021891f1236 0xafc49040fd81a6) (w 0x7c607e81a981a6 0x447d8869072d 0x245a11ac043123e 0x2464021891f10d2))))) (q (q (q (q (w 0x2d1447d4283818a 0x9dc07e803f0506 0x34c49082bf04fa 0x434665427d81fa) (w 0xefc39b81f70d9e 0xe2411a866b0e92 0x185c53b88b10de2 0x247c0f8891903a2)) (q (w 0x9bc06989210086 0x7c613e80fd007e 0xa0e39b83ff0799 0x1bc43358749088e) (w 0x40c1658022851b 0x72c7718313185e 0x447d828d046a 0x24842448043123e))) (q (q (w 0xa360f880fd01a6 0x6cc0dc8f0505e1 0x268c0448447045a 0x1bc4244828d0c22) (w 0x34c4908043123e 0x246407e81f104de 0xfc1648da48373 0xe240dc41f19232)) (q (w 0x34c49081f11162 0x3f415f827d01fa 0x26ba07ec0d31242 0x219a0dcc031005e) (w 0xcfc5bf41f18f2e 0x143c242850c84df 0x8d43358f4c84fb 0x332c77186cf0396)))) (q (q (q (w 0x34c49086f10712 0x247c0d489190c2e 0x3dc228828d8086 0xfc30b800111f6) (w 0x10c48f81a91232 0x1d245fe82828533 0x23ec42b82350cd6 0xe2437886170002)) (q (w 0x409c45880d31242 0xfc0d489190532 0xb2a11ac043123e 0x8d40e58313185e) (w 0xa3408681031026 0xa6481388b10712 0x247c30b800111f6 0xfc06989210086))) (q (q (w 0x2482086c1a91232 0x43608680d3016e 0x2240cb81df0771 0x140c42b800111f6) (w 0x13920d4c043123e 0x22411681b30212 0x184442b81e91346 0x77c22a822a83bf)) (q (w 0x247c37881a90c22 0x6a606989210086 0x41ac0df81b50939 0x434463822d0332) (w 0x6a445881970112 0x43404c88c68353 0x6a416082931052 0x4341ef88c68133)))))))) (q (q (q (q (q (q (w 0xe5c47d8043123e 0x1f4a0d4c8fb0132 0x3e5a0efc19b05c6 0xe340f7824d154e) (w 0x77c8358a9d1162 0x77e48c88570e36 0x81c002837d0759 0x77c21f8c7b0336)) (q (w 0x10042a7850b0ac2 0x19dc58d8efd15c2 0x185c48b89191386 0x132c06d86110c32) (w 0x246c1a381a90002 0x26407e80d31242 0x10c48f810d118e 0x3dc41428af481b7))) (q (q (w 0x41ec29b81f31cd6 0x19dc58d80c90b82 0x245c48c845b0dda 0x34c49086190c2e) (w 0x6a6021891f0132 0x3e072800f0ee9 0x10c48f81a904e1 0x34c10e41df81b6)) (q (w 0x37fc66f880683df 0x7bc0ea8c451a5e 0x3f406988dd1b0a 0x6a4021891f0132) (w 0x7ce0ef891701b6 0x12c1868c85046d 0x1dcc3bb875701f6 0x2e5a025cdff01ca)))) (q (q (q (w 0x158428783630262 0x338426980f918be 0x12c0e581d3001e 0x16ec187400f8dda) (w 0x337c01781cb0bae 0x3c10e404b834a 0x246437686770096 0x40ef891703e6)) (q (w 0x246c46e80db0352 0x231c04c80d31242 0x3e021891f021a 0x6942eb83e30f4d) (w 0xc2432983651ed6 0x132435884d30616 0x246c46e86b50d5a 0x447d810d118e))) (q (q (w 0x11f2025c043123e 0x36e06989210d96 0xd8c18681cb1c01 0x10042b080db0872) (w 0x2484025850f0a1a 0x7bc0d4809901a6 0x36e76084ce8097 0xa6c68582371a9d)) (q (w 0x12c07b80da81cb 0x231c0df80991232 0x3bd4402404b821a 0x37fc06d86751e1e) (w 0x36140ea8c451a5e 0x3f406988dd0096 0x43446381bf0132 0x12e0f78043123e))))) (q (q (q (q (w 0x34e0e581d50481 0x447d804b072d 0x10e021891f0352 0x68c025c4690719) (w 0x39841548b0904de 0x3c021834705de 0x43446380fd0132 0x10e09f8b14801f)) (q (w 0x1d404cc4df0451 0x4fc6c740db83ce 0x231c153891881f7 0x1ac15240fd9242) (w 0x35c7b58a8d041e 0x86c1a7833d1e02 0x409481181a31efe 0x111c111410d8592))) (q (q (w 0xc2c813807f0396 0xfc16480f71b42 0x245c81180b68353 0x3af47b88ec90dbe) (w 0xcd437784d70af2 0x38447d41bf807e 0x3540cc81a9037e 0x24641648a2905ce)) (q (w 0x6a601f8335057e 0x245c47d901b0181 0xfc17483fb078e 0x332c16383891fa6) (w 0x16242c7826304d6 0xb6c0bc8c5b0496 0x22c40888ccb0d9e 0xafc48c88570352)))) (q (q (q (w 0x23ea060c3350dde 0x6a601f8b1f1cf6 0xe2416a89530651 0x6a415188b0837f) (w 0x152455740c18182 0x39420d4c1a301c2 0x19dc20a41df8b12 0x90c10a41ef832e)) (q (w 0x19dc0fb41f387f6 0x332c36781790e6e 0x1bbc1c48fe90222 0x8560448ec4840f) (w 0x88e21381e50a75 0x32aa11ac1d515a5 0x25a421442418542 0x39a44fa80228487))) (q (q (w 0x15740ef84da84c7 0x27045bb8cdd07e2 0x65c1c080890826 0x11d20efcf110982) (w 0x37cc1c9427185ba 0x30a2141c86312de 0x984140428d8c3e 0xa6633b87830503)) (q (w 0x3afa153c713002d 0x100433580f712a2 0x7543e08235061a 0x8fc00b42cb8afe) (w 0x2d1c2588016847f 0x11ec21384471982 0x18475f42e38cee 0x254437682270c1e)))))) (q (q (q (q (q (w 0x15fc5e386cb0cee 0x12ec33386a4844f 0x89e1138417002e 0x7c00a801b0045) (w 0x12c42aa8016802b 0x60c77c89590b66 0x25fc5c980168037 0x6142e9401f92f6)) (q (w 0x25fc2c28016830b 0xbe600d895905e3 0xc3e03a807f0045 0x39c33c42dd85ba) (w 0x1fdc1e843118206 0x3b40fe431385aa 0x1bc41888679113e 0x79c08f895683fb))) (q (q (w 0xca684288c2823f 0x22ba19ec00f1211 0xc4a1a7c8ad0002 0x5340fe83110242) (w 0xf62090c6f108b6 0x6dc1e482f507c6 0x33c041414d8842 0x5320fec8d50a9a)) (q (w 0x5362a381871092 0x5a11cc23906e9 0x1d1c19382f59dae 0xc4e19a8f1e8623) (w 0x14521b7c66b1921 0xe9c45943758d9a 0x3ccc27a43938776 0x15e400b43978592)))) (q (q (q (w 0x76a1cfc18d0216 0x77c4bb43b181ee 0x77e2bf80150e8e 0x9be137838d0551) (w 0x7f6461816f03f9 0x3d2c67282a991f6 0x136c0da80228773 0x27c21dfc10f020a)) (q (w 0xefc09580d5069a 0xb4e45882d30112 0xb4a0d7c1af04a5 0x94e1dc8197106a) (w 0xee41298835114d 0x25740a784bc84a7 0x256a052c10b014a 0xefc2598517097a))) (q (q (w 0x158405d83350112 0x1c9c0fc85470b4a 0x2ee1808007032e 0x5a404483bf0259) (w 0x2ee18081970176 0xee405d88570149 0x210c05240bb84a6 0xa0a05dc3b90176)) (q (w 0x16ac71483e31bfa 0x32e42a38729195a 0x4c48585bd02de 0x24341dc87270112) (w 0x65c1948909121e 0x28ca05dc0010176 0x542bf86ef0486 0xf8c36983a4829f))))) (q (q (q (q (w 0x196422d85e30bc2 0x94e0ef80ba8487 0x10ca141c60311d5 0x13043a38b77043e) (w 0x224009890b032e 0x2ec129890d0002 0x29205dc3b90002 0x2961dc872703f2)) (q (w 0x7e62a38adf0eb1 0x56e57083e302b5 0xc8c16b82f7066a 0x22419e822d0a9a) (w 0x184422d81b7002a 0xd340b78082843f 0x87c4d180838a9a 0x30c576421f800e))) (q (q (w 0x4844d1854d1c7e 0x2ec1dc821f06ae 0xcac17b40c3814a 0x17419181671146) (w 0x8a41168061072a 0x22426d8dfb035e 0x116c37d814d002a 0x30c4639051036e)) (q (w 0x17605d86110772 0x180c030c55102b5 0x1ff4309890b036e 0x1844052805d050e) (w 0xaa402ec3b90176 0x8a403284da814b 0x23f43098d2880cb 0xf8c0328199036e)))) (q (q (w 0x2942608b770702 0x2240cb805d11fe 0x1761dc87a30772 0x90a032c2870605) (w 0x2dc02e40a5866a 0x60c23b87d680bb 0x57a05dc1970112 0x109c044843107ee)) (w 0x30e14581eb0822 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,38387305941911552959955004),(2,2150150837085366486082543937691666),(3,1491011),(4,1436703261813415940),(5,14362280022),(6,106115153993780),(7,15033172055),(9,125908443381812),(10,163),(11,14631420108),(12,8560081975006121230376),(13,1153045214564884673),(14,1013427027099820072),(15,1153045214095122592),(16,855784545252950148),(17,9798992004),(25,62871780490838325389951121),(26,15101255893),(28,120960574365829),(29,139649050722388),(31,1581108),(33,136905708183592),(35,16948995738812707946740435164724346884),(37,4021840619162602684460),(39,34088551882759),(40,1416262035217472893586792406120777455407300649),(41,69823350931503),(42,123708011634809),(43,2040039),(44,104465886683271),(46,1148544363044741160),(47,70126109906042825508036648),(48,1044961018637885500),(49,9076694405056833142919),(50,8301998720050741059669),(51,127007888695361),(55,79792683055667943508590596),(56,10737942580),(57,468412297619251205),(58,9195020328),(60,3984965149812209393705),(62,959381083127947397),(63,9195003944),(65,6510100545),(66,9731907624),(68,1122344),(71,8523053361275547402280),(75,140202094542912),(76,74357498019799896817729576),(77,9150242665829724356728),(79,16711983329),(80,81917978796085),(82,574473395282612384192801513524),(83,1108009218089869462),(84,524930102672417253277450035241),(86,314468810313168049529332179006),(87,1121520017039089871),(88,8449613206687674122437),(89,9076757451601110794292),(90,53332622876737),(91,17114341416),(92,7563885725885284810792),(93,140752589430824),(95,121500061835284),(96,77380661303738386036498528),(97,127008962699304),(98,1876181),(100,127008962437172),(101,7932924208294592167999),(102,8523710524),(103,116561118134333),(104,14647097636781151133702),(105,77077470618077465642606631),(109,9076843019994030727208),(114,122105418783585388707782694),(115,10000425012),(117,117107988783156),(118,10000310324),(120,14295408692),(121,117107988668468),(122,954845044417790005),(125,140204444647464),(126,8265109688217842221120),(128,1237124),(134,262474724126350174289956085801),(137,1144037457097621564),(138,123709286187092),(140,490925348289355796),(141,136904298913844),(143,968374534258720808),(145,572024226576769071),(152,1148548762098712766),(154,387322213545615364),(155,4361032538128893993128264437407782),(157,68010194902612204447858742),(158,314468810091798112895806922805),(159,16712015912),(162,51130982113313),(165,382838955822972940),(167,1148541614467506228),(168,7674638251220450508936),(169,4021840612566875078672),(170,123709756711120),(171,14352044306644888641580),(174,9408839372927153684625),(175,1040449720550473860),(177,67626139557933),(188,1148555360443310255),(189,123709823770769),(191,12953239697),(194,9445746381770603233425),(195,1031427681042202664),(196,1153061707910340784),(197,1581191),(198,1761487),(199,16711950376),(200,2109620688964945342835172097466404),(201,2190762709802665327811794007851074),(202,127554490236968),(203,1908776),(206,1771072099552969424901),(211,21103644618587364169430307100682256390),(212,454916894383054889),(213,2150183025642303247206571399487492),(214,10773348927599370608644),(215,1044930230432989224),(216,95118829854760),(217,125905692565544),(218,90718635196456),(219,125905154768936),(220,37936842579973),(221,544992185599828009),(222,125905692565556),(223,77380661402805482875707444),(224,117110202990646),(225,628943666140936430689460854825),(226,1026915284114505769),(227,70125630461850189386809384),(228,123159530176565),(231,9076829513045653504052),(236,468430989786751023),(237,17614360195764928077464281604348329988),(238,69825498636354),(239,9408875429215654805544),(240,100617059360808),(241,7248551989),(242,127005338427432),(243,100616522227752),(244,127005875298344),(246,7858781405290879688745),(247,140203235794984),(248,38085074315869460088864812),(249,2854842505497516498230491344073290666511605801),(250,55531511750701),(251,1035923583015108649),(252,53332018692116),(253,1035927981531652230),(254,116561118240852),(255,2398355985748178935849),(256,11208491143),(259,77380661263193894091276329),(266,14429986856),(267,631419546256333135290557579426),(268,8523219990610918957096),(269,3837170492802037260324),(270,1008875592206434356),(272,463918595878346759),(273,1108012517094187048),(274,1044931881714614312),(275,348491517697192112757312915559641983074477),(276,1044926384022028328),(277,1044931881714384936),(278,1044931881580167208),(281,67076719624269),(282,4058752127206357917737),(283,14905446628856175190060),(284,311992928795602617048517427244),(286,16710942784),(287,9445881507353959432352),(288,36573806365385931802943496),(290,50583239565331),(291,609133602643964089856338354214),(292,42374132393061257800559636903828439048),(293,102266259734690),(296,69822679785517),(298,3837377684773041152017),(301,8187912261),(303,105016045478050),(304,1153052362061512877),(305,125909182636178),(306,1035932928863944745),(307,604184865318429929678664278057),(308,69825498636353),(311,30225949688228049144086548),(312,475424290046519946943859703848),(314,4464566958540355608614),(316,59380138156052),(318,47834259382294),(319,4685932398172464144437),(320,5192928283823740048429882445013154),(321,963875880622014549),(323,123703179010133),(325,127008962699430),(326,9445804949459567386829),(327,454899300049502253),(328,9408884439713444389057),(332,633902378396425620482678194338),(334,1148541615004549206),(335,136904768413748),(337,1153061705292939447),(338,32038895664264827462058000),(339,140204578554060),(340,123159530963028),(341,11879702568),(342,87970863415382),(344,8301967167362673287304),(345,9445764402760879775782),(346,136353737015396),(347,11879686184),(348,869291495843684413),(350,136903426236500),(351,1148544913606451296),(352,11879456808),(354,14905541226988338339893),(357,5192928275964873094176271323553833),(358,5192928283521803768453551821955104),(362,12282388532),(363,12550823988),(364,12013690932),(366,100617327550504),(367,74357940935334443680751763),(368,9408807852128613974068),(369,9445881510652963987496),(374,414364154623983636),(376,9445746398265291145376),(377,1044941227563221032),(378,9445881518898026217662),(379,1098981675118133300),(380,1153045213960741024),(381,1098976176620339252),(382,9002857882567748780084),(383,1107989974219931700),(385,8301998720050741059670),(386,572010484829167648),(391,9799016488),(392,1148553160010858686),(393,1148541612991053885),(396,8523595838),(397,140202162528439),(399,33539064520742),(400,127008023158919),(401,102266460979240),(402,6328060360181297961070076001270360651977022056877330660638724),(403,140202833731774),(404,7896161332229927927872),(406,7896161326732369723446),(407,16711860310),(408,486442091774746677),(412,414377899526201397),(414,15034138720),(423,7896161326732369788982),(427,100609676443681),(428,9150598488138068394000),(429,12886450229),(430,270246217769164845),(431,32038821863774984626946052),(432,2150145891370613264440178894028844),(438,140203236532400),(439,9408965499558934593647),(440,999912929481638033),(441,117656200593472),(442,1130538761300140230),(443,16712114228),(445,106115690905654),(446,38085074311363111413989420),(447,8560325195777566638213),(448,13960265768),(449,1099005318040232005),(450,1108003718115483700),(453,12953239688),(454,4021840609816753848364),(456,105015642783906),(457,70124412589387219871383605),(458,140200551743650),(459,414377898653687828),(460,53332421566486),(462,136904567349300),(463,17114521804),(467,8560320627847918526517),(472,25091328610893871687006314351854501892),(475,463904850171043881),(477,454916894383153205),(478,15101255751),(480,120960977658043),(481,292768064330965033),(482,963876435411075158),(485,468430992672546863),(487,1153045212618424485),(489,3689691126247949647876),(490,262474421489161483201370275844),(491,2150145892881106406623418683408388),(494,87970997739560),(495,7858857966484880531497),(496,69521425950584441463431209),(499,15905554483),(500,6510329921),(501,1459221259950268420),(502,1153061708313092311),(503,15369609352),(505,1116974629257887796),(508,1031448024021835924),(513,8264789916149141192745),(514,53332153114692),(515,436884901539946513),(516,1468220762757849094),(517,1468229558850871302),(524,1013409977488539702),(525,5704744980),(526,1035945575865442438),(527,4706088545150464891001834642219144),(528,15638241320),(530,4685968447310448222249),(531,15638257704),(533,123704789999668),(535,140203236450487),(536,127556637982760),(540,1148555359436914878),(541,860287595594170409),(542,7181353014),(544,486439341452091430),(545,1098981675117215781),(546,15053020595190753755202),(547,12953460776),(548,134155788247245),(549,16443416628),(550,5704785973),(551,5172633486054134205238603736866857),(553,1117016417612955768),(555,127006546518056),(556,9445602261083559821364),(557,16443547700),(558,134151425646644),(559,31435797989182994966487072),(560,436896996302168104),(561,117110270623796),(563,539061437393782748522743209248337298997254),(565,468430991934496847),(566,117110606323764),(567,17114800168),(568,105559827841088),(569,1112489724348448852),(572,66800826302577616448790664),(573,140203236532443),(574,140203236540614),(575,8449599697538193727694),(577,314468810276279067181973127244),(581,314468810054886610900305330238),(582,136905706864680),(583,675614167583424552),(584,140754200477925),(586,110016271425549869557055508),(589,127008022913064),(591,32040371597466399528099881),(592,17114456257),(596,17181909032),(599,932341890627543176),(603,38386973823950984403320852),(614,262468980252917933260457435157),(616,1121517267924459716),(618,1148541614467711169),(621,70126183859667699789512744),(624,571992890495377449),(626,9408663730892552978472),(630,136349576364152),(633,9076843046387410665607),(635,6510190609),(642,6174498869),(643,15503909074),(649,490947339595644932),(651,122060220711062),(654,17114521735),(657,1148541614467686593),(658,50581561843748),(664,490930295487635460),(666,436895897126101045),(667,134155788370125),(671,138003004563508),(672,66526561099861),(684,15034196180),(697,74960484937854440364720150),(698,866596112242166784197556568142),(714,1098981675453677620),(717,7248248883),(719,4685945929314257789010),(721,123709353992340),(724,436884902143926289),(730,9445746397715198877729),(735,123709353992244),(737,15436906723),(741,4501496501875354517541),(746,12396648917279913017360),(748,468429892825489444),(756,88517196365909),(758,9445881507351610359970),(766,114905475432480),(767,454899300183744553),(768,14832099388),(769,117660629778493),(771,13429779179795036676140),(781,571992890495377440),(786,1148554259388268664),(787,69823350890549),(790,135254830145683),(806,544994385696464934),(807,140202833838295),(809,67076987822125),(811,105014568083509),(816,1639370194458083372),(824,69823350890528),(825,15101255873),(828,9076897063189559279668),(832,9408884439714182652111),(833,29140413947945),(835,1144045712428351662),(836,127008023117957),(841,8560329705974398591153),(852,140752857964720),(875,8523710517),(893,15369609380),(895,2150190460839210897409972111556612),(903,32038969464754120205443078),(913,633902378211985196394403463260),(917,50581897388052),(921,302089107283003952454703890501),(925,1153061708313116862),(926,127558449922193),(939,1751936540138848260),(940,53332018872340),(941,9187478468785342161058),(942,1787965337157812228),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,4685932398172464201781),(948,81073589989720068),(950,3350793),(951,67),(952,122105418783589787157012497),(958,212945636320753039272520499204),(959,3350807),(964,77380661339775981498007756),(966,3350821),(967,14295416965),(972,53332018831392),(973,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(977,17114259508),(978,9371959417022582866041),(980,14794766178158820032578),(986,53332018733109),(987,1153045214430716119),(988,3219781),(992,633902377325937933076073472041),(993,1098976177224319028),(995,3285319),(996,3318087),(998,14942340130748496445506),(999,14942268070955837972498),(1000,14610298737421724516418),(1005,1107986125392363572),(1006,3318097),(1008,140203236565207),(1010,68010121097625910757654649),(1011,3318111),(1012,127008694263970),(1013,130857387614374),(1022,8486515701484524347494),(1023,4021845122214286106644),(1034,124805576818740),(1040,292763115588943889),(1041,117112082309172),(1047,10738507828),(1050,140202162446388),(1053,9408839382824301903924),(1056,122606351818844),(1058,15503909011),(1061,81922609545268),(1062,10738647061),(1064,140752589668497),(1066,1121517267924459668),(1073,544992186539229222),(1076,544996034964398118),(1079,9003038026551904075828),(1080,118211795263540),(1091,864760401983094836),(1097,1121523864859607092),(1098,118208238608436),(1100,116558232870965),(1101,125906363392052),(1109,8449568160235771043890),(1133,15503990919),(1137,554003234286264358),(1138,16711983287),(1145,1116972980930379896),(1147,1117012568181407864),(1153,1153061709118496958),(1166,3689691127350883926025),(1175,6752310062980900307046),(1181,12885778485),(1183,136904768675892),(1184,51682885672982),(1185,59379802611780),(1187,9408956488511254487160),(1188,4464575975085928947734),(1190,927845989125062799),(1191,67074571878445),(1194,123709756710964),(1195,968374536339898420),(1196,1153045213960839328),(1198,17114521810),(1199,116558367064148),(1201,116009483796532),(1205,468430991934283783),(1206,15100723336),(1210,127008962355252),(1212,1148524018187550862),(1215,1153045214363558048),(1216,9445881510652762488994),(1218,1099005318040682629),(1222,140200014921878),(1224,127008023134358),(1226,869298093988085922),(1228,2150192935207172841350569497231368),(1230,135254628819094),(1232,69825498636335),(1235,2089209),(1238,140752589652128),(1239,30240126828564),(1242,136905574121655),(1243,1116974629257904180),(1244,1143996227424780340),(1245,262470492037476332793191841836),(1248,968383332164452484),(1252,1121523864993710215),(1254,15100993672),(1257,454899300049428500),(1258,9150598491986426708088),(1262,127557107761288),(1269,954851638131720256),(1272,50583239622676),(1276,15101255878),(1279,7010483406423381401742),(1283,382843355278901268),(1284,1013431976714698897),(1286,123615875171906914477318165),(1291,140754200207543),(1296,35737685082132),(1297,35737819324436),(1298,8188076085),(1299,74961813071869564577718292),(1300,32989040254996),(1302,74357940935342691024519315),(1303,87970997764241),(1309,8523579452),(1311,571992890495352870),(1312,1108007568553975958),(1313,69825162911797),(1315,4362412049),(1318,127557644689544),(1320,454914143926263849),(1328,15101288641),(1330,463926289976598566),(1331,3911173669917072728105),(1334,32989040255012),(1337,572010484829167686),(1338,391858251249393671),(1339,34088551882790),(1340,463926291520200745),(1341,135256373731543),(1342,122060220833975),(1345,5704917069),(1349,7248502869),(1351,140754602934455),(1352,571992890495377446),(1353,53332018872373),(1355,9372062948129248026684),(1359,572010484694786101),(1360,77380034150470326601253037),(1361,134155922612429),(1363,1148555905367113890),(1365,114905475416096),(1366,8523710556),(1374,100615448461398),(1378,1116993323036344440),(1380,139648111247486),(1381,16711901399),(1387,7248511027),(1389,16712122612),(1392,50583239688252),(1393,53332018757652),(1396,69825297104947),(1397,53332153114644),(1398,53332622876704),(1401,13429680096205456506924),(1402,1148553160883396798),(1404,15101313217),(1405,76774611343354311962173478),(1406,30240126844950),(1411,1121531010141839510),(1413,8523620405),(1415,1148553160883421371),(1417,53332153114677),(1420,10067517576),(1421,140203236565158),(1422,9408884439711967797410),(1423,5704704053),(1424,67076719550524),(1425,311992929939422362203222278210),(1434,15905554492),(1437,8302025743298712887456),(1438,15034196175),(1440,8523522101),(1442,5839167541),(1443,1153052362061488304),(1449,5704925204),(1457,1153061709118447799),(1461,8523522108),(1467,127558449922184),(1470,1148544913472413846),(1472,127007553274052),(1478,1153027620096721056),(1479,1153045214564835488),(1480,1112515566226948150),(1485,8560329699926749085863),(1486,10738647173),(1490,35737685008401),(1491,14905446623357811671084),(1492,106115355779234),(1493,140200551833772),(1495,114362497957957),(1496,122105418783585388640698400),(1498,38387232159450402621153321),(1506,6778691661),(1507,1153061709118496990),(1509,3837386691972967055367),(1510,1148545463630962895),(1513,1148541614467629206),(1515,1148544912331382946),(1518,62870636617056572025143429),(1523,1108003720128938134),(1529,1148541614467727510),(1531,57181383336013),(1532,127008962781399),(1538,127008694124680),(1547,8523726910),(1548,127008693616775),(1549,77380661402821425928437922),(1550,9445881521099733975103),(1552,136904768676053),(1553,2040033),(1555,262471398990104467996261335084),(1556,9445804950009323200717),(1557,1148541615004549255),(1558,8560316187477793742984),(1560,17114652887),(1568,3394583748518380445701),(1570,495452590638030889),(1575,486445941139406884),(1576,38085074315869460290175015),(1577,2150190453584585897409895756611588),(1578,4058752127208773836841),(1579,1035953266741813289),(1585,454893802491289620),(1586,53332421550148),(1588,572010485097603104),(1591,3837386693623241170985),(1592,9150598490336890814584),(1594,391843407506776071),(1601,38085074315869460290191404),(1603,876636),(1607,753723),(1609,1117010915222388856),(1614,1026879545892315177),(1615,463926290647785513),(1616,3837386676580274069545),(1620,6174416941),(1621,4464575966839121977352),(1622,6174548027),(1624,1004420927289540672),(1625,468430992672219143),(1632,9408884439712974512304),(1636,1148544913472233662),(1637,1148524020133937302),(1639,140203236540631),(1640,468430992873545735),(1643,69823350923296),(1645,1004420926618452022),(1650,696373),(1651,127008023158934),(1653,127008023134391),(1657,9003056068993060544676),(1658,12396648917279309037584),(1659,9003020034147855515796),(1662,140202833797265),(1666,468400752277233669),(1667,6174761020),(1669,14905446628855839596585),(1673,981902380337037398),(1674,55531511849020),(1677,14647106643980540108804),(1680,118211594346631),(1683,122060220809399),(1685,69521647351997886754103337),(1687,463926292258414633),(1688,1148555359436914881),(1690,127008023117960),(1691,136354073288824),(1693,6510329888),(1695,633902378211985201893505482950),(1696,17181712591),(1697,8188076097),(1699,3837377684775725506565),(1700,14905446628855638204448),(1704,1004420928631717972),(1713,1044949476517675141),(1715,127008492937366),(1716,8560316187477793636484),(1719,135255031472307),(1720,9261373532570748764310),(1723,8560316187478465282246),(1724,32040223973970916959363076),(1725,3837386668332997222436),(1731,8523726942),(1737,9150598488138068787264),(1747,463906499438460975),(1750,7674638256168252850309),(1752,140202431144134),(1754,5172623582532897584992720542728230),(1756,631423777755100336306609701014),(1757,2040001),(1758,140752589545632),(1759,896276805966422054),(1761,1035950524204638342),(1764,9445881521099197178046),(1770,1013427027905618080),(1779,116009349562505),(1781,1310855),(1782,1187975),(1783,105563250786368),(1788,17114341552),(1791,47832447107091),(1792,140203236311206),(1796,136904567431383),(1799,67075914219597),(1802,17114800357),(1810,14315123789751604518916),(1811,53332421566496),(1812,50581897322528),(1813,140752589668512),(1816,3136266277794537988117),(1817,136904768659639),(1818,1121517267790217349),(1820,8523522113),(1821,16711983319),(1822,1153061707239112879),(1823,6510256195),(1825,14429618321),(1827,292768063391268881),(1828,136905574064343),(1834,9999671349),(1842,3691421716),(1844,15369773189),(1845,135255434215631),(1846,1148545463832297679),(1848,262473514794787767779483754517),(1849,53330676531248),(1850,53330676531260),(1852,6510092350),(1853,17114521813),(1864,46733606707253),(1865,17114603728),(1870,1040449725516660871),(1872,4685909879623900274705),(1877,1153061708313141438),(1880,144296839149656702550584573363150118862852),(1881,8523620412),(1882,35738289086496),(1884,571992890830938160),(1888,10067542161),(1889,17114800372),(1890,14429986952),(1892,1098995421161300116),(1896,954863736451006548),(1899,1153061708849963198),(1900,1049456374747553926),(1903,572010484829003831),(1904,1044953324808372359),(1907,81917643251765),(1908,144296838723723621971026709771024144056324),(1910,1153061707440644256),(1915,35738154827793),(1917,571992890495352854),(1918,140203236565190),(1920,32038969437732522441342982),(1921,999887088542466111),(1923,1044962121573073041),(1926,53330676457520),(1928,140202833797267),(1930,436884902009708561),(1932,9408695262138332397718),(1937,53332018757692),(1938,1153045212618539184),(1939,12752183462),(1940,67076383744045),(1944,8486529194685113376822),(1945,50581092057133),(1949,82473305383048),(1952,35738154770449),(1956,105007723020320),(1957,2089185),(1963,140203236507841),(1967,140202833854684),(1968,1153045214430683344),(1969,4685936901221664596009),(1972,17114800343),(1973,2150098843603716459575852614696964),(1975,12282232968),(1986,118211661512887),(1990,119687567288493311217205314),(1992,73753035317191151109456005),(1993,50583239622709),(1994,5704745013),(1996,14765695109),(1998,3800484172986658979881),(1999,123709958094993),(2000,4362584112),(2009,15100993684),(2013,382836208453361669),(2014,1116972980796063751),(2016,747666814557536356),(2018,1099008066954502340),(2019,10738630803),(2025,124807321936022),(2028,117108727005331),(2033,17114259622),(2034,53330676514864),(2042,38387232159441056772317225),(2043,123709488275639),(2047,9371981942711529709673),(2050,35738289143825),(2052,67076048461901),(2054,74961813071872313356787732),(2063,571987392802971689),(2065,454896551404675113),(2066,55528894382085),(2067,463901001746030614),(2071,864791188107345973),(2073,4058752127205888040982),(2075,633902377916810261919564226722),(2080,127557309071505),(2081,1153027620231053457),(2083,17046528094),(2084,35737148137504),(2095,14631444613),(2098,1148541614467727558),(2100,1148544913673797847),(2102,1148536116506837125),(2109,140203236565127),(2112,6510329873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac12e8bab042d 0x7a42138089032a 0x2e6c836815e8243 0x1fac0f784270112) (w 0x333c36884110cee 0x4841c9414d80ba 0xd1c19e8535084e 0x56e0a6805d002a)) (q (w 0x59e00a8121114d 0x119a0cac05d02b6 0x1f2c3fc861d07ca 0x13a41cb8a0d01a2) (w 0x132c2a3819514ea 0x23344638329118a 0x17ac0a6815b117e 0x12ec00b415b80ba))) (q (q (w 0x1b2c14c8681032b 0x11ec3a3857f178e 0x9841ca873683d7 0x19dc37684c10532) (w 0x174213815b0e8e 0xa4400b415b802a 0x85e33b874907da 0x168438385611a61)) (q (w 0x128c32c85470e3a 0x109c15f8cc10d42 0x17422387490cee 0x1d2c171421f82b6) (w 0x1740ad821f0487 0x87e3768d3e82b7 0x109c15581e50455 0x92c16f808e83cb)))) (q (q (q (w 0x2a8c4c282231cda 0x17044ba81b708b6 0x7bc21386ed0e4e 0x2c3c2b083e8811f) (w 0x2240d781e50496 0x5421386770dda 0x2c3a0f7c15b00ba 0x5042d242238ac2)) (q (w 0x101457585cf0e4a 0x19dc11188c90a8e 0x6bc0f2824b0dda 0xca404784270112) (w 0x17400a81ef118a 0x53419e814d02b6 0x109c5a38216829b 0x79622387490cee))) (q (q (w 0x5360ad803f0299 0xa0a047c015011d 0x12ec34f8659050e 0x23c5e680170e8e) (w 0x19dc213847b03d6 0x5340ad805d002a 0x23e02e814d0486 0x53602e81e50552)) (q (w 0x174090c0150241 0x23e423088fa82b7 0x23c0ad88ad029a 0x87c1918aa0829b) (w 0x1bb42c38b0f1302 0x1d1c23d84270cee 0x5402e814d02b7 0x23c1d082a8829b))))) (q (q (q (q (w 0x79600a805d02b6 0x5340f2803f1185 0x35c439c408f811e 0x1f041b180f70802) (w 0x53637783b7204e 0x145c3668401089d 0x7da0f2c6ef0a32 0x18c39f8f190512)) (q (w 0x7be07b81e480c7 0x2c820fbc6d500c5 0x87e19f82178e1a 0x9143ae85050f35) (w 0xd8c1b742238ede 0x90e0ea830d2066 0x90c20086cd20c9 0x79407b857f1292))) (q (q (w 0x1b3403142538afe 0x15fc3778bf317a6 0x185c0f7824280c7 0x7bc200837483df) (w 0x7be30b86ef0f82 0x145a121c61704a5 0x4443778d2703ee 0xb2410d8f0083ef)) (q (w 0x134c11983d484a7 0x143428880250d5a 0x240407b8ed10732 0x865ce8020804b) (w 0x7c2119c7690421 0x976186830b059e 0x281a144c3892085 0x6860d080e300e6)))) (q (q (q (w 0x186448c87e1122d 0x1f8445942918c2e 0x3ccc28983308553 0xaa615488b48557) (w 0x140c21781cf18ad 0x2572169c08f0dde 0xb7e22d839f0892 0x16f41e581f506f9)) (q (w 0x10f445a82df1166 0x42c5be87270a06 0x1c9c66d8547195a 0x2a2c014853083eb) (w 0x2c8c106821118ca 0x16941be848104ee 0xd5c2d58e290f32 0x1c9c71f8cad03ea))) (q (q (w 0x140c21e8547011e 0xb4c15441f599ca 0xd8c0fa86170c32 0x5a0facce5011e) (w 0x2bd420782d38a6e 0x19dc77e85c108b6 0x186445a88b30dda 0xb7e047834f0c2e)) (q (w 0x33940fa83630f46 0x7d63938ce5043a 0x87658e87e11191 0x2322171c03f114d) (w 0x73e0e7833f807e 0x1d2441d884108b1 0x44417f436f802a 0xdd61b7888685ff)))))) (q (q (q (q (q (w 0x7d4672872705c6 0x30448443938a8e 0x1d2448c86170002 0x7d41c988c7057e) (w 0x11941c641f5811e 0xeec1988f230d06 0x389215fc3470592 0x2bcc791433182ae)) (q (w 0x351c19243938a8e 0x34bc2de886314ca 0x3f92192c1d5188a 0x3eec09a4399869a) (w 0xb941cb43a5848a 0x2bf41d2820b0a6a 0x87c12286831ed6 0xc040038fbb0592))) (q (q (w 0x144a1cbc547190e 0x27c479187251a0a 0x125413c43a58a8e 0x1ac67a43b98a8e) (w 0x3640a087570f32 0x1e343ee88010772 0x8440d687850f16 0xc040038c51041a)) (q (w 0x1ae1d28547190e 0x1ce0398d0509e1 0x1c342e8821b03e1 0x1c8479187250d5e) (w 0x9e210dc547190e 0xc2a1d2c5470ffe 0x319205ec2d1017a 0x12040c98b230ba2)))) (q (q (q (w 0xe940a08aed0b56 0x2fdc10d8c51041a 0x321c180800700d6 0x1ae2a38073072e) (w 0x1c94232800906f1 0x151c03980099e46 0x15d20c9c22f0462 0x1f9c1f584371506)) (q (w 0xde43d587b10f72 0x86e12c8a8b1286 0x8c42a380730326 0x19746274193845e) (w 0x151c0358193033e 0x1c94017851280d7 0x64e2a381f91e46 0x51c0a080ab0ba9))) (q (q (w 0x1e343ee88010772 0x151c10481ad0f16 0x144c27840ab8c32 0x2b5a0a3c54704f2) (w 0xf5c18584e90a26 0x82c0a380bd026a 0x31440f8827b0156 0xc741cb8547190e)) (q (w 0x2ae03586190326 0x1d843fd80df0771 0xc4015820a817b 0x13c4013819c8057) (w 0x2ac05e81cd0056 0x151c6438193063a 0x22013c06b0c32 0x23c30c85470e4e))))) (q (q (q (q (w 0x140c2a387270436 0x8bc118808f0c32 0x7e40178f228013 0x9e401789428057) (w 0x9c004802b04b2 0x23c393850300d6 0x262a3839903ea 0x31d41e981410f31)) (q (w 0x31442898dff15ae 0x151c64387270326 0x101401780010c32 0x31d2013c08f15d6) (w 0x143c804840b0d5e 0x1f1c68d83eb04fa 0x1eac3d787ad0f72 0x9c118822f06f2))) (q (q (w 0x101430b8619005e 0x25c00084cb15d6 0x1c39383990012 0x260fa808f0602) (w 0x10e43358c551231 0xae38386ab0e7e 0x1c8438f854f0719 0x83401483308063)) (q (w 0x245c30380d30492 0x55c3fd808f06c6 0x4c4667406b9236 0x34bc48c80ab8cee) (w 0xd94180800706c2 0x1ac5fb891b06d2 0x2437785930056 0xd340fa808f06c6)))) (q (q (q (w 0x242414880091212 0x240078009011e 0x95c069820c80d7 0xac329871f122e) (w 0x448486ef0b26 0xcf205ec34b011e 0x2464069c9170fc2 0x37e04786170c32)) (q (w 0x1aa09ac7490181 0x242409a88c7017a 0x7d400480df0002 0x16d4390400986c6) (w 0x110c106406b876a 0xd1c19d837d04ee 0x23c393806b066a 0x1b3c35d8287087a))) (q (q (w 0x1c4c00b84bb0e0e 0x1d1c2bf86ef0e72 0x2f60048363064e 0x12ec383860300d5) (w 0xd8c2c3831116c6 0xe840048747050e 0xa1c05e88af0de2 0x18a414040bd8012)) (q (w 0x1d1c33b890306da 0x14dc45941418982 0x1b3469386cb0d76 0xc9c39c8713002e) (w 0xd8c3a386ef0afe 0x2405e8287012e 0x12ec29c85ae828f 0x22d40df88ca82af))))))) (q (q (q (q (q (q (w 0x8e413b827510d2 0x55c3908335063a 0x10f40478727028e 0x1c4c00b87070cd6) (w 0x1cec33b83270e72 0xd8c3a386ef0afe 0x2405e8287012e 0x12ec1a6806a817b)) (q (w 0x1ce43838713002e 0xc9c3a386ef0afe 0x3ba4511833080d7 0x83402686b30052) (w 0x7543e085f7188a 0x19ac33b87fd1956 0x1ac48785871d56 0xc04003874706c6))) (q (q (w 0x98c464406b811e 0x1c4c00b85231e22 0x1d1c2bf86ef0e72 0x51e1438097064e) (w 0x232c39082bb0625 0x306c0478c4502ae 0x19dc3358707002a 0x1ce438980170e76)) (q (w 0xa1c04b857f0dde 0x51e0a383270e8e 0x2414380bd00d6 0x1c4c169406b86c6) (w 0x1ce462b86bb0d96 0x54377857f03d6 0x18441938747011e 0x2f40a087fc817b)))) (q (q (q (w 0x2f604780150c2e 0x1d1c377857f1835 0x9343a385ec8283 0xd8c00480bd00d6) (w 0x95c1414157802a 0x26043fe81d5041a 0x1940ab832d0b0e 0x2f4035824d0282)) (q (w 0x242cc82870e8e 0x26047801506c6 0x24742fc40659f42 0x13c435686b104b6) (w 0x8446da82e509d6 0x87c6298275041a 0x221c2a382450342 0x10f4377808f0e4e))) (q (q (w 0x232a035c8bf0002 0x194463806b0156 0x33941b782e280d7 0x1ac3a480c10a8e) (w 0x36e2035c59300ca 0xc34335840101ee 0x1bbc0ea82351942 0x87c1228f6a8157)) (q (w 0x321c180800714ee 0xfc46540c18a8e 0x3dc0608b7d0283 0x151c643807306be) (w 0x23c39380ab01fa 0x1ae004806b00ca 0x1aa055c135118d 0xe6c453406b8b26))))) (q (q (q (q (w 0x3e84393815786f6 0x10ea0cec06b0012 0x24720cfcb1b20f6 0x2b5c70784e90ba2) (w 0x91c5a980d90d5e 0x7546508307041a 0x232a0d0c5471956 0x6845be81ad871e)) (q (w 0x3dc04780090dde 0x6841c78cb08343 0x151c643807306be 0x23c03580090e4e) (w 0x1940558065033a 0x25c739890880d7 0x1ae000800900d6 0x1ac00483490759))) (q (q (w 0x151c1a8852480e7 0x25a0cdc08f0336 0xb8a0cec0010156 0x6740cd801505c2) (w 0x9340398001012e 0xb24341419b80d6 0x1c8412c871c833b 0x164c21c81408343)) (q (w 0xc1c0ea8395012e 0x6740d086af0e0e 0x93400480150a8e 0x23c000807300d6) (w 0x1cc04b80ab0336 0x1d1c776406b8002 0x2403583b302d2 0x430183ac80e7)))) (q (q (q (w 0x1ce00480730742 0x25c672814f05c5 0x1ac00080730337 0x6fe2bf90688343) (w 0x23c1658147035a 0x1cc04b80090342 0x1ae03587470002 0x1ce459819f05bd)) (q (w 0x364658ce50019 0x184400a82a9043a 0x51e04786190c2e 0x23c30b800d1169) (w 0x240c24c82a6801b 0x1d246648bd71dfa 0x1cca0d0c8a71166 0x15842b384390e0e))) (q (q (w 0x101477e84010a16 0x2c7446388c90a8e 0x68626586110342 0xe6c0fac19f1165) (w 0x186400a85410342 0x340a38097011e 0x7e603580650343 0x82656b8e0f0719)) (q (w 0x82e53684cd135d 0x185c4968a770406 0x24465803f0423 0x7e4047806b0c2e) (w 0x3f04105421b80ca 0x1c9c53b81cb0406 0x1ac30c86170012 0xcfa101c1f9011e)))))) (q (q (q (q (q (w 0x82e04786190fc2 0x72c7e283e7060d 0xbd210ecb1b08b6 0x1d24117c38f0942) (w 0xf8c10e88c917ae 0x82c04b84050a8e 0x19410d86ed0406 0x2400a81f901be)) (q (w 0x196047806b0c32 0x23c30b839b1169 0x7e6032806b017a 0x19dc0fa84c1206d) (w 0x1864308801503f2 0x1ac05e8747011e 0x3c4413141f580ca 0x5a41d981ac83f3))) (q (q (w 0x185c00487fd1dda 0x1ac05e808f0e8e 0x67c485400980ca 0x7d4180800903d6) (w 0x18640328287017a 0x23c00a806b0c22 0xe4c1d485d48013 0x1e7c3b087dd0ff6)) (q (w 0x22c2032c547195a 0xa6c67280650f46 0x2404782a1052a 0x1ae2e28001087a) (w 0x1bbc00081cf05c5 0x55c03585c519ca 0x33d2035c06b0e4e 0x2f1468587dd02de)))) (q (q (q (w 0x151c05ec065195a 0xa541508001087a 0x139c17741578536 0xd1c69581a314a2) (w 0x55c4588835122e 0x1ae0358009011e 0xb8c2a3872706e9 0x1ae03580ab19ca)) (q (w 0xa6c03283bb0f45 0xd3c48482a1052a 0x421e806b012e 0x192035c009011e) (w 0x19615082950536 0x18640068919125a 0x24047806b0c2e 0x9cc15f81f0801b))) (q (q (w 0x321c7dd821f0182 0x2f2035c5471952 0x32a464382a1052a 0x23c00480ab8a8e) (w 0x1ad41678208817b 0x320c10b40c18d5e 0x764060830703e2 0x151c6548c8703aa)) (q (w 0x67e5e2832482af 0x2f40a081d902ae 0x1c9c2a38c8700d6 0xaa035c08f0012) (w 0xd941d180310b26 0x231c14d86ef06c6 0xb3c61380c08057 0x8d46508307090e))))) (q (q (q (q (w 0x246c18080070056 0x231c14d81d903aa 0x242409a81d9033e 0x4035891b1232) (w 0x23c00680090e4e 0x162460e82108057 0x5c38986ef0282 0x232c3a481890d52)) (q (w 0x18644968c5700ca 0x184400482930c2e 0x144c2204031811e 0x2bac2028027005e) (w 0x1940188027812e 0x37c49685471952 0xac30b8619040a 0x36004808f001a))) (q (q (w 0x23c0558c31012d 0xae000800d0012 0xbe31484c51e0d 0x3f400482a11052) (w 0x448485eb0e4e 0xae015808f001a 0x140c0a3843d00c9 0x23c004802b0c32)) (q (w 0xe9c06480728063 0xac30c8611001a 0x192018c031011e 0xac30c8031124a) (w 0xac0d0808f0012 0x29dc1398c828063 0x1ac105802680d7 0x321c65480650326)))) (q (q (q (w 0x3439385470062 0x2401582050c32 0xac30c80d3011e 0x89a006c08f001a) (w 0x8ec3a3867708f6 0x53c67e881c804f 0x23c00482a119ca 0x7bc416402b801a)) (q (w 0x15fc047874719fa 0x3401580090542 0x15443914031811e 0x183c20b80170976) (w 0x1cec3658aa7050a 0x19dc23d8bc7004e 0x1d1c14980150062 0x342bf86ef0012))) (q (q (w 0xa72013c02b0602 0x26b4715808708f2 0x1d1c14382930302 0xa8437c8359098e) (w 0x340138009011e 0x34143819b0013 0x3bb40be88ca804f 0x23c3a380270486)) (q (w 0x341438009012e 0x240df8096804f 0x26013800d050e 0x2447d83a103fa) (w 0x9e08581e4801b 0x642015c0e51761 0x3d2c00640318346 0x11ec1468016801b)))))))) (q (q (q (q (q (q (q (w 0x230a032c6770e8e 0x1ae004800d0636 0x66413586350bc1 0xb6c17381790496) (w 0x23f416386cf0d82 0x940f98ccb1fa6 0xfc1c4808f0e92 0x5400688c3066a)) (q (w 0x2a3a012c0090de2 0x1d2415180250ac2 0x23fc47d800d1186 0x96004806b11f2) (w 0x1d2401f8d510299 0x230c04787270c2e 0x92a035c009001a 0x94c09c819919e6))) (q (q (w 0x38f40b086b90d8a 0x5d400b858d1dae 0x3dc15986350942 0x299c813836311fa) (w 0x240400a803f076e 0x34461874911aa 0x23c0ea86170012 0x1ac47c896b00e7)) (q (w 0x23fc30b8025115a 0x5a012c009011e 0x1c4c00a84a117ae 0x230c3a4838f1b92) (w 0x240128677001a 0x23e463a8072804b 0x230c01f806b0592 0x22b4004800d011e)))) (q (q (q (w 0x230c02a800911fe 0x1ae004800d004a 0x19dc3a4838f1d55 0x34461802500d6) (w 0x3e1469040098012 0x363a48389040e 0x8a012ce7b0011 0x3c4764406b81de)) (q (w 0x2322039c44b09ae 0x224526408f83da 0x10445c04097832e 0x2f62a489068157) (w 0xae2060c1b30459 0x32c57440d382ea 0x4fc61040cb858e 0x92c16d831481bf))) (q (q (w 0x7b2072c0150722 0x164405840fd8c2a 0x1d343db40b1922e 0x246453c80b0826b) (w 0x134406f83e300ae 0x2c600a88fb0eb6 0x4d400b84bb1ec1 0x154405880af0e9a)) (q (w 0xf72057c54d0a72 0x160448f40b18302 0x20c206fc0af0a9a 0x5a40b585b1098e) (w 0x37c53e88bb0ce2 0x24142a6891f0a72 0x24f206fc0af0aa2 0x2bc48f80df0c9e))))) (q (q (q (q (w 0x231a057c5390a9a 0x4d646180df8a8e 0x5062bb857d08fd 0x7a0a3c54d123d) (w 0x60c2a889050ea6 0x51e0a380af11a2 0x8c087841317cd 0x135c42a8e3501d2)) (q (w 0x1ba429c85491186 0x51c6dd80af118e 0x230c50b88a6829b 0x23241a985512046) (w 0x63c6dd8e090e9a 0x2be0578147029a 0x47452085611a75 0x267400b41478dee))) (q (q (w 0x53e2d68434829b 0x2e320abc0150495 0x5460d4179802a 0x62600a8bd682fb) (w 0x26520c8c0151751 0x543f44193802a 0x67e00a82b08337 0x379a0d0c0150729)) (q (w 0x5412f41ad802a 0x6fe00a89c08367 0xc8a0e3c015038d 0x5414c41cf802a) (w 0x7ae00a84e483cb 0x61200ac01502b5 0x3a4187415b8ea6 0x30621080c0830b)))) (q (q (q (w 0xe6c4ae86cd03ed 0x39ec49e41ef8b26 0x2de05b88d083e3 0xb2406b80dd0ef9) (w 0x5bc33881f083e7 0x7d610a88d083e3 0x7de49e8b0b123d 0x39ec101cb1f1209)) (q (w 0x7d40fb800d1176 0x5bc30d400d91a2 0x1a8a0fbc93d03eb 0x3943438667056e) (w 0x65c04481c703c2 0x71e37b818d0216 0x70a0f0c16f028d 0x18d41f786fb0102))) (q (q (w 0x2414070900d0387 0x34dc47b81c703c2 0x7dc45d86f7133a 0x23ca0f0c10b031a) (w 0xe7c31684b91ac6 0x65c37785930a3a 0x247c00681e10112 0x18b40d683ee83ef)) (q (w 0x24a42c9895d073e 0x7c448280e118c6 0x7bc45d41f18dde 0x340f081f703e2) (w 0x6b469a400d923e 0x42c4ce89911a6e 0x3600688450de6 0x36c43688d371735)))))) (q (q (q (q (q (w 0x320f0c47d1c02 0x290c46841ef8ce6 0x7be057893d03de 0x349c1b186d500c5) (w 0x318c45d83ab0222 0x24a41a381690542 0x7e4776883111a2 0x15fc67e81df09aa)) (q (w 0x38426081ef0e8e 0x18e0068035120a 0x211446d868911e5 0x3600684c100c6) (w 0x18e256840d0701 0x77e314841103c1 0x5040f0c557002d 0xaf445641418afa))) (q (q (w 0x5060a08a7c83df 0x22d20f8cff7122d 0x2c2c46941f789c2 0x290c48342059b76) (w 0x81c070872a840f 0x10e10286e90086 0x5c0e18c9f1191 0x232c021818d1596)) (q (w 0xc5a102cdbb00ae 0x27243608b0704ca 0x1ba402b8111136a 0x81445342078c7e) (w 0x81602182071b76 0x5c0e18a511255 0xd1c270818d1596 0x826021820500ae)))) (q (q (q (w 0x8141048a431179 0x3922021c043040e 0x1ba4463820594f6 0x63c08942099b76) (w 0x44e0218209068e 0x1ba427082051241 0x82608980430412 0x81c10482051161)) (q (w 0x3da437480430226 0x2822006c0af001a 0x1d4c17c404388a6 0x44e1a281a6815f) (w 0xe2c09780ef09d9 0x25040d3c90502ea 0x2246fc893d0ad2 0x23440068913088e))) (q (q (w 0x24f42b49080840b 0x24f2103c00d1226 0x8262b085691eae 0x37e416190811061) (w 0x84616182888417 0x33947ce82b51209 0x2a3c6fc88bb0526 0x1d242b082091262)) (q (w 0x344898569127a 0x21c10388308413 0x8241058a97034e 0x13b47ec88f2834f) (w 0x23440d382048413 0x816759893c834f 0xcac4bc8deb0145 0x5e41618191055e))))) (q (q (q (q (w 0x1d240ba8df90942 0x23440d380f7040a 0x3a4077809a8147 0x28a04dcec102ca) (w 0x24f40fa80a386a6 0xc5c16e809882f3 0x64637a842703d2 0x20c2035c0e900d5)) (q (w 0x22ec08482071632 0x44a0d3c08902f2 0x35407480ef1f7a 0x24a420388311d82) (w 0x5bc5a08905018a 0x69c49e893511e2 0x5e445d81090146 0x24e04980b881d3))) (q (q (w 0x2440d88b3504d9 0x27409c81568123 0xdc40b2816111ee 0x12d4019409d82e6) (w 0x5645558dac8067 0x1a3c5ee80188173 0x1b240be873f0d1a 0x5740ab81fb0666)) (q (w 0x23dc38984390172 0x2440d0809d0066 0x2140b980110126 0xed2008c2c10a9a) (w 0x1f341a38eb50ee2 0x26ec3868d428067 0xd1468a80328123 0xce2b385630a9a)))) (q (q (q (w 0x822049c06b0251 0x20c4008817300be 0x244c49a88f10066 0x314494800d1176) (w 0x189404480a3068a 0x460748197012e 0xda4048865b03c5 0x17e2a682c91e66)) (q (w 0x544820803d09d9 0x5cc16084c50136 0x3ad4051403d9062 0x28c1a28d068137) (w 0x12942d3409d8a9a 0x24d4478809d00be 0x22ec2a680c51252 0x26c1b1803d0146))) (q (q (w 0x65c312835b0022 0x28c1d08089012e 0x1ac097401181d2 0x5cc02fcded007b) (w 0x3c341508831010e 0x28c0b780a30022 0x2b841dd82aa8023 0x151c39580e3068e)) (q (w 0x22ec04ec2c90137 0x4600889050146 0x2b1409580db00d5 0x224090819706fe) (w 0x3a400886f1001a 0x2cf476c90408023 0x13147cc83f500fa 0xd142a6852480fb))))))) (q (q (q (q (q (q (w 0x24a400881a30146 0x33944824011818a 0x24a008c0110147 0x740c184ed091e) (w 0x2412049c8d1123e 0x344898093168a 0x25fc63840938022 0x5dc3a38e9312b2)) (q (w 0x36e2a883388173 0x28409480f71df5 0xb240bb8f4b127a 0x4448f88bb0126) (w 0x3ecc0c28f6e8127 0x40c18740e382ee 0x2ee3a980ba81d3 0x24c077c0891399))) (q (q (w 0x6a049c011123e 0x60c3a98dd508a6 0x247a00dc011123e 0x4a2089c01102ee) (w 0xd1408981399dce 0x44e45d801b11a2 0x3dc164801b0ae5 0x247a07bc8bb0226)) (q (w 0x3dc49e80110172 0x291c46840a38146 0x3de161815a8173 0x4a44a689ff0041) (w 0x19c2010c109070e 0x6c101411382d6 0x24f4418811311a2 0x2e657c80b88037)))) (q (q (q (w 0x16140108f4111a1 0xd4c00d88bb0172 0x4448f809302ee 0x18d439e401b9062) (w 0x68c06d892907c6 0x67c4ea82ef120a 0x2344084812701aa 0x28c049835301ee)) (q (w 0x247c00d8181010e 0xfbc51340b98022 0x49c06a80b90086 0x24c1a980a30212) (w 0x6c0c080870986 0x247c7a58011123e 0x1c3c17540118022 0x21402f401b85ce))) (q (q (w 0x241c41981730087 0x24e6dd88d280bf 0x2322021c043103d 0x239449540a39b76) (w 0x3de06289228173 0x5a089cdbb1185 0x25644bf82f1171e 0x55e062892a82a3)) (q (w 0xc9c33e82611755 0x56e0fa88b482b3 0x34ec84081690085 0x2c2b480110e9e) (w 0x38cc45e4043801a 0x58668a809082bb 0x4404980430951 0x5740b880328087))))) (q (q (q (q (w 0x15a402f893902ae 0x10c008813f0ede 0x10c1f4800d0016 0x230c76f81ee8067) (w 0x446dd8033120e 0x44237800d0016 0x10e31f8e328067 0x36ec11e8c9f08e1)) (q (w 0x1384499405f8022 0x55a0aec01100ae 0xd1c0ae8f632046 0x10c453405f80be) (w 0x10c45a415d9b76 0x10c0e0416580ae 0x5741a3816501fa 0x3b0c019801100be))) (q (q (w 0x2bea021c0110db6 0x15c47f81ef03aa 0x17fc47e405f8022 0x230c0f7805f1c2a) (w 0x446dd80330086 0x1d340bb81508067 0x34019833d0022 0x34019833d022a)) (q (w 0x38545a080928067 0x10e01980110146 0x28ec02fc0b91179 0xcc2a383470022) (w 0x10c4d38033013a 0x34005800f0022 0x2765a080328087 0x4404e89a70125)))) (q (q (q (w 0xcc021800f0776 0x44611800d0016 0x463798b90801b 0x73a019c59b05d1) (w 0x2432021c0170782 0x22f204ec933004a 0x2312051c8af004a 0x248207ec8d3004a)) (q (w 0x24e208ac909004a 0xca0aec90f004a 0x3ae2019c3510232 0x30a208cc34306ba) (w 0xd9c02541658cd6 0x11e0238a768097 0x242a0b5c5cb05cd 0x241a0b8c92b004a))) (q (q (w 0x5e60128921006a 0x19bc0e888e30e59 0x67e004890682fb 0x7820b1c1631e51) (w 0x3147af8bcd0aaa 0xc0c46241a7832e 0xce019826e8363 0x1e452884690061)) (q (w 0x1e61a3800d0c32 0x68c52885d90061 0x8a018c00d0c32 0xc3c5bb8c1907ea) (w 0x5d405741d1832e 0x786265859e815f 0x2f1a0fdc76f04fd 0x12ac219420383ca)))))) (q (q (q (q (q (w 0x25c00b4205881e 0x9fc48a800908f6 0x81446280ef115e 0x1dbc00680890176) (w 0x642102c90d084e 0x81419e42078212 0x1dbc0f98a20840b 0x13e1b5804f0592)) (q (w 0xc520f9c19b0409 0x1bdc08883631ade 0x8241a290048413 0x2c608880b1105a) (w 0x274058804f1169 0x2dac47f40b1801a 0x60c3a9801f06a6 0x7cc04e80b11196))) (q (q (w 0xb1200fc205001a 0x5ac02385430f9e 0x409436b80d71476 0x1dbc732835319ca) (w 0x1c2409182c91236 0x126c458800d022a 0x81400f89171232 0x12c42c18202808f)) (q (w 0xd8c0f48f268163 0x1dbc13f8767115e 0x30c48c4123921a 0x7e00f8047067a) (w 0x25c2078155002d 0x3c04484c1180a 0x81c1964047803e 0x3400f8503008e)))) (q (q (q (w 0x7ce1a9860082d7 0x7460bb8fc703a1 0xf3c79286570449 0x7ec6c984470ea6) (w 0x1be40b58047084e 0x3400f800f0a06 0x40c187822882d7 0x7a409081910076)) (q (w 0x5a41664103884e 0x5c25d895903ca 0x1d1c3768677179a 0x109c08188bd08f6) (w 0x7420f2c00d033e 0x67c0f28a2301aa 0x7c007828702d6 0xfd40a741d1801a))) (q (q (w 0x2bc469414f9f32 0x34143819f002a 0x7c007816b03a2 0x1d1c0588064802b) (w 0x4a40c2812c80cb 0x6447348ed08163 0x288a0b5c00d065a 0x39a44af8185909a)) (q (w 0xa1c00a816b02ee 0x3c0238503001a 0x2ec6c94015803e 0x140c37c8047002a) (w 0x56006801f001e 0x10cc0ac8c2b0839 0x65c04b8747034e 0x1ff2023c0890982))))) (q (q (q (q (w 0x140c00a800f01c6 0x6120acc00d003e 0xdfc45a81770202 0x3400a87fd032e) (w 0x22400f800f0a06 0x404058415982b2 0x5644658183003a 0x140c00780150ffa)) (q (w 0x57a00ac00d003e 0x1044190843107ea 0x20a00ec4270112 0x17ac00a801f8ede) (w 0x57e230801482b3 0x760ac801d06e5 0x720b5c03b0459 0x234a00ec5eb02be))) (q (q (w 0x5660ac801d02ce 0x40c2238df91179 0x7600e84e302b2 0x22401ec18b0079) (w 0x289400a410382ea 0x7600e87090bd6 0x22ba01ec1750079 0x48c462415988ae)) (q (w 0x241c04d88d28247 0x26e00682c90012 0x132c2a090090905 0x1c2413f88c3118a) (w 0x3449d876f0136 0x59e00e85eb002a 0x35dc82f84dd0a0d 0x30c0448d6913ba)))) (q (q (q (w 0x740b384270822 0x29b40698a768187 0x8b411581990396 0x30c0448427088e) (w 0x229c54f88ac8187 0x15a400e80c30432 0x262069c5eb002a 0x22f40f486f50212)) (q (w 0x3400e80c30012 0x34c04cc4270112 0x26604c85eb0246 0x7a4308808905e5) (w 0x241c48a88bd0002 0x30c006801d0012 0x38c44a040d38132 0x48e539856915d6))) (q (q (w 0x17ac00a8457115a 0x34c04c80c3003a 0x56061809902b2 0x76085818d0299) (w 0x109c04cc41113ba 0x30c00a80110112 0xe841b940118bd6 0x30e7a588d2802b)) (q (w 0x4a40b18cad0761 0x35c3b78169028a 0x3ac2069c3471452 0x34c1da8eb5049e) (w 0x29b449d802d01ae 0xb243b780a11452 0xcf40af80c3068e 0x2ec19e40a188c2))))))))) (q (q (q (q (q (q (q (q (w 0x22401e80a08177 0xed40b482ac8143 0xdfc0e580190526 0x66401681971dd2) (w 0x39541a38a2314da 0x2f2c48780890ede 0xb24462828f0b7a 0x27406281710c26)) (q (w 0x5400680110142 0x3a405840158142 0x256411f40199ede 0x2863a3817712fe) (w 0x9c2058c0e30679 0x4247f1898d0f1e 0x30e00a88d3114e 0x13046158dc30865))) (q (q (w 0x25c00f833d034e 0x5400888bd032e 0x5aa00ac0c30112 0x2242718197008e) (w 0x5a41a383b50526 0x30c00f833d0032 0x5608180150022 0x22bc00f80e31211)) (q (w 0x4040cb814e808f 0x5dc72a812902a2 0x54585833d0112 0x5dc0aa813a8187) (w 0x28ec04b84c10a72 0xcf406188a7068e 0x22401e80151616 0x5a42b48d3a807b)))) (q (q (q (w 0xf400a80b10032 0x14842ce848a8033 0x33451d831908d2 0xd1c487876f075e) (w 0x6400a804706d6 0x5408188c4802b 0x3040c940158032 0x26c29a8447066a)) (q (w 0x22f4000833d1ffe 0x5402e89070f4a 0x66044800d0022 0x1dbc45a827f1195) (w 0x11e5858018807b 0xcf419686271b25 0x6400a86f9008e 0x11c05d4019801a))) (q (q (w 0xd4c17640198032 0x111c116819901c2 0x3ffc05e83a711a6 0x419e80890c22) (w 0x5402e89070f4a 0x23fa023c00d0022 0x784194405d8246 0x26e2b4800d1186)) (q (w 0x26c1a38b2103f9 0xc0400a801100ba 0x17602387090032 0x6402e80ef0679) (w 0x11e585804680bb 0x1d4c22383871e49 0x11c19e805d0032 0x11e67288f88033))))) (q (q (q (q (w 0x1d8a00ac019002a 0x1e7c0ed81ab19a2 0x35c1da8365049e 0x24e43b7816f1cea) (w 0xb449982c91b4e 0x3f41a28a6d1452 0x140c0518011004a 0x138c0bc800d002a)) (q (w 0x2c2c00cc00d002a 0x17601a88c6805b 0x13a04dc4191161 0x17404d80150a06) (w 0x138c00a8503005a 0x3a4407e40198032 0x22b2016c9070146 0x26e313805d889a))) (q (q (w 0x6404d8ce51185 0x942818019005a 0x305a00cc00d002a 0x2a4401e836b0bde) (w 0x36a016c0190022 0xe9c4588b7707c6 0x3cc404480c5115a 0x18440068011005a)) (q (w 0x2c7c238402d8032 0xb446588a70c26 0xb600c8011001a 0x3ffc0628e91120d) (w 0x6401680a301fa 0x5401285030022 0x85400a4019801a 0x12e40e340198032)))) (q (q (q (w 0x340128011003a 0x4600a80190dee 0xd14817810d08e1 0x70200ac0110ede) (w 0x5451482ef0346 0x4427180c5193a 0x2a4461401581aa 0x7d44614019915a)) (q (w 0x6e46bc402d915a 0x13c42b588cd114e 0x2bb43da8c690b56 0x5401681a90a92) (w 0x4ac06a812d02d2 0x288c07e40158022 0x35428180150146 0x56085800d0256))) (q (q (w 0x28c07e82411065 0x8c4228b0b1266 0x1a4043808100ee 0x440128503002a) (w 0x3446314015801a 0xcdc48b88fb0f36 0x24640ff828b19ce 0xdac08581cb03a6)) (q (w 0x464548901f1ec6 0x22c408a88c71236 0x44281876f002a 0xf7c4154015801a) (w 0x1ac72183451e2a 0x3400880c51a42 0x6a016c01509ae 0x5f40e581d70196)))))) (q (q (q (q (q (w 0x11c446581a310c6 0xc0421e876f19ce 0x138c00680110a06 0x2f9c2008a7d0ac2) (w 0xb400a81110dee 0x4441088248037 0x444760816f0f6a 0x274c0e188fc805b)) (q (w 0x3401287b50022 0x1bdc00e802d01aa 0x17f201ec01b002a 0x3d4020842d02de) (w 0x359c0d68561005a 0xf4422841119d6 0xb600d80150222 0x2bb426485611a4d))) (q (q (w 0x207c0b680e10eb2 0x70a01ec1111d82 0x6a426488c91322 0x7401e80d50eb2) (w 0x1bdc012802d1186 0x3400880150222 0xf7c0f8401b8036 0x724008800d018a)) (q (w 0x6e00d88c7002a 0x51c48380bd1f25 0x94490816f068a 0x6c006850301fa) (w 0x6542d84015802a 0x6e2c089f91676 0x172016cba50021 0x4a402d804f00d6)))) (q (q (q (w 0x42c4fc850312da 0x6a01ec01502ee 0xf437b80a70c02 0x540bb810b068a) (w 0x3409c80a28037 0x3fdc6728906807b 0x5dc00d8345007a 0x3401285030216)) (q (w 0x504047401b802a 0x441a98ce51186 0x44437b80a70036 0x31c781403d802a) (w 0x232c02d8023076e 0x66c4b68129173a 0x27e4008801b114e 0x542c081770216))) (q (q (w 0x3a7407b4015807a 0x3430b861909ae 0x4ac44c810f0022 0x24ca00dc10f00ee) (w 0x44006861703ee 0x24640ad8932807b 0x8a020c00d004a 0x104027c081108a)) (q (w 0x104379809880b7 0x4400686170c22 0x44006861700b6 0x66c01e401b8036) (w 0x3400a80250036 0x184403b8ee08037 0x340e18c56807b 0x10444ee40418022))))) (q (q (q (q (w 0x7401e8041009e 0x1bdc308800d004a 0x14da00dc01b002a 0x42c00e89910d7e) (w 0x232c01ec5c10de6 0x186430b801b1192 0x56008800d002a 0x145c13384231d89)) (q (w 0x1ae4362858b1f22 0x70c31a801d002e 0x42c00680250022 0x6e0c6801502ea) (w 0x22c448c8c9f122d 0x106008801b1616 0x28c64f801b02e1 0x4428180411266))) (q (q (w 0x23f200dc00d004a 0x318c48b8171027a 0x339c28180110ede 0x946b38561208e) (w 0x5d409380d5001a 0x6b44ee8623002a 0x1044422810b1322 0x22b2020c6f3003a)) (q (w 0x132402088b11526 0x42c00d899119ce 0x8200dc0150ce6 0x5d40c6801b02fe) (w 0xcf200ac0150216 0x20c462401b815e 0x11c2010c0150ede 0x138c010801f093e)))) (q (q (q (w 0x702010c0111276 0x22bc271801100f2 0x8601088a7002a 0x22ac0bb83fd0559) (w 0x39541a383df1216 0x340088015118a 0x35c00240418592 0x288c1b4836514da)) (q (w 0x13e00883c3068e 0x4bc6f781f30071 0x234a01cc1770252 0x13c72a80390142) (w 0x8419e893b0082 0x1ec0804039802a 0x37b40358129025e 0x229c016881d0302))) (q (q (w 0x54010833d0072 0xe658583728043 0x8ca020c3a1002a 0x29dc330827309ee) (w 0x143b28f6b1002 0x94c06b80dd0a0a 0x127c732854d03c6 0x10463a819d0ede)) (q (w 0x3272002c0110592 0x6c0088005018a 0x704002c0150042 0x441a980308037) (w 0x5400288af09c6 0xb9425b40058036 0x88c57e80491332 0x407c51d82451ed6))))))) (q (q (q (q (q (q (w 0x24542a3821f1f76 0x243b7890f11f2 0x141a7833d033a 0x6e0068011002a) (w 0x6c0008b0b120d 0x540028009067a 0x189c0d8401b801a 0x2400d87a5069e)) (q (w 0x8600a800d000a 0x15843f281651b0d 0x298457c8dbd0c6a 0x5400680090f4a) (w 0x27ac47e80418ea6 0x8400086271b26 0x166400487a5069e 0x1be400280150036))) (q (q (w 0x189c480810d001a 0x6c3d280210002 0xd3c00480110ede 0x160068015000a) (w 0x55406a83f91a25 0x14e42a9803302f6 0x17141a98a3b00a6 0xcf40168827098e)) (q (w 0x256200dc015003e 0x1d1c428829d0302 0xb4413801b122a 0x6e00a801f067a) (w 0x4400d83df1215 0xf1200dc015001a 0x5400288c50072 0x3e5447c401b8036)))) (q (q (q (w 0x6e00a83530036 0x6c00080790021 0x11ac0a94021801a 0x158484085a1105a) (w 0xe2410887391206 0x1c1c23886f10e92 0x2894018816302ae 0xd4c2a681e31616)) (q (w 0x6c0088001000a 0x5419e801f001a 0x412466b838c805b 0x14c2a980330286) (w 0xd4c00886d71476 0xc405081568063 0x7b4000805508e2 0x4400d8353005a))) (q (q (w 0xc2016c005001a 0xb400489070b8a 0x23f4006801b0002 0x6c000802d0042) (w 0x2c2c19e4021801a 0xca4004890700aa 0xb400280150042 0x16006801b0002)) (q (w 0x11c43a48189045d 0x55c37684e3003e 0x31462b86191616 0x6e0028011001a) (w 0x11c200fc7470f11 0x7c0ab84e1015e 0x236c260806b0b46 0x138c30880c518ae))))) (q (q (q (q (w 0x4400680050c32 0x7e00a801b067a 0x11c4062806718ad 0xcf400f81c100aa) (w 0x186400a84e30036 0x6e008800d000a 0x241a00fc015008e 0x2400f8b0b1626)) (q (w 0x102010c00d0036 0x1e942708d930306 0x1be4010833d065a 0x6c0048011002a) (w 0x151c111402d801a 0x94453a833d1342 0x22cc26582871f76 0x23f4492890b1256))) (q (q (w 0x440028619005a 0x54006801b0012 0x364c5238358805b 0x1be4008802d00aa) (w 0x8419e801b001a 0x2fc7cf4031802a 0xfbc06a80170af6 0x3b4401880871d82)) (q (w 0x7c1438e691cd6 0x364c2e086f5068e 0x8419e87fd00aa 0x4400286170df2) (w 0xb400a800d0036 0xa1c091833c803f 0x7c47e890b1256 0x6c004802d0602)))) (q (q (q (w 0x4400a80050c32 0x75409b4005801a 0x444059400d86d6 0x5600280128023) (w 0xc3418481cd174d 0x3c4008401b849a 0x162008c0050dee 0x79c11282290366)) (q (w 0x1449f401f8842 0xb60528aac8043 0x22437d80430459 0x1421081b700c6) (w 0x8c03f84da8063 0x3142ac80308067 0x35ea018c0150b32 0x1dfc3e540398c2e))) (q (q (w 0xb44659840901fe 0x28fc186866d0be2 0xdac0ea84251fea 0x10e00380828083) (w 0x230c09a802d1641 0x143848599018a 0x1401f80fc805b 0xa9427b838c808f)) (q (w 0x664106831f03b2 0x754556802d04b2 0x232c09a8b210c2e 0xfc01e88c3119a) (w 0x31431a85990b8a 0xb8c02380050e12 0x2312018c0050062 0x10c0188005007e)))))) (q (q (q (q (q (w 0x11e01f88d08063 0xc600280430062 0x132c5758e7109d1 0x389c2a385ab0a8e) (w 0x1261f4856702de 0xca430881b70059 0xfc00488d30a06 0x232a016c005018a)) (q (w 0x185c2748aad0706 0x234c194845b005a 0x230c06f84cb0012 0x314281803f0b32) (w 0x11c0218031000a 0x241a016c0050086 0xe744d380131dbe 0x14062811303de))) (q (q (w 0x3b7c2f480708063 0x122023c0050ad2 0x11e02380931272 0x11c171826900bd) (w 0x17141ce89a70026 0x4e002802d0062 0xa4c1608ef71049 0xcc03a80cf045a)) (q (w 0x116c0db842108ba 0x31401f88c30bd6 0x2ed4056402d800a 0x67c016861706d6) (w 0x230c0098901000e 0xb600280c5007e 0xb41b580cf0005 0x230c04f8905033e)))) (q (q (q (w 0x31448088fb007e 0xe0028013000e 0xbea016c00505ed 0x1417e4031800a) (w 0x12600280e6808f 0x3b2027c00501d5 0x140794053800a 0x16600282d880ab)) (q (w 0x112a02dc00506ed 0x1422d405d800a 0x18e00282d480bf 0x6f2033c00505ad) (w 0x1429f4071800a 0x1e600289b680ef 0x19e203dc0050b29 0x143d1407f800a))) (q (q (w 0x23e00287c28103 0x2052049c00507e5 0x144114099800a 0x286002882e8137) (w 0x21c2052c00510dd 0x1444940a7800a 0x2b600288948153 0x226a057c0050fb5)) (q (w 0x144dc40b1800a 0x2ee00280c88167 0x258a05ec00512ad 0x1423140bf800a) (w 0x30e002829e8183 0x2552063c0050b7d 0x1442540c9800a 0x33e00280f08197))))) (q (q (q (q (w 0x46a068c0050855 0x140db40d3800a 0xfe002803e81af 0xd5a06dc0050369) (w 0x141c240dd800a 0x386002845c81bf 0x11b2071c005030d 0x140d740e7800a)) (q (w 0x3ae002848c81d3 0xb8a076c005023d 0x1403940ef800a 0x1600282fe80e7) (w 0x182078c00d123d 0x19c016833501ae 0xcc03a822d039e 0x35c2f5805f01c2))) (q (q (w 0x452016c0030842 0x231c71d891f01e2 0x4c19e800f007e 0x5dc5174061805a) (w 0x1240068a471066 0x19ac6df400d820a 0xa4c03486a30866 0x11c0cc8039041e)) (q (w 0x2ab43908659066a 0x3407e87090aa2 0x140c01f81d50c2e 0x3602480590982) (w 0x344688e391279 0x17c0fc863504c6 0x142006c0d3007e 0x19bc3368a3f129e)))) (q (q (q (w 0x364c384836b084a 0x2432682870f4a 0x24f2023c1d50df2 0x11c71c809f1e96) (w 0x18400680c5007e 0x364a023c003005a 0x1840068047013e 0xb400180c5007e)) (q (w 0x8c0248128801b 0xb66f580a10202 0x4c48c803d0679 0x38e4001403d801a) (w 0x11c5fc809c808f 0xf40018287001a 0x1445fc88ca80a3 0x5401e803f001a))) (q (q (w 0xe01e8003050e 0x187c03280471279 0xf404f800d1262 0xc04f88d10006) (w 0x22b2001c03d007e 0x3bc00180c51c72 0x27c45d400d8006 0x22c400688bd0012)) (q (w 0xe00980c50006 0x247a006c19f1209 0x2448a4013822a 0x3c009403d9226) (w 0x14607e88d0808f 0x8a030c1770059 0x35c02f80b101c2 0x38c06b801f0006)))))))) (q (q (q (q (q (q (w 0xd347a4401f8006 0x19637b80dd000a 0x6ec49e40678006 0x7c00180bb1266) (w 0x52034c0c5001a 0xa6c025407580ce 0x3341d78a3b052a 0x1714006834d076a)) (q (w 0xc06e801f018a 0x38e404080688097 0x12e03a80030096 0x12c18080c503dd) (w 0xc1419e40698006 0x19c06e84910e9a 0x1a4001804b0dd6 0x171405c406780ea))) (q (q (w 0x19c02580031c2a 0x31401f88c28097 0x185c19440678096 0x140c01f88cb11a2) (w 0x7c00180bb018a 0xcd420d401f8096 0x1fc03880d500f6 0x1bdc08e80af01ca)) (q (w 0x17c033801f002a 0xe00188e50006 0x42c00e86c90149 0xc02e80cf00e6) (w 0x23fc0178018802b 0x22b447e86190082 0x104c06540198006 0x2240cb812b185a)))) (q (q (q (w 0x42c00c801d8006 0x544824019802a 0xfd408040198032 0x18a42628ec1086a) (w 0x11200fc0cf010e 0x40404a80db07ea 0xb409580e902e6 0x33c0448197012e)) (q (w 0x3a8400f8826808b 0x11430c8041121a 0x22bc00588f91216 0x232a00cc0030032) (w 0x54462404198de 0x242200cc0191186 0x5600c88fb002a 0x16a441281730059))) (q (q (w 0x1bdc0028363003a 0xc200cc011023a 0x7602e805501b6 0x209a00cc0190029) (w 0xdc15081091e76 0xcd402281c5076a 0x33c06080e7011e 0xc02e80dd00c6)) (q (w 0x6600a801911f2 0x8c027811700fd 0x17403180ed003a 0x44484402d8dee) (w 0x6600a801911f6 0x6446180111189 0x6fc6164011802a 0x224095804900a6))))) (q (q (q (q (w 0x246200ac003032e 0x5200cc02f01e2 0x100a017c10b09c6 0x22c4017836b0032) (w 0x117a00cc0110086 0x1a4c69a40318a8a 0x36c019822d0132 0x43c0828c9300a6)) (q (w 0x560448015032e 0x5cc09280d515c5 0x6fc5d74033810a 0x354024805309e2) (w 0x128c40f8e43010e 0x15242d285a102da 0x359c2008040806f 0x232401b85610a2e))) (q (q (w 0xbc30c80030216 0x234446388a71192 0x6600180110032 0x4ac02480530045) (w 0xbe07681110112 0x37c6b383e10179 0x2d4020c5610dee 0x19400c4049823a)) (q (w 0xbc02080368097 0x4402588c70222 0x236404140118032 0x4600888c51212) (w 0x661aa808d0295 0xde1aa83410f41 0x2b6a008c03f0021 0x44020c6e900b6)))) (q (q (q (w 0x772008c011065e 0x42025c0110ede 0x8a007c04b001e 0x18400740118402) (w 0x12e649812a801f 0x2342027c03f1199 0x1140044053807e 0x3c00189291256)) (q (w 0x36c05f809a80ab 0x1e4044812b09da 0x18408a405f89c6 0x12a021c00f0086) (w 0x22400a80cf014e 0x28b200ac0431226 0x8c27d8cf700b2 0x32011c05d00d6))) (q (q (w 0x184c0008043808a 0x116007801500aa 0x36c26d404b80be 0x17e08384ed00b3) (w 0xfa2032c4cb0125 0x6411b40678ace 0x1bfc1a680d9075e 0x34543e687d11a36)) (q (w 0x389c2a384cb1882 0x66033834d02de 0x5cc517819700bd 0x11c03280191062) (w 0x24d42f58055000e 0x3402280891176 0x3d2c00780150096 0x560078045127a)))))) (q (q (q (w 0x11143b280d915d5 0x389c2a38d151882 0x107a00cc16f069a 0xcc16084c507c6) (w 0xce0cb808902e6 0x7aa022c4cb0441 0x740478915157a 0x18c02e802d019e)) (q (w 0xbc01e401d801e 0x1fa00ec00f003a 0x33c060810908e6 0xb600784e300ba) (w 0x340048fff0001 0x542f5801d005a 0x24f200ec00f0006 0x3c00a801d0102))) (q (w 0x1840418046802b 0x2200ec007001e 0xb60078933005a 0xb40f48109125d) (w 0x7400a800f00c6 0x24f40908930805b 0x3c00a801d005a 0x2b))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,66527433515093),(1,229),(2,135254360178871),(3,1491011),(4,17114497145),(5,14362280022),(6,136353669955668),(7,127),(8,91819959533700),(9,1117015861346697302),(10,16643530792),(11,14631420108),(12,17614319707706769028926463325879017478),(13,122107890831942699203239958),(15,15503892625),(16,16712007895),(17,74357276843544439575068804),(18,17114521721),(19,77077212323132438330400809),(21,1000287590675131501545376759840),(24,3837377684225969987616),(25,69521130509924390442541096),(26,15101255893),(27,224857241919534),(28,4464575966839121977380),(29,139649050722388),(30,1117010369560166486),(31,193),(32,2040023),(33,136347898249256),(34,463918596079673351),(35,136354475262048),(36,7932924163758934728745),(39,876608),(40,1116998269160570944),(41,16643981376),(43,2040039),(44,70126183859652306492497960),(45,2040053),(51,53332153065537),(55,79792683055667943508590596),(59,16846069893),(62,8265105232449856651397),(64,2089143),(65,6510100545),(68,1122344),(72,2150175605558407404426254113685548),(78,1035897191648772182),(81,819724409534857270),(83,14430150789),(84,136904768659620),(85,127008023118020),(86,14429716627),(89,139647976980564),(90,53332622876737),(91,1148554252474908712),(94,118209782268054),(97,16712007863),(99,15101239501),(100,15101288661),(103,1745045),(104,15100682373),(110,12281454625),(117,16712122408),(119,12214337590),(125,140204444647464),(128,1237124),(152,1148548762098712766),(159,16712015912),(174,69277353599062),(176,144296507045546232796515715886639256813612),(184,1026889992394014806),(199,16711950376),(205,15503990999),(208,17114325164),(239,1148554259925229688),(298,3837377684773041152017),(302,311992928795566581653757542422),(447,8560325195777566638213),(478,15101255751),(485,468430992672546863),(516,1468220762757849094),(540,1148555359436914878),(546,15053020595190753755202),(599,932341890627543176),(633,9076843046387410665607),(635,6510190609),(737,15436906723),(769,117660629778493),(950,3350793),(951,67),(980,14794766178158820032578),(996,3318087),(998,14942340130748496445506),(1006,3318097),(1187,9408956488511254487160),(1235,2089209),(1315,4362412049),(1330,463926289976598566),(1380,139648111247486),(1553,2040033),(1586,53332421550148),(1591,3837386693623241170985),(1607,753723),(1621,4464575966839121977352),(1658,12396648917279309037584),(1677,14647106643980540108804),(1687,463926292258414633),(1696,17181712591),(1700,14905446628855638204448),(1783,105563250786368),(1811,53332421566496),(1827,292768063391268881),(1852,6510092350),(1888,10067542161),(1957,2089185),(1990,119687567288493311217205314),(2084,35737148137504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753348 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3c271803b0151 0x640198832803b 0x24ac022893900ce 0x4fc00e89070042) (w 0x15c499818f1242 0x66001800f002a 0x64080810700b1 0x4fc010800b0112)) (q (w 0x15c45e80070df2 0x16c07d800f002a 0x1bac0754007802a 0x234a003c015000e) (w 0x2e0078007007e 0x2da00ac00f0085 0x542718009000e 0x3ec469400b8016))) (q (q (w 0x3c003800b00b6 0x20c4694007807e 0x3c3b78921007e 0x3c4d3800c8017) (w 0x1dbc04188c8801b 0xf2c12e40158006 0x1c00781d5061a 0x244697809c8033)) (q (w 0x209c32d870b003e 0xda415087250e42 0x15341d783b52092 0x940ae860302de) (w 0x8a00ec00f000e 0x1bbc4a380a70b86 0x7448981df09ae 0x3402380150ede)))) (q (q (q (w 0x3c00180510016 0x86083807c803b 0x62012cec10202 0x16f463782550a12) (w 0xa5c01b4019800e 0x1b404582130292 0x3e468d8133034a 0x6c0d0402d800e)) (q (w 0x8a00dc00706c6 0x4c4366807709e6 0x18a4016801b0872 0x6446586ed0cee) (w 0x1ea422287cd0f02 0x15842b185670946 0x13dc2d285ab1f1a 0x1534647861902da))) (q (q (w 0x846f74019800e 0x13c00c881f1d82 0x33c281876f0106 0x6e1b48e788033) (w 0x20c2010ca47000d 0x640298021004a 0x340238015019e 0x3c00e85030016)) (q (w 0x20c0774015807e 0x3c3b78047002a 0x2c040800b134e 0x12bc34c837e8017) (w 0x3504043801f1592 0x291c0bb88331d82 0x32401a88d3002e 0x2c059803f018e))))) (q (q (q (q (w 0x2a00ac007001e 0x241a005c0151e96 0x2e007800b001a 0x1f243b6806f0055) (w 0xa402684090f96 0x29946558c6f1a5e 0x5c40ae81d50072 0x36001800f000e)) (q (w 0x27200ac4e30015 0x319400683e30156 0x120467a87cd0542 0x16ac01887dd0946) (w 0x152405a816f1a92 0x2c00786190002 0x28c47a8939000e 0x3c49586190002))) (q (q (w 0x124001800b000e 0x234c00980070016 0x24ac30c8001007a 0x3c00a800b127a) (w 0x31ba006c003000e 0x24ac0cd8933077a 0xf40018007001e 0x24f430c80010146)) (q (w 0xc003800f1256 0x42009c0150016 0x20cc0c080d1015a 0x1405e83631c8e) (w 0x4c06e86f70222 0x1864000803d11a6 0x3c006893d1256 0xc0058015000e)))) (q (q (q (w 0x24c42c980268003 0x400488bb03be 0x244898015000e 0x24c2002c0150002) (w 0x244c002861503be 0x1c00080091252 0x582002c003002a 0x151c824801b00ce)) (q (w 0x2c0b7834d1c4e 0x23c449a8007800e 0xc00a80091252 0x22ec48f800511a2) (w 0x20400a80010012 0x60008f4b0002 0x24e400340058082 0x1448a892b11ea))) (q (q (w 0x22f2001c003001e 0x248431f80030186 0x44d3800f0002 0x44d388d28007) (w 0x2001c00f0006 0x1f80031846 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h14 h15 h28 h44 h58 h59 h62 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,Z1765,Z2630⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4026,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2849⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4118,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1341,(R Z2169 u108 108),(R (R Z3102 u92 92) u108 108)⟩,⟨(R u76 Z821 76),(R u79 Z1582 79),(R u79 Z2415 79),Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u100 Z1847 100),Z2675⟩,⟨⟨(R u79 Z344 79),Z4045,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1199,Z2009,(R u120 Z2907 120)⟩,⟨⟨(R u76 Z592 76),Z4140,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u21 Z1458 21),(R u37 Z2278 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z897,Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z415 1),Z4066,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1227 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z2934 121)⟩,⟨(R u14 Z683 14),(R u62 (R u14 Z1510 14) 62),(R u62 Z2335 62),(R u120 Z3295 120)⟩,⟨Z929,Z1648,(R u121 Z2516 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨⟨(R u14 Z478 14),Z4087,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1288,(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨(R u79 Z773 79),(R (R Z1552 u78 78) u126 126),Z2382,Z3323⟩,⟨Z967,(R u101 (R u65 Z1704 65) 101),Z2589,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1005,(R Z1787 u36 36),Z2643⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4031,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R u120 Z2887 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4124,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1586,Z2420,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u100 Z1857 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z370,Z4051,Z370,Z370⟩,Z1214,(R (R Z2034 u36 36) u56 56),(R u120 Z2911 120)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4145,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3226⟩,⟨Z903,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3561⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),Z2064,(R u121 Z2938 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u14 Z1514 14),(R u14 Z2342 14),(R u120 Z3299 120)⟩,⟨Z934,(R Z1655 u92 92),Z2547,Z3649⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R Z2804 u126 126)⟩,⟨⟨(R u76 Z489 76),Z4091,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨Z777,Z1558,Z2388,Z3351⟩,⟨Z971,(R Z1734 u36 36),Z2593,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1799 100),Z2647⟩,⟨⟨Z285,Z4036,Z285,Z285⟩,Z1180,(R Z1983 u167 167),(R u120 Z2894 120)⟩,⟨⟨(R u76 Z548 76),Z4128,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1388 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1591 79),(R u79 Z2426 79),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R (R u100 Z1868 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,(R u120 Z1218 120),(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R u85 Z1488 85),(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z921,(R (R Z1630 u64 64) u160 160),(R Z2483 u108 108),Z3611⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨(R u79 Z755 79),(R u62 Z1518 62),(R u62 (R u14 Z2348 14) 62),Z3309⟩,⟨Z943,Z1659,Z2560,Z3665⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4017,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R Z2827 u56 56)⟩,⟨⟨(R u76 Z501 76),Z4097,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1319,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z797,Z1571,(R Z2404 u15 15),Z3380⟩,⟨Z982,(R u100 Z1751 100),Z2606,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1809,Z2662⟩,⟨⟨Z300,Z4041,Z300,Z300⟩,Z1190,(R u101 Z1995 101),(R u120 Z2903 120)⟩,⟨⟨(R u79 Z555 79),Z4134,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1392 u92 92),(R Z2219 u108 108),(R Z3155 u126 126)⟩,⟨Z883,Z1597,Z2435,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R u100 Z2687 100)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,Z1222,(R u120 (R u100 Z2049 100) 120),(R u121 Z2930 121)⟩,⟨⟨(R u79 Z660 79),Z4160,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u14 Z1503 14),Z2329,Z3260⟩,⟨Z925,Z1640,(R Z2487 u108 108),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R u14 Z466 14),Z4083,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u121 Z2974 121)⟩,⟨(R u79 Z761 79),Z1537,(R (R Z2378 u78 78) u126 126),Z3318⟩,⟨Z954,(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4021,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R u120 Z2838 120)⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R Z1337 u92 92),(R Z2165 u108 108),Z3052⟩,⟨(R u79 Z811 79),(R Z1577 u15 15),Z2411,Z3424⟩,⟨Z986,Z1755,(R (R Z2618 u59 59) u179 179),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,Z993,Z1782,Z2639⟩,⟨⟨(R u100 Z183 100),Z4027,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z2850⟩,⟨⟨(R u76 Z541 76),Z4119,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1353,Z2170,(R (R Z3103 u92 92) u108 108)⟩,⟨(R u76 Z822 76),Z1583,Z2416,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨(R Z349 u69 69),Z4047,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1205 u56 56),Z2011,(R u120 Z2908 120)⟩,⟨⟨(R u76 Z593 76),Z4141,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u21 Z1461 21),(R u37 Z2281 37),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z898,Z1608,(R (R Z2457 u44 44) u176 176),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u37 Z1885 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1228 120),(R u100 Z2055 100),(R u121 Z2935 121)⟩,⟨(R u14 Z684 14),Z1511,(R u62 (R u14 Z2339 14) 62),Z3296⟩,⟨Z930,Z1652,Z2537,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u120 Z2791 120)⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,Z1296,Z2117,(R u121 Z2982 121)⟩,⟨(R u79 Z774 79),Z1553,Z2383,Z3325⟩,⟨Z968,Z1712,Z2590,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z1788 u36 36),Z2644⟩,⟨⟨(R u14 Z258 14),Z4033,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u120 Z2888 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4125,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1587 79),(R u79 Z2421 79),Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R (R u100 Z1865 100) u108 108),(R u120 Z2680 120)⟩,⟨⟨(R Z374 u136 136),Z4052,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u120 Z1215 120),(R u100 Z2042 100),(R u57 Z2923 57)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4147,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3231⟩,⟨Z906,(R (R Z1627 u28 28) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨(R (R u14 Z697 14) u142 142),(R u62 Z1515 62),(R u62 Z2343 62),Z3300⟩,⟨Z936,Z1656,Z2548,Z3651⟩⟩,⟨⟨⟨Z147,Z4012,Z147,Z147⟩,(R u85 Z1111 85),(R u37 Z1915 37),Z2806⟩,⟨⟨Z495,Z4092,Z495,Z495⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨(R u14 Z791 14),Z1560,Z2390,Z3352⟩,⟨Z972,(R Z1735 u36 36),Z2594,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1800 100),Z2649⟩,⟨⟨Z286,Z4037,Z286,Z286⟩,Z1182,(R u101 Z1985 101),(R u120 Z2895 120)⟩,⟨⟨(R u79 Z550 79),Z4130,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1389 u92 92),Z2214,(R u121 Z3143 121)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,(R u79 Z2427 79),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1049 21),(R (R u100 Z1869 100) u108 108),(R u120 Z2684 120)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1219,Z2046,(R u57 Z2927 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4153,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1496,(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3612⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,Z1256,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨(R u79 Z757 79),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z2349 14) 62),(R u120 Z3310 120)⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),(R (R Z2562 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4018,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z505,Z4098,Z505,Z505⟩,Z1331,Z2152,(R u121 Z3039 121)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1574 u15 15),(R Z2406 u15 15),Z3412⟩,⟨Z983,(R u100 Z1752 100),Z2613,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,Z1811,(R Z2669 u56 56)⟩,⟨⟨(R u79 Z331 79),Z4042,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1193,(R u101 Z1997 101),(R u120 Z2904 120)⟩,⟨⟨(R u79 Z556 79),Z4135,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1393,(R Z2220 u108 108),(R u62 Z3166 62)⟩,⟨Z894,(R u79 Z1598 79),Z2437,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2688⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,(R u120 Z1223 120),(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4161,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u62 Z1504 62),Z2330,Z3261⟩,⟨Z926,Z1641,Z2488,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1102 u150 150),Z1905,(R u62 Z2770 62)⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,(R u121 Z1274 121),(R u121 Z2100 121),(R u121 Z2975 121)⟩,⟨(R u79 Z767 79),(R (R Z1549 u78 78) u126 126),(R (R Z2379 u78 78) u126 126),Z3319⟩,⟨Z956,(R u101 (R u65 Z1692 65) 101),Z2577,Z3690⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4023,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1143 21),Z1957,(R u120 Z2839 120)⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,(R Z1338 u92 92),(R Z2166 u108 108),(R Z3099 u108 108)⟩,⟨(R u79 Z812 79),(R Z1578 u15 15),(R u79 Z2412 79),Z3425⟩,⟨Z988,Z1757,(R (R Z2619 u59 59) u179 179),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z996,Z1784,Z2641⟩,⟨⟨(R u76 Z184 76),Z4028,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1166 85),(R u37 Z1969 37),Z2852⟩,⟨⟨(R u76 Z542 76),Z4121,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1358,Z2181,(R (R Z3104 u92 92) u108 108)⟩,⟨Z823,Z1584,(R u79 Z2417 79),Z3488⟩⟩,⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R Z1037 u92 92),(R u100 Z1850 100),Z2677⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,(R Z1206 u56 56),Z2020,(R u120 Z2909 120)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4142,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u21 Z1462 21),(R u37 Z2290 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z899,Z1609,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,(R u120 (R u100 Z2056 100) 120),(R u121 Z2936 121)⟩,⟨(R u14 Z687 14),(R u14 Z1512 14),Z2340,Z3297⟩,⟨Z932,(R Z1653 u92 92),Z2541,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u120 Z2792 120)⟩,⟨⟨(R Z483 u12 12),Z4089,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1305,Z2124,(R u121 Z3026 121)⟩,⟨(R u79 Z775 79),Z1554,Z2385,Z3327⟩,⟨Z969,Z1729,Z2591,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1796 100),Z2645⟩,⟨⟨(R u14 Z261 14),Z4034,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u120 Z2890 120)⟩,⟨⟨(R u76 Z546 76),Z4126,(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1588,(R u79 Z2424 79),Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3911,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),(R (R u100 Z1866 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨(R Z377 u136 136),Z4054,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1216,(R u120 (R u100 Z2043 100) 120),(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4148,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u85 Z1482 85),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z908,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2475,Z3609⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R u79 Z751 79),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z2345 14) 62),(R u120 Z3307 120)⟩,⟨Z941,(R Z1657 u92 92),Z2551,Z3661⟩⟩,⟨⟨⟨Z153,Z4015,Z153,Z153⟩,Z1128,(R u101 Z1932 101),Z2823⟩,⟨⟨(R u76 Z499 76),Z4093,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u14 Z792 14),Z1562,Z2394,Z3359⟩,⟨Z979,(R u100 Z1749 100),Z2600,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u100 Z1801 100),Z2651⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4039,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1187,(R u101 Z1986 101),(R u120 Z2899 120)⟩,⟨⟨(R u79 Z551 79),Z4132,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1390 u92 92),(R Z2217 u108 108),(R u121 Z3144 121)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1595 79),(R u79 Z2428 79),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),(R (R u100 Z1870 100) u108 108),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,Z1220,(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z656 79),Z4156,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1500,(R u101 Z2322 101),Z3258⟩,⟨Z923,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2485,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3999,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R u121 Z1265 121),Z2086,(R u121 Z2944 121)⟩,⟨(R u79 Z758 79),(R u62 (R u14 Z1520 14) 62),Z2356,(R Z3313 u126 126)⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4019,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨(R Z510 u78 78),Z4101,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1335 u92 92),Z2161,(R u121 Z3040 121)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1575,(R Z2408 u15 15),Z3417⟩,⟨Z984,(R u100 Z1753 100),(R (R Z2615 u59 59) u179 179),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,Z1817,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u79 Z334 79),Z4043,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1194,(R u101 Z1998 101),(R u120 Z2905 120)⟩,⟨⟨(R u79 Z557 79),Z4136,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u21 Z1449 21),(R Z2221 u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z895,(R u79 Z1599 79),Z2439,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u37 Z1878 37),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),Z2052,(R u121 Z2932 121)⟩,⟨⟨(R u14 Z674 14),Z4166,(R u14 Z674 14),(R u14 Z674 14)⟩,(R u14 Z1506 14),(R u62 Z2332 62),Z3262⟩,⟨Z927,Z1646,(R u57 Z2490 57),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u62 Z2771 62)⟩,⟨⟨(R u14 Z476 14),Z4085,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨(R u79 Z771 79),(R (R Z1550 u78 78) u126 126),(R (R Z2380 u78 78) u126 126),Z3321⟩,⟨Z957,(R u101 (R u65 Z1698 65) 101),Z2583,Z3694⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4024,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1144 21),Z1958,(R u120 Z2840 120)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4116,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1339,(R Z2167 u108 108),(R Z3100 u92 92)⟩,⟨(R u79 Z813 79),(R Z1579 u15 15),Z2413,Z3427⟩,⟨Z989,Z1758,(R (R Z2620 u59 59) u179 179),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1002,Z1785,Z2642⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4029,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1167 85),(R u37 Z1970 37),Z2858⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4123,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,Z3105⟩,⟨Z830,(R u79 Z1585 79),(R u79 Z2418 79),Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u100 Z1854 100),(R u120 Z2678 120)⟩,⟨⟨Z369,Z4050,Z369,Z369⟩,Z1213,Z2026,(R u120 Z2910 120)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4143,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u85 Z1475 85),(R Z2299 u173 173),Z3211⟩,⟨Z901,Z1614,(R (R Z2459 u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,(R u85 Z1069 85),(R u101 Z1889 101),Z2700⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨(R u14 Z688 14),(R u62 Z1513 62),(R u62 Z2341 62),(R u120 Z3298 120)⟩,⟨Z933,(R Z1654 u92 92),Z2545,Z3647⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z488 76),Z4090,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2135,(R u121 Z3027 121)⟩,⟨(R u79 Z776 79),Z1557,Z2387,Z3328⟩,⟨Z970,Z1732,Z2592,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1797 100),Z2646⟩,⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),(R u37 Z1974 37),(R u120 Z2893 120)⟩,⟨⟨(R u76 Z547 76),Z4127,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1384,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1589 79),Z2425,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3913,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u100 Z1867 100),Z2682⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,(R u120 Z1217 120),(R u100 Z2044 100),(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4149,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨(R u79 Z753 79),(R u14 Z1517 14),(R u62 Z2346 62),(R u120 Z3308 120)⟩,⟨Z942,(R Z1658 u92 92),Z2553,Z3663⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4016,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1129,(R u101 Z1933 101),Z2824⟩,⟨⟨(R u76 Z500 76),Z4094,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u14 Z793 14),Z1566,Z2399,Z3372⟩,⟨Z980,(R u100 Z1750 100),Z2601,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,Z1808,Z2656⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4040,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1188,(R u101 Z1987 101),(R u120 Z2900 120)⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,(R Z1391 u92 92),(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),Z2429,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u120 Z2686 120)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R u120 Z1221 120),(R u100 Z2048 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z657 79),Z4157,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1501,Z2325,Z3259⟩,⟨Z924,Z1634,(R Z2486 u108 108),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u14 Z465 14),Z4082,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨(R u79 Z760 79),Z1527,Z2366,Z3317⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4020,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u120 Z2837 120)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R Z1336 u92 92),(R Z2164 u108 108),(R u121 Z3041 121)⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1576 u15 15),Z2409,Z3418⟩,⟨Z985,(R u100 Z1754 100),(R (R Z2616 u59 59) u179 179),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,(R u100 Z1845 100),(R u120 Z2674 120)⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1196,(R u101 Z2000 101),(R u120 Z2906 120)⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,(R u21 Z1452 21),Z2222,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z896,Z1601,Z2444,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1226 120),(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨(R u14 Z677 14),(R u62 Z1507 62),(R u14 Z2333 14),Z3263⟩,⟨Z928,Z1647,Z2511,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u62 Z2773 62)⟩,⟨⟨(R u14 Z477 14),Z4086,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨(R u79 Z772 79),(R (R Z1551 u78 78) u126 126),(R (R Z2381 u78 78) u126 126),Z3322⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),Z2588,Z3703⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4025,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u120 Z2841 120)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4117,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1340 u92 92),Z2168,(R (R Z3101 u92 92) u108 108)⟩,⟨(R u76 Z820 76),Z1580,Z2414,Z3430⟩,⟨Z990,Z1763,Z2627,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
