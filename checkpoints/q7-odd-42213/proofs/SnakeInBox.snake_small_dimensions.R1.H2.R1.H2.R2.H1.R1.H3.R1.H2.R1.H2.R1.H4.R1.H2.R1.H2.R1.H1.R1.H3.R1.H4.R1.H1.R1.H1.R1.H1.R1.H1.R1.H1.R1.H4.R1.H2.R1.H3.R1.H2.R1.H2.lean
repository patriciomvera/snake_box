import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2715010 : Store4 := (node (node (node (node (node (lf 57349) (lf 385059) (lf 14027432081) (lf 3326251)) (node (lf 86321394720901) (lf 11879653521) (lf 995415378645057692) (lf 126453501706256)) (node (lf 10268893331) (lf 12953575611) (lf 15638241449) (lf 126455917625396)) (node (lf 4362346521) (lf 14027382921) (lf 140754200363224) (lf 17046683755))) (node (node (lf 1409392645) (lf 7315234853) (lf 50583239688212) (lf 3293509)) (node (lf 2951695242168969035784) (lf 103366241058964) (lf 140202699579599) (lf 10201423896)) (node (lf 119307817394327) (lf 35738289045536) (lf 15906676909) (lf 139650862661696)) (node (lf 29139809902597) (lf 1679555) (lf 140203773386943) (lf 29139809902597))) (node (node (lf 2617368583) (lf 7449468967) (lf 119311441764505) (lf 3342673)) (node (lf 29139004497941) (lf 12819325083) (lf 55531981545509) (lf 139648446742556)) (node (lf 51129237020685) (lf 581699) (lf 140203773452495) (lf 17046683715)) (node (lf 1368103) (lf 7315628109) (lf 3227907) (lf 1368103))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 14967070875) (lf 3309935)) (node (lf 117108525703317) (lf 106115557138589) (lf 130857454854342) (lf 13087604776)) (node (lf 423372451980951566) (lf 1630279) (lf 811091) (lf 139652339056726)) (node (lf 26940786663433) (lf 7449731143) (lf 3277083) (lf 26940786663433)))) (node (node (node (lf 9518817198302440767492) (lf 876603) (lf 5704933395) (lf 3227955)) (node (lf 112711552868493) (lf 3557187603) (lf 778331) (lf 139647641436176)) (node (lf 14429659287) (lf 140200686117039) (lf 1925227) (lf 16912908340)) (node (lf 106113677893777) (lf 972891882010476680) (lf 13946306040904549089338) (lf 17047715966))) (node (node (lf 10000343173) (lf 12684992677) (lf 51682885648406) (lf 3293511)) (node (lf 1543675923) (lf 1360022) (lf 139652943757518) (lf 139648178307096)) (node (lf 972865490711134356) (lf 106115691323553) (lf 9298226494919463764140) (lf 14362894422)) (node (lf 55528894275589) (lf 1794255) (lf 140203706269886) (lf 55528894275589))) (node (node (lf 10134560903) (lf 12819243183) (lf 16711885013) (lf 3293533)) (node (lf 46732801155093) (lf 35738221977645) (lf 486445941139456036) (lf 548899)) (node (lf 121506840682651) (lf 1630403) (lf 17248936145) (lf 126458065109076)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 3326211) (lf 10847144907794593103878))) (node (node (lf 10268778631) (lf 11215841098488869093392) (lf 6241869853) (lf 3219847)) (node (lf 117108525670533) (lf 139101174472861) (lf 1908841) (lf 126455112319016)) (node (lf 4362346525) (lf 12027736546106338197510) (lf 2072825) (lf 136354743648356)) (node (lf 468396903785332744) (lf 14027448519) (lf 3227941) (lf 468396903785332744)))) (node (node (node (lf 1204359) (lf 1925293) (lf 1744981) (lf 3195197)) (node (lf 9961593105863934074886) (lf 33538661834773) (lf 8523604047) (lf 98966247473176)) (node (lf 1253401) (lf 1581121) (lf 1007723) (lf 116561118134336)) (node (lf 105563922038928) (lf 1044953874766004360) (lf 16980484317) (lf 105563922038928))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 122610110881943) (lf 3244363)) (node (lf 10134659219) (lf 4094124059) (lf 6308986960) (lf 105563585773596)) (node (lf 6107144219) (lf 869299194305052832) (lf 69826438094895) (lf 15436636262)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 17249067201) (lf 95119098552453))) (node (node (lf 11208417415) (lf 11745419407) (lf 1794139) (lf 3309923)) (node (lf 83418980840616371454885892) (lf 11658630518499585654812) (lf 1892455) (lf 15301640227)) (node (lf 8117414157133615890572) (lf 11953868503918561476612) (lf 1153052362330144944) (lf 16913170516)) (node (lf 15503532199) (lf 15906480269) (lf 3326217) (lf 15503532199))) (node (node (lf 92919001325701) (lf 12953460911) (lf 6241755165) (lf 83572547584016)) (node (lf 1677910035) (lf 1564735) (lf 66527500738601) (lf 16912810024)) (node (lf 4362346513) (lf 14430036103) (lf 2072805) (lf 15772467302)) (node (lf 792726454291169416) (lf 16040845519) (lf 3227943) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 51132995510293) (lf 3178821)) (node (lf 44533509398543) (lf 32988906012692) (lf 6376087639) (lf 116558433779736)) (node (lf 13745371906056) (lf 35738221944865) (lf 1639370194860736556) (lf 12885778496)) (node (lf 811043) (lf 745551) (lf 69827176546398) (lf 811043))) (node (node (lf 1006706695) (lf 3288719375) (lf 122060287959190) (lf 3178833)) (node (lf 15944596496403) (lf 3959840795) (lf 6174670880) (lf 126454307012636)) (node (lf 120409073885339) (lf 1153027620231053472) (lf 16040911055) (lf 16643981379)) (node (lf 125905424130181) (lf 7315529805) (lf 1157564759124410560) (lf 125905424130181))) (node (node (lf 13745036271623) (lf 1450033) (lf 6241869851) (lf 3342701)) (node (lf 99516339626131) (lf 139101174472891) (lf 495453140528414758) (lf 2064419)) (node (lf 6375858199) (lf 14295801989) (lf 1153051262549885104) (lf 14362173526)) (node (lf 1035923583082487942) (lf 6376005711) (lf 3195157) (lf 1035923583082487942))) (node (node (lf 11342585993) (lf 11879686313) (lf 139103053766813) (lf 98965710602256)) (node (lf 47830433718279) (lf 69823350956079) (lf 1908967) (lf 13087703092)) (node (lf 2214830105) (lf 14564253893) (lf 1876149) (lf 16643981419)) (node (lf 1044931881915957384) (lf 1712335) (lf 3195179) (lf 1044931881915957384))))) (node (node (node (node (lf 155653) (lf 483375) (lf 1712273) (lf 3178801)) (node (lf 112709673787525) (lf 12953460881) (lf 1826911) (lf 15771762704)) (node (lf 118207768879251) (lf 140200686117051) (lf 2040041) (lf 12080472116)) (node (lf 4362346513) (lf 15638143175) (lf 8523833435) (lf 17047576702))) (node (node (lf 2483200005) (lf 7315365933) (lf 990910679573102740) (lf 3342661)) (node (lf 7674566190327676371080) (lf 12752044182) (lf 122610177982670) (lf 15771828248)) (node (lf 88520954912905) (lf 35738154827808) (lf 16980484301) (lf 14227767363)) (node (lf 55528894308389) (lf 1794253) (lf 140754603065566) (lf 55528894308389))) (node (node (lf 2617434119) (lf 7449600047) (lf 16711885015) (lf 3162451)) (node (lf 46731190542357) (lf 104466222637210) (lf 57731139018789) (lf 11274616867)) (node (lf 51131384569877) (lf 680003) (lf 9372022478413690945710) (lf 17047249022)) (node (lf 56628003282983) (lf 6241755149) (lf 3252619) (lf 56628003282983))) (node (node (lf 9739988966106397196292) (lf 26941055115281) (lf 122060556427418) (lf 3342703)) (node (lf 99516071190661) (lf 139101174472885) (lf 130857454854310) (lf 116559507521576)) (node (lf 1318945) (lf 56630687948871) (lf 811059) (lf 126459138850916)) (node (lf 26940786647049) (lf 5302181903) (lf 3293467) (lf 26940786647049)))) (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 6107619411) (lf 3277107)) (node (lf 112711552835717) (lf 3959840787) (lf 6376054863) (lf 85772107743256)) (node (lf 14429642899) (lf 17114325179) (lf 893035) (lf 139650057355316)) (node (lf 106113677861009) (lf 1044949476048404616) (lf 17249050861) (lf 106113677861009))) (node (node (lf 11074084997) (lf 11611185293) (lf 47834259308566) (lf 3342663)) (node (lf 5570207763) (lf 12752044182) (lf 6376104017) (lf 10469269532)) (node (lf 972861642219094152) (lf 141300197744817) (lf 1957999) (lf 15301640259)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 17249067261) (lf 88253503491431971867082756))) (node (node (lf 11208302727) (lf 11879702671) (lf 14564368537) (lf 3342685)) (node (lf 46732801187861) (lf 35738221977629) (lf 468429893160960036) (lf 1597475)) (node (lf 6936696433977169445004) (lf 1613893) (lf 17248936113) (lf 14227955796)) (node (lf 11745435815) (lf 14832738501) (lf 3350935) (lf 11745435815))) (node (node (lf 11342520455) (lf 11215908654132681342992) (lf 51133398294557) (lf 3277179)) (node (lf 7822230220957885309074) (lf 103915996946589) (lf 66527500755045) (lf 11275165736)) (node (lf 270365) (lf 14430101703) (lf 2040037) (lf 16913301604)) (node (lf 468400752277372936) (lf 16040730831) (lf 3309861) (lf 468400752277372936)))) (node (node (node (lf 1597575) (lf 1925295) (lf 51132995625029) (lf 3277117)) (node (lf 113259362508934) (lf 29140480991253) (lf 778319) (lf 105563317338136)) (node (lf 13745439023113) (lf 35738356260913) (lf 1941739) (lf 117660629778496)) (node (lf 303139) (lf 647245) (lf 16980484285) (lf 303139))) (node (node (lf 11074183301) (lf 1433647) (lf 122609976533143) (lf 3260747)) (node (lf 10403111059) (lf 8254890043) (lf 51683221176352) (lf 116558702215196)) (node (lf 10404369013426366930962) (lf 1153027620231151792) (lf 13503516619794991923246) (lf 1925187)) (node (lf 125905692598437) (lf 1679437) (lf 17249050873) (lf 125905692598437))) (node (node (lf 13355901063) (lf 16040452263) (lf 6376104027) (lf 3178861)) (node (lf 86321931657363) (lf 11658617006051033448476) (lf 61029942616135) (lf 15435874339)) (node (lf 4228128791) (lf 11953940561512599404548) (lf 1071986469257216176) (lf 139652204838996)) (node (lf 11745419399) (lf 8707854109071898083468) (lf 3326221) (lf 11745419399))) (node (node (lf 10268778629) (lf 11879702673) (lf 12839352759550854397980) (lf 85771570872336)) (node (lf 47830433718291) (lf 4362592315) (lf 15638257893) (lf 139649252048936)) (node (lf 270353) (lf 127008023109831) (lf 2072789) (lf 136354877866086)) (node (lf 1044931881915957412) (lf 1712209) (lf 3309863) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 50583239802948) (lf 3195205)) (node (lf 44533509398537) (lf 29140413874196) (lf 69825364418639) (lf 117657945423896)) (node (lf 17593863946248) (lf 35738289143856) (lf 13429720636300764741676) (lf 15772155968)) (node (lf 1351717) (lf 876623) (lf 69827176546366) (lf 1351717))) (node (node (lf 1543577607) (lf 7449485359) (lf 118761685827734) (lf 3211601)) (node (lf 29138736029715) (lf 8254873627) (lf 6913040483) (lf 15771861020)) (node (lf 119857237680274) (lf 1153027620096835744) (lf 16040911023) (lf 16644595832)) (node (lf 99517413499013) (lf 5436448781) (lf 3162371) (lf 99517413499013))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 4501428942933745877018) (lf 3162479)) (node (lf 117108525670547) (lf 103916399665309) (lf 468430992672604198) (lf 98967321215016)) (node (lf 423355958903881742) (lf 15369543813) (lf 1007715) (lf 15772336214)) (node (lf 1384489) (lf 7449747535) (lf 3277077) (lf 1384489))) (node (node (lf 11342651529) (lf 12953460909) (lf 139103053717709) (lf 105562780467216)) (node (lf 5838659603) (lf 8523358271) (lf 15638257833) (lf 116560312827956)) (node (lf 4362346525) (lf 13356277897) (lf 1745077) (lf 16644923512)) (node (lf 1044931881915941000) (lf 14027448465) (lf 3244331) (lf 1044931881915941000))))) (node (node (node (node (lf 155655) (lf 876591) (lf 5839167571) (lf 3211569)) (node (lf 95118293082253) (lf 7084346957107568115856) (lf 6376087639) (lf 136349106503696)) (node (lf 10268893319) (lf 12953575599) (lf 16712016041) (lf 15772057652)) (node (lf 88521223381137) (lf 15638143185) (lf 8523833403) (lf 16913465464))) (node (node (lf 4630683653) (lf 11879686309) (lf 1761367) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1556646) (lf 139652943790294) (lf 136349643374616)) (node (lf 720660063086346376) (lf 106115691421873) (lf 16980484269) (lf 14228676692)) (node (lf 55528088969221) (lf 1925325) (lf 140754603065534) (lf 55528088969221))) (node (node (lf 4764917767) (lf 7449468943) (lf 14564384921) (lf 3244381)) (node (lf 29138736029701) (lf 1548349) (lf 59930162274341) (lf 12080021539)) (node (lf 3394345040695296950284) (lf 811075) (lf 16040960233) (lf 117661971955796)) (node (lf 56627600613383) (lf 14027432133) (lf 3260675) (lf 56627600613383))) (node (node (lf 9740061023700435124228) (lf 35737416605713) (lf 1810525) (lf 3252619)) (node (lf 117108257235077) (lf 106115557073053) (lf 127558852591782) (lf 117659019165736)) (node (lf 2214830105) (lf 56630687883271) (lf 679987) (lf 15301697636)) (node (lf 216195324652584968) (lf 7449862223) (lf 3326235) (lf 216195324652584968)))) (node (node (node (lf 1204357) (lf 1433773) (lf 5839151123) (lf 3309875)) (node (lf 918828891648401540) (lf 11289668610479358230546) (lf 8523604055) (lf 10200834072)) (node (lf 14429642887) (lf 17114325167) (lf 909419) (lf 12885450816)) (node (lf 88521156264080) (lf 1044953874094915720) (lf 17249050845) (lf 88521156264080))) (node (node (lf 13221568645) (lf 15906218149) (lf 51682885550102) (lf 3162443)) (node (lf 3422740499) (lf 4228358203) (lf 6376103969) (lf 92369446043676)) (node (lf 972865490711134344) (lf 141300197744801) (lf 69826438291535) (lf 15302418532)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 141304359002305) (lf 88255274378863047984037892))) (node (node (lf 13355786375) (lf 16040468655) (lf 16711884953) (lf 3318163)) (node (lf 46732801122309) (lf 35738221912093) (lf 486445941139210276) (lf 14227767331)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 15906513073) (lf 15772319828)) (node (lf 127005338443943) (lf 15906480325) (lf 3178761) (lf 127005338443943))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 6241820749) (lf 3309947)) (node (lf 7822230220957885309060) (lf 139100905971869) (lf 57731273498665) (lf 15771959336)) (node (lf 4362346521) (lf 15503843527) (lf 2040021) (lf 139653278580836)) (node (lf 468400752277356552) (lf 14966972615) (lf 3162407) (lf 468400752277356552)))) (node (node (node (lf 1597587) (lf 128655344124076) (lf 51132995624981) (lf 3326269)) (node (lf 113261375774854) (lf 33538661720085) (lf 1040479) (lf 10201096216)) (node (lf 18143619751945) (lf 35738356260897) (lf 1958123) (lf 125357211287616)) (node (lf 319523) (lf 630851) (lf 1153060608667254972) (lf 319523))) (node (node (lf 13221666949) (lf 3288719399) (lf 122060287959238) (lf 3293515)) (node (lf 84672462880915) (lf 4228341811) (lf 6308986912) (lf 117658213859356)) (node (lf 102814874558611) (lf 1153027620231151776) (lf 13503584176538449985582) (lf 1597547)) (node (lf 99517145063557) (lf 5436448837) (lf 17249050817) (lf 99517145063557))) (node (node (lf 13356032135) (lf 16040583343) (lf 6241869907) (lf 3195245)) (node (lf 99516071190675) (lf 106115557187765) (lf 61029808136231) (lf 876579)) (node (lf 6375858209) (lf 14295867589) (lf 1153052362329948336) (lf 125358687682646)) (node (lf 15503581351) (lf 1695823) (lf 3293455) (lf 15503581351))) (node (node (lf 11342520453) (lf 106114751766697) (lf 139103053766869) (lf 9663963152)) (node (lf 1677910023) (lf 69823350956091) (lf 15638257893) (lf 105565196386356)) (node (lf 532513) (lf 127008023044231) (lf 2072757) (lf 16913317990)) (node (lf 8560081976655523119240) (lf 5436465169) (lf 3326247) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 50583239802900) (lf 3227973)) (node (lf 2951623176328392572936) (lf 270245118056103956) (lf 8523604055) (lf 125354526933016)) (node (lf 17593863929864) (lf 35738289143840) (lf 16980484325) (lf 136352327729216)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 69827176415294) (lf 29140078370853))) (node (node (lf 2617319431) (lf 4228243495) (lf 122060220711062) (lf 3244369)) (node (lf 46730922074131) (lf 12819341499) (lf 106993846205060452603936802) (lf 136349911810076)) (node (lf 119859250946194) (lf 1597507) (lf 17114718415) (lf 2064451)) (node (lf 1026915284316102788) (lf 6241755205) (lf 3187075) (lf 1026915284316102788))) (node (node (lf 13745036271621) (lf 26941189333009) (lf 14967087323) (lf 3211631)) (node (lf 86321931657349) (lf 139100906021021) (lf 495453140528185382) (lf 105564391079976)) (node (lf 423372451980984342) (lf 117111747289221) (lf 1007699) (lf 136353804124246)) (node (lf 26940786663461) (lf 5436465167) (lf 3227927) (lf 26940786663461))) (node (node (lf 24740957921293) (lf 11879686289) (lf 121510330736797) (lf 116557896908816)) (node (lf 5838659591) (lf 8523341883) (lf 15638257833) (lf 117659824472116)) (node (lf 35736342700049) (lf 14564335815) (lf 2039929) (lf 2064491)) (node (lf 385069) (lf 1712333) (lf 3260715) (lf 385069))))) (node (node (node (node (lf 286739) (lf 483363) (lf 6107603027) (lf 3244337)) (node (lf 112710479126669) (lf 3959857203) (lf 8523604059) (lf 16912613392)) (node (lf 118207768879239) (lf 17114341567) (lf 1908905) (lf 136351522422836)) (node (lf 106113677893785) (lf 1044953874766020804) (lf 8255135803) (lf 139654620758136))) (node (node (lf 4630814725) (lf 12685025453) (lf 51682885648454) (lf 3227975)) (node (lf 7674638256168252833928) (lf 1556630) (lf 139652943790286) (lf 16912678936)) (node (lf 7969714099905612644488) (lf 106115691421857) (lf 15906480301) (lf 14362001475)) (node (lf 55528894341157) (lf 1695939) (lf 140754602934462) (lf 55528894341157))) (node (node (lf 4765048839) (lf 11879702695) (lf 136903762043033) (lf 3277149)) (node (lf 46730922074117) (lf 35738222026805) (lf 486445941139456068) (lf 12885426211)) (node (lf 3394471143134332141580) (lf 1614019) (lf 16040960177) (lf 125358553464916)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 3293443) (lf 10846892702916925472774))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 6241869909) (lf 3187075)) (node (lf 99516339626117) (lf 139101174472877) (lf 1071984270166769830) (lf 125355600674856)) (node (lf 2214830097) (lf 12027664488512300269574) (lf 67076786634802) (lf 15772450916)) (node (lf 468400752277372964) (lf 6375989263) (lf 3178789) (lf 468400752277372964)))) (node (node (node (lf 1597573) (lf 1532077) (lf 102157552558725185994768402) (lf 3178813)) (node (lf 1140973575) (lf 1482805) (lf 778327) (lf 92369177608216)) (node (lf 963853893275631750) (lf 1144019871287689390) (lf 876643) (lf 13087801408)) (node (lf 105563922071696) (lf 1044953874766020744) (lf 141304224653501) (lf 105563922071696))) (node (node (lf 11074117765) (lf 15906218125) (lf 122610110881991) (lf 3195211)) (node (lf 5570224147) (lf 4094124083) (lf 6376005665) (lf 98966515908636)) (node (lf 972865490711117960) (lf 141300197728433) (lf 69826438291503) (lf 15435874371)) (node (lf 99517413531813) (lf 1925339) (lf 17249067257) (lf 99517413531813))) (node (node (lf 11208351879) (lf 12819226791) (lf 1117012018962530456) (lf 3162467)) (node (lf 83417800140907063963435012) (lf 33538661785629) (lf 1062977070777794724) (lf 14362001443)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 1153052362330144976) (lf 136353669906516)) (node (lf 11342766215) (lf 13758931085) (lf 3293449) (lf 11342766215))) (node (node (lf 9731907717) (lf 11879702697) (lf 6241820701) (lf 3342715)) (node (lf 1237015) (lf 139100905906333) (lf 66527500754985) (lf 136350717116456)) (node (lf 270361) (lf 15503909063) (lf 2039989) (lf 15435915366)) (node (lf 128104984289417) (lf 13893165199) (lf 3211559) (lf 128104984289417)))) (node (node (node (lf 106662426886276) (lf 1417261) (lf 46734814781461) (lf 3350935)) (node (lf 1187857) (lf 32988906012708) (lf 69825364451415) (lf 13087473688)) (node (lf 17593863946260) (lf 35738356162593) (lf 1941613) (lf 126456722931776)) (node (lf 417827) (lf 876621) (lf 2089087) (lf 417827))) (node (node (lf 1105927) (lf 4228259887) (lf 999917878962077846) (lf 3342667)) (node (lf 1220629) (lf 8254906427) (lf 6308888608) (lf 125354795368476)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 17114718439) (lf 1925315)) (node (lf 125906229469349) (lf 6241787981) (lf 17249018049) (lf 125906229469349))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 8255152219) (lf 3309933)) (node (lf 117108257235091) (lf 106115557187741) (lf 495453140528414790) (lf 16643981347)) (node (lf 6375563287) (lf 15369609413) (lf 1153052362061512880) (lf 126458199326806)) (node (lf 15503515783) (lf 5436465223) (lf 3178773) (lf 15503515783))) (node (node (lf 10268844169) (lf 97318390276241) (lf 121510733455517) (lf 92368640737296)) (node (lf 5838675991) (lf 4362592303) (lf 16712016103) (lf 12080144436)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 1876181) (lf 139653412798566)) (node (lf 1044928033423917192) (lf 1513254010252525584) (lf 3162411) (lf 1044928033423917192)))) (node (node (node (lf 4630585349) (lf 4094009381) (lf 46734747664404) (lf 3260741)) (node (lf 2951695242168969052168) (lf 32988905898004) (lf 140202699612375) (lf 126454038577176)) (node (lf 88520954929289) (lf 292768064666468384) (lf 15906676941) (lf 16913006656)) (node (lf 55528357437477) (lf 1695949) (lf 69826371108926) (lf 55528357437477))) (node (node (lf 4764803079) (lf 3154436111) (lf 14564384981) (lf 3293521)) (node (lf 46732801122323) (lf 12685107355) (lf 1876069) (lf 16912711708)) (node (lf 1286173) (lf 565315) (lf 17114718383) (lf 2064579)) (node (lf 1026919682631049348) (lf 7315497029) (lf 3195139) (lf 1026919682631049348))) (node (node (lf 22541666164741) (lf 35737416622097) (lf 14832853147) (lf 3285391)) (node (lf 99516339658901) (lf 106115557138605) (lf 128108608413863) (lf 11274838056)) (node (lf 423372451980984334) (lf 8412670172895966150788) (lf 1007667) (lf 16913186902)) (node (lf 22542605918217) (lf 6375989319) (lf 3244315) (lf 22542605918217))) (node (node (lf 9887797121271134789636) (lf 12953460905) (lf 139103053652125) (lf 117657408552976)) (node (lf 10256777027746147745798) (lf 8523341871) (lf 1908965) (lf 125356405981236)) (node (lf 2214797329) (lf 15638077639) (lf 17249018073) (lf 2064619)) (node (lf 483373) (lf 14027432081) (lf 3309867) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a2c4c5110b11 0x45a3c5c3630916 0x6d4150478d8192 0x101421440e781ce) (w 0xc0c1848214836b 0x1e3e2ae859c8607 0xa623c8c48f0859 0x128421a47938192)) (q (w 0x169412982aa8f2b 0xb741778215061a 0xafc09e47978b2a 0x107209ec14d02a2) (w 0x3dc3c8414d880a 0x1c2428e86fe857f 0x15bc2ba87848f23 0x1e6e25d84d68f33))) (q (q (w 0x1e7636e85010e29 0x10ea3cfc5010d39 0x15742cc47a186de 0x1e9628185808f47) (w 0x108a3d3c2750429 0x9fc19d47a986aa 0x1eb62b487088f57 0x15cc3a7456f8ade)) (q (w 0x1bea3d8c5690f5f 0x1ed62ba87b38ae6 0xe742ff864d0c69 0x15a438347b78416) (w 0x73c15447b98aea 0x1ef613f83328f77 0xa823dfc371002d 0xbc415347c1835e)))) (q (q (q (w 0x82c2e586008f87 0x1f161b8843a8c03 0x132a3e3c307054d 0x19942ee47c98ac6) (w 0xe341e2838e8bbb 0x1f2e1128214878b 0x165239dc73b002d 0x1d723e6c47f0a46)) (q (w 0x108a3e7c445089a 0x1f461aa847d01b6 0xa8a3e9c48d096d 0xc2c10a47d58396) (w 0x1efe1a487be8faf 0x107a3ecc5170b29 0x160c2ce47db880a 0x1f7e28e85508fbb))) (q (q (w 0x82a3f0c565083d 0x4dc23145ff8bfe 0x1f8e13c81fa826f 0x1f9629282790ab1) (w 0x15423f3c78f0851 0x1fa628381fb045a 0x141c3f5c27f03f1 0x61c174833a8fdb)) (q (w 0x1fc623e87a88fdf 0x4b23f9c077024d 0x37409747f580ee 0xd541fe83908fef) (w 0x1fee2b282988ff3 0x12d23fec48f084d 0xbec19047ff82ea 0x1702401c1751003))))) (q (q (q (q (w 0x242fd88058cca 0x244028630900f 0x19943184805873a 0x202e24684269013) (w 0x21c051480d880a 0xb741778214901f 0x20460d184ca85bb 0x1722409c495096d)) (q (w 0x158426345c98b96 0x68c0f345cb8836 0x11bc065841c902b 0x20661808334902f) (w 0x46a40dc5690d4d 0x46a40ec16f01ee 0x30c357481f81de 0x170c2e080089043))) (q (q (w 0x170e2b2841c8b83 0x208e12782470665 0x12d22e1c5c30535 0x18408d4825892a) (w 0x20a63008662904f 0x82a415c0ef022d 0x17ec1054807900e 0x18c6318839c8bf7)) (q (w 0x852416c2d50429 0x1e2216dc2eb05b6 0x153a175c5af0b66 0x1f8414d482f878e) (w 0x20ce064829a9063 0x1ac2410c0c91041 0x167241ac18102f2 0x16ec00448378abe)))) (q (q (q (w 0x11bc20e45bb8b7a 0x20e6237814c8b7b 0xafa41dc0f7022d 0xdbc3af881b06c2) (w 0x20f623784b49037 0x169241fc16f1075 0x3bc2164841860e 0x64c0cb88329087)) (q (w 0x206e2b4881a908b 0x20a2423c1631075 0x1674121853305ea 0x31408e48298b32) (w 0x212e0d1829e9093 0x20e2426c1d10db9 0x203417548398196 0x1b603680a2909f))) (q (q (w 0x15a43a8884f0ebd 0xd841b7844d0b02 0x137e26f881b0ada 0x12d240dc0cb0531) (w 0x123c3ff484f82d6 0x1b6040806c90a3 0x20b2429c2670645 0x123c25a482d85be)) (q (w 0x127417d859c90ab 0xa6c2b184c890af 0x155c1e4855090b3 0x216e12880948793) (w 0xc3a42ec2710671 0x10ea107c20d041e 0x1dfc416430f8216 0xb9410a485f85c6)))))) (q (q (q (q (q (w 0x9ec10a42d785ae 0x218e13d833a90c3 0xaa230dc6690c35 0x1eda029c05300aa) (w 0x1362432c52d0a5e 0xc1416b48678382 0x2062434c3390676 0x9ec138821505ae)) (q (w 0x9c4416481990d2 0x218e16f886290d7 0x4a23fbc0730fed 0xa9a436c12d0052) (w 0xc14430486f81de 0x218619a833b0602 0xa921e9c34b07a5 0x14ac2704871860e))) (q (q (w 0x1f2e12487ca90e7 0x217243ac49d0369 0x14dc2d148778606 0x17262e4800890f3) (w 0xcec19c83051059 0x1f5e18687d690f7 0x169443ec2530549 0x93c154487f861a)) (q (w 0x12ec26c4881854e 0x22163eb82a69107 0x2172443c4bb09b5 0xb9c16c8215060a) (w 0xb9c16c821490bb 0x21ce1b088729113 0x222e444824d0b49 0xd4c1ce88090c39)))) (q (q (q (w 0x21ec43588609013 0xbc11581bc90d7 0x13e027885a837b 0xdda115c5150a85) (w 0xd1c1af43778692 0x14a6289852886bf 0x146228dc50b0a35 0x6540e345198a16)) (q (w 0x7260ca81c8838f 0x103a146c1970519 0xcfc1a9440f8686 0xd9e1a0836686a7) (w 0x6aa1b4c34106d1 0x143429a41ab8326 0xd4619f83508a6b 0x12f2299c50d0a65))) (q (q (w 0x64c0d644bd8a1e 0x1b60c2806c835b 0x1fa22a1c4430f89 0xcbc44547c584f2) (w 0x1fa62868864865f 0x222e3c5c70011 0x171400445bf8b7e 0x17162fb820a8013)) (q (w 0x82a2fbc5f90415 0x1824146420b8bfa 0x17f6305828c8bf3 0xe72146c60d0519) (w 0x18bc1ce46098c5a 0x1836319839c8c17 0xe72316c6350739 0x190c207439d8c6e))))) (q (q (q (q (w 0x18be32884bc881f 0x162225ec64f0979 0x19bc2c446338cd6 0x162633685888c6b) (w 0x196a2f6c6670bd9 0x199c2e246378cce 0x182633386088b8b 0x12f2207c667081d)) (q (w 0x19a42ec44bd8cce 0x184633486108bb3 0x16fa321c6690ca9 0x19a42fb45bf8cd2) (w 0x182e334860a8bef 0x17c22f4c6650bd1 0x199430e45f18cca 0x189e33286268c3b))) (q (q (w 0x187a2fcc6650bf1 0x197c004461f8cbe 0x82e32f820a8013 0x173a306c65f0c19) (w 0x19342ea45cf8c9a 0x178e32685e28bab 0x18a2310c64d0c41 0x193431f46298c9a)) (q (w 0x192632686488c7f 0x18b22e3c64d0b8d 0x185c2f2462d8c9a 0x17d630b85f48bcb) (w 0x18522e8c6170ba1 0x185c2e946158c2e 0x185e39b80168ba7 0x5a1d3c3a7002d)))) (q (q (q (w 0x1b2c00b4347868e 0x193e39a80168c9b 0x5a19ec33d002d 0xe8400b43498692) (w 0xeb61d680168743 0x5a328c6e1002d 0x1c9400b46558e5a 0x197e38780168cb7)) (q (w 0x5a332c73f002d 0x1ca400b46678e86 0x19ae39880168cd3 0x5a336c697002d) (w 0x541d840178df2 0x3e00783b0802b 0x18ba009c0130761 0x66425e43b18332))) (q (q (w 0xcbe192832e897b 0x1332317c1a310b1 0x1f2414b466f8346 0xb2c35f46978346) (w 0xa2414388068d97 0xa7c14c81a10dc3 0x4c00a873a8df3 0xd1a387c77b001e)) (q (w 0x1392392c1050202 0xbec18e472983a2 0x1cc616583228e5b 0x1eda39ac2cb0e59) (w 0x132c285821d077e 0xd241c647378992 0x1c9608081050e4a 0x7dc152830b0f95))))))) (q (q (q (q (q (q (w 0x1cfe0e884fb03f2 0xce23a1c1d109c5 0xcbe444832f0612 0xcd23e4c3050671) (w 0x6f40a8432f865e 0x101c40241bd8542 0x66c26547cb8812 0x2dc2b082a110b3)) (q (w 0x1f2a42dc4210836 0x1f8414c486580b6 0x70c0e2880690f7 0x222e1788330900f) (w 0x12d23eec4870fb9 0x64c0f344898912 0x17c432488d832a 0x11bc061811d083a))) (q (q (w 0x223e233841a90cb 0x224623384870969 0x1222449c4650fb1 0x3c408b448988ce) (w 0x12d244bc0bd112b 0x127c387489988ca 0xb4c10586129137 0x176e00485da913b)) (q (w 0x131c26481a506a1 0x1e561b58794913f 0x3c00980150cbd 0x20403780a69143) (w 0x228e2d685a68103 0x46a17ec2fd0b39 0x1b42452c05b01ea 0x229e0c981990992)))) (q (q (q (w 0x7b4266805f06a1 0x8dc11d859a9153 0xd0c19f841a9157 0x8dc11d859e915b) (w 0x65402185ba915f 0x2f4262811b03d2 0x107420d8061018e 0x182431f840707ee)) (q (w 0xf6428c86530cae 0x22b425c84b50772 0x131610e816f0a16 0x472458c0f51009) (w 0x10c0f448b3816e 0x182a45ac05b0236 0x1df445bc63b0912 0x22ee3e387889173))) (q (q (w 0x18408d80ef092a 0x22e61ec88b907ee 0x99c45bc8b707ed 0x12d41ec88b90e3e) (w 0x15d43be816f0972 0x22b426285cb069a 0x14643218604898b 0x8741dc88b984d6)) (q (w 0x18243298518917b 0x230602f81e8917f 0x87445fc50b117d 0x12ec29985989187) (w 0x86439b88c58ab6 0x181432e826b03fe 0x171430148c78c16 0x9426648c984d6))))) (q (q (q (q (w 0xfdc30486389197 0x233e10e8518919b 0x941a885c90c45 0x10fc21c48d1867e) (w 0x23562d585a291a7 0x132246bc0250239 0x16ac2d348d98a1e 0xad42fc85fa91b7)) (q (w 0x2376299859a8bf3 0x16c446fc3070b4d 0x434085866491c3 0x23962bd875091c7) (w 0x131626288e78aea 0x23a60ca819303d1 0x34231fc63f07ed 0x5bc25a45db8bb6))) (q (q (w 0x23b602284da91d7 0x23be11d82351105 0x23c602f80c70239 0x1f2a479c4bb0991) (w 0x22b420e8421069a 0x23de42f82a091eb 0x135a47cc5750db1 0x235a1efc3df07ca)) (q (w 0x2a42e443e580be 0x78c0d2811d0236 0x23ee2ba871e91af 0x23f617182e10d7d) (w 0xd42476c04311d9 0x22f445348ff876a 0x12ec26342018402 0x2406099815e914f)))) (q (q (q (w 0x2302465c1a51195 0x194c32c85bb11ae 0x235e47b88fa9183 0x1cf247bc0f10b7d) (w 0x15d43be49038aea 0x47405b88d6920b 0x22ee2ba88ba91af 0x13240ff83c1117d)) (q (w 0xf0426649078e6e 0x2e42394909877a 0x1704323890b817a 0x1c32486c6310c1a) (w 0x103a487c73d0b6a 0x2ae20a84550156 0x22e2207c0850429 0x12ec2994415843a))) (q (q (w 0x16642fc83db0ace 0x2a431b80ab0b3a 0x46c08e86030b0a 0x78c482826b1192) (w 0x2ae457828f0432 0x1974233861b11fd 0x16641ed8533118e 0x13342ad850f07ca)) (q (w 0x80405588f30992 0x12dc1db88af117a 0x3bc44088d68157 0x241a100c0610236) (w 0xbc43ee859d0ab6 0x66c0f481c10556 0x46c47480ef0402 0x12dc055806107ea)))))) (q (q (q (q (q (w 0x131424a88af02de 0x1fa100c90f0157 0x1064263407f8282 0xb8c3ec4141913e) (w 0xd1439e870d098e 0x119410080ab067e 0xf0446140ab898a 0xbd432e88dc8403)) (q (w 0x156c28787b70c16 0x17e648484c911e6 0x142c46786010cb1 0x144428685988c07) (w 0x119c23480d08c6f 0x227e2ad859881a3 0x180c10082f50fb9 0x23cc2ad88289173))) (q (q (w 0x20a631b88b90992 0xbd42ad86030991 0x20a41ed859f0b32 0x12ec0a04829876e) (w 0xbd42c2859b0a66 0x18c43db865d0c3a 0x11b447245338c16 0x17e40f1811d0a66)) (q (w 0x60422984910402 0x1b643be826104b6 0xbd42c2859c8a67 0x131c1ed889e8bf3) (w 0x10642fc86030f6e 0x4742bd87511122 0x12dc1db882903c6 0x15d43be86d90a66)))) (q (q (q (w 0x98412d8181098a 0x12542fc45338156 0xd141ca84c70c06 0x98429986c9067e) (w 0x272055c0ab04b6 0x19641f385d300fe 0xf0446788c3082a 0x16d4390407f88a6)) (q (w 0x3d42ed43958b56 0x11c6054846d08e2 0x2a423884931161 0x78c0d2811b023a) (w 0x114c2568905051e 0x80446588b08a67 0x2722e9c0a908a6 0x1fe03f84150042))) (q (q (w 0x1fa04ec41911a1 0xf9c04e84cd043a 0x46c08e80a90ba6 0x22542e4407f9212) (w 0xf9e229839d121a 0x1fc2edc05f0926 0x12b445a84ab120a 0x7a203fc5331212)) (q (w 0x242403f82350bb6 0x12b44828533116a 0x1e2203fc8f91206 0xe561ca871f0b62) (w 0x23ea256c8fd0541 0x8e40b045339176 0x207c29945db846e 0x119c473481f83c6))))) (q (q (q (q (w 0x243423688e69053 0x45c02f805b1052 0x191423948298236 0x2741a880b90c3a) (w 0x105426646458832 0xe4c1cc86450bb6 0x20a402f805b00c2 0x1056482811b022e)) (q (w 0x207c20a80ef0a65 0x1314055816f00fe 0x27203fc8f91206 0x80428784c7114a) (w 0x46c08e80a90ba6 0xdbc270409d88a6 0x105629b84f90157 0x272299c4bb11d9))) (q (q (w 0x6040f184c50926 0x143c0a0409d80fe 0x190c06888cf0c16 0xfdc31d85d90c36) (w 0x694133828f01a3 0x78c08d811d0152 0xac40af41418302 0x17042fd82f3063a)) (q (w 0xe6c1ee85d3914a 0x131404e84b70282 0x2a40d2826104b6 0x6040f1811b023a) (w 0x46c08e847100fe 0x131414781e3034a 0x241a04ec07f0302 0x242422983e70a1e)))) (q (q (q (w 0xd4446784cc8283 0x2f431d861b0c86 0x50425b80d107ee 0x17c08b8909116a) (w 0x192448540d18236 0x133446786571182 0x78406883990c8a 0x22d408d811700be)) (q (w 0x119c30540d19212 0x133426488ff0a1e 0x18ec30d8643119e 0x50425b890907ee) (w 0xdbc201838a8283 0x78e3bb868909f2 0x12dc1ee80f10ba5 0x9840a0839b0926))) (q (q (w 0x99c12d80d1116a 0x722068c28f0302 0x12ec0a0c6530bda 0x7a426684cb119e) (w 0x2424068805f07ca 0x604262809d116a 0x23e4481807f04b6 0x27628588d880ff)) (q (w 0x12da068c57b0e45 0x8e4480439b87ba 0xf9e2ba876a87cb 0x4c32a407f80fe) (w 0x188a238c00f002a 0x131645481c90bea 0x174e0d2805f03d9 0x171c16980b91129)))))))) (q (q (q (q (q (q (q (w 0x2e62e285ff0c1e 0x79c48488f30989 0x229405c819f0446 0xc8c19082ad111a) (w 0x10fc3d040b98ba6 0x176617b8320898b 0x24142ec80d10171 0x23dc2f740b9851e)) (q (w 0x106408b88b50392 0x88c0f384cd11e6 0xab4446889d033e 0xa3c482846f0ba6) (w 0x133627c838a81a3 0xbdc06845db8806 0x2e419183211206 0x66c0f640b980fe))) (q (q (w 0xc14180840e81a3 0x100c1418331014e 0x1dfc35f86870312 0x23f402b80610aea) (w 0x2dc06884ac881f 0x1fc47d840f023a 0x5bc473846f0172 0x3460ac81168173)) (q (w 0x18f2207c71b1141 0x23d41fb80bd0b82 0x17b6456805b00c2 0xee61da83b90b95) (w 0x1842e0863d07ed 0x8f40cf889c8b97 0xc840f681eb055a 0x1c7c2f688650646)))) (q (q (q (w 0x12d41dc83d90efa 0x223447888ad0972 0x186e2f881c88bdb 0x18f6285850f098d) (w 0x22ea2cdc5850b35 0x1e22321c11b01de 0x15d42f646458aea 0x239c05c807f051e)) (q (w 0x229444b85ca8bdb 0xf6424a88f10c86 0x22b425c84b50772 0x239c05c807f111a) (w 0xaaa03fc16f0bda 0x541a440b98382 0x1fe03f83e68b97 0x21604285250461))) (q (q (w 0x1fe03f84f107cd 0x138a2f6c53709c1 0x17fa321c4f90a6e 0x138a324c25b04c2) (w 0x169a32bc53b03aa 0x4c334481f8fae 0x20a63ad8015001e 0xdc4432c10d0875)) (q (w 0x5161dd8144911b 0x1c3a1ddc8cd096d 0x167a44ac47f08f2 0x1fc3cc489f85f6) (w 0x16c418185a680ff 0x9ec18185a48f33 0x14dc1e448a18b62 0x16c429b88a109f2))))) (q (q (q (q (w 0x22c62da87849153 0x22d627c836f071d 0x22e61fc83fd0e1d 0x1e2245dc3d90969) (w 0x23c42e048bd892a 0x18c2452c8a5112e 0x223a243c491090e 0x7641544407880e)) (q (w 0x9ec1388214911f 0x14542d187829183 0x235e1418682918f 0x172e1b583710b95) (w 0xf161e2835f0719 0xb61c7802d070d 0x220a46cc35f070d 0x43421b48dd8a56))) (q (q (w 0x97c2ec48e586e2 0x23de47783208bb3 0x6aa456c8ad0e45 0x12da0d5c0230bd2) (w 0x11c1b343df87be 0x22ee45d84b88bd3 0x23fe1ed83d709ad 0xbdc47b43df87be)) (q (w 0x240624f843491ef 0x241e1a780c70841 0x137e27084df09c5 0x1e92484c5b70b01) (w 0x5ec41e44498892 0xcbe183832e9217 0x228242ec85d10c1 0x147c2ac48618a6e)))) (q (q (q (w 0xaa4025812a9143 0x24460848438921f 0xcba489c5250b29 0x16b42d2432f8b5a) (w 0x21762da885c922b 0x10ea48bc5af0b01 0xc0c19a49198212 0x124097491b90c6)) (q (w 0xfcc1c5491d8252 0x16ec30c8352923f 0xb9617283309243 0xcc60ba848f096d) (w 0x155243ec25510f9 0x1440ec492387e6 0x249e12381d8924b 0xcfc1a180c9083d))) (q (q (w 0x24ae06081169253 0x11bc210492d82f2 0x1234485492f8186 0x3a41ac84229263) (w 0xdb61b684e09267 0x13c426549358a82 0x6de0db82a0926f 0xd1419f81a3126d)) (q (w 0x24de03d812a8543 0x10ea46cc02d11b1 0xc821f6c43907da 0x5d4190493984ce) (w 0x24f6028843a9277 0xe3a49fc27f0ab1 0x21c053494180f6 0x25161fc85569287)))))) (q (q (q (q (q (w 0xc724a3c17b0639 0xbc4155494982ea 0xd0c1a087fc9297 0x7da4a7c727129b) (w 0x1a4096495183a2 0x243a4aac10512a7 0x60c191490f820a 0x25660e084da92af)) (q (w 0xa8a4adc5730e79 0xa8436f495d860e 0x4ac2ba86f700f6 0xd0c20f80b70e7a) (w 0x11143918109067e 0x15a439e42a192b6 0x257e0e882a892b7 0x129a026c04d1231))) (q (q (w 0xdec09549618746 0x1cd60b4873486f7 0x1cf24b1c4450f41 0xa8439c49658ae2) (w 0x253c4b2872b12b6 0x256e15b831a8543 0x1bda4a7c43f129d 0xa8434a89291206)) (q (w 0xe22481c94f0e46 0xf341af494f80de 0x196a1e6c387005a 0x1d34009800f002a) (w 0x259e1b1880c92cb 0x7e23d3c26d0f4d 0x10aa0e6c1cd04de 0xbb43584969880a)))) (q (q (q (w 0x136c12081c685db 0x16d42ca496b89ae 0x3342e4496d85d2 0x54336496f817e) (w 0x25c6351800f0026 0xa624b9c7d70b49 0x3dc21446e18dc2 0xf5c1b44975880a)) (q (w 0x25e624781b492ef 0x57a4bdc62d0b11 0x200417d81330132 0x6142c485e10cea) (w 0xedc355862d0c1a 0x12d441e848907ae 0x10142b384270662 0x81c0cc8007032e))) (q (q (w 0x1e24786d50d92 0x66624e82fb0fcd 0x1eea103c0f710e9 0x5a408b4675821a) (w 0x73c08282a88d93 0x66607b81988dab 0xb0c0e780b3021d 0x5d439647bb854a)) (q (w 0x25f60b6872c8fcf 0x132243ec87d09c5 0x1254427497f8a2e 0x1e8c214484f88de) (w 0x2606030811c8f47 0x16924c1c04d0259 0x21dc41649858a6e 0x2152416c91b10c6))))) (q (q (q (q (w 0x14f44a2485582de 0x23e442286c490c7 0x1f6616287d890ef 0x246e09280ef12f1) (w 0x1ec092494580f6 0x13c42b886d092f3 0x64c0ca805703d2 0x1b644a286c31236)) (q (w 0x65643b868d0dae 0x58c0c380070d8d 0x64c0cb829a800f 0x2dc363c8f90d8a) (w 0x205c3558007032a 0x1b1420288770d1a 0x187c309400791f2 0x1a0cac2d106a6))) (q (q (w 0x2222003c6d90ad2 0xedc23946ab8a7e 0x25160b784b69237 0x1b324c3c3f3096d) (w 0x1e36c80070ae6 0x1b624c4c1810645 0x110c2c0498b8ad2 0x263e0848128931b)) (q (w 0xd6e1ad80730719 0x1e824c8c1030f41 0xd6c4c8864d020e 0xd6e00386cf06de) (w 0x193600381090d9d 0x15442ac83eb0455 0x13c41ad86d087d7 0x1b321adc98b0dae)))) (q (q (q (w 0xba43e64845908a 0x10fc422868c9327 0x1b1400386cf088a 0x4241f6400791f2) (w 0x1c32689368d9f 0x1b342b986d8908b 0x211436cc68d10ee 0x1b4a363c6c7016e)) (q (w 0x1b5c27484ef06b6 0x1b1c36180071316 0x1c326812a86b7 0xa6c05b88e900ae) (w 0x1b140cb86c70d86 0x1e36c819311f2 0x1a3443b85770d99 0x1c278835b0da2))) (q (q (w 0x262c36b86c70d86 0x64e1508694800f 0x12f20cbc3450761 0x24a40c942a1868a) (w 0xd6e2d58984868b 0x264a1d8c4451321 0x13ac44344bd8b6a 0x1a3627588828c9b)) (q (w 0x732299c4eb0a65 0x13ac47941cd89f6 0x5c60b885d88d2b 0x24e22ecc5b11059) (w 0x5e441e46c382fa 0x3ac00680ec8d8b 0x12941d484a881d7 0x12961d288a881db))))))) (q (q (q (q (q (q (w 0xdea1dcc3b70771 0xd41e2437b8212 0x13c43b143c5871a 0x11b41ce44a989de) (w 0x12ec40846c788ce 0x7a2368c4eb0d9b 0x2482369c1c500b6 0x9f42ac46d7800e)) (q (w 0x1d9c23846d98a4a 0x2046079842888e3 0x20b603381cf03ed 0x2012422c4f10de5) (w 0x6d421380f306c6 0x175c0674805800e 0x1d82067c0070b76 0x1e1a2ebc495091e))) (q (q (w 0x175c25a4877904a 0x23a603d81f89153 0x19ce0b581730ce5 0x132c26382210a31) (w 0xd644a748f98ac2 0x3dc24c84289243 0x24a631583688933 0x12d23c9c2870f25)) (q (w 0x1fa24a7c4b7076e 0x1c37c47e9800e 0x201e00388068df3 0x16ea39bc0070e6d) (w 0x1c00445bb800e 0x16fe00385be8013 0x17223e5c0070f95 0x1c2e045c9800e)))) (q (q (q (w 0x171e00385c68b83 0x18022ffc0070bfd 0x1c2fd4601800e 0x171600385c48bf7) (w 0x82a2fbc0070bed 0x1c47a420b800e 0x1ede00387b691eb 0x2322324c0070c91)) (q (w 0x1c44e48c9800e 0x229600388a4913b 0x2342486c0071219 0x1c30148d1800e) (w 0x1b8600386e08c07 0x7e2003c00712dd 0x262e033896f839e 0x264606980dd0e75))) (q (q (w 0x246c323c60d0c8d 0x264e22e84a69237 0x1eda4cac4f50155 0x253c132c8cd04ca) (w 0x2440af4997896e 0x266607e84288123 0x266e3aa81a30dc9 0x14624cec0070739)) (q (w 0x12ec36684c9077e 0x8942a9499f8346 0x16ec2e649a1845a 0xf92032c0650b9b) (w 0x171c2e085ff0bbe 0x126e24d859e87cb 0x159c47a845712f5 0x121423384b492f7))))) (q (q (q (q (w 0x2696246859e9347 0x153a319c5670c66 0xe724d3c52307fa 0x11e44b849a98b92) (w 0x62419b49ab88fe 0x26b628e85588313 0x24524d7c1a30535 0xac0f946ab8d56)) (q (w 0x5b441d491583f2 0x26ce07a85c09363 0x33a3f9c4450fe5 0x121431840cf8152) (w 0xb2c40d49b58916 0x39422584229037 0xa41c449b786b2 0x137a014c3590846))) (q (q (w 0x1bb24dcc51509ee 0x5343ad49bb84fe 0x145427e89bd8156 0x27060d185c2937f) (w 0x26ea4dfc9bf0dda 0x2340a549c389e2 0x4a430b80770166 0x1aec3fb891d025e)) (q (w 0x2dc06480cb0d46 0x1e0a0a5c3a50422 0x16543bf4211860e 0x26f248ec51308ca) (w 0x24744df876709ea 0xcac19485150296 0x15cc3bf414b864a 0x52c4dec74d09eb)))) (q (q (q (w 0x26fe2bb87668297 0x13a42a7837d09c1 0x1d9a1bec5130a2a 0x79c0cd81a3099e) (w 0x138c27081c106f2 0x1bb427c85130a2a 0x52c1be825904fe 0x15d43bf414b8656)) (q (w 0x52c1bec70506f3 0x18c431383688297 0x271e08482a8938b 0xebc1d584a3118d) (w 0x260e08389829393 0x15c40f681a308e1 0x41409680570efe 0xebc1d583a509de))) (q (q (w 0x1dc419482591376 0x272e1bc87050296 0x4ba4e6c1010551 0x2732058c12d0162) (w 0x272c30b827f03b2 0x185a4e5c14b0426 0x7624e6c101020a 0x4b4154804b03de)) (q (w 0x272c3bd8581139a 0x52c19583290426 0x394039812e83df 0x21b407781b50e9a) (w 0x4243c1875b093a 0xca40f7886d060e 0x1f741b2899c83df 0x11c41a689c9101a)))))) (q (q (q (q (q (w 0x1dfc2b8841b0f16 0xbc43998509029a 0xeac48e8405084a 0x13d43a683af074a) (w 0xca422288288653 0xcac1d783ab074a 0x1c140a58771064a 0x11c20a5c1ef06f2)) (q (w 0x16542b884651382 0x144c1d783ab074a 0xca603088d683df 0x1c1406481ef1375) (w 0xcac2b985750e9a 0xebc0a58971064a 0x52e3bf83a50756 0x4620f7c5b50efd))) (q (q (w 0x125425843258192 0x235e1a584208657 0x4b248ec0d70c2d 0x2494153499d8212) (w 0x52c1098925854a 0x394097421389a2 0x84e13f8212825f 0x26ee0f581c10549)) (q (w 0x26e610989b90ee1 0x210a494c5c91251 0x1dc2421c2ab06c2 0x25a24e5c21309f2) (w 0x1d6c2bb874d10de 0x145427083610156 0x270c19489ba92d3 0x964376896908e2)))) (q (q (q (w 0x84c3b889cb0296 0xebc4b889b90ef6 0xca613f83a50756 0x1e0a1d2c101054d) (w 0x10b4241849d0b52 0x16a606e812488e3 0x11c24b4c9cd054d 0x1d6c4e584e106c2)) (q (w 0x145415380ef0212 0xca410987710296 0x40c06b812a8297 0xca6178893a8427) (w 0x49c06e80d30691 0x5b44004471830a 0x1d0e28a874292e3 0x22fa48ec0e51239))) (q (q (w 0x3bc4a549b98e66 0x270e0ba83229377 0x1d9a07dc0fb0b91 0x5b419049cb8af2) (w 0x87c11184c882db 0x273e27589be939b 0xc601880350279 0x200a01ac0c91361)) (q (w 0xb24300413d84b2 0x1dc1c749d1858e 0xa1c144880693a7 0x52c09e871a93ab) (w 0x274e22289d293af 0xca24ecc1a103d9 0x52e0a5871b04b2 0x1dfa194c5cd00c5))))) (q (q (q (q (w 0x60425b45cd8b56 0x2776241897493b7 0x169202ac0551279 0x14540a5893d8b9a) (w 0xc8a0a5c9d70f06 0x32420e4295852a 0x277e3f3878293af 0x21ea4f0c5690efd)) (q (w 0x68c14b49e38192 0x16c428a884093cb 0x123421b875a9083 0x46c25b80ef0906) (w 0x1bb4341806102fe 0x141c1bf83850806 0x14542aa83f30aa2 0x1e0c1bfc14b0a26))) (q (q (w 0xe16351871b1082 0xe12420c1c10d19 0x194a1c2c71b03de 0x9840f649e78b8a) (w 0x32414f49e9833e 0x6941a784ca93d7 0x7141b2864c93db 0x45c05685c093df)) (q (w 0x224406488330c62 0x26f4399850911e2 0x1b4434a86d3077e 0x66403f87050346) (w 0x1d9c3b884bb07be 0x14542a984ff09f2 0x1e0c376814b0a26 0x1dfc1c281810b56)))) (q (q (q (w 0x26f635189e10ef6 0x10401083c31219 0x27c05081eb023a 0x114c248826700c2) (w 0x100c25c84b70d06 0x1ccc28489bd07e6 0x6042d587830dda 0x86351877f070a)) (q (w 0xfcc05587d30eb5 0x13a427785530ee2 0x52c28985150042 0x6042d587830dda) (w 0x27843bd877f070a 0xdfc46340218d46 0xfcc0c084b70906 0x144c28a80210aaa))) (q (q (w 0x8635183850296 0x1c1448685331395 0x1ccc28480c9018e 0x1d3423689e10ef6) (w 0x1dfc08d811d0ae6 0x27e28a80ab0ee2 0xd4c469841f0e99 0x2bc077896b0976)) (q (w 0x189c2e0811706ce 0x121c48685f10c3a 0x120c22987330a12 0x286246875b0922) (w 0x1d342bb88a70ecd 0x28423683bd0782 0x1dc404f805d00b2 0x1244246875b0156))))))))) (q (q (q (q (q (q (q (q (w 0x12e425b868308a6 0x141c2a983f30806 0x76c0a585130a2a 0x1dfc0c085ab0f06) (w 0x1c404841e8143 0x1c1423686c70f96 0x13ac4e789cb0e9a 0x1a0c02e80590ee2)) (q (w 0x1424201809f0156 0x154c4f0877b0e66 0x144c28a814b09d2 0x114c248848d0eb6) (w 0x154c1f984b9096e 0x1e0c0c080a109d2 0x52c28985150b56 0x141c2a8405d8efe))) (q (q (w 0x14541c2802100ba 0x86351814b0a26 0x172202ec2f50b35 0x165204fc0f301f2) (w 0xbd42ff40a1858a 0x212c3b3437f85f2 0x37435d85710596 0x5421c2c021016e)) (q (w 0xf841ce408d811a 0x12dc0c1868282a3 0x25e21e1c3f30806 0x156c26c445381be) (w 0x166e1ed87b6890f 0x1f7416488af129e 0x200c0ba83310b3e 0x14242fc82fb0fce)))) (q (q (q (w 0x1c143c1848d0e66 0x5ac25b462786f2 0x15543f783f30d76 0x144c28a877f0b6a) (w 0x1e0c24680210296 0x2722313c6270e36 0x189c2cb84250b9a 0x16a603885a88c4f)) (q (w 0x4aa351c0b903cd 0x277c38d484b81ca 0x27260c287f2937b 0xbc428a893d1379) (w 0x24f44a4871a927b 0x252608482a6927b 0x26f6313875b0042 0x26f24efc16b1079))) (q (q (w 0x111449b49f185e2 0x27ce05b8021126f 0x10ec3b383610c99 0x27843bd84450a02) (w 0x20f435d49f58042 0x27de0108163030e 0x1d9a4fcc4450251 0x20dc14b81a30ae2)) (q (w 0x26f418387830efe 0x1c1437689f1127a 0x84415349bd86f2 0x27d40fd4211906e) (w 0x7444b4877100e2 0x840a582a30382 0x4b44fb874c92d3 0x84222807b11a6))))) (q (q (q (q (w 0xeac4b48307094e 0x27cc14e819b075e 0x27c4313875b0422 0x24f44de83790e0a) (w 0x189c3ad80210212 0x60c3f986828423 0x223214ec02102c6 0x34c30b8021088a)) (q (w 0xde63768021070a 0x12ec34a83df1371 0x258c3b387710346 0x12d44a784670ae2) (w 0x189c3ad8021053a 0x13d43a6877f0592 0x27843bd837d0422 0x1dfc313875b06f2))) (q (q (w 0xdf410882cb0d76 0x1d6c01081090dda 0x185a1bcc71b0c4e 0x8406e80d30cea) (w 0xb2c35d86270eb6 0xfd43db43858e36 0x119c341877f82e2 0x12d425b894f030a)) (q (w 0x111403d829d024e 0xe1401087330a12 0xb1c16486270eb6 0x13d43a682cb0d76) (w 0xde438d837d0422 0x189c3ad80210212 0x27dc0f7833a853b 0xa7410882c50296)))) (q (q (q (w 0xde61f983888423 0x24441518307094d 0x8422083af0756 0xe1648e802086fb) (w 0xdec0b188990845 0x10ec02a83850252 0xa74010844106fa 0x189c3ad82110e9a)) (q (w 0x189c3ad80210212 0x1e0c2e688c680ab 0x15602a8483092a 0x205a108c1831271) (w 0xf0a14ec81b0aca 0x154c055875b091e 0x145437684ef0ee2 0x154274814b0a26))) (q (q (w 0x1d6a1bdc9e10ef6 0x1aec24780d3126e 0x60c14e84b70c2e 0x100c0fd86830372) (w 0x154c382807b07e6 0x1dc427587671396 0x144c28a87431316 0x15427480210296)) (q (w 0x6e61bd89e10ef6 0x15421bdc0cd0b81 0x52c289851503de 0x6e438d805509d2) (w 0x3bc24784288297 0x1d6a0dcc4050296 0x840a581b90212 0x1d3427889be8043)))))) (q (q (q (q (q (w 0x1544f0877b0042 0x52c3a186ec8297 0x843a689cf0ee2 0x15427489e10ef6) (w 0x15602280ce8043 0x64c20281b5084e 0x6c0d281ec8297 0x18841bf849a834b)) (q (w 0x6e619f83531012 0xa3415a82af0635 0xad615c845a83df 0x144410485fd0acd) (w 0x19341f085348413 0x233c34a81dd1106 0xae647786590cc6 0x1fa21bec4570acd))) (q (q (w 0xe1644181e7033e 0x109a1d5c44f0719 0x143c10443af92ee 0xf5c23386308413) (w 0x12dc213894f096a 0xee425c43c3880a 0xb8c176445b8d8e 0x157c15a828c85db)) (q (w 0x7b411a81c8851b 0x11c0f442b583d2 0x13d62478974808f 0x12e2284c33f0dad) (w 0x144e363841b076a 0x47228ac01f0dad 0x144c1ce45cd803e 0x68c165829e8a27)))) (q (q (q (w 0xb4410586128bfb 0x184e11185188417 0x69c14f4617853e 0x115c0a846278592) (w 0x5461bf859d0b3e 0x67c0f344578b8e 0x17cc0a886490392 0xae40f741518bf2)) (q (w 0x159c05685c70b92 0xb4c18d41ef8976 0x72410181fd047a 0xad4031826703ce) (w 0x18442fa85d10982 0x2b4312862b0ace 0x64c0f7892906d2 0x77444141ef808a))) (q (q (w 0xc6e46185350d2a 0x6f21b4c0211109 0x115a308c0df05c2 0x15d435344578b92) (w 0x13d435dc6910d07 0x12dc18b849a8ddb 0x96c3db83d707c2 0x70c3db47058bf2)) (q (w 0x186c2fd471b86c6 0xf8424d82f90c37 0x1c140f5871b138a 0x11447d85f913d2) (w 0x119c0da8405084e 0x1c1613087048e67 0x17444e6895700c5 0xd8c1c286c70e36))))) (q (q (q (q (w 0xe1623381930976 0x18c2e885cf02a1 0x12dc24d818305f2 0xe144e283d707c2) (w 0x11447d85f90e0a 0x119c0da8405084e 0x1392031c1930e66 0x70438d870109f2)) (q (w 0xd841de89e903d6 0x19e20a8c5f9084e 0xf5c25b81830bb6 0x15c1c289c50e02) (w 0x1bd42fc870502a2 0xef41a5819300c6 0x1014213804506c2 0x18e1a78467036a))) (q (q (w 0x18b44e286610635 0xf5c198415184b6 0xe160c981510637 0x7bc2c482b312b5) (w 0x7be18d81930c5a 0xef402288fb070a 0x119c0da8405084e 0xe16031834f08de)) (q (w 0x1dc20184cd0e01 0x99c0a886790f16 0xe1437a81ef06c2 0x64c1a786ed00c6) (w 0x1141de834b09ea 0x119c0da8405084e 0x23ec37a406388de 0x1c542b8871e82a3)))) (q (q (q (w 0x7b413383f683df 0x18e400f80270662 0xef40c986091012 0x7bc18d838588ce) (w 0x101421384f500c6 0x11407d86c680c7 0xf843e1849a899b 0x101421380ef099a)) (q (w 0x13360da84f50326 0x1afa2c4c1870c21 0x16262c485cf8aea 0x1aec2c487c70e15) (w 0x13d425f834f099a 0x11bc0da846501de 0x15e42c444cd80c6 0x1bfa2c4c46f08ca))) (q (q (w 0x162438485d18ae2 0x13d403184cd0d76 0x18c482870280c7 0x18e202841d083e) (w 0x1392266c5c90d8d 0xc1410a458983ae 0x176e01082a70602 0x184600d802303d9)) (q (w 0x1446288850f0acd 0x17ea31cc0ef0551 0xb2414f425d84ba 0xc4c41b4661833a) (w 0x9c14d829f03da 0x19841de8457003e 0x86c14f4457883e 0x161417e4705833a))))))) (q (q (q (q (q (q (w 0x1c1445785fa85fb 0xf842c1839c8e67 0x14523a1c59f0b3a 0xa7c0f68563139a) (w 0xbfc2fd819d0536 0xef417e87330e86 0x17242e0841d083e 0x6d42028427008a)) (q (w 0x185c31747338326 0xef436b86178346 0x172432c841d083e 0x6d42028427008a) (w 0x8442e474d8326 0xa6c144874c8eb7 0x101420f81a3069e 0x1c6c23582d08e9b))) (q (q (w 0x17142f8860f056a 0xa1c11a87050bf6 0xa6c14f81e903da 0x109c02281a1003e) (w 0x107420f83bd036a 0x17c415a446b880a 0x1c6e0f485fb0e36 0x167c3b3c153096d)) (q (w 0x13563c584d5119a 0x1d9e3a183d70ecd 0xad42f785f50c16 0xbf438d826309aa) (w 0x106c20388af08da 0x94011861103d2 0x64c4ef814b0036 0x101421380450c6e)))) (q (q (q (w 0xed41fb4407836a 0x101c03144d587ae 0x1e2c404440789ea 0x1614156859c8c23) (w 0x119c31b89c48b0b 0x6e40ca459d88da 0x18442c2859d07c2 0x67439982890532)) (q (w 0x109c02281930342 0x119c20f8817036a 0x101420e874d08da 0x11ac39941958c6e) (w 0x65414d828908ae 0x11431b8193083a 0x6560da8405084e 0x18dc23687670d8d))) (q (q (w 0x54c1da87428373 0x106c25a84b108af 0x64c0ca80070372 0x101421380450c6e) (w 0x65627a8407036a 0x1b5a203c4f30bd9 0xef40c981a10346 0xca40f6446b808a)) (q (w 0x171c2fd864902e2 0x13ce02281930b82 0x17541cc84590121 0x99c18983190e36) (w 0x7a40f682350c92 0xa7c14384f3003e 0x64c330846b0536 0x1a5a048c045077a))))) (q (q (q (q (w 0x844b944598c26 0x13ce01087d688d7 0x98c12e459d8556 0x8d419481e884bb) (w 0x64c2e085fb04ba 0x17b619482b48bab 0x184e17982f70bf5 0x8fe11e823f02bd)) (q (w 0x79c11c823702bd 0x17540f34239847e 0xc8a11fc193100e 0x57a166c261059a) (w 0xca4121824502ce 0x24a440381eb1106 0x17042fd83990262 0xef436b41678326))) (q (q (w 0x1df2121c41d083e 0xe663b282458ae2 0x18ca2eac5710e29 0x187c16383150542) (w 0xd4c14c84b70c32 0xa243c583d707c2 0x109c04883850006 0x11b423381b5080a)) (q (w 0x2762048c3990832 0x65a150c6d70a2a 0xacc28885670c22 0x18840ce861505a2) (w 0xd4c14c829b0c46 0x1c621c2c0030512 0x8d438d878112ba 0xa6c0f482870382)))) (q (q (q (w 0x145415081a10e0a 0x106404883850dae 0x11440b80ef0326 0x119c0da8405084e) (w 0x5d41e1409188da 0x2a406682a18b82 0x101421380450326 0x107c0da8399070b)) (q (w 0x722288c4050122 0xa4c09981e70472 0xadc0af4239850e 0x8e42b386350576) (w 0xa4c10186328473 0xca40f581ed0392 0x2411c815302e6 0x16fc2f785c10bbe))) (q (q (w 0xf8c0cb81930152 0x2a42e3878b07c2 0x54e0c98427008a 0xa1c149825d0bd9) (w 0x64c2df85ef0b82 0x57c0b9826a8473 0xaec15b81ff0406 0x181c11c85670c6a)) (q (w 0x2a42e381970b82 0x1e2c1f181530326 0x1c28883990d8e 0x119c048841f019a) (w 0x109c02288170326 0x12c2048c1b5080a 0x33436b8153876a 0x24420e841b0152)))))) (q (q (q (q (q (w 0x101421380450326 0x24627a8195036a 0x8c0f481c10c71 0x13d40da814b0036) (w 0x65e048806308de 0x1b5c0b583b50965 0x11401280a90326 0x106c21380250296)) (q (w 0x18c27a8405036a 0x152048c1970122 0x6d420d8427004a 0x185a012c193080a) (w 0xd3c14485c90cb2 0x107420f829b08da 0xa8202ac1a30326 0x6d42028427008a))) (q (q (w 0x116433741978326 0x1c32c846d0832 0x6d402280550326 0xad20ffc405084e) (w 0x1a8a101c1ed0572 0x206211cc72109e6 0x8435486c1030e 0x85c0e082390b3a)) (q (w 0x25dc04d899f102a 0x80c19481730966 0x196431581a301de 0x64c02285bf0bde) (w 0x1c40b8195072a 0x33405f81970326 0x109c0da804500aa 0x106c1a681a3013a)))) (q (q (q (w 0x24420284f503fe 0x1140a088ce80ab 0x232c0f484bb046a 0x6c01181a513da) (w 0x13d4236846f0296 0x6d402a80630122 0x51a04dc405084e 0x161c0b3807d139a)) (q (w 0xae414681310ace 0x25dc1ce83f70976 0x8240b584b307ae 0x190431580090b8e) (w 0x6540c980450b92 0x106c1a7814b069a 0x101421380910136 0x18c0da80a909ea))) (q (q (w 0xa1c324400980aa 0x10ac01f804680ab 0xc1c451404781fa 0xa7a03ec71500c7) (w 0x1992048c19d059e 0x237c37a409b820a 0x1c2c37a85ad0e16 0x4c60108302813b)) (q (w 0x1e5a0a0c0210429 0x8416e41478042 0x59e01082da8297 0x21a20cac02105ad) (w 0x8443541978042 0x7fe0108888834b 0x3a101c0210e7d 0x84009400f8042))))) (q (q (q (q (w 0x5601080148027 0x2302104c0210f31 0x842ec42158042 0x97601088608473) (w 0x2062135c021065d 0x842e5428d8042 0xa86010881e8527 0x1aaa15ac0210f4d)) (q (w 0x123c00440218042 0x3c00b400983b6 0x27604e8708856f 0x19aa15cc0150cc9) (w 0xaee00780150026 0xb5e00484f50d1d 0x1a4a16dc1c111b9 0x65216ec6f513ae))) (q (q (w 0x4c15b430384da 0x9d409842b7802a 0x1942194c3350676 0xce2197c00f002a) (w 0xb9c16c8131056a 0x1f2219ac5ad0652 0x1eac16c81ff056a 0xda43dd814087c7)) (q (w 0x13d6476896a88b3 0x46c2e4803f0855 0x60405e842b813e 0x141c1c54511880a) (w 0x3c00982b88a2b 0xb1c16485fe8573 0x167625d84ca8b0f 0x208434580cb0d21)))) (q (q (q (w 0x172e0a585948b7f 0x45a288c0c70a21 0x141c0fc416582ca 0x59c3e045d98502) (w 0x1eda2f6c30d09e6 0x9e40a045ef85e6 0xb1c4bd460784de 0x12ec2e082890532)) (q (w 0x1b72308c41f069e 0x6d230bc6f100c6 0x25d435d461f81de 0x27c2e6841e8c67) (w 0x1b1a04fc4050a22 0x27e04f84b707ae 0x1162172c27505c9 0xc1c199826d04ea))) (q (q (w 0x116630f836884eb 0x1a9c2d6827505ce 0x101416e89d7084a 0x9d216ec28f05ae) (w 0x1a9c34585ad05d2 0xb5c21289750d26 0x123c37682dd08de 0x12dc02b837885bb)) (q (w 0x201438b4379823a 0x10143ce84fd069e 0xe1c308879e89fb 0x1c3ed834b138a) (w 0xf0c1f983d70d8e 0x15f4212844f096e 0x109c1b083450822 0x5d42368467080a)))))))) (q (q (q (q (q (q (q (w 0x109c02282d70ffe 0x1bb416e81b5080a 0x27c4eb43c3891e 0xd1421383c30302) (w 0x101437682dd036a 0x5ec012409f891e 0x96202841d096a 0xc1c13f80210665)) (q (w 0x14521e1c6bf05bb 0xfcc1a5836100f6 0x243e386dc8a23 0x12d40b189788a2b) (w 0x128a2e6c14d016e 0x18d62d385a507e2 0x145231cc479081d 0x14560da80ef0b9a))) (q (q (w 0x1bc4356818704d5 0x61c172426b8dba 0xb9635f830706d2 0x16b419a81870785) (w 0x9ac0da80ef05ca 0x14940a3426b8012 0x187c1b482e58b56 0x11bc135871f0d62)) (q (w 0x123c04f851508ca 0x6d407785cc84d7 0xf5c32083f6866b 0x940c18007076a) (w 0x12d40a684b10836 0x101421380450326 0x1a543b54025836a 0x1e2c0cd81b3117e)))) (q (q (q (w 0x141c13c877503f6 0x64c1b482170406 0x24378807b0222 0x6d4236846701de) (w 0x123c1358025080a 0x220a101c09f0222 0xd6c29586e90172 0xb9437384f308d6)) (q (w 0x6d407785ab0ae2 0x9423786ad08ca 0x123c13580090222 0x165205cc203013e) (w 0x9e429281fb0452 0xda4114c5ab0a0e 0x1ec101846501de 0x123c1358025036a))) (q (q (w 0x27e05c809f0222 0xcca05cc25903e1 0x9e42a841f183fe 0xcba101c4fb0a6e) (w 0xc040a0426b8026 0x123c4ba86a8865f 0x15d438543c3813e 0x173623786c08a2b)) (q (w 0x145604f85150f11 0x10140c388170d81 0x1d6c3c446618e42 0x27c39085150cc2) (w 0x13ec39445158786 0x191604f86448cc3 0x6d41e181110709 0x145404f86450e16))))) (q (q (q (q (w 0x247c1984385891e 0x18443b685018a02 0xd843a083630c62 0x107c1de834b008a) (w 0xe14202841d08ce 0xf0c4af877700f6 0x6d40778405084e 0x123c28a86450e16)) (q (w 0x27e04f80090de6 0x2436d85750de1 0xf0e24e809e870b 0x18ca28ac19b12fd) (w 0x19aa308c09f091a 0x11bc2e746338cc2 0xcba322c187066a 0x19141c2432f860a))) (q (q (w 0x173a322c3c30c22 0x6d423780ef08a6 0x18441e18645066a 0x11bc19a4453870a) (w 0x114e22981508c8b 0x1bd40c386450d5d 0x19143ad86f48c8b 0xf0c38483850c22)) (q (w 0x31c2e4445388a6 0x6dc1f34611817a 0x2640dbc31f058a 0xfdc2ad815f0996) (w 0x18ec42b82fb0266 0xf5c363860b0bca 0x10640b18023096e 0x11b42338979019e)))) (q (q (q (w 0x17e40548931004a 0x109c022834101de 0x114c1e181b5080a 0x8e1c28111013e) (w 0x265c012c9cd063d 0x12ec2cf852f0fd2 0x14bc4cb81b68133 0x271417d859f0132)) (q (w 0x25e40b184b707ae 0x53420f83bd08ce 0xd0407785f90046 0x6d42028427008a) (w 0xe1404f84530786 0x37c49885ce8047 0x8e04f84530046 0x114c01181990d05))) (q (q (w 0x2642e84023813e 0x259c236846705f6 0x257c092870102c6 0x2436d86f700f6) (w 0x107c05b80ef0bf2 0x101404f841b036a 0x8c22983c30e12 0x2a60cc86908133)) (q (w 0x27c22980230132 0x1b6c20c83348133 0xd3c07d40cf8012 0x1c041b186c7008a) (w 0x1bdc0da80ef12be 0x101421380cf029a 0xf0c04c80090db6 0x140437f40cf8046)))))) (q (q (q (q (q (w 0xd2c1b0807b019e 0x1b6c2298405084e 0xf0c04c80230012 0x8c04f84530152) (w 0x1142e481b88047 0x107c21380bf019a 0x27c2028345036a 0x7ca04cc3c30046)) (q (w 0x167a054c915037e 0x3ee1bf80cf8fd2 0x18b407d82c90fcd 0x215a07dc3bd067e) (w 0xd8c07d41258b06 0xa6418a84b681f7 0xf842cc859f0abe 0x49407d89c507ae))) (q (q (w 0xef420c833f0bf2 0x61c3ad40fb808a 0x100c0b9867a824b 0x144428384b70716) (w 0x6de03d83610696 0xcc35f80d30cc9 0x12dc0b189790eb6 0x7ec4c5838b07e6)) (q (w 0x6dc03d827f0a0e 0x101440b83610696 0x6d421380fb01de 0xf0c011809f080a) (w 0x3ec21341b78132 0x19ea0dcc1b5080a 0xde41d5817f00f2 0x1094208869309fa)))) (q (q (q (w 0xd8419f834b0afa 0x6d42028427008a 0xf340b18986862b 0x25b4283875b0a3a) (w 0x119407b86a70d16 0xd84233846f062a 0x6e40da8405084e 0x15f4212844f013e)) (q (w 0x10641de81b70822 0x2401183c30132 0x12c40b984d4836f 0x1140038641096a) (w 0x6d40a6841b084e 0x6dc4eb81930786 0x6b20a6c4050046 0x1b720d6c299043e))) (q (q (w 0x26437880fb024a 0x6d421382d7013e 0x101440b86ad0786 0x266004814d0046) (w 0x12d4258800708ad 0x27c04c841b083a 0x109c02286df0046 0x240a681b5080a)) (q (w 0x13643b740238786 0x143c28681c103a2 0x1bac0da80ef0552 0x2624780090046) (w 0x61c3d58303032d 0x2663d687068047 0x1afa04fc49d13bd 0x1e42ec40fb9262))))) (q (q (q (q (w 0x1c40338664829b 0x1abc17486f480cf 0x147c1ab84ce832f 0x6e622e8480836f) (w 0xe3416bc361084d 0xe441f483768607 0x9c43d4315871a 0xd601a86a6863f)) (q (w 0x107a19ac3ef0711 0xebc25843578982 0xde640b86bc86ef 0xca21c2c3fd0ab1) (w 0xce2194c187032a 0x61c194830904da 0xd941b189a884db 0xca62da871c8613))) (q (q (w 0x17fa1b1c5250281 0xb2416385c702e2 0x61434287e701fa 0x1e1c49886bd0e72) (w 0xd964bc80cd017e 0xf8a1d5c01d053d 0x87c10543af908e 0xf0e1978332843f)) (q (w 0x18e21e6c27f0a4a 0x11343d243e788fe 0x16941f885a687d3 0xfde0bf882687df) (w 0x260220cc0c9107d 0xb1414f417f82fe 0xa9441189248837 0x24604886f888a7)))) (q (q (q (w 0x18ba0b2c0c302c9 0x4c222bc29f0fb2 0x14e42a741318a4a 0x11e42c8870f1172) (w 0x101409283788983 0x15a400484cf8d4a 0x13f62ba870689ab 0x13562b4800909aa)) (q (w 0x1542267c569099d 0x97429b835b0262 0x15a426784fc8263 0x13f62b8869c899f) (w 0x1f92280c68f09e2 0xa9419787d307e6 0x13a43ad816303a2 0x1354267869f0a02))) (q (q (w 0x140409886a88a03 0x140626a84e90d3e 0x10741bb80070c55 0x151c2704377880a) (w 0xbc40b183370a23 0xf841eb849b096e 0x11b42338595138a 0xd84022837708ca)) (q (w 0x1014246880b036a 0x1adc29d87de866f 0x13a435684f103fe 0x64c19b449b85d2) (w 0x126a19bc4d509d2 0xcdc16c8215102e 0xcde26784d5080a 0x9fc24dc1d111d1))))))) (q (q (q (q (q (q (w 0x151e15a81f88a3f 0x1354274851f066d 0x205c35c43378a02 0x160e2b884a88afb) (w 0x8c2be45918dd2 0x135420283370b22 0x1db219bc501099e 0x15c409885cf908a)) (q (w 0x13a428f45d189d2 0x9b42be451f8ba2 0x147c3bb85830dd2 0x13542028501066e) (w 0x13c434e426d899e 0x1bfc27886da866f 0x15c428fc5750a03 0x15f613684cf09aa))) (q (q (w 0x15d413f849b0d21 0x15f413684d509d2 0x126c2ba87008937 0x17442c8426d84da) (w 0xe9619783a48937 0x1d92136c5b504d9 0x15f627884d58ae2 0x1bac03d81d10fd9)) (q (w 0x243b786a10afa 0x9b613685690ef2 0x1ada2bec5710dcd 0x58c24e8571107a) (w 0xcee13f87ef0676 0xccc2b883070ed9 0x13f42be833b04fe 0x2427784eb0b6a)))) (q (q (q (w 0x1a2a19dc26d099e 0x94c2a844fd9072 0x7fc28e85478a8e 0x1ab435b82b500f6) (w 0x13f441c82e905b2 0x13bc274833b05d2 0x9b4267800909d6 0x7fc15a854689fb)) (q (w 0x1a4436d879100f6 0xcec17182d909fa 0x2427584ef09d2 0x9b62da826d099e) (w 0x224c317433b840e 0x277403144cf883a 0x15a4136833b0f0e 0xd1414482428677))) (q (q (w 0x76c103849a8487 0xb0a24dc00909de 0x4c438544fd88c2 0x3241d741318e02) (w 0x2427484eb0262 0x9d42b8876c8263 0x15d408884250262 0x126c30b86f28263)) (q (w 0xcec10389750906 0x81c098427584da 0x4c613a826d0676 0x1ab2054c1cb0151) (w 0x9d620286db102e 0x2427485710151 0xb9c0ff8275056a 0x126c17182e905b2))))) (q (q (q (q (w 0x16d4136833b0262 0x4c627885d48153 0x1ac425a8465029d 0x1274160881702e6) (w 0x6fc0178033054a 0x176413c86070cf6 0x1c5c0e8895103f2 0x13a420284bf09d6)) (q (w 0xbe03d86f50012 0x4c434986dd0baa 0x2a42b4871d0012 0x6d44dd88368067) (w 0x12343ed84c31066 0x1c740a7c0c90012 0x1c5c42685690152 0x2409886f509d6))) (q (q (w 0xcc05485690e3a 0xa92019c0a90baa 0x21340fc8607057a 0x1b74274869300f6) (w 0x13ac38b80330262 0x2a42b4871d0012 0x53e426814e8067 0x1bd427587170066)) (q (w 0x15a438e80090262 0x205c35840338152 0x2a401985d4837f 0x1c5c27585d48067) (w 0x11ac292820284db 0x1b7427587170a6e 0x2401987210262 0x7bc05485690e3a)))) (q (q (q (w 0x1a4a019c5750152 0x2427886dd005e 0x13c40a7402f8e3a 0x4c600484eb0e2e) (w 0x1ec0e6814b037d 0x1c5c0988693005e 0x13c427586dd072a 0x15a438e8009080a)) (q (w 0x175405486f50066 0x11aa017c5750152 0x68c4f540338a4a 0x4c64d8802e8153) (w 0x11ac29282270aa1 0xdfc190414f8a6e 0x107c1a785c70c92 0xb2416380f901e6))) (q (q (w 0x3240548181022e 0x6fe39c8779080a 0x3f42e386491005 0x3343f38875058e) (w 0xcc2ca41cd817e 0x24d44d3870f08ba 0x16ac43c8537029e 0x53e09c84628067)) (q (w 0x53a0f7c53906d9 0x1654292814101da 0x1af43e684c10e1e 0x1e1c01784251262) (w 0x13e432b81ef0ad2 0x21f412385508407 0x24c435e814b0a76 0x13e401782030b26)))))) (q (q (q (q (w 0x250a101c5690f0e 0x99c3428077030a 0x203a123c54b1006 0x13c1428077030a) (w 0x1c3c12384e30aa6 0xc440a0814f1172 0x614040427583de 0x99c09b8685075a)) (q (w 0x152c12388030e1e 0xb5c27040818a92 0xaac0eb8081048f 0x21d40778275041e) (w 0x1014212865701da 0x1af424681ef0622 0x1e1c0df86a51262 0x80c2c6858b0ed2))) (q (q (w 0x13e42b487b90066 0x15142354033805e 0x3b620284ce8103 0x52c177853f08d5) (w 0x7be27688f2837f 0x80e38384190d49 0x3b62d584ed01d9 0xe2c1ce84511171)) (q (w 0xd84265834b069a 0x1de4202878b084e 0x223a107c4bb0e72 0x1c107806910fe) (w 0x68c39c80ef01fa 0x1dcc24780ed09da 0x123c0da85ab0ed2 0x13cc10b899e841f)))) (q (q (q (w 0x9d62d584ed0c6a 0x16ac2ca82e50101 0x20423c82748103 0x3bc07e80070cb2) (w 0x32c35e8739084a 0x80c076820f036a 0x1da401987730e0e 0xa7a040c569091e)) (q (w 0xb140df86bd0196 0x1c1c3b481a30102 0x15a43c385ab0ad2 0x3b6144829a8103) (w 0xd3c16482c7047e 0x13b425d81a30996 0x171c324881481fb 0xb1c07c80f3100e))) (q (w 0x60405481170592 0x12ec0d184cb069e 0x11407e40a989da 0x1f9c01784051016) (w 0x12340da802f0152 0x1ce43bc802f039a 0x1dcc3b487070102 0xce2b880330ad2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,810728206269186100),(16,1148557006153957565),(17,1153027618821611673),(18,257522057164158973076612423712),(20,8117540287063663362181),(22,1044953874766020741),(23,139094060081216),(24,66498963746517840032841861),(25,76471199675162544673824809),(26,9297843608127434924085),(35,3837314625581896466439),(38,972895727280791687),(39,13825794191),(41,1630343),(42,122105418783584289330438185),(46,69826370871355),(49,140204712902849),(50,19948751844240868136501252),(51,1135000025098764425),(54,7674552683927042113669),(62,9408979013656820613184),(63,1026920226614485017),(66,76471494859125663271723153),(70,4462635249165255850931743397904516),(72,2150098844208105591414070947512326),(76,12080578612),(77,1134991228871524484),(78,999898081778991156),(79,69824827531293),(80,1153060608667254845),(85,130857454854359),(88,972865490711109768),(92,761199607497687089),(103,2576121063724932449364843182899244),(104,427876601364160532),(115,846776247090651269),(117,954862087519273109),(118,29139474219027),(125,9297861644516311343169),(146,139101174210713),(151,7969952794534355206277),(152,1139458540185002004),(155,999920078253432979),(158,11879309377),(160,12483674284),(162,27808282570471177405546516),(163,77380661434354321914568854),(165,139100905914525),(166,11342758033),(167,999920078253678749),(168,12885426228),(169,51683221151813),(178,46731190542358),(179,103915996954781),(182,35738289045529),(184,4362461201),(191,22541666254865),(196,77378373754336014173970577),(201,548888),(202,106115557081245),(203,9334903780586948034588),(204,69824827367449),(210,140750441848992),(213,14646949005897947717653),(214,722987208043732520057752944644),(218,51682885672982),(219,127558718431396),(220,1004424227167240348),(222,564567155771003225575670390932),(223,1153061709319479453),(227,1324083581899038726),(228,1324114368627269638),(241,76774722528260949912895504),(247,486445391383175204),(248,9445872482560639369390),(255,139101174472878),(256,4021809092317285990449),(259,69824827531289),(260,140202632290476),(261,32038895677780574146494492),(264,35738288988177),(265,7969961830870668173448),(266,12953534641),(271,32038895677780574146437148),(276,9408979009255486333064),(277,1144045712428351662),(284,140200686035104),(289,247613700556247612757293187076),(290,1876075),(291,8781695141199198478418),(302,140203236270257),(306,17614096561584327188230061121174118446),(309,981897982156013608),(310,9335088434772565631040),(326,140750441676957),(329,981902929958592644),(330,2398315446753254703125),(334,46733606690845),(336,140754602934444),(347,981897982156111924),(348,138553096519884),(349,1035947774888738918),(351,5839044633),(358,292758717542432797),(365,1076452127142633573),(366,1153061709319512233),(370,9408979009255486234774),(373,17249017982),(374,1139514621720789020),(382,8523595835),(385,70125667413868634723508306),(388,2150190460839210870385628521054212),(391,118761685827731),(394,70126184012817578937352326),(397,47834057990209),(399,3136216737647807332357),(402,382835107062530056),(404,1157564209099112512),(405,8523579472),(407,12953575596),(408,5839126593),(410,7969930302377627345032),(411,8412399911282416099352),(414,80273342496835),(418,5704802357),(419,108311694327940),(420,109411205955716),(424,1459212463857246212),(425,1459221259950268420),(427,3726688205987186515988),(429,140204712976574),(431,1026937276964839556),(433,139104127238318),(434,190088020091609138712205246765564292822044925543768085),(435,1468220762757849094),(436,17114169494),(443,252568181165571289328839467014),(444,9150287688078209990709),(445,119989023840511190087385094),(446,441403896880578610),(450,1153051262549860528),(458,17248010304),(460,876644),(461,51682348367887),(462,15053020595190753755202),(464,112709740839044),(466,106114416058515),(467,113809252466820),(469,270245116042616837),(470,120406322233476),(472,127008022667411),(476,468429892288651341),(477,262471701406026817888745422864),(481,1153027620096835756),(482,70126110225840184721842312),(484,1153052362061488304),(486,9445872506750096605353),(489,8707854109071897624645),(495,468430992672677920),(497,1153060605781156000),(498,9683496604854182252543147880195922846789358632964),(499,9335047910077265846336),(500,17181909145),(501,77380624464302782478155950),(502,118761685901462),(503,140754602811582),(507,22541666271249),(515,140203236565190),(519,981897982156210240),(522,17114652887),(525,103907405889556),(533,1012661249297580966309670305796),(548,17181909205),(553,9445768899769209946280),(555,5192923322689463487414233655967764),(556,1148512469288411221),(557,8275485593014007968720859458715680),(565,140754603065516),(568,534850246823776878918754173062),(579,554003234286264358),(580,6107602976),(588,50033618206745),(594,140203236368577),(596,1035953266741813289),(598,869294244891885596),(606,139101979811997),(610,127008023158934),(614,262471398990104467993576652804),(618,16979419236),(623,136905171468519),(633,17114325164),(634,88859885128367218314510359),(638,1004423126179086523),(640,8412526037911579992116),(644,3689691126247949647876),(648,1067480670539399345),(649,1010191111911886876312072634400),(650,1067443828376248418),(652,200118431744044),(653,1639370194458083372),(655,9335079414379171356724),(660,1135037413527748780),(665,544992186538844167),(666,1648386740299874350),(673,136903627292807),(695,2039860),(706,69825297096763),(707,14905446628856040955950),(708,127558852591751),(717,2251609936497483573855380341899308),(718,468430992873914404),(724,6235720159176139391109),(733,1751936540138848260),(734,46734747344916),(735,810733705034899477),(736,1787965337157812228),(737,414377898519330836),(738,1751958533056086060),(739,1823994134176776196),(740,1842008532686258180),(741,9445872506202152616093),(742,1144000075715551317),(743,9371972902526926135401),(745,3837377657284981891077),(747,17047404639),(749,12953419926),(750,3252503),(753,3318043),(754,3350811),(756,1468220762757849127),(758,9408699764637844086932),(759,2150158270771006118245676999884844),(760,3252519),(762,3350823),(763,1769972931565568044),(764,69825297129531),(765,1783483730447679532),(766,3726535066004918345748),(767,1819512527466643500),(768,1842030525603495980),(769,4021732513529488326700),(771,12483698857),(772,14352044320389790793794),(773,14499618272979467206722),(774,14794766178158820032578),(776,15089819494548301324294),(777,1783483730917580844),(778,3350845),(781,32040297616812779986280454),(782,3252549),(783,83019436843093),(784,3318085),(787,454899300049461268),(788,3318087),(790,14942340130748496445506),(791,3984965149811403989012),(792,14610298737421724516418),(793,7305671841799350550630),(794,1153061706970874046),(795,8523702366),(798,58830852235332),(799,1824002384541089808),(801,17114652838),(803,12876304794493026664514),(804,14905446628855839596585),(806,544992186539229222),(807,80273342496875),(808,756685010740740136),(810,1026900988382969956),(811,15571148975),(813,954843394345042004),(815,864771401797632064),(818,138548264091780),(819,1143994578694602878),(820,963850593599782998),(821,1035908187637710950),(822,684627416702812184),(825,10470162465),(826,14429790343),(838,544996034964398118),(842,544994935452770340),(843,3837377668281373466665),(865,292768063391211537),(866,51682750996505),(867,15053020596840490975298),(868,292749920375586836),(869,1134992872366907445),(870,3837386693623106936873),(871,118761685901465),(872,4464575992129231691817),(873,3837386660635610390535),(874,11342651527),(876,9445872504002324045969),(880,2150098844208105591415719610859524),(903,1117012568181407864),(914,8560262111843518054532),(916,127558852591785),(918,69823350931488),(920,292763116058705949),(922,69823350874141),(923,17282012711237326575327518455906025508),(925,1116972980930379896),(941,16980123808),(959,2150158271677700482956648545353745),(966,382835107532316694),(967,69825297276990),(969,382838957635182617),(970,140202229817551),(973,495453140528439366),(976,127008090284182),(977,572017632124526614),(980,990910679573176468),(983,139104864895060),(984,16979525716),(985,139100301197364),(986,16979230772),(987,262470492037476332793191841836),(990,1153027620231151785),(991,118210855846020),(993,1228863),(994,1153052358101770376),(995,17114341526),(997,262468981064678267941168398340),(998,1153060606586618013),(999,119307280253014),(1000,972894631258988691),(1002,104465350074518),(1005,47834460618772),(1006,8523571262),(1008,46733808001044),(1009,1044930232648499336),(1010,9445872504002324045993),(1011,8523358268),(1012,314470321470415540720478142508),(1013,1044941227764793480),(1014,106114214838408),(1015,9445872482559699689625),(1016,972894631258988692),(1018,972865490711134353),(1019,972865490979594373),(1020,1044953875101622408),(1021,45633759518740),(1022,5839142982),(1024,69823350833184),(1025,8523358256),(1027,2150190453584585897409895756611588),(1028,262473514794756239832709087236),(1029,69824827506758),(1030,69824827531334),(1032,423386199231766547),(1033,8523481120),(1034,3837377660034230853670),(1035,46734747541533),(1038,5838675976),(1040,810733700538114069),(1042,8523579424),(1044,981902380337037398),(1045,83015275585556),(1046,1044928033289609351),(1047,9445804952208547750093),(1048,382843355278901268),(1049,382835108740366361),(1050,105563585519641),(1051,69825297104947),(1053,47830903496724),(1054,51682751021085),(1055,5838675988),(1056,752167665607172197),(1057,896320790592208983),(1060,238708374114467845),(1061,7969952790685863182469),(1062,1040437078246555688),(1063,8523522077),(1064,6174728257),(1065,292766963879641105),(1066,6174728217),(1068,743151119899574340),(1069,56826191711672146827321412),(1071,106115557138606),(1073,1153061707910340784),(1074,118761685827719),(1075,752161617890566242),(1078,972865490711134341),(1079,1556503),(1080,17114341542),(1081,127558851878983),(1082,69824827531286),(1083,1144050652847767584),(1084,140754603008222),(1085,382843355748802580),(1087,17181958319),(1088,1433750),(1091,468430992873930790),(1093,869298093987987519),(1094,14497276039),(1096,69825095966752),(1098,9335169515514481582200),(1099,46731391868947),(1101,77078171589914098054824056),(1102,32038784983802034472189980),(1103,69826371108929),(1104,9445777926760882086064),(1106,14647097636780345917465),(1107,486445941273698372),(1108,139652338778144),(1109,69827176046639),(1110,14227832899),(1111,69825296998447),(1112,141303888748664),(1113,81915763957768),(1114,1040450275608494216),(1115,262468980990891291646330404880),(1117,6174662688),(1118,17047715935),(1119,4021795574921199894572),(1122,110621398422651286210592814),(1124,32038895664264827462058000),(1126,32039854998555396720312336),(1128,3099395315889445421062),(1129,122060220833942),(1130,140204713033950),(1131,108308070047764),(1132,70126110225840185393381574),(1133,140204712902846),(1135,140754602934465),(1136,17114579137),(1137,138552894742660),(1138,122060287959175),(1139,1482836),(1141,6308986905),(1143,468430992873758767),(1144,382828510462550021),(1146,262473817100029646078455365636),(1147,3837386693622905561120),(1148,13429698115552707969092),(1150,106115557138460),(1151,468430992672694351),(1152,1148538315999994054),(1153,1777731),(1154,1482859),(1155,454914145603756037),(1156,136904768684225),(1157,51682751291421),(1158,17614157431096058850378155918396276740),(1159,118757524668551),(1160,122060287959193),(1161,1153060607593250989),(1163,140204444549336),(1164,118761685827737),(1165,2150165702038314504837535380291612),(1168,7969952820925654245509),(1169,1153052362329686097),(1171,1035925232349929606),(1172,30830486412040401280090116),(1173,238708374383042582),(1174,29139004497942),(1175,46733807820825),(1176,572004987136647197),(1177,990910679572783237),(1179,968366838886088852),(1181,4362584112),(1183,9445795942808658911401),(1184,8560262142083242205337),(1186,6308888601),(1187,35738289143837),(1188,14429962393),(1189,11141300287),(1190,712771),(1191,6308864032),(1193,972865490711134343),(1194,118757994471559),(1196,752158319288533062),(1199,15503532182),(1200,139652943691981),(1201,127008022667414),(1202,981901280825409620),(1205,88859885128367218314510342),(1206,1139540462862344349),(1207,1044931881915711623),(1208,69823350833177),(1210,51682885672985),(1212,761196308224721044),(1214,69823350931481),(1217,972895727750684807),(1218,140754603008190),(1219,14026522656),(1220,35738154827801),(1221,1044931881915850887),(1222,140754200363223),(1223,972895727750684820),(1224,9150292209824074612856),(1225,139652943814862),(1226,130857387729111),(1228,51682885648391),(1229,8412679160296561352741),(1230,972895727750684808),(1232,1071984268623061157),(1233,50033618231328),(1234,69826371051582),(1235,1153060608801571021),(1237,9335047910074916995096),(1238,9445872504003733618864),(1239,454892702778335252),(1241,14647012045846229434372),(1242,14610298740171107565634),(1243,120960574496901),(1248,3726656680787848798228),(1249,4362567728),(1250,262474119257666047147430658054),(1251,14429765785),(1252,7932807100959311429777),(1254,468429893160902701),(1256,15089914069593136472110),(1257,8560257638483614703761),(1258,2150190453584401461496005454520324),(1261,51682415747097),(1263,6308929565),(1265,382843355748802585),(1266,454896551270432809),(1267,1643872141999194156),(1271,4464575992130506661895),(1276,968361891083763860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715010,get4 s2715010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce01985690ddd 0x186030817d0239 0x1eda040c05b0235 0x127c21e40a9850e) (w 0x5f6220891081fb 0x1b320dbc4ff036d 0x110410941cd89da 0x83e1a187ca8407)) (q (w 0x1262109c21d0c05 0xd04494423f8816 0x6fe2d581be84eb 0x2712142c33f1011) (w 0xd0418442b58682 0xb662da83cc85af 0x1a92171c4ed1029 0x1dca098c5690262))) (q (q (w 0x21d4077895f019e 0xb244d182fb0e72 0x12d423687e7058e 0x1c1c3c3849d02ea) (w 0x33e0198569005e 0x1f14114853d1129 0x13f431a42298b56 0x8a427982a10282)) (q (w 0x8a62d581bf10fe 0x1014212807b06f2 0xcc09885690e0e 0xa6a067c575019e) (w 0x21cc2cf41318342 0xce2ba80328613 0x8a219dc0570715 0x1af4019842500f6)))) (q (q (q (w 0x33c06486a50196 0x3bc1b242298ad2 0x3243528779016e 0xbc114878710ea) (w 0x15a406787070066 0x98444e40338aea 0x1b9c27586e8819f 0xcdc34742298952)) (q (w 0xd0e279835a866f 0xc6e202831b1015 0xddc23684670569 0xd3e2028429008a) (w 0x1014246880b0636 0x202c269889e8637 0xd960048405091a 0x91a1b6c483048d))) (q (q (w 0x120c29b84e9080a 0x2411485ab10f2 0xc6c28f42478066 0x123440586370682) (w 0x2411484d1080a 0x91c2e78033005e 0x91e2b880330012 0x109a18dc3b50a11)) (q (w 0xc2617d849d0612 0xcc421383d7069d 0x1e043a0870b0bae 0x21e21a0c405084a) (w 0xd042d5853706da 0x24274802f080a 0x1dda1a0c03309a2 0x1c021a7c76d09d6))))) (q (q (q (q (w 0xad21b6c6ff09d6 0x109c4cc894f07ae 0x123c0ba83310912 0x2420284eb0ede) (w 0x3bc3f28368856b 0x123c198842907e6 0x16ac12384e9080a 0xbc0048341069e)) (q (w 0xd8427242478066 0x101418443419016 0x91c184c00909d2 0x1d8a1a7c033005e) (w 0x91c1a782b506ca 0x1f8a017c033005e 0x15c4017403380f6 0x68c22b402f8aea))) (q (q (w 0xa7c0d486e0848f 0xf40e442b58c4e 0xdde18383ee869f 0x1a621bcc2c70c91) (w 0x20fc1bfc02f0ae6 0xed6278862e875f 0x1562124c2490281 0x13221e6c27f05b2)) (q (w 0x210c27343ef8426 0x1e3c2cc82f10a56 0xd0624683410aba 0x69e14f81a70dc1) (w 0xa6220cc01f0995 0x8641914457850e 0xd0224cc2c9053e 0xfc13a449b83a2)))) (q (q (q (w 0x44c21687a307c2 0x207424680bb018a 0x20213ac3af09a2 0x9d43da408181f2) (w 0xa540f64275805e 0xc7417a8648852b 0x6fc3e642f58646 0xac401c83e487c3)) (q (w 0x1c4418e83210236 0x5740b0823f042e 0x13cc18380f702de 0xd6c43c82f10906) (w 0x1c8c3a587530b56 0x30413a802f0ae6 0x5761d780bb018a 0x5861cf83a30945))) (q (q (w 0x5760ae802f0f65 0x125c13ac40b0851 0x5760ae837e8563 0x23421bfc10112bd) (w 0x821d7c29f0512 0x68c34a43e5860e 0x10a603d87ec8817 0x25b224bc561084d)) (q (w 0x8ac2aa449d85b2 0x128e0c5875a8457 0x12fe17c825b0641 0x502260c9870aa9) (w 0xbb40cb427384e6 0x75e0eb82a4832f 0x1a5a176c64708e5 0xebe0d189e5075e)))))) (q (q (q (q (q (w 0x1e02261c05f1091 0x15414b44cf8c6e 0x121423484b480ab 0x13f617f859e89a7) (w 0x1722284c5b5127d 0xb7228ec0c50176 0x6a420c42dd8b5a 0x18c38c44199092)) (q (w 0x1c5c27587148a3f 0xeae1d5811c8a73 0x20422a2c2cb128d 0xc04161440d881a) (w 0x151e4e6889c8587 0x1e1a194c5b30651 0x4244b1455d85f6 0xc1c2d889848afb))) (q (q (w 0x162e223843a8b07 0x1d643c084150edd 0x1646039884a8b1b 0x1df22c9c43f0e95) (w 0x164a28fc4310a3e 0x164e0b781170192 0x1bac19081bb0171 0xa9403f82f109e6)) (q (w 0x7042c987030af2 0x193c287850d09b2 0x46c02b810b021a 0x163428f816f01de) (w 0xe6205cc7590f02 0x2e62c680b909d6 0x9143b288410551 0x2e62c6850d0172)))) (q (q (q (w 0x13ac3cd83610875 0x1df20ddc3990a1a 0x324122c74b0ae6 0x1c0a1ccc16f022e) (w 0xe6607783990af2 0x18f43cd803f11a1 0x45c06480bb0236 0x1d9427589050e06)) (q (w 0x6ec077816f0732 0x1d6428683970172 0x15a43be40b98b1a 0x135a05cc0b90ef2) (w 0x2e435041bb89de 0x70434684d48173 0x15a43bc850d0552 0x163405c877d0212))) (q (q (w 0x60c42940b98eb2 0x3460aa80d0872f 0x2e42cb8495099d 0x5563fd841c8173) (w 0xf6424b4399858a 0x15cc38843d991fe 0xb9e1738912892f 0x133e37d802f0df9)) (q (w 0xc9e19387d503fd 0x259226ac5751041 0x1382286c829005e 0xd1a1b9c54106e6) (w 0x45a1a3c10d0216 0x23d200dc11b0036 0x241c08b811d0076 0x147e03b86788a1f))))) (q (q (q (q (w 0x107401d801f041d 0x108608b811d0842 0x46c01e803f09b5 0x97c46645418a66) (w 0x164e08580b48b1b 0x146a2e7c0090e25 0xada28dc6010cb2 0x133a2e8c4a1093e)) (q (w 0x16bc1f444cf8ae6 0x1756241817c8b5f 0x10721bdc0bf06f5 0x180e05f85d98812) (w 0x135a30bc5b707d1 0xd4226cc4d90bd2 0x31c2e345e98c46 0x144438462b817a))) (q (q (w 0x41433440518f8e 0x32441d46358202 0x12ec27683de8c6f 0x18ee01787888c73) (w 0xfaa31ec8f70f6d 0x8b61068225045a 0x3a2eac5d50969 0x1e22320c47d08ee)) (q (w 0xc8a322c7530ae6 0x16ea323c223043a 0xd4430c85c50516 0x86c10c829e8517) (w 0xe1629383848b8b 0x60c0c0851f0d21 0xa4c1b5800e8307 0x147e06e81268527)))) (q (q (q (w 0x1cc1fd833500d9 0xcd61ba886480db 0x3f21fdc02f0e11 0xc1c4a4461986c2) (w 0xfec37e870b0c93 0x19a647f84b28cc3 0x119402d8561041e 0x1654357811d0b7a)) (q (w 0x8429184bd09aa 0xecc0b788f10e12 0x1bf438184830ba2 0x198434884ef07f6) (w 0x27438583070132 0x1c2c20a87010622 0x2282010c3fb0dfa 0x1114488409987fa))) (q (q (w 0x146429889e6813b 0x131c2658221117e 0x54e1de8152841f 0x100c33c81731025) (w 0x13a4394422187e6 0xdb4267836f0a02 0x227a1b6c56f0e0e 0x15c41b643fb892a)) (q (w 0x132e1ed83fa86db 0x251226ac52b09b1 0xa4c21b4501892a 0x135e1b084d6886f) (w 0x25822dec5bf0b79 0x229436d4661873e 0x19be348816f0dee 0x1abc341c83d0f65))))))) (q (q (q (q (q (q (w 0x23c099815a8d1b 0x71c27a8005011f 0xc8c37a400589b6 0x98c264851712da) (w 0x1a3409f8005033e 0x18c44e685e10be2 0x253c29787e90c1a 0x11743cd83df05fa)) (q (w 0x1bdc0b984a708a2 0xdac1b0836d0e06 0x1bfc1b787010976 0x133c24186790ae2) (w 0xf8435740058b2e 0x15cc37d8173107a 0x1438585ab0ba2 0x1633c84cf0906))) (q (q (w 0x1f743f482650049 0xbec17e894f096e 0x90446a870b092a 0x1e6c1ef84db0a56) (w 0xd841b687030dee 0x1bfc1b787010976 0x133c00281730ae2 0xcbc12b40258cf2)) (q (w 0x1e6c26d852b0382 0x4e429282150282 0xa4c23c84630b2a 0xdb409f8197097a) (w 0xdbc38084bb06c2 0xdc404985710dfe 0x16d4267836b000a 0x1a0a012c0250dea)))) (q (q (q (w 0x14ac46a870b092a 0x15c437f836d0f36 0x5cc1b7870106c2 0x1abc33c84cf000a) (w 0x141c2844005804a 0x19bc31840258db6 0x114437d834d0946 0x141c45382930ae6)) (q (w 0x15542ab85170a46 0x1c0c37b85b50506 0x1c2c29680050806 0x1bfc3cd852b11aa) (w 0x1c041b683610ae2 0x200a049c4cf06de 0x136c28b84c903ba 0x14ac46a870b0976))) (q (q (w 0xd842b886ff0f36 0x133c1b7870106da 0x71e04986f50db6 0x5d44b881e10235) (w 0x10e404e80ef0d22 0x71c2a98383099e 0x1420186db027a 0x235438584bb09b6)) (q (w 0x15c437f879b0a56 0xdbc380836d06c2 0x24e04986f5099e 0x1e42a9851503e9) (w 0x70404985070502 0xdb43cd84db0a56 0xdbc38084bb06c2 0x100c2b886ff099e))))) (q (q (q (q (w 0x21640fa4093800a 0x71e03c82810a0e 0x12ec0e381c1110d 0x141c03c83910696) (w 0xd842b886ff06da 0x14201836f0e02 0x71e2678093085e 0x4f438585ab08d5)) (q (w 0x9f437a81bb0a56 0x1c0425d83610506 0x15bc38384cf06de 0x1b6c00285710dfe) (w 0x99440941dd838e 0x11440ba8803129e 0x17e438186f70526 0x14b429780930906))) (q (q (w 0x1b6c2da86f50376 0x1bfc25d8361038e 0x133c1b787010ae2 0x16ac385856f0e0e) (w 0x78604985ab0cc2 0x67c22882fd0fd1 0x229c264829302a6 0x14ac2aa85170a46)) (q (w 0xd841b686f70f36 0x133c1b787010976 0x1420185710dfe 0x71c36d80930906) (w 0x6ea0a9c1e103ba 0x174429185550a56 0x7740f081530e16 0xdbc38084bb06c2)))) (q (q (q (w 0x1420185710dfe 0x15bc38384cf0126 0x45a002c1c70db6 0x111407786910b7e) (w 0x5ac3da8435087a 0x24e26780050d5e 0x11e42ca814f06c5 0x24c0a587cd056e)) (q (w 0x16ac46d88d504aa 0x8401240938e16 0x1aba010c70b0b56 0x12d441e84650b96) (w 0x16ac2ac89a7049a 0x15cc37d852307fa 0x11940508396804b 0x12d424484b7119a))) (q (q (w 0x13e436d87010c72 0x1bd40ba80250a0e 0x148c2b986fb0042 0x120c2e883b307fa) (w 0x1bdc38585ab0126 0x15c437f84cf0e06 0x224431c83ba8043 0x58c0c180a6804b)) (q (w 0x6044e986908127 0x141cb83230cf2 0x28636d84cf07fa 0x84c04383d3098d) (w 0x151c1cb80a10cf2 0x167c2cc82f90ab6 0x1bfc38185530a56 0x1b6c29183fd0766)))))) (q (q (q (q (q (w 0x242c357847f0bf2 0x15cc37d857106da 0x9404380928143 0xecc38186f70cf2) (w 0x84417c8546810f 0x1c0425d8087072e 0x1abc09e80a109f2 0x1bfc38185f91216)) (q (w 0xdb42b986fb07fa 0x8424a86db0ae2 0x1bec24a890a810f 0x23e420f40938ae6) (w 0x1ac308838b0696 0x23144e640a1806e 0x99209ec2d303fa 0x197409e832304be))) (q (q (w 0x182430588cd0c1e 0x132c09ec4b70bf2 0x60444884b7029f 0xecc38186f70d22) (w 0x54c222894082a7 0x21c2838093092a 0x133c1fe85730df6 0x142b886ff06da)) (q (w 0xfd433c40878042 0x60c03c84b7027a 0x141c24a838b1216 0x1437f87030dee) (w 0x15c41b6841106be 0x200c11d80ce8127 0x242c1fd81750e5a 0x1b6c24a87030bf2)))) (q (q (q (w 0xcaa049c4510126 0x24c067c46d0772 0x15c437f836d0f6a 0xdb406786fe8127) (w 0x242c0a740cf8ae2 0x1a440c08813092a 0x114437f87030dee 0x4f6067857106da)) (q (w 0x1c041a584bb041d 0x17e445a838907f6 0x4f4222849500e6 0x133c38186f7019e) (w 0xdb422880050dfe 0x88404987b50ae2 0x21e0108087056e 0x1b6c38083f70049))) (q (q (w 0xb437d850709f2 0x253c23283f30052 0x5c0b784b5096e 0x3bc084810d0d22) (w 0x1c0c37b830f0876 0x15c400286ff099e 0xa0c0c440258042 0x18c41fa86790127)) (q (w 0x149416c832f0cde 0x1194357819712da 0x12dc4a7883d1122 0x1bec348816f096a) (w 0x1bdc012843f088a 0x1bd42da84cf0e06 0x8424a8021010e 0x9629e88d48043))))) (q (q (q (q (w 0x8401284950e15 0x2f40478610810f 0xe2c1a588f9083e 0x194c337850700ea) (w 0x233430486310bca 0x253c41e88910d8e 0x5c17e84b5096e 0x42c086816f0df6)) (q (w 0x10f4348843f01de 0x1c2c043809d086a 0x133c38186f7004a 0x142b886ff06da) (w 0x9601083f907aa 0x21e0c883270939 0x5c03a80310715 0x14942c7808c8063))) (q (q (w 0x4d430385530aae 0x15c459800d0b26 0xc4006835f0716 0x19bc28380a1010e) (w 0x182431880970ca6 0x224436386af119a 0x10fc21886fb107a 0x1437f87030dee)) (q (w 0xfe41ea83a9073e 0x253c25b811107e2 0x15c41b684b508ca 0x133c250870b02de) (w 0x18c2006c4830042 0x141c37d866f1122 0x223400b802d0052 0x253c232800d061e)))) (q (q (q (w 0x1bdc088816f096a 0xfe41ea80050e06 0x94250870b0906 0x1b3a002c021099e) (w 0x133c0028691088a 0x128446a40058042 0x42c154400d8a7a 0x8624a88ea802f)) (q (w 0x1312002c0050e11 0xf62012c359068e 0x89c124402987ae 0x30435a4031857a) (w 0xd42043c6fd0d36 0x3c44d9408d803e 0x25e1ba8588811f 0x28634c802f0d35))) (q (q (w 0x33e371802f0dc9 0xdda09ac44b0b21 0x42431a413d8b5a 0x54e084858a829f) (w 0x146a04cc4ff0131 0x2ec07641838a16 0x6262da83cc81db 0x16320c8c3b71235)) (q (w 0xcfc1454197840a 0x65e0cb8264833f 0x1ea20ddc4eb0a81 0x92c04a40db81b6) (w 0x1daa04ac0a70146 0x1c22051c77509d6 0xa92053c6a70192 0xd2c19d41c789e6)))))))) (q (q (q (q (q (q (q (w 0x1dac27886f083bb 0x7d61a4891883c3 0x1d540fec02f0e8d 0x83e10c84c8840b) (w 0xbc10cc5730e91 0x1bc42b986e28443 0x906039851e844f 0x11b42e089b50605)) (q (w 0x3cc07c8057003e 0xd2c08b811d083a 0x101439e877d0fb6 0x1044088844f09d2) (w 0x3ce3c28009084a 0x1141eb84671219 0x253c25b81b5096a 0x101439e877d084e))) (q (q (w 0x101421540f9818e 0x3e424584850a26 0x1df407980c7017a 0x2f60b784050e7a) (w 0x3ce3c283090f11 0x3cc3ba83650f09 0x277c35f40f38f12 0x61c14640238046)) (q (w 0x1c2440b86bf01f3 0x1c7c01181e10af2 0x1a9c004840501e6 0x1e143c4848d017a) (w 0x152c44589a48047 0x61c0ca84e10a56 0x205c40686bf06c2 0x10142bc86570e12)))) (q (q (q (w 0x1e2405e86a709d2 0x13bc3ba80230b72 0x1e1400481e10de2 0x1afc04f878881e7) (w 0x19c4b78664813f 0x3bc2d4897901a6 0x9fc04f8187036a 0x123401185b901e6)) (q (w 0x1e1400484e90f12 0x1992011c0bd0d4e 0x1b54033c0e301aa 0x262c1128368813f) (w 0x356332809b105a 0x28a019c4e90065 0x6c40d980d506fe 0x123c22c84e90066))) (q (q (w 0x2f435387850012 0xd843fe40338046 0x7842778775080e 0x2401180330de2) (w 0x227a011c4050f0a 0x123401184df0a56 0x1c7c30b80228067 0x6942de86be817b)) (q (w 0x1a9a06ac5b7051a 0x2f406a81630c6e 0x15bc20280230e3e 0x15bc01140bd8046) (w 0x243a01ac0bd006a 0x764029804b078a 0x15ac15382a9049e 0xbac019861f089a))))) (q (q (q (q (w 0x2f4208803507d2 0xce24780230a06 0x3ea01ac7f70135 0x16bc353404b81a6) (w 0x1b5433240538046 0x12c49886bf01ba 0xcc35380ef0256 0x185c226871f036a)) (q (w 0x14c3c4848d00f6 0x25d435380330046 0xbec1084023891e 0x61410886868067) (w 0x17b42bc81bd0de2 0x11bc35f80df02ce 0xa9c178888108ca 0x1d44011875f0212))) (q (q (w 0x120c488404b8af6 0x14e2228175096a 0x1d7c084809f126d 0x27e2bd87510046) (w 0x1d7c38f804b00a5 0x12e2bd87510046 0x254a029c8bd1215 0x8c3af8107088a)) (q (w 0x27e205ec57b0ea2 0x1d7c05e80670212 0x19e2bd87510046 0x1d7c08487c70095) (w 0x12e2bd87510046 0x1a1c0c280530d7d 0x58c3c4880104ce 0x1d4403386f10096)))) (q (q (q (w 0x14e04f871f0af6 0x12c04fc8bd0969 0x14c0c386bf08de 0x15ec3a8806702c6) (w 0x19e27588a680a7 0x2f63ad81631151 0x14a206ac1d10fd5 0x1fd206fc22f07a2)) (q (w 0xd7421140e38316 0x3ee13e827281e7 0x59e1b8807708e1 0x3dc206801b05ad) (w 0x6e247816f057e 0x3de00f802703d9 0x253c25b821b0b35 0xfec45787dd05fa))) (q (q (w 0xbec0ba83210e5a 0x6d61ad8756834b 0x7f20dec46f0ea1 0x128444d41e18ae6) (w 0x96012838c83fb 0x8be3af80230ea1 0x8ba124c5c51191 0x15a428189090886)) (q (w 0x1efa125c5b70892 0x10e2126c49f026e 0x22ec2874255893e 0x13e41b7802c84af) (w 0x266c06485c2805b 0xd241c3425f8e8a 0x996086810b068e 0xc1410a85270455)))))) (q (q (q (q (q (w 0x8ae1cf8301065e 0x114a139c10b0741 0x8ba13ec3e505ba 0x20f43a8428b8af6) (w 0x12b2146c1790af6 0x238c06c85db035e 0x1bc433a80e70cca 0x1afc47e857900fe)) (q (w 0xa2c21288bd051a 0x1a9a06cc597000a 0x1406c805380a6 0x1ef412e892681b3) (w 0x1bc13940e78666 0x37c29480a502c2 0x100c2ab855509fe 0x23843e3804b031a))) (q (q (w 0xb7c17085b10472 0x9440e982d5042a 0x12e3c4885f04a6 0x12e02588710f11) (w 0x16c402880e710e1 0x3640258789060e 0x13e4115404b800a 0x14618383fd070a)) (q (w 0x12e00285750095 0x1fbc0dc809d0179 0x97a037c4650b6a 0x1a62050c0a110aa) (w 0x1db206cc7530042 0x3240b7802104ae 0xf6c1dc88cc81bf 0x12d4258859f02e6)))) (q (q (q (w 0x1a7419b87dd092a 0x22b406c80df0d52 0x1bc05084250172 0xcbc028857105e2) (w 0x11942da8301042a 0x14942ca85730096 0x1392028c5b5065e 0xfac06a81d10702)) (q (w 0x149402885070312 0xc042da832f042a 0x14618281ff060a 0x144037c7bd08a5) (w 0x253c17640a18b6a 0x366110875681ab 0x2f435a846f0e89 0x153446c8361085a))) (q (q (w 0x117c4db85950bae 0x48408f87250746 0xb0c09d80ef0212 0x9ec10a83a5054e) (w 0x15c43ad81870666 0x165205ec4f90b6a 0x43c0a4836f0a22 0xb0c05981d7031a)) (q (w 0xccc1418215054e 0x2f427c85b50eb6 0x195a050c0510142 0x21c1da40b389f2) (w 0x21e14786e50eaa 0x1a3c34e840b0d3d 0x47401d8090817b 0x1adc0bc80c11256))))) (q (q (q (q (w 0x37e39587650dce 0x1ae41df86d311a1 0xa2406480c10992 0x279434b829f0ac6) (w 0x10640d340e78346 0x12ec0bc80c10376 0x1bac36f86e90d5a 0xb1411480df01ce)) (q (w 0x37e0ff823305d2 0x139c28b836f010d 0x14ec0ea815d0aa2 0xa3c08880df09f2) (w 0x7fc13882e90b6a 0x1d544cd81ee810f 0x68c06740df8dca 0x37c2b981e10d2a))) (q (q (w 0x2cc05e894901b2 0x7140f340bd83fe 0xa1c06583af0426 0x1a5c4f2829f077e) (w 0x1a74345869f0346 0x1d5206fc2290d1e 0x157c4f240e783c2 0x43e3b086e50b32)) (q (w 0x15cc01787a30ea5 0xa8c07380ef021e 0x175c260852b04a6 0x37c3ad894902c6) (w 0x21c05980bd0a2e 0xba416280510b6a 0x2840ff82710466 0x632028c5710096)))) (q (q (q (w 0xf8c0e58429029a 0x28417481ff00a2 0xefc04640518b6a 0x1e4a043c6950b3a) (w 0x161c17a408d858e 0x2ce2e380a1897e 0x2f6359802f0d69 0x8ba03fc07f0009)) (q (w 0x43e2b480df8ada 0x43e08784f71319 0x16cc11782650f41 0x137c2a4857f0ada) (w 0x8ba08fc10f09ee 0x15b42d9811f005a 0x13dc26f85490afe 0x121413a402d821e))) (q (q (w 0x3c32080f2821f 0x47e42d800481e7 0x486388802f0e25 0x4ee0bc846f04ad) (w 0xc520a4c5310b3d 0x127c135414d86b2 0x62624189de82c3 0x36a0d7c0e10fe1)) (q (w 0x33a06dc47d087e 0x16542b9852302c2 0x9020b0c5ad07ca 0x9aa0dcc109088a) (w 0x18c174849f0f9a 0x74e37885ad027a 0x5ac23d883d0dc5 0x120c24f826b02c2))))))) (q (q (q (q (q (q (w 0x1ab4378813d00c6 0x15cc067406383a6 0x18e37980630de2 0x1bbc2cb80510de1) (w 0x20ca031c0630496 0x3242b1856106ae 0x4f624a81a4819f 0x8dc24c80a90531)) (q (w 0xb9a054c31d0646 0x30424c41618b6a 0x20d408b41a582ee 0x7562ba800483a7) (w 0x120ebc57b0009 0x239c00241e18af2 0x3ae14780ea83df 0x5720ffc28f0b7d))) (q (q (w 0xa3c053415d851e 0x160298004814f 0x7420f85651065 0xc7c14f401d803e) (w 0x314098401f819a 0x31621f879480a7 0x83a098c59d0e8d 0x127c2d1420f843a)) (q (w 0x8e0178022842b 0x1b120a2c4af0289 0x185432c421d892a 0x1542110c51905a2) (w 0x1d7a018c5a50062 0x1d7a115c30706b6 0x8ac037871307ca 0x8ae38985b1060e)))) (q (q (q (w 0x1a9a119c17f0d09 0x1d6409e42398ae6 0x6e11f801a8483 0x77e0ef89d50535) (w 0xbf2113c023044d 0x1bac09e423f892a 0x15cc37842518dbe 0x18c12886dc84a7)) (q (w 0x97e163845684a3 0x552132c5710de1 0x8d424342718196 0x16446642359156) (w 0x31c308808f0236 0x1661ce86310842 0x1bbc08dc5690de1 0x239409b865084e7))) (q (q (w 0xf841354275893e 0x340dc827504d7 0x94437986f10b56 0x189426a41b9888a) (w 0x120c378860b11aa 0x1bac25c84b708da 0x1b8c1ef84250dbe 0x99437384bb04a6)) (q (w 0x9d629a84d884a3 0x9ee30586250cba 0x12241ef82510772 0x1ba411484bb02e2) (w 0x1bbc09e86f3082a 0x61436e86770236 0x1bac0dc8163030e 0x1b9c12986e30dbe))))) (q (q (q (q (w 0x9ea0dcc42504ca 0xee41fa81710912 0x1ba411484bb0972 0x1bac09e86f3082a) (w 0x1b9c12986e30dbe 0x946139842504ca 0x12e41dc88ff116d 0x1b8c36f86eb0452)) (q (w 0x1b9c37484bb04a6 0x1054379422984ca 0x5d4128813d0452 0x18c36e86df0dd6) (w 0x119408dc11b0dde 0x16ac13541b98372 0x3bc1724229801a 0x32429f8141022e))) (q (q (w 0x75410a84630272 0x16ac1148479093e 0x60409e86f30de2 0x94c37186df0dd6) (w 0x18c36e81b90d1e 0x18c01186e480c7 0x1b92031c2530dc6 0x1b8c23782270236)) (q (w 0x18e03186ad04a6 0x2ca08dc5c90bd1 0x64c09e40b38986 0x26820dcc6a10273) (w 0x1afa113c4f90806 0xbc3b041bd837a 0x1b4c059402f8ea6 0xe7c1d484808167)))) (q (q (q (w 0x94611587608453 0x18a0fdc1fb00c5 0x1efc21d425384fe 0x9ae282806284cb) (w 0x41e0fa810704c9 0x7dc03142658406 0x9ce1e3855483ef 0x82c14d85631399)) (q (w 0xd3c0f6421f843e 0x17c413dc1a3102a 0x1b820c1c5fb0306 0xec18e81a5046e) (w 0xb2c08e81170646 0x126c03141a58182 0xa2e2b9866484ff 0x1954327816f04ad))) (q (q (w 0xa2c32d80c90ae2 0x11140fa428d8cca 0xe841d6828b0a1a 0x18a0fac665074e) (w 0x161c054428f8a0e 0x23dc23680a98c5a 0x604146889107be 0x32419e864f09d6)) (q (w 0x19b42b88655019e 0x15a439d865b03ea 0x60a067c6650516 0x17412b83c10426) (w 0x6041da84f1097e 0x13e405580630a56 0x189c06782bb0c66 0xd2432780510cbe)))))) (q (q (q (q (q (w 0x196c06485710caa 0x1cec2cb81f50cda 0xeb4145850d0ad2 0x17633283a70742) (w 0x2ae0fa828d0cd9 0x6041ef88f70151 0x91c03182dd0cbe 0x2ac232846d08ce)) (q (w 0x105433584bb09d6 0x32402e86670b56 0x195439d81f50cda 0xcf432785710ad2) (w 0xe8433283ad0a1a 0x176145865b074e 0x3ca054c0230489 0xbbc04240ab81d2))) (q (q (w 0x33e2228166810b 0x882074c23b0469 0x12ac0a240f38446 0xc62d58030828b) (w 0x6ea00ec0c70039 0x9dc03140c78976 0x60e13c806282cf 0x18a0d8c1b100c5)) (q (w 0xa0403141bb89f6 0x886137806283eb 0x18a03cc07900c5 0x1c4031407b80f6) (w 0x1ae035806280e3 0x18a0e5c1cb00c5 0x6cc03141d183a2 0x1d603a80628367)))) (q (q (q (w 0x18a0e7c1cf00c5 0x7e403141f383e6 0x7660ed81d880c7 0x75209dc0c30275) (w 0x139202ec66500ba 0x94c03141db83a2 0x8d60e7865e83f3 0x1ba091c12303f5)) (q (w 0x1594023406f860e 0x37a023c297075e 0x5c02e40df884a 0x8ea015c02b0477) (w 0x1594121423b80e2 0x9161de83528487 0x1ec0fb426f883e 0x14cc01e832483ef))) (q (q (w 0x119c1ef863c84ef 0x12ec0c0825708da 0xb2c1d581a484f3 0x73c02e41a58182) (w 0x1df40bb81a48503 0x17642e341778e7a 0x15a438f428b8c56 0x50214bc24b051b)) (q (w 0x10da0a0c1830442 0xea41cf84250f9e 0x26441b889188443 0x1ec22281090256) (w 0x2c225814c8533 0xa8e2d583e0829b 0x17215bc0d70251 0x2c6058812d020a))))) (q (q (q (q (w 0x362082c101056d 0x172096c42502ba 0x263c436898301a6 0xaee0848187056f) (w 0x46e27885d30235 0x11601f80450231 0x93208cc6411265 0x31408c890108ee)) (q (w 0xa9c18681d8849b 0x1a402e83b1002e 0x424095807300f6 0x22420080a480d3) (w 0x292044c18f02ce 0x18c1c8804f079e 0xffc1cf828f03ea 0xdbc01240a5831e))) (q (q (w 0x13413240258376 0x7440fc404d8016 0x2c609780b082cf 0x762097c1d10475) (w 0x5c153818f849e 0x13c440a40178216 0x8ee08087c68217 0xa820e7c1cf0551)) (q (w 0x11d41af424f893e 0x3f2132c3cb081e 0x20d4061882b09ae 0x1114081843881fb) (w 0x3f638880fd0d26 0x127c10a84750a56 0xe42081c3e70d62 0xaaa15ec44500f6)))) (q (q (q (w 0x20ac05a82c110ce 0x19cc15e869301d6 0x153c0a081f50a56 0x1c5425d84eb0ab2) (w 0x2d638886b10196 0x148c0ea83c7051e 0x12ec081840f0ae6 0xf9c2b8871509d6)) (q (w 0x148c41740eb801a 0x14dc0dd8215081e 0x3413280eb0e2e 0x1652075c05d0ae2) (w 0x85420785230062 0x50600685370376 0x32c02e88d70169 0xff438886b108de))) (q (q (w 0x1c5c018853f0296 0xa3c2b981d50a46 0xc60a085230b2a 0x15cc29580fd0d61) (w 0x103c24f8215026e 0x1c5c27584bb0062 0x17400680eb0282 0x170a018c5710e2a)) (q (w 0x2d60d180cb08de 0x15cc0ea86b10e22 0x1c5c25d8103026e 0x13c4006849f10f2) (w 0x1ac2075c5710e2a 0x75438880b50546 0xc4075840f0ae6 0x1742b8800d0e2a))))))))) (q (q (q (q (q (q (q (q (w 0x3bc30c879a8063 0x3ae0b780c9022e 0x125a04ec49f0139 0x14e404e869301d6) (w 0x237c03e852b0e2e 0x8c203ec49f042a 0x22c0d881830732 0x11bc06585230542)) (q (w 0x1c4415186b1016a 0xa3c0fd408b8ae6 0x1c41b481b10306 0xfd4259409d8212) (w 0x3d407888f500ca 0x274349892d023a 0x2d40b5808b0906 0x1c4435880cb08de))) (q (q (w 0x15cc00c870d0e2a 0x3403e800f0546 0x6ec42684e28033 0x14dc15186b1016a) (w 0x1c542b9871103aa 0x974139859480fb 0x4c291807d07ca 0x22e0068537042a)) (q (w 0x6a447a84930cd1 0x2760b584bb0b86 0x2d435883e7028d 0x1a5428b85730e22) (w 0x55205ac1a3021a 0x271c35881ff08de 0x2c0088235037e 0x1c5c05a8595058a)))) (q (q (q (w 0x2e00687150116 0x1494291824f0025 0x272005c00d0016 0x11941f386b10196) (w 0x14e438c80370016 0x15c438a808b0e2e 0x1fc002400b801a 0x22e2bb876a8023)) (q (w 0x14dc25282150571 0x26bc477819e813b 0x234408d84c3139a 0x1b4c076816f075e) (w 0x68c3688695077e 0x10943be873d00fe 0x2d63b584bb09e2 0x1dd405a86490d4d))) (q (q (w 0x1d442bb80c5013a 0x148424f8208813b 0x26443185590572 0x5fc34382830806) (w 0x106c037409989fe 0x160c3ba40b589a2 0x2643b581a3016a 0x1044117804b0192)) (q (w 0x2d60e582a48133 0x172075c9130541 0x3e00a8013001e 0x4e15481b10501) (w 0xdf200ac5cf0e21 0x5dc35f40fd88aa 0xbc42a241038d4e 0x46e1f2806e821b))))) (q (q (q (q (w 0x4de1b4801303f5 0x5062d8811b0d4d 0xc1c03780b50329 0x34c06e8106816b) (w 0x51e2228069020f 0xf1406980a50525 0x60c09181b30026 0x1a41b48255051e)) (q (w 0x111403d8109133a 0x1a600e808e8027 0x165424f85250541 0x16ac00689ab001e) (w 0x29635382a3037e 0x23c03281710bf5 0x19600e889701ea 0x2343c6811d0932))) (q (q (w 0x109405c80a50192 0x234032408f868a 0x1a2c0e9811d0932 0x2e40ba808f03fe) (w 0x23e14e8345084a 0x15c400580190061 0x2e2cb871f072a 0x4c21280b9011e)) (q (w 0x127c23c80ea8027 0x3415181bf001e 0xd1403240198b56 0x45c0648499011a) (w 0x251a018c0c9023a 0x1acc032c2cb0f86 0x2363888109028e 0x69435980190ea1)))) (q (q (q (w 0x1a643a581810e46 0x4e0098711011a 0x18c2d282db0ea9 0x96417885ab0ae2) (w 0x5d4191831d045e 0x23603d8009051e 0x2744314866304e9 0x12ec47b83df0b0e)) (q (w 0x15c43aa8175011f 0x1d5c2cb808d045e 0xad2046c0090eb2 0x15c43aa808f11ee) (w 0x1e3408e822f0076 0x23434d81810192 0x165c00487570eb2 0x15c4117408d868a))) (q (q (w 0x8c091c75501d7 0x1dd20a5c4eb028f 0x2340a580d981b2 0x484117408d8026) (w 0x1d1a046c013011a 0xda20a5c7510ae2 0x1654087852501de 0x21441ef84650322)) (q (w 0x1acc0df81750662 0x1d442d587230e96 0x18c2958840821f 0x1cc417882590b4a) (w 0x43c0bd82cb128e 0xa3c3a885ab0976 0x1d1403d87490296 0x43e04680130e22)))))) (q (q (q (q (q (w 0xcc442883b70035 0x1a643a2874b0e92 0x4c0468711021e 0x4c275814a8027) (w 0x25aa009c08d0e92 0x23625d80c706ce 0x1cdc30981ab04f1 0xc7419182f3041e)) (q (w 0x12ec1ef88f70912 0x8042098066818f 0x95c20b811e80cf 0xacc0b6856700ce) (w 0xb142a382af055a 0x12ec47b83df018e 0x1cf409f81e10ed6 0x19e0ba80050912))) (q (q (w 0x124c0ab814500b1 0x30c48581650972 0x122403386bf037a 0x75439e800502ea) (w 0x16600480b90026 0x4c02c81d50ee9 0x1202cc01302a2 0x784051400583aa)) (q (w 0x166009805903aa 0x16400981d50ea1 0x1660bd84d28027 0x4c432383bf117d) (w 0x12d2033c7230d2a 0x5bc35340c3837a 0x43e4378116818f 0x4da00dc94f0035)))) (q (q (q (w 0x47e03d823b0212 0x8bc129828f0282 0x4c2d8806f07ca 0x4c4064810e8263) (w 0x94c183833902c6 0x1d42087c0130b62 0x43c037813187ca 0x4c02580130b62)) (q (w 0x18c11281c68027 0x7440dd807b03ee 0x1f410a840e80c7 0x165c38f8395001a) (w 0x744321400d8a6e 0x3a087c01300fb 0x14dc2d8821506e6 0x16c429b81bb0792))) (q (q (w 0xde418e413784a6 0x5a4398413f8642 0x5161bd86e08283 0x171c24c8613027d) (w 0x3c407a805f0b82 0x3c60b78117023a 0x2ec14a805b0b81 0x130c0b680f10c26)) (q (w 0x2ee4c482c90302 0x2b420f89af06a5 0x3fc1bd80030812 0x64c0ac8043129e) (w 0xd4a021c61d0bba 0xa2420f89af08da 0xc05f84090c06 0x2b620a87748007))))) (q (q (q (q (w 0x56c24180bf91b6 0x1062e388070082 0x68406680f71061 0xbc40218040819b) (w 0x10601180b90326 0x105429a84dd0ee9 0x56c241849311b6 0x7ac01d803f0072)) (q (w 0x198c17885970082 0x50424481330c02 0xc06685c70bc6 0xbcc17b85ff02ea) (w 0x2e4309861d0326 0x9ea01cc10f0046 0xc8c01c8147011e 0x17c417b859702ea))) (q (q (w 0x43c01180b90c26 0x10400081c88073 0x17c401180b90bfe 0x6dc4b184a88003) (w 0x1b1c0cd83d5001e 0xec12a84b503ca 0x111408780ef02b2 0x1b1c1ee815b01fe)) (q (w 0x2fc24184b5096e 0xc24481330002 0x64c1788175053a 0x184c30e85dd0c02) (w 0xbcc17b85ff0bc6 0x43c27780230172 0x8c01c84f10246 0x6d41174001821e)))) (q (q (q (w 0x12a41ad876a8073 0x1a2a01fc10f09e2 0x29435388db0312 0xbc400280010d36) (w 0xb244e140018046 0x2ea000c001000a 0x1ae2020c10f068a 0x1dd400c88db0312)) (q (w 0x1042778039082a 0x10608780230172 0x43c01181e100fd 0x15c405640418082) (w 0xbc402080008087 0x8ac05c800a8003 0xd6c13e80418046 0x1c7a056c597072a))) (q (q (w 0x8ac05686a70c92 0x10c01f40ad8046 0x1ada01fc10f09de 0x15c412380438032) (w 0x26438f40bb821e 0x12d423280bb017f 0x8c115816f13be 0x43c0648597072a)) (q (w 0xfc05680c901a2 0xbc400080230456 0x1fc2b880be8177 0x8c0028597072a) (w 0x405d8005821e 0xbdc0a286128003 0x7b411e834e80ff 0x8aa05dc1a3102a))))))) (q (q (q (q (q (q (w 0x449d40bf8046 0x1c7c04c80ac819b 0x142cb8395021e 0xd6c08d800a8133) (w 0x165c1ca80050132 0x334005c0090172 0x2b6183871e8133 0xc1c002800d0081)) (q (w 0x334002c0ad0ae2 0x754008400d8132 0x3449d822a8023 0x2a000c0090002) (w 0x241158005800a 0x1c5c183803e8017 0x2fc08784ef082a 0x600080cd001b))) (q (q (w 0x4242228471071d 0x29427f80770806 0x184c03f88a5006e 0x7c2b886bf0d0e) (w 0x99c05c83170626 0xfe14e834504c2 0x10608480cf13a5 0x100c02088a50d4d)) (q (w 0xc7416385fb09fe 0x15c435f868702ea 0x2405c829d007e 0x96c130834504ce) (w 0x57a01fc10f0002 0x782020c4930736 0x1daa01fc005007e 0xd341f740438086)))) (q (q (q (w 0x279434b8563050e 0x116c316407f8346 0x178c24481330082 0xd1414e81750006) (w 0x188c2c382c70626 0x43c12d807f13a2 0x10c00480b90002 0x240878011053a)) (q (w 0x160028003807e 0x23a008c29d03a9 0x75412d807f0632 0x165c1178571040a) (w 0x43c004822b0002 0x2405c80050eae 0x1dd42d589ac800b 0x3413386810806))) (q (q (w 0x1427484ef0952 0x160008259021e 0x4405e82270109 0xe4117867f09e6) (w 0x96408782670006 0x1429b84d10002 0x48a000c00b0012 0x8c08784f1082a)) (q (w 0x1aca000c001000a 0x640ea88db021a 0x17ba001c0010ea2 0xb3423488ef0c72) (w 0x1acc3a381410a8a 0x1d4400c81d50ae2 0x5d408787230e96 0x5d425a894f0002))))) (q (q (q (q (w 0x43a480030906 0x4fc014863e8007 0x5d41988211129e 0x7542d3848f05e2) (w 0x1d143a4874b0b56 0x1d4408780030002 0xa4407e40058002 0x68c12383af00ce)) (q (w 0x15c43a389ef0976 0x12dc4a784650052 0x1d442d5810f096a 0x2e24181750002) (w 0x19f419880fb1245 0x168427982110a4a 0x362d582f10616 0x1d243a8800b03a9))) (q (q (w 0x43a280050002 0x6435940038006 0xbc400687450a8a 0x16ac0ea835b0b46) (w 0x68c02340058a6e 0x1600287508017 0xe0008003021e 0xc27780050e91)) (q (w 0x1c42001c001021e 0x1bc00080030262 0x400187110b62 0xc2c18710800b) (w 0x1efa000c0050002 0x1ec09a843b0406 0x1a9a001c43f0212 0xa4a002c6bf125a)))) (q (q (q (w 0x46412687bf0fa2 0x14006c0c5087e 0x10fc469843501de 0x16000817d0ae6) (w 0x1600281d70001 0x272008c0e500b9 0x15cc208871f072a 0x1fe2014c5970002)) (q (w 0x8e4220828f00f6 0x128424f800f0002 0xbcc1f74039800a 0x12ec18e832305ee) (w 0x13c40d1857d0eea 0x15dc38f876b0d96 0x3c1d981af0ae6 0x110400284a1093e))) (q (q (w 0x8e4000403f8002 0x8e43248039007e 0x35c02e40398002 0x10cc04a81270106) (w 0x1dc1ff838906e2 0x11041aa81af0ce6 0x128424f800f0002 0x17201fc163000a)) (q (w 0x2ac21d83890092 0x1a2c1ff800d01b6 0x5ac21f83550ce2 0x401c803f02e6) (w 0x14250849f001e 0xe4201cc00103ae 0x2dc08e8057051e 0x12dc23283f30846)))))) (q (q (q (q (q (w 0x10fc01c8483096a 0x128424f800f06aa 0x1c7a01fc001000a 0x3bc21d800d0206) (w 0x119421180b7022e 0xe40888483096a 0x3c1aa8573087e 0x400284a1093e)) (q (w 0x141888028800b 0xe40b781d7007e 0x17343a940058002 0x16d41748092801b) (w 0xa62c28792801f 0xe621280b90279 0x1eda01fc94b106d 0x176a021c7e909fa))) (q (q (w 0xa6435240478212 0x9c14240498ad2 0x1be248814880cf 0x21ec14f862700cd) (w 0x15a400c855c80cf 0x1edc4e8806680ff 0x97c23684670d8e 0xfd4134880280cf)) (q (w 0xb242fb860513b6 0x1de40338491063a 0x97c00c87870e72 0x5d402480c900fe) (w 0x65c40140678ad2 0x11b4233849513b6 0x643c387390ef2 0x1bc02480c904be)))) (q (q (q (w 0x643c3807f00ce 0x1262b487af0ad2 0x1eba033c7350f0d 0x15a402486bd08de) (w 0xfea037c7850093 0x1f9c16482c70fd2 0xbac233846d00ff 0x110c2b685810ea2)) (q (w 0xb4135873d0eea 0x1e12024c04900de 0x77408e406f8ae6 0x3240c0878f083e) (w 0x1b0c342840305f6 0x1e1c27c836f05f6 0x1e1c24a87730032 0x1d3c23786bd0032))) (q (q (w 0x20e024878500de 0x1ce400c807f0f0d 0x1af423684670f0a 0x1fe037874f08de) (w 0x15f435240838106 0x1fe03f87730106 0x1dd2041c447056d 0x21603f802d0ad2)) (q (w 0xb8a041c1090105 0x23e478811d03be 0x23c12d82130c5d 0x60414f82c9058e) (w 0x1d42047c4ed0346 0x24e03f85690ada 0x2562b4856b0ed5 0x1a9a04cc7e1135d))))) (q (q (q (q (w 0x1cf43be80a7011e 0x23e23680950ad2 0x20c0c280330d0d 0x20c2d787888107) (w 0x6f2041c08f0ad2 0x24c20880830ad2 0x126024807f010a 0x94c1e1407f852e)) (q (w 0x8ca041c16105d2 0x584041832f001e 0x1a9406484650652 0x15cc3a7846f0d7a) (w 0x1e14024807f0e3a 0x3e435e400f80fe 0x1e1419487b108de 0x1fe024871d001e))) (q (q (w 0x1fc30b80490519 0xcbc0f8400f801e 0x1e40fc86d90396 0x634129828f0806) (w 0x1e1418883290eb6 0x16c409b80b48093 0x5bc007882480f3 0x12403c878700ff)) (q (w 0x1fe40fe40498d4a 0x474077805711a6 0x10fc39a87870d92 0x1e6060871d0302) (w 0x3c03c81550e9d 0xa3c060871d0596 0x1e1400c887680f3 0x1af438e8181001e)))) (q (q (q (w 0x12602486a500f2 0x3c2b889c10ed1 0x12435287850192 0x1da2024c06f0e9e) (w 0x1284110406f8bfa 0x20e3e1883680f3 0x4244ce808906d1 0x176c458822c810b)) (q (w 0xa3c12981fb0212 0x94c08f804900f6 0x22638e8049051e 0x13409a80170e75) (w 0x11a00bc109088a 0x8a44c94047841a 0x176c0ec816111ca 0x271c0848445008e))) (q (q (w 0x12438e8089002e 0x12438e86490f0a 0x11e03386bc802f 0x95402780850e1d) (w 0x1ec08489c700f2 0x11c1888049088a 0x3c2ea4047802e 0x13635e817b0092)) (q (w 0x1e14065857100dd 0x5c023804d0e9e 0x5e024857d0d7a 0x111400b82bb0e39) (w 0xa6402440478092 0x33c21d404d802e 0x4240198685009f 0x12422280170f0e)))))))) (q (q (q (q (q (q (w 0x1e12019c047009a 0x5e00b80330032 0x660e180e903d5 0x5c125807f0e41) (w 0x15a40c0809e8067 0x1a9c00b800f0066 0x110c48b80170ad2 0x1efa007c0170a06)) (q (w 0x1cd435f80d301ba 0x1e2408481530256 0xa5c03d8569088e 0xa9c0c782a88067) (w 0xcc01681090a86 0x3e00b800f0b5e 0x1d743c280230f61 0x7441544017801e))) (q (q (w 0x4606b8010805b 0x1d7a019c12b039e 0x35425a40478ad2 0x1d4035805c8093) (w 0x3c0238016809b 0x37c2b48016801f 0x1afa007c00f002e 0xd1439140178ae6)) (q (w 0x7cc04b802a808f 0x7440dd825303f2 0x1ddc00287568057 0x1e24002875e80cf) (w 0x109413f80d880d7 0x1c84002871280df 0x160c015876080eb 0xb244be407980ea)))) (q (q (q (w 0x1d64002878080ff 0x1c9c0028740810b 0x23e2e2820a8113 0x3c00281b90d51) (w 0x25624a84fc8127 0x24ac04bc03b0239 0x25c08b409d8182 0x1db40028754812f)) (q (w 0x1dd40288716813f 0x29e0078597014b 0x1c42055c0510e25 0x29c2b987450056) (w 0x1d7c015871e815b 0xc6a015c0a7015a 0x170c25c8603004e 0x4ec237892f013a))) (q (q (w 0x17ea013c0c902f2 0x8fc08b811d00d2 0x1332034c0c902de 0x47404b8531003a) (w 0x5bc0108897012a 0xae01580c900d2 0x3c015807900cd 0xdbc0ed402b827a)) (q (w 0x3c03380698376 0x1d842b9800080cf 0x1ac007806700f3 0xae05c800f0056) (w 0xd1402680250e45 0x240c393836f061e 0x1405240258e5e 0x144388404d801e))))) (q (q (q (q (w 0x3c002805080cf 0x96012802a813b 0x109406c81bb00dd 0xac03e87888057) (w 0x109409680d90057 0x32410c4025804a 0x134164898880df 0x1a43ba806f0b8a)) (q (w 0x2ac007404d804a 0x5742cb807f00d3 0x1bc1a1876080df 0x364012821702ba) (w 0xac3af4025809a 0x9602680d9004a 0x23341ed80950bf5 0x125424488a5129e))) (q (q (w 0x5fc0b7823f0a02 0x2e404e87110192 0xae2b98047084a 0xac2b980470071) (w 0x144390402b804a 0x27a01cc00f000a 0x78c1a585710132 0x1840c0811d00ae)) (q (w 0x142b987530192 0xac01c800f084a 0x14438a402b804a 0xa7c11183b50073) (w 0x15cc03380c90ae2 0x1360ce800f000a 0x13416482611311 0x2482015c02b004a)))) (q (q (q (w 0xfdc280868707e6 0x131421f80ef11c6 0x3c212806b06de 0x4cc17f8040809b) (w 0x253c2ef85fb0c62 0x225c452823f0912 0x1410e88bd018e 0x1d44035877d0e7a)) (q (w 0x1dd40078425009a 0x1662020c02b004a 0x1dac4ca852b117a 0xa7c2af8223076a) (w 0x14020819d0536 0x1343a880c900d6 0x943ba800f084a 0x165c055402b8056))) (q (q (w 0xac06c815d0083 0x1c9c120404d801e 0xac06c815d009a 0x3c0ae8078809b) (w 0x13601580d9009a 0xa1c41b82370491 0x1dac0e089af0216 0x5fc27c85770682)) (q (w 0x1234007822f0efa 0x192c23940578ebe 0x147415884b5129e 0x7a402d8113022a) (w 0x1dac0e081a309e2 0x30427c85770682 0x364012848d00ae 0x1d7c011822f0e7a)))))) (q (q (q (q (q (w 0x664026800f0056 0x15e015804d0ebe 0x1e24015858301b1 0x15e026871f00ae) (w 0x4fc05d831300a9 0x13c407685c70be6 0x130c2bb876b0346 0x1cf401281810102)) (q (w 0x1343af822f0efa 0x9602b800f0056 0xe2015c05100e9 0x23201cc00f0ae2) (w 0x1b1c30585f50c4a 0x22441ef850f08da 0xe4026c4bb0172 0x5bc13680c9001e))) (q (q (w 0x142688067013a 0x3c0128573008e 0xae00780050056 0x9440158041001d) (w 0x4033402b8056 0x3c01580230ae6 0xd3414380f28057 0x7344d7862f053e)) (q (w 0x32401380390346 0x13bc21280b900ce 0xac2b9800f0002 0x2a405c4027804a) (w 0x9c02880148073 0xac27785730002 0x4f2013c025001e 0x9c01c8573008e)))) (q (q (q (w 0x15cc01887528057 0x3c00280390056 0x1d62018c0270302 0x401740418152) (w 0xac023c573005f 0x2ca018c00f0062 0x15600784ef01da 0x15cc3a980c901e1)) (q (w 0x3c2128005010a 0x222023c00f008e 0xc40158047129a 0x20ca013c00f004e) (w 0xae0648243035a 0xa2c018c0af04dd 0x179c2f585bb0c42 0x1932015c0c90056))) (q (q (w 0x3c064804504ee 0x7b4143808e808b 0x684029801f0032 0x3c06484ef00be) (w 0x278c31082448033 0x32410585ff02aa 0x1b4c1218832803f 0x11e00780c909de)) (q (w 0x47400e803b0055 0xaa200ec0c9022e 0x3bc21d836112b2 0x238c041402b925a) (w 0x12423280fd1266 0x31c1ef88bd0042 0x1dac25d802b0d7e 0x1cf426885770146))))) (q (q (q (w 0x3c01285970efa 0x860138751087e 0x6e3be80c70035 0x9c010875f091a) (w 0x13ac0264021804a 0x81c06480c7003a 0x1cf4010800f004a 0x121c2cc401d804e)) (q (w 0x7a015c52f0386 0x69a00fc047033a 0xac00f8045043e 0x165c00c88bd0052) (w 0x1cf43be84ef043a 0xc200cc00f0192 0x188414585c70346 0x23c40508055012e))) (q (w 0x7400c81810f1a 0x1cf401280210192 0x6a00cc0270efa 0x9c00c806b091e) (w 0x1ad200cc00f004a 0xdc6c1000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497145),(1,118211795427368),(2,17114521721),(3,15089819494550180372486),(4,66527433515093),(5,257522056758416179545309093929),(6,1144030864054665309),(7,983093),(8,117108257235078),(9,1148544363044741160),(10,7896161332229927927872),(11,14295466012),(12,10200981529),(13,702630819223224348),(17,712789),(22,15503376424),(23,1139528367697019001),(25,7969952790685863182376),(26,76170296349823742843740306),(28,107),(31,747680010039181363),(32,1753195),(33,21103644623547587729727411729937678380),(37,1581108),(39,7969961800084342620305),(40,139654956851321),(44,50033618067485),(46,9798992004),(49,140203235942440),(50,82467734593565),(51,9372085516706530361408),(52,9372085517803693015093),(53,138546921807958),(54,65289632094028340084744325),(56,84121834528808),(58,864760405808562240),(61,10268778536),(67,802221719300356454291347898377),(69,16913178724),(72,2150098844208105591414070947512326),(73,968357487130877976),(77,1134991228871524484),(88,972894628239057032),(92,876630),(94,1139528367697264668),(97,1135023664799662112),(113,972883632652992657),(115,139103523487844),(117,15369683156),(130,972894628239057043),(131,972895727549358229),(140,972894631326097541),(144,1139528367697559616),(146,139101174210713),(151,8523364120095532040232),(156,69826102435864),(158,69826102444097),(166,70126184003809827041116293),(167,84122774044758),(168,12885426228),(170,414377898989232148),(179,1044962120096088104),(190,122060220833945),(201,548888),(221,15638257704),(232,15503515688),(234,2072628),(235,1744948),(247,688180),(252,1044941227563221032),(253,1044931881580167208),(264,35738288988177),(278,9445877007603427811493),(279,16913187028),(284,14295433240),(287,1040443),(297,12953460776),(312,414377898989232157),(319,1044962115666501672),(327,1908776),(349,972895729965310105),(410,127008090284167),(459,35738154770449),(502,118761685901462),(580,6107602976),(695,2039860),(702,15503909017),(713,118207835963539),(749,12953419926),(765,1783483730447679532),(781,32040297616812779986280454),(782,3252549),(791,3984965149811403989012),(797,139646433157205),(802,17046683732),(825,10470162465),(867,15053020596840490975298),(914,8560262111843518054532),(920,292763116058705949),(922,69823350874141),(923,17282012711237326575327518455906025508),(959,2150158271677700482956648545353745),(976,127008090284182),(991,118210855846020),(1025,8523358256),(1034,3837377660034230853670),(1054,51682751021085),(1063,8523522077),(1094,14497276039),(1096,69825095966752),(1102,32038784983802034472189980),(1111,69825296998447),(1118,17047715935),(1119,4021795574921199894572),(1157,51682751291421),(1191,6308864032),(1194,118757994471559),(1214,69823350931481),(1225,139652943814862),(1230,972895727750684808),(1243,120960574496901),(1252,7932807100959311429777),(1263,6308929565),(1266,454896551270432809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715010 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x24a00ec0510d25 0x14353801d0032 0x7600780190d36 0x8e200fc28f04fd) (w 0x6401186990032 0x18c3224019803a 0x44409c401d8032 0x9605c80218032)) (q (w 0x9e084812f0255 0x9a00ec4110039 0x9e22083350022 0x4440c9813d0039) (w 0xa62b9877d0032 0x1c4a00ec01f0039 0x1c40a7401f804e 0x7c0dd802d03f2))) (q (q (w 0x74400c8029003a 0xe409e8120803b 0x1d4c31d8760803f 0x9e007801d0002) (w 0x9c00f801d045d 0x7400c81110326 0x6403d8166803b 0x642be801d0376)) (q (w 0x5343928032803b 0x64147807b0896 0x1d64010401f803a 0x4c0118752804f) (w 0x84007801d003e 0x7c11781210082 0xa4028822e8053 0x3c00e801f0026)))) (q (q (q (w 0xa401387608053 0x3c00e801f0026 0x740098068804f 0x7c0148027045e) (w 0x4f43584013801e 0x7e00c81110326 0x7c39a883d0e21 0xc21280b9092a)) (q (w 0x111403d899d02c6 0x4aa001c0130032 0x424222807b020e 0x4c00c8003003f) (w 0x4c00f80188007 0x7c032801a803f 0x3c212800300ea 0xe00980190212))) (q (q (w 0x8b200fc4450031 0x7ec2ed82a7065a 0x1ec4ce8253051e 0x3c00e80050212) (w 0x7c00180130032 0x164c3df40038026 0x129c4c98461136e 0x2234008801382fa)) (q (w 0xfb421d800f000a 0x7e2128024803b 0x9600c81090039 0x71401f80070535) (w 0x98c0ce81e70382 0x1b1c2be87170086 0x12dc25a894f07ea 0x4440c981731122))))) (q (q (q (q (w 0x109405c80190212 0x1e001823f092a 0x1ac4003804f0cf5 0x64084849513be) (w 0x1e012801f0e22 0x42421d83ed0025 0x4e00780050032 0x64c25b894f0efd)) (q (w 0x7e0ba80190222 0x122400f84830871 0xc8419182f30592 0x1d4c4e4868904ce) (w 0x6408480030026 0x1421281750172 0x15cc0354013801e 0x9c200fc00f084a))) (q (q (w 0xb2c00f8753001a 0x1421280130036 0x41c00c4013801e 0xbdc048401f8026) (w 0x64c0088037063a 0x2e400c80030222 0x4616580b7084a 0x443a9800d02a9)) (q (w 0x2dc00f801b0596 0x1421281750026 0x10940038075001e 0x1e00c8445001e) (w 0x64c3bb876f0279 0x3c27780190222 0x3c00287a10006 0x111400380190212)))) (q (q (q (w 0x15f400c400d8032 0xc00384ef0e2e 0x30a003c00d001e 0x111400e400d917a) (w 0x32008c0190212 0x38c15d867300a2 0x640848007088a 0x1600780050022)) (q (w 0x143a285730ebd 0x362bb80e6800f 0x64c092813d0029 0x6401787590222) (w 0x1c20880bd001e 0xbc42780050ebe 0x1400384110ebe 0x1b408c4007801e))) (q (q (w 0x1874043401186b2 0x8f401e85fb0c36 0x20540f682c9058e 0x2413383970422) (w 0x68c00780070efa 0x4404d40138006 0x112c03b81270202 0x4c343818501c2)) (q (w 0x5c00c85770ed6 0x41401a40118ae6 0x1c7c0c3844b0252 0x4400c857301c2) (w 0x2554039805c8023 0x4e22581050162 0x1cda008c011002d 0x27941c98563050e)))))) (q (q (q (q (w 0x22c12d81a30016 0x164165817b0e62 0x2400c81110326 0x1c00885730006) (w 0x22fc3174015801e 0xfd400582cf0286 0x12d425b894f08d2 0x58c0c58687091e)) (q (w 0x64c38f808b0026 0xc00480190222 0x3c00380110ae6 0x843a9400b802a) (w 0x24005874b0002 0x1d42008c00f000e 0x2c000801100ce 0x1e003800f0012))) (q (q (w 0x1c27880050019 0x13c40458003001e 0x26001800f000e 0x8ba005c00501d6) (w 0x13c4004800b01ce 0x3c0018005000e 0x15ba002c1d70007 0xc0ea40078006)) (q (w 0x2e00181ee8013 0x542006c0031139 0xc025400f8006 0x8fc485800c8007) (w 0x1c8c09e400d892a 0x1c42008c0b9000a 0x32008c011000a 0x200c4be88af0436)))) (q (w 0x4405c8139092a 0x2a001c003001e 0x1e22001c0030046 0xc00280010012) (w 0x400487848003 0xe 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h28 h44 h48 h58 h59 h62 h64 h81 h91 h92 h100 h112 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715010 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1049 21),(R u120 Z2053 120),Z3525⟩,⟨Z284,(R u120 Z1227 120),(R Z2377 u112 112),Z3911⟩,⟨(R u91 Z541 91),(R u91 Z1580 91),(R u100 Z2689 100),Z4043⟩,⟨(R u48 Z796 48),(R u100 Z1851 100),(R (R Z3103 u92 92) u123 123),Z4160⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1083 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3639⟩,⟨(R Z379 u136 136),(R (R Z1335 u89 89) u92 92),Z2425,Z3934⟩,⟨Z598,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2792 120),Z4078⟩,⟨Z897,(R u101 Z1890 101),Z3257,Z897⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1142 21),Z2253,Z3696⟩,⟨Z471,(R u85 Z1487 85),Z2551,Z3960⟩,⟨Z689,(R u37 (R u1 Z1672 1) 37),Z2849,Z4101⟩,⟨Z936,(R u37 Z1913 37),Z3321,Z936⟩⟩,⟨⟨Z158,Z1193,(R u101 Z2317 101),Z3824⟩,⟨Z498,Z1538,(R (R Z2641 u113 113) u123 123),Z4021⟩,⟨(R (R u15 Z749 15) u143 143),Z1765,(R u57 Z2926 57),Z4132⟩,⟨Z995,(R u37 Z1970 37),Z3446,Z995⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1057 21),(R u57 Z2074 57),Z3557⟩,⟨Z289,(R u57 Z1245 57),(R u48 (R u15 Z2386 15) 48),Z3917⟩,⟨(R u91 Z548 91),Z1588,Z2700,(R Z4048 u62 62)⟩,⟨Z817,(R u100 Z1866 100),(R Z3129 u62 62),(R Z4167 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3649⟩,⟨(R u1 Z408 1),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R Z2433 u79 79) u112 112),Z3939⟩,⟨(R Z614 u92 92),Z1640,Z2804,Z4084⟩,⟨Z903,(R u101 Z1895 101),(R (R Z3263 u123 123) u125 125),Z903⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R u100 Z2263 100),Z3747⟩,⟨Z475,Z1511,(R (R Z2563 u58 58) u178 178),Z3989⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R u120 Z2893 120),Z4117⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),Z3327,(R Z962 u27 27)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1205 u56 56),(R u48 Z2333 48),Z3868⟩,⟨Z503,Z1542,Z2647,Z4027⟩,⟨(R u15 Z780 15),(R Z1788 u36 36),(R u122 (R u121 Z2973 121) 122),Z4145⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),Z3491,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1064 85),Z2117,Z3599⟩,⟨(R Z323 u5 5),Z1294,(R u48 Z2390 48),Z3923⟩,⟨Z565,Z1606,(R u37 (R u21 Z2720 21) 37),Z4068⟩,⟨(R (R Z828 u79 79) u112 112),(R u100 Z1870 100),(R u122 Z3201 122),(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z68 65),Z1128,Z2203,Z3665⟩,⟨(R u65 Z434 65),(R u21 Z1455 21),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3946⟩,⟨(R u15 Z622 15),(R Z1653 u92 92),Z2826,Z4090⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),Z921⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),Z2276,Z3773⟩,⟨Z484,(R Z1524 u62 62),Z2594,Z4001⟩,⟨Z723,(R Z1734 u36 36),(R u120 Z2907 120),(R Z4122 u62 62)⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),Z3359,(R u91 Z971 91)⟩⟩,⟨⟨Z181,(R u120 Z1217 120),(R u48 Z2344 48),Z3895⟩,⟨(R u15 Z513 15),Z1553,Z2662,(R Z4032 u62 62)⟩,⟨(R u15 Z785 15),(R u100 Z1800 100),(R u122 (R u121 Z2977 121) 122),Z4149⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),Z3501,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),Z2135,Z3632⟩,⟨Z363,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2395 15),Z3929⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1620,(R (R Z2777 u56 56) u62 62),Z4073⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1132 21),(R (R Z2219 u105 105) u123 123),Z3689⟩,⟨Z460,(R u21 Z1464 21),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3954⟩,⟨Z654,(R Z1657 u92 92),(R u120 Z2838 120),Z4097⟩,⟨Z925,(R u37 Z1908 37),(R Z3313 u112 112),Z925⟩⟩,⟨⟨Z146,Z1182,(R u37 Z2285 37),Z3817⟩,⟨Z491,Z1530,(R (R Z2616 u59 59) u179 179),(R Z4013 u62 62)⟩,⟨(R u15 Z743 15),(R u100 Z1753 100),(R u120 Z2911 120),Z4127⟩,⟨(R Z985 u81 81),(R u37 Z1960 37),Z3413,(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1221 120),Z2365,Z3901⟩,⟨Z521,Z1562,(R u120 (R u100 Z2679 100) 120),Z4037⟩,⟨(R u48 Z790 48),(R u100 Z1846 100),(R u122 (R u121 Z2981 121) 122),Z4156⟩,⟨(R Z1040 u92 92),(R u120 (R u100 Z2043 100) 120),Z3519,(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1050 21),(R u120 (R u100 Z2056 100) 120),Z3545⟩,⟨Z286,(R u120 Z1228 120),Z2382,Z3913⟩,⟨Z542,Z1583,(R u120 (R u100 Z2690 100) 120),Z4044⟩,⟨(R u48 Z797 48),(R u100 Z1852 100),(R u57 Z3117 57),Z4161⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1085 21),(R Z2165 u105 105),Z3641⟩,⟨Z401,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R Z2430 u79 79) u112 112),Z3935⟩,⟨Z602,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4081⟩,⟨Z898,(R u101 Z1891 101),(R (R Z3258 u123 123) u125 125),Z898⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),(R u100 Z2257 100),Z3697⟩,⟨Z472,(R (R Z1496 u89 89) u125 125),Z2557,Z3981⟩,⟨Z690,(R u37 (R u1 Z1677 1) 37),Z2858,Z4102⟩,⟨Z943,(R u37 Z1914 37),Z3322,Z943⟩⟩,⟨⟨(R Z163 u36 36),Z1194,(R (R Z2325 u105 105) u125 125),Z3825⟩,⟨Z499,Z1539,(R (R Z2642 u113 113) u123 123),Z4023⟩,⟨Z777,Z1782,(R u57 Z2927 57),Z4141⟩,⟨Z1001,(R u37 Z1971 37),Z3447,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3559⟩,⟨Z292,(R u57 Z1254 57),(R u48 Z2387 48),Z3918⟩,⟨(R u91 Z554 91),(R u91 Z1592 91),(R u37 (R u21 Z2710 21) 37),Z4049⟩,⟨Z820,(R u100 Z1867 100),(R u122 Z3195 122),Z820⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3651⟩,⟨(R u1 Z415 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u48 Z2437 48),Z3941⟩,⟨(R Z615 u92 92),Z1641,Z2806,Z4087⟩,⟨Z904,(R u101 Z1896 101),(R u120 Z3292 120),Z904⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),(R u100 Z2264 100),Z3749⟩,⟨Z478,Z1512,(R (R Z2565 u58 58) u178 178),Z3990⟩,⟨Z718,Z1712,(R u120 Z2894 120),Z4118⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),Z3328,(R u91 Z967 91)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1206 u56 56),Z2336,Z3870⟩,⟨Z508,Z1543,Z2649,Z4028⟩,⟨(R u48 (R u15 Z781 15) 48),(R u100 Z1796 100),(R u122 (R u121 Z2974 121) 122),(R Z4146 u62 62)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),Z3495,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1068 85),Z2122,Z3602⟩,⟨(R (R Z348 u69 69) u79 79),Z1296,(R u48 (R u15 Z2391 15) 48),Z3925⟩,⟨Z567,Z1608,(R u101 (R u85 Z2736 85) 101),Z4069⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),(R u122 Z3202 122),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1129,Z2214,Z3666⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3950⟩,⟨(R Z643 u5 5),(R Z1654 u92 92),(R Z2829 u56 56),Z4092⟩,⟨Z922,Z1905,(R u120 Z3301 120),Z922⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),(R u37 Z2278 37),Z3810⟩,⟨Z486,(R Z1525 u62 62),Z2600,Z4003⟩,⟨(R u15 Z730 15),(R Z1735 u36 36),(R u120 Z2908 120),Z4123⟩,⟨(R u91 Z979 91),Z1957,Z3380,(R u91 Z979 91)⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1218 120),(R Z2354 u62 62),Z3896⟩,⟨Z516,(R u15 Z1556 15),(R u120 Z2674 120),Z4033⟩,⟨(R u48 (R u15 Z786 15) 48),Z1808,(R u122 (R u121 Z2978 121) 122),Z4151⟩,⟨(R Z1037 u92 92),Z2011,Z3505,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3633⟩,⟨Z372,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3930⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2778 u62 62),Z4074⟩,⟨Z883,(R u37 Z1880 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z883⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),(R (R Z2220 u105 105) u123 123),Z3690⟩,⟨Z462,(R u21 Z1467 21),(R u57 Z2490 57),Z3956⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1658 u92 92),(R u120 Z2839 120),Z4098⟩,⟨Z926,(R u37 Z1909 37),Z3317,Z926⟩⟩,⟨⟨Z149,Z1187,(R Z2299 u173 173),Z3818⟩,⟨Z492,Z1532,(R (R Z2618 u59 59) u179 179),Z4017⟩,⟨(R (R u15 Z746 15) u143 143),(R u100 Z1754 100),(R u57 Z2923 57),Z4128⟩,⟨Z989,(R u37 Z1961 37),Z3417,Z989⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z1223 120),Z2372,Z3903⟩,⟨(R u15 Z525 15),(R u15 Z1563 15),(R u120 Z2680 120),Z4039⟩,⟨(R u48 Z793 48),(R u100 Z1848 100),(R u122 (R u121 Z2982 121) 122),Z4157⟩,⟨(R Z1041 u92 92),(R u100 Z2044 100),Z3521,(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1052 21),(R u57 Z2067 57),Z3546⟩,⟨Z287,Z1229,(R u48 Z2383 48),Z3915⟩,⟨(R u91 Z546 91),(R u91 Z1584 91),(R u120 Z2691 120),Z4045⟩,⟨Z814,(R u100 Z1861 100),(R u57 Z3118 57),(R Z4165 u62 62)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1103 85),Z2170,Z3644⟩,⟨Z402,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R Z2431 u79 79) u112 112),Z3937⟩,⟨(R Z612 u92 92),Z1634,(R u120 Z2794 120),Z4082⟩,⟨Z899,(R u101 Z1892 101),(R (R Z3259 u123 123) u125 125),Z899⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1145 21),(R u100 Z2258 100),Z3745⟩,⟨Z473,Z1500,Z2560,Z3983⟩,⟨(R Z693 u142 142),(R u37 (R u1 Z1678 1) 37),(R u120 Z2886 120),Z4114⟩,⟨Z946,(R u101 Z1932 101),Z3323,Z946⟩⟩,⟨⟨(R Z164 u36 36),Z1196,Z2329,Z3854⟩,⟨Z500,Z1540,(R (R Z2644 u113 113) u123 123),Z4024⟩,⟨(R u15 Z778 15),Z1785,(R u57 Z2928 57),Z4142⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1972 37),Z3449,(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u57 Z2080 57),Z3560⟩,⟨(R Z296 u69 69),(R Z1256 u27 27),(R u48 Z2388 48),Z3920⟩,⟨(R u91 Z558 91),(R u91 Z1597 91),(R u37 (R u21 Z2716 21) 37),Z4065⟩,⟨(R (R Z825 u79 79) u112 112),(R u100 Z1868 100),(R u122 Z3196 122),(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3661⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R u48 Z2439 48),Z3943⟩,⟨(R Z616 u92 92),Z1642,Z2823,Z4088⟩,⟨Z906,(R u101 Z1898 101),Z3294,Z906⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R u100 Z2269 100),Z3756⟩,⟨Z479,Z1514,(R (R Z2567 u58 58) u178 178),Z3995⟩,⟨Z719,Z1729,(R u120 Z2901 120),Z4119⟩,⟨Z969,(R u101 Z1937 101),Z3351,Z969⟩⟩,⟨⟨Z178,Z1213,(R u48 Z2340 48),Z3871⟩,⟨Z511,Z1545,Z2651,Z4029⟩,⟨(R u15 Z783 15),(R u100 Z1797 100),(R u122 (R u121 Z2975 121) 122),Z4147⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),Z3498,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2124,Z3604⟩,⟨(R (R Z352 u69 69) u79 79),Z1305,(R u48 (R u15 Z2392 15) 48),Z3926⟩,⟨Z576,Z1609,(R u101 (R u85 Z2742 85) 101),Z4071⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1874 37),(R Z3208 u125 125),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),(R (R Z2217 u105 105) u123 123),Z3668⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1458 21),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3951⟩,⟨Z650,(R Z1655 u92 92),(R Z2830 u56 56),Z4093⟩,⟨Z923,(R u37 Z1906 37),(R u120 Z3305 120),Z923⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R u37 Z2281 37),Z3811⟩,⟨Z488,Z1527,Z2613,Z4005⟩,⟨(R u15 Z734 15),(R u100 Z1749 100),(R u120 Z2909 120),Z4125⟩,⟨(R u91 Z980 91),Z1958,Z3388,(R u91 Z980 91)⟩⟩,⟨⟨(R u100 Z183 100),Z1219,Z2361,Z3898⟩,⟨(R u15 Z517 15),Z1557,(R u100 Z2676 100),Z4035⟩,⟨(R u48 (R u15 Z787 15) 48),Z1811,(R u122 (R u121 Z2979 121) 122),(R Z4152 u62 62)⟩,⟨Z1038,(R u48 Z2020 48),Z3506,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635⟩,⟨(R Z375 u136 136),(R (R Z1313 u58 58) u154 154),(R u15 Z2401 15),Z3932⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2790 120),Z4076⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z894⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),(R (R Z2222 u105 105) u123 123),Z3691⟩,⟨Z463,(R u85 Z1475 85),Z2511,Z3958⟩,⟨(R (R Z670 u69 69) u79 79),Z1659,(R u120 Z2840 120),(R Z4099 u62 62)⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z3318,(R Z932 u81 81)⟩⟩,⟨⟨Z152,Z1188,(R u101 Z2304 101),Z3820⟩,⟨Z496,Z1536,(R (R Z2619 u59 59) u179 179),Z4019⟩,⟨(R (R u15 Z747 15) u143 143),Z1756,(R u57 Z2924 57),Z4130⟩,⟨Z990,(R u37 Z1962 37),Z3425,Z990⟩⟩,⟨⟨Z261,(R u120 Z1224 120),Z2373,Z3907⟩,⟨(R u15 Z530 15),(R u15 Z1569 15),(R u100 Z2683 100),Z4040⟩,⟨Z794,(R u100 Z1849 100),Z3052,(R Z4158 u62 62)⟩,⟨(R u21 Z1044 21),(R u120 (R u100 Z2049 100) 120),Z3522,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1053 21),(R u57 Z2070 57),Z3547⟩,⟨Z288,(R u57 Z1242 57),(R u48 Z2385 48),(R Z3916 u62 62)⟩,⟨Z547,(R u91 Z1586 91),(R u120 (R u100 Z2692 100) 120),Z4047⟩,⟨Z815,(R u100 Z1865 100),(R u57 Z3124 57),Z4166⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1104 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3645⟩,⟨Z405,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R Z2432 u79 79) u112 112),(R Z3938 u62 62)⟩,⟨Z613,Z1635,(R u120 Z2795 120),Z4083⟩,⟨Z901,(R u101 Z1894 101),(R (R Z3260 u123 123) u125 125),Z901⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),Z2259,Z3746⟩,⟨Z474,Z1501,(R (R Z2562 u58 58) u178 178),Z3987⟩,⟨(R Z695 u142 142),(R u101 (R u65 Z1692 65) 101),(R u120 Z2889 120),Z4116⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),Z3325,(R Z957 u27 27)⟩⟩,⟨⟨Z175,Z1199,(R u48 Z2330 48),Z3866⟩,⟨Z502,Z1541,(R Z2645 u123 123),Z4026⟩,⟨(R u15 Z779 15),(R Z1787 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1973 37),Z3488,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),Z2086,Z3598⟩,⟨(R u15 Z305 15),Z1288,(R u48 (R u15 Z2389 15) 48),Z3922⟩,⟨(R Z560 u79 79),(R Z1603 u79 79),(R u37 (R u21 Z2719 21) 37),Z4066⟩,⟨(R (R Z827 u79 79) u112 112),(R u100 Z1869 100),Z3199,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),Z2201,Z3663⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),(R u48 Z2444 48),Z3944⟩,⟨(R Z617 u92 92),Z1647,Z2824,Z4089⟩,⟨Z920,(R u101 Z1901 101),(R u120 Z3295 120),Z920⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R Z2272 u112 112),Z3765⟩,⟨Z480,Z1517,(R Z2590 u113 113),Z3997⟩,⟨Z722,Z1732,(R u120 Z2906 120),Z4121⟩,⟨(R u91 Z970 91),(R u101 Z1938 101),Z3357,(R u91 Z970 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1215 120),(R u48 Z2342 48),Z3872⟩,⟨Z512,Z1546,Z2656,Z4031⟩,⟨(R u48 (R u15 Z784 15) 48),(R u100 Z1799 100),(R u122 (R u121 Z2976 121) 122),Z4148⟩,⟨Z1034,(R u101 Z1997 101),Z3500,Z1034⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1076,Z2126,Z3613⟩,⟨Z353,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3927⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1614,Z2753,Z4072⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1876 37),Z3211,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z88,(R u21 Z1131 21),(R Z2218 u105 105),Z3670⟩,⟨Z459,(R u21 Z1462 21),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3953⟩,⟨Z651,Z1656,(R u120 Z2837 120),Z4094⟩,⟨Z924,(R u37 Z1907 37),(R u120 Z3308 120),Z924⟩⟩,⟨⟨Z141,Z1180,(R u37 Z2284 37),Z3816⟩,⟨Z489,Z1529,(R (R Z2615 u59 59) u179 179),Z4011⟩,⟨(R u15 Z737 15),(R u100 Z1750 100),(R u120 Z2910 120),Z4126⟩,⟨(R u91 Z982 91),(R u37 Z1959 37),Z3412,(R u91 Z982 91)⟩⟩,⟨⟨(R u100 Z185 100),Z1220,Z2362,Z3900⟩,⟨(R u15 Z519 15),(R u15 Z1561 15),(R u120 Z2678 120),Z4036⟩,⟨Z789,Z1817,(R u122 (R u121 Z2980 121) 122),Z4153⟩,⟨(R Z1039 u92 92),(R (R Z2034 u36 36) u56 56),Z3517,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3637⟩,⟨(R Z378 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z3933⟩,⟨Z596,(R (R Z1630 u64 64) u160 160),(R u120 Z2791 120),(R Z4077 u62 62)⟩,⟨Z896,(R u101 Z1889 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z896⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),(R u100 Z2251 100),Z3694⟩,⟨Z469,(R u85 Z1481 85),Z2541,(R Z3959 u62 62)⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u120 Z2841 120),(R Z4100 u62 62)⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),Z3319,(R Z934 u81 81)⟩⟩,⟨⟨Z155,Z1190,(R u101 Z2311 101),Z3823⟩,⟨Z497,Z1537,Z2630,Z4020⟩,⟨(R (R u15 Z748 15) u143 143),Z1763,(R u57 Z2925 57),(R Z4131 u62 62)⟩,⟨Z992,(R u37 Z1969 37),Z3445,Z992⟩⟩,⟨⟨(R Z272 u5 5),(R u120 Z1226 120),Z2375,Z3908⟩,⟨(R Z536 u27 27),(R u15 Z1573 15),(R u120 (R u100 Z2685 100) 120),Z4042⟩,⟨(R u48 Z795 48),(R u100 Z1850 100),(R u122 Z3090 122),(R Z4159 u62 62)⟩,⟨(R u21 Z1046 21),(R u100 Z2050 100),Z3524,(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
