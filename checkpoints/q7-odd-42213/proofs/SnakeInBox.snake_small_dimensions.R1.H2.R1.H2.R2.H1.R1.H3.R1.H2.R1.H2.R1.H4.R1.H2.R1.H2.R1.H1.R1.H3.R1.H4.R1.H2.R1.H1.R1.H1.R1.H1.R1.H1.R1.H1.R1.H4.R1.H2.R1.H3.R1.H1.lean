import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1581121) (lf 68726792364093) (lf 141838207991812)) (node (lf 1237015) (lf 53331750412361) (lf 3178801) (lf 1237015)) (node (lf 96218610196615) (lf 59930162274341) (lf 3342701) (lf 96218610196615)) (node (lf 132504104607913) (lf 131957436039342) (lf 125357748158536) (lf 132504104607913))) (node (node (lf 13221666949) (lf 56630687899719) (lf 141304224751857) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 14430134471) (lf 3506497) (lf 6789122479188201341064)) (node (lf 8560118009301034123400) (lf 131407143526567) (lf 3424633) (lf 8560118009301034123400)) (node (lf 9002857885867424759972) (lf 811091) (lf 131956428636256) (lf 9002857885867424759972))) (node (node (lf 40133852209159) (lf 13490512009) (lf 3326211) (lf 40133852209159)) (node (lf 6510092321) (lf 14832853147) (lf 3539273) (lf 6510092321)) (node (lf 11611185293) (lf 136904835899561) (lf 3441023) (lf 11611185293)) (node (lf 136902151184553) (lf 1728691) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 7674638247921714299016) (lf 13758931085) (lf 3326235) (lf 7674638247921714299016)) (node (lf 99517413531813) (lf 794719) (lf 3408225) (lf 99517413531813)) (node (lf 35737416622121) (lf 139104396091565) (lf 126454038577176) (lf 35737416622121)) (node (lf 106115557187765) (lf 3080313) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 9798992004) (lf 106115691389105) (lf 141304224768189) (lf 9798992004)) (node (lf 5838675991) (lf 53331750363153) (lf 3359031) (lf 5838675991)) (node (lf 1384489) (lf 1603340847750348836) (lf 3342703) (lf 1384489)) (node (lf 483379) (lf 1657386792661942320) (lf 1753174) (lf 483379))) (node (node (lf 4764852231) (lf 127008023109831) (lf 141304224555201) (lf 4764852231)) (node (lf 846764701211852940) (lf 15101255881) (lf 3227973) (lf 846764701211852940)) (node (lf 1433773) (lf 9076870068535266394278) (lf 3539321) (lf 1433773)) (node (lf 9002857885867424645268) (lf 2023669) (lf 136354877866086) (lf 9002857885867424645268))) (node (node (lf 40134926082057) (lf 1794253) (lf 3457285) (lf 40134926082057)) (node (lf 12953329817) (lf 68725987057741) (lf 3260747) (lf 12953329817)) (node (lf 1433647) (lf 1941613) (lf 92368640737296) (lf 1433647)) (node (lf 12819325083) (lf 16712114357) (lf 12819325083) (lf 12819325083))) (node (node (lf 12013756563) (lf 6376005711) (lf 3309863) (lf 12013756563)) (node (lf 125905424130181) (lf 123160269373646) (lf 3514795) (lf 125905424130181)) (node (lf 62126769446957) (lf 1080994217999302828) (lf 117659019165736) (lf 62126769446957)) (node (lf 16980091067) (lf 9445854497302812360888) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 4630683653) (lf 9445602263833815416992) (lf 9445872513900345000124) (lf 4630683653)) (node (lf 118207768879239) (lf 14698602707) (lf 3506487) (lf 118207768879239)) (node (lf 1333091880732508196) (lf 1892455) (lf 3457393) (lf 1333091880732508196)) (node (lf 12550824083) (lf 9445818464107210014896) (lf 1966192) (lf 12550824083))) (node (node (lf 11208302727) (lf 1646665) (lf 1157563658807279808) (lf 11208302727)) (node (lf 6375612439) (lf 14430052505) (lf 3227975) (lf 6375612439)) (node (lf 4094042157) (lf 132506789404901) (lf 3416479) (lf 4094042157)) (node (lf 170427658059798) (lf 2056439) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 92919001325701) (lf 7315529805) (lf 3178773) (lf 92919001325701)) (node (lf 106113677861009) (lf 139103322218701) (lf 3424599) (lf 106113677861009)) (node (lf 7449468967) (lf 68726792429613) (lf 123154966773776) (lf 7449468967)) (node (lf 1548349) (lf 16712130791) (lf 1548349) (lf 1548349))) (node (node (lf 29138736029701) (lf 7449731143) (lf 3457321) (lf 29138736029701)) (node (lf 810742502202318980) (lf 1585320401457348640) (lf 3424613) (lf 810742502202318980)) (node (lf 91882494582086001678942224) (lf 7584211023) (lf 123158187999296) (lf 91882494582086001678942224)) (node (lf 139101174472877) (lf 1007707) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 13221568645) (lf 1459208065542299652) (lf 210014909087838) (lf 13221568645)) (node (lf 1261025489527685140) (lf 1540282755446358086) (lf 3375425) (lf 1261025489527685140)) (node (lf 101716705222823) (lf 1612345298024710182) (lf 3539315) (lf 101716705222823)) (node (lf 1387141674136125460) (lf 9445818463007429755056) (lf 131955757547606) (lf 1387141674136125460))) (node (node (lf 13356032135) (lf 1477224663142154248) (lf 3227907) (lf 13356032135)) (node (lf 2214797329) (lf 16711950489) (lf 3408201) (lf 2214797329)) (node (lf 11879686309) (lf 132506789404841) (lf 3539325) (lf 11879686309)) (node (lf 136902151184565) (lf 2056403) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 13758505101) (lf 7315628109) (lf 3424537) (lf 13758505101)) (node (lf 55528894308389) (lf 1826911) (lf 3277149) (lf 55528894308389)) (node (lf 11745419407) (lf 139104396091621) (lf 1245208) (lf 11745419407)) (node (lf 68723839311925) (lf 3080313) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 12147925139) (lf 16040714439) (lf 3195179) (lf 12147925139)) (node (lf 2751782919) (lf 6913040483) (lf 3457383) (lf 2751782919)) (node (lf 132504104607919) (lf 13503521126143398363182) (lf 138551351017536) (lf 132504104607919)) (node (lf 16980091061) (lf 16980598971) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 1106053) (lf 175926223011888) (lf 1711436586065690716) (lf 1106053)) (node (lf 1677910035) (lf 53331750395977) (lf 3375413) (lf 1677910035)) (node (lf 127005338443943) (lf 1603340847750594628) (lf 3211631) (lf 127005338443943)) (node (lf 132504104607889) (lf 1974385) (lf 126457259802696) (lf 132504104607889))) (node (node (lf 13221798021) (lf 12027736550504854511622) (lf 141304224751809) (lf 13221798021)) (node (lf 1270064576834265106) (lf 14967038151) (lf 3522881) (lf 1270064576834265106)) (node (lf 8560118009301034107016) (lf 127008828350631) (lf 3449251) (lf 8560118009301034107016)) (node (lf 9002857885867424759956) (lf 811059) (lf 126459138850916) (lf 9002857885867424759956))) (node (node (lf 22541666164741) (lf 13490495625) (lf 3350935) (lf 22541666164741)) (node (lf 53328528744465) (lf 9224371956933029675162) (lf 3162443) (lf 53328528744465)) (node (lf 15906218149) (lf 128108474212521) (lf 3473791) (lf 15906218149)) (node (lf 864792845361676440) (lf 9224480056518695862450) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 7674638256168252850312) (lf 15906480269) (lf 3359007) (lf 7674638256168252850312)) (node (lf 125905692598437) (lf 778331) (lf 3440993) (lf 125905692598437)) (node (lf 62126769446959) (lf 139104127590605) (lf 105564391079976) (lf 62126769446959)) (node (lf 139101174472891) (lf 3080313) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1409359877) (lf 7121298999747529801888) (lf 141304224653533) (lf 1409359877)) (node (lf 188435) (lf 62128917192721) (lf 3408183) (lf 188435)) (node (lf 26940786663461) (lf 9003074085041039229124) (lf 3375473) (lf 26940786663461)) (node (lf 417811) (lf 1657386792527724592) (lf 1835104) (lf 417811))) (node (node (lf 2617434119) (lf 127007486173319) (lf 141303956250849) (lf 2617434119)) (node (lf 990895282853200020) (lf 16711950551) (lf 3293509) (lf 990895282853200020)) (node (lf 1532077) (lf 8781695141208057757862) (lf 3187075) (lf 1532077)) (node (lf 3422871575) (lf 2056437) (lf 138555109113976) (lf 3422871575))) (node (node (lf 84122371432583) (lf 14631420108) (lf 3514795) (lf 84122371432583)) (node (lf 15100813465) (lf 1567305453124927564) (lf 3293515) (lf 15100813465)) (node (lf 3288719399) (lf 68727060930661) (lf 105562780467216) (lf 3288719399)) (node (lf 12550824091) (lf 16980549861) (lf 12550824091) (lf 12550824091))) (node (node (lf 7748434236364146507923) (lf 7449747535) (lf 3375401) (lf 7748434236364146507923)) (node (lf 99517413499013) (lf 1843297) (lf 3539297) (lf 99517413499013)) (node (lf 62126769446953) (lf 1135039063399170220) (lf 1474612) (lf 62126769446953)) (node (lf 106115557138605) (lf 2056315) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 78582687194285503361908741) (lf 1613893) (lf 9445872513899808129212) (lf 78582687194285503361908741)) (node (lf 83573018345606) (lf 14430134419) (lf 3522871) (lf 83573018345606)) (node (lf 1333088032240467976) (lf 61029808136231) (lf 3482023) (lf 1333088032240467976)) (node (lf 102266662445202) (lf 8892402629997261095088) (lf 2031736) (lf 102266662445202))) (node (node (lf 13355786375) (lf 40136939708425) (lf 3162371) (lf 13355786375)) (node (lf 1288081172622163982) (lf 16711868569) (lf 3293511) (lf 1288081172622163982)) (node (lf 7315267629) (lf 136904835916005) (lf 3441021) (lf 7315267629)) (node (lf 20804059158) (lf 2023651) (lf 20804059158) (lf 20804059158))) (node (node (lf 92919001391241) (lf 5436448781) (lf 3277077) (lf 92919001391241)) (node (lf 123708011454609) (lf 15101305037) (lf 3473751) (lf 123708011454609)) (node (lf 11879702695) (lf 13429734148748914294828) (lf 131951059927056) (lf 11879702695)) (node (lf 35738222026805) (lf 16712130775) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1243006692703223812) (lf 7449862223) (lf 3506473) (lf 1243006692703223812)) (node (lf 1026915284316102788) (lf 1585320401457250336) (lf 3539301) (lf 1026915284316102788)) (node (lf 106114751783081) (lf 7584210991) (lf 126456722931776) (lf 106114751783081)) (node (lf 16980123837) (lf 1007675) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 11074117765) (lf 125907840311429) (lf 25636585582) (lf 11074117765)) (node (lf 1261021641035644936) (lf 1540282755446358038) (lf 3408193) (lf 1261021641035644936)) (node (lf 97318121808009) (lf 131407277777063) (lf 3252619) (lf 97318121808009)) (node (lf 1387137825643986964) (lf 1007715) (lf 136353804124246) (lf 1387137825643986964))) (node (node (lf 7305658333200028598407) (lf 1477224663142137864) (lf 3252619) (lf 7305658333200028598407)) (node (lf 4362346521) (lf 16711753881) (lf 3424585) (lf 4362346521)) (node (lf 12685025453) (lf 136904835915945) (lf 3359103) (lf 12685025453)) (node (lf 101716973658265) (lf 2056371) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 918828891648401540) (lf 14027432133) (lf 3473689) (lf 918828891648401540)) (node (lf 55528088969221) (lf 6510338139) (lf 3293533) (lf 55528088969221)) (node (lf 16040452263) (lf 132507057823949) (lf 117657945423896) (lf 16040452263)) (node (lf 68723839311917) (lf 3080313) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 12147957909) (lf 16040845519) (lf 3244331) (lf 12147957909)) (node (lf 6912548903) (lf 15504023779) (lf 3539303) (lf 6912548903)) (node (lf 106114751766697) (lf 132507192058063) (lf 1638472) (lf 106114751766697)) (node (lf 16980091053) (lf 16846119099) (lf 16980091053) (lf 16980091053))))) (node (node (node (node (lf 1204357) (lf 175926223011872) (lf 1711436586065690684) (lf 1204357)) (node (lf 204823) (lf 62127843418185) (lf 3391797) (lf 204823)) (node (lf 127004935774343) (lf 1603340847750594596) (lf 3285391) (lf 127004935774343)) (node (lf 1466419) (lf 1657386792662171728) (lf 131954818023496) (lf 1466419))) (node (node (lf 2617319431) (lf 127007486189767) (lf 141304224686305) (lf 2617319431)) (node (lf 119859250946194) (lf 14430036119) (lf 3547567) (lf 119859250946194)) (node (lf 385069) (lf 131407143297191) (lf 3473785) (lf 385069)) (node (lf 9002839869819446395028) (lf 679987) (lf 131956697071716) (lf 9002839869819446395028))) (node (node (lf 22541666230281) (lf 181425459019852) (lf 3416479) (lf 22541666230281)) (node (lf 53330676293657) (lf 1810525) (lf 3195211) (lf 53330676293657)) (node (lf 15906349229) (lf 136905372803273) (lf 3506559) (lf 15906349229)) (node (lf 1531963) (lf 16980582645) (lf 1531963) (lf 1531963))) (node (node (lf 1543675923) (lf 1695823) (lf 3522847) (lf 1543675923)) (node (lf 99517145063557) (lf 778327) (lf 3473761) (lf 99517145063557)) (node (lf 35737416605737) (lf 139104127590573) (lf 109962437656616) (lf 35737416605737)) (node (lf 12685107381) (lf 17249018101) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 4630585349) (lf 9445602264933595545760) (lf 9445872513900345131228) (lf 4630585349)) (node (lf 188423) (lf 123709085573265) (lf 3424567) (lf 188423)) (node (lf 26940786663433) (lf 9003074085041039229092) (lf 3408241) (lf 26940786663433)) (node (lf 12550840499) (lf 141303419363505) (lf 1867876) (lf 12550840499))) (node (node (lf 4764917767) (lf 127008023044231) (lf 141303956250817) (lf 4764917767)) (node (lf 990895282450497676) (lf 15101255833) (lf 3342661) (lf 990895282450497676)) (node (lf 1532079) (lf 9076843046387410583718) (lf 3219847) (lf 1532079)) (node (lf 20804157478) (lf 2007267) (lf 20804157478) (lf 20804157478))) (node (node (lf 92919001325703) (lf 5436448837) (lf 3547567) (lf 92919001325703)) (node (lf 12953329809) (lf 1567320846287716428) (lf 3342667) (lf 12953329809)) (node (lf 3288719375) (lf 62129722662957) (lf 109960827043856) (lf 3288719375)) (node (lf 16845856923) (lf 16980549813) (lf 16845856923) (lf 16845856923))) (node (node (lf 1220629) (lf 5436465167) (lf 3408169) (lf 1220629)) (node (lf 125906229502117) (lf 53332690051153) (lf 3375461) (lf 125906229502117)) (node (lf 62125695639569) (lf 1957999) (lf 109964048269376) (lf 62125695639569)) (node (lf 12953559221) (lf 1024123) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 10000343173) (lf 55530505183301) (lf 9335178535360133824700) (lf 10000343173)) (node (lf 1253401) (lf 1761367) (lf 3178813) (lf 1253401)) (node (lf 1333091880732508168) (lf 1612349146651181126) (lf 3539313) (lf 1333091880732508168)) (node (lf 1482805) (lf 9445818464107209818288) (lf 2064508) (lf 1482805))) (node (node (lf 11208351879) (lf 1477224663142154308) (lf 3187075) (lf 11208351879)) (node (lf 1288081172622131214) (lf 16711950537) (lf 3342663) (lf 1288081172622131214)) (node (lf 4094009381) (lf 128108608659625) (lf 3473789) (lf 4094009381)) (node (lf 106115288703145) (lf 2023603) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 7379454317793297612932) (lf 6241755205) (lf 3375385) (lf 7379454317793297612932)) (node (lf 1351717) (lf 16980386013) (lf 3490135) (lf 1351717)) (node (lf 12819243183) (lf 13429788193594314162220) (lf 105563317338136) (lf 12819243183)) (node (lf 68723839311931) (lf 16577781975) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1243022085866012676) (lf 14027448519) (lf 3522857) (lf 1243022085866012676)) (node (lf 1368103) (lf 1585320401323032608) (lf 3359079) (lf 1368103)) (node (lf 132503030849705) (lf 7449927759) (lf 131954281152576) (lf 132503030849705)) (node (lf 12685058221) (lf 8255135803) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 13221601413) (lf 112163609419908) (lf 25636585566) (lf 13221601413)) (node (lf 1261025489527685128) (lf 1540278906820018198) (lf 3440961) (lf 1261025489527685128)) (node (lf 8560118009301034123428) (lf 128108608413863) (lf 3375481) (lf 8560118009301034123428)) (node (lf 103916265447589) (lf 1007699) (lf 125359358771296) (lf 103916265447589))) (node (node (lf 1122313) (lf 114912455614661) (lf 3260675) (lf 1122313)) (node (lf 6509830169) (lf 123159665246360) (lf 3457353) (lf 6509830169)) (node (lf 15906250925) (lf 136905372803301) (lf 3383707) (lf 15906250925)) (node (lf 136901614280873) (lf 1859795) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 6493974569610265067656) (lf 14832738501) (lf 3490073) (lf 6493974569610265067656)) (node (lf 55528894341157) (lf 6510338135) (lf 3318163) (lf 55528894341157)) (node (lf 12819226767) (lf 132507057823917) (lf 123155503644696) (lf 12819226767)) (node (lf 11658900736126696767532) (lf 3080313) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 99516071190661) (lf 16040714383) (lf 3309867) (lf 99516071190661)) (node (lf 6912598055) (lf 1876069) (lf 3178861) (lf 6912598055)) (node (lf 106114751766673) (lf 132507192058031) (lf 117661166649416) (lf 106114751766673)) (node (lf 12886466746) (lf 138555311210682) (lf 12886466746) (lf 12886466746))))) (node (node (node (node (lf 1204359) (lf 175926222913568) (lf 1711436586065559612) (lf 1204359)) (node (lf 1677910023) (lf 62128917192777) (lf 3522869) (lf 1677910023)) (node (lf 95668787273862) (lf 1603336999258325028) (lf 3309935) (lf 95668787273862)) (node (lf 434227) (lf 1657386792662171696) (lf 136352864600136) (lf 434227))) (node (node (lf 4764803079) (lf 127008023060679) (lf 141304224686273) (lf 4764803079)) (node (lf 10805797013) (lf 9076798001593970114710) (lf 3178821) (lf 10805797013)) (node (lf 163831125229612) (lf 9076870068535266394310) (lf 3506553) (lf 163831125229612)) (node (lf 9002857884217955877012) (lf 1666398938913718322) (lf 131956831289446) (lf 9002857884217955877012))) (node (node (lf 40133852274697) (lf 1695949) (lf 3449251) (lf 40133852274697)) (node (lf 53330676293649) (lf 68725987057755) (lf 3244363) (lf 53330676293649)) (node (lf 15906218125) (lf 136905372803241) (lf 3539327) (lf 15906218125)) (node (lf 4094124083) (lf 16712114405) (lf 4094124083) (lf 4094124083))) (node (node (lf 1812127763) (lf 5436465223) (lf 3211559) (lf 1812127763)) (node (lf 125906229469349) (lf 778319) (lf 3490145) (lf 125906229469349)) (node (lf 62125695672361) (lf 139104127393965) (lf 1376296) (lf 62125695672361)) (node (lf 139100906021045) (lf 17249018041) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 2483200005) (lf 9445602264933595480224) (lf 9445872513900345131196) (lf 2483200005)) (node (lf 712727) (lf 6107586579) (lf 3473719) (lf 712727)) (node (lf 26940786647049) (lf 9003056068993060733092) (lf 3441009) (lf 26940786647049)) (node (lf 12148170899) (lf 141303419347121) (lf 1884262) (lf 12148170899))) (node (node (lf 10134560903) (lf 963883583378350214) (lf 1157563659344281824) (lf 10134560903)) (node (lf 990895282853150860) (lf 16711868617) (lf 3211591) (lf 990895282853150860)) (node (lf 12483674284) (lf 9076870068535266164902) (lf 3391869) (lf 12483674284)) (node (lf 20804157462) (lf 2007219) (lf 20804157462) (lf 20804157462))) (node (node (lf 110512261111943) (lf 6241787981) (lf 3383707) (lf 110512261111943)) (node (lf 15101075617) (lf 16980353243) (lf 3359063) (lf 15101075617)) (node (lf 7449485359) (lf 68726792429645) (lf 1179664) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 16443547829) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 29138736029715) (lf 6375989319) (lf 3424553) (lf 29138736029715)) (node (lf 125906229436549) (lf 1585320401457348688) (lf 3391845) (lf 125906229436549)) (node (lf 62126769446929) (lf 7584211047) (lf 1572928) (lf 62126769446929)) (node (lf 139101174472885) (lf 8389615675) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 11074084997) (lf 55530236715013) (lf 9445872510601273245884) (lf 11074084997)) (node (lf 18143619768329) (lf 52232641372183) (lf 3350935) (lf 18143619768329)) (node (lf 1333091880732491784) (lf 1612349146651181094) (lf 3391859) (lf 1333091880732491784)) (node (lf 1387141674136125476) (lf 9445818464106941382832) (lf 123159664394326) (lf 1387141674136125476))) (node (node (lf 11208417415) (lf 1477220814650114056) (lf 3195139) (lf 11208417415)) (node (lf 1318945) (lf 15101141145) (lf 3375433) (lf 1318945)) (node (lf 7315365933) (lf 136905372803303) (lf 3506557) (lf 7315365933)) (node (lf 106115288703129) (lf 2056419) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 11611021453) (lf 7315497029) (lf 3408153) (lf 11611021453)) (node (lf 55528357437477) (lf 16980353229) (lf 3178845) (lf 55528357437477)) (node (lf 16040468655) (lf 13429788191944442740780) (lf 109961363914776) (lf 16040468655)) (node (lf 35738221977645) (lf 2039929) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 99516071190675) (lf 16040730831) (lf 3162411) (lf 99516071190675)) (node (lf 3154452519) (lf 1859683) (lf 3424615) (lf 3154452519)) (node (lf 106114751783057) (lf 7449927727) (lf 136352327729216) (lf 106114751783057)) (node (lf 139100905971885) (lf 16980599003) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 11074183301) (lf 1630279) (lf 25636487262) (lf 11074183301)) (node (lf 1261025489527668744) (lf 1540282755446259734) (lf 3473729) (lf 1261025489527668744)) (node (lf 8560081976655523119240) (lf 131407143526599) (lf 3408249) (lf 8560081976655523119240)) (node (lf 6936804533563976614036) (lf 1007667) (lf 126458870415456) (lf 6936804533563976614036))) (node (node (lf 22541666164743) (lf 14027399367) (lf 3293443) (lf 22541666164743)) (node (lf 6509830161) (lf 6376104027) (lf 3490121) (lf 6509830161)) (node (lf 12684992677) (lf 132506789388457) (lf 3408255) (lf 12684992677)) (node (lf 106115288604825) (lf 1859763) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 7674566190327676371080) (lf 15906480325) (lf 3522841) (lf 7674566190327676371080)) (node (lf 55528894275589) (lf 6510338127) (lf 3375457) (lf 55528894275589)) (node (lf 1450033) (lf 139104396091597) (lf 125354526933016) (lf 1450033)) (node (lf 11658900734477227950124) (lf 3080313) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 12147925125) (lf 1712209) (lf 3326251) (lf 12147925125)) (node (lf 10847144907794660253702) (lf 55531981545509) (lf 3309933) (lf 10847144907794660253702)) (node (lf 132504104607917) (lf 131407143362735) (lf 123158724870216) (lf 132504104607917)) (node (lf 12886466734) (lf 2072701) (lf 12886466734) (lf 12886466734))))))
set_option maxRecDepth 65536 in
private def p2689477 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a22d6c2210531 0x3940cfc19f075e 0xfb420e43af80fe 0x16c61ce841c8b5f) (w 0x1434277c53109dd 0x105c1d584128a1b 0x104e29e84ce8757 0x115420bc53d0911)) (q (w 0x16ce17085ae899f 0x13842dac5310a5d 0x10c00044e18806 0xdbc20d45b7807e) (w 0x10741cf81ae8b73 0x112c2a084910b77 0x16f626884d5088e 0x6ba2dfc3a50535))) (q (q (w 0x14f429d45c1830e 0x113c29d841e8b87 0x16541ac858c8b8b 0xec420645c78b22) (w 0x172e15d857a8b93 0xf7429d853d0a39 0x111c29083de8b9b 0x126a2e8c4e30b9f)) (q (w 0x14b426245d38a62 0x14ec29e84de898b 0x10722ebc2f30bab 0x176624c844f0a76) (w 0x176e2c582b70af5 0x177627c851309a5 0x139a241c4170905 0x177e25084e789d2)))) (q (q (q (w 0x10722f0c3ed0831 0x147c1ef45e38bae 0x14f424c45e5888a 0x81c2e7849c8bcf) (w 0x113c24c82068b9f 0x105c24c45e98a76 0x17b610381ad0bd7 0x4ba2f7c3b50345)) (q (w 0x1794242417b82f6 0x8422f2c1870336 0x98c20a45f18302 0x17d624481ac8be7) (w 0xeaa2fbc39f0835 0xf142c945f986b2 0x17462e882f28bf7 0x91423e84dd0995))) (q (q (w 0x63c0d145fd824e 0xf340f784108bff 0x49c221847e8c03 0x1214298851e88ff) (w 0x18162d882988c07 0x181e0fc83cd0821 0x15aa304c3f9025d 0xdbc20f460b80f6)) (q (w 0x183e09c812e8c1b 0x14ea308c5310909 0x17a420f45e78bce 0x184e0de83e88bd3) (w 0x107227ac53d09e9 0xe7c20e461587e2 0x18661fb82c28c2f 0x49a30dc2cf0495))))) (q (q (q (q (w 0x16c414d447d88fa 0x3240f982108b63 0x8a4112857c8c3b 0x17ae2f582048afb) (w 0x81230fc5230a65 0x111624284450936 0x65a310c3ed0809 0x14ec2d94445888a)) (q (w 0x113c2fa4623889e 0x17ae2f581ac8beb 0x1272297c5d30a5d 0xdaa2e9c46f0a46) (w 0xfec1e1462584be 0x914262850287f7 0x140e06a8110898b 0x112c2a084d50c09))) (q (q (w 0x6b42468491088e 0x148c268444785ba 0x107414cc2990a82 0xb74223839f074a) (w 0x12ee29184ba888f 0x181611c84d189c6 0x3d4223462785e6 0x1504291848c8c53)) (q (w 0x18ae20e81ad091b 0x11ec316c51b0871 0x50c1b5462f8002 0x48a318c30b061e) (w 0x18ce1b5813d0286 0x4ba314c21f0c51 0x148c237463583ee 0x18d231bc50f08df)))) (q (q (q (w 0x18b4263463583ce 0xbba316c2450002 0x61c0cb44e189c2 0x18ee2fa84b68c73) (w 0x6b231ec3a30359 0xb84179463f830e 0x7a40fd812e8c83 0x7ee16b861a83d3)) (q (w 0x110216bc2e10bc5 0xe3c31244418886 0xc34091830f027a 0x41a1c7c1bd01ce) (w 0xbac21844438072 0x186e27484d48bc7 0x1e42ff46258922 0x190e1d780090bff))) (q (q (w 0xf0a322c3ed0805 0xd9c097464787ee 0x10441fb83f90496 0xd9e0fd81e90756) (w 0x1072324c2e10c55 0xfb4324464b85c2 0x177e2ef82048c93 0x81a326c28705e9)) (q (w 0x464083464f82d6 0x14bc202411982a6 0x3140ec85ea8ca3 0x18940d84653830e) (w 0x2240c3829f0c4b 0x18a42c4465585ba 0x12fe27484be8caf 0x45432cc23908e6)))))) (q (q (q (q (q (w 0x15ba32dc16b050e 0x6f40e0856b0ca6 0x9fc16b465381ea 0xfb40838153072e) (w 0x117e226845e85af 0x31432d82d70b21 0xc7401c80f5043e 0x194c2b38049064a)) (q (w 0x61c32442d78af6 0x6e4329c56b0c93 0x195c11382d70ade 0x3d432442d781ea) (w 0x1562324c3c90ad6 0x196408942d785ae 0xf4432483e88cb3 0x81a16bc2d7063a))) (q (q (w 0xf243094649818a 0x10ec21c80008c27 0x197e1e3830a8cbb 0xbc232dc0490cb5) (w 0x314327466185c2 0x15962b2856d0b0a 0x8da1fdc29107f5 0x95c201464f8092)) (q (w 0x11d622684748cc7 0x6b4332c44d0925 0x19a60c780088ccf 0x8e2335c103025d) (w 0x19be024866d850e 0x49a243c44d090d 0x134417a462f8c5e 0x11ee23d81268ce3)))) (q (q (q (w 0x4ba263c4c70489 0x14420fac1f503ca 0x139627285118a26 0x69a339c119072d) (w 0x19de30386758776 0x115e242853108ad 0x1042242c4ef08d9 0xf1417a82c507ce)) (q (w 0x7041f446798776 0x12f233dc3c50846 0x1a40c944bd8a26 0x18ee0c3863a80d3) (w 0x14ec33ec6170359 0xbcc26f844f0912 0xa2c2a6453b818a 0xb8429d454d850e))) (q (q (w 0x2f4320467f850e 0x12402385488c83 0x1a061b2830c8a93 0x1224341c0850365) (w 0x19e422684ea8d0b 0x17ac0d681d10926 0x133c04e444d830a 0x3d434244938366)) (q (w 0x10d421980008cf3 0x10d60de86428867 0x19b2321c3e70245 0x11c231dc0490c76) (w 0x189414e44718a26 0x19b6043809c8c4b 0x10ec21c85b70002 0x10ee29184588873))))) (q (q (q (q (w 0x81c04c8459893a 0x140e281830e8b6f 0x1662342c2dd0b79 0x15f41cb85690cb6) (w 0x9d610f82750452 0x9fc125844d0c8d 0x16441cb839106be 0xa842bd85670cb6)) (q (w 0x87c13a8589044e 0xfa4191832501ea 0x31418e83d1078a 0x40c2b786290ab2) (w 0x115c0cd427582a6 0x89c2c44323813e 0xaf4114836686bf 0x18a41af827505d6))) (q (q (w 0x36432c4275878a 0x19cc1c8827f0b8e 0x15ec024863b0b22 0x159c2b5865506be) (w 0x9d433d81b90232 0x3d41e8821f07d2 0x1564192831d0072 0x15ea13ac3c507fe)) (q (w 0x1644223835f0cfe 0x156407a821f0ade 0x9d613a84210846 0x27218ec4590139) (w 0x7d421a43258092 0x2721b3c3c90206 0x113c22a8391810a 0x89c2bd80490cf2)))) (q (q (q (w 0x3d410f84470b12 0xd9c2b38559018a 0x7b40d142278072 0x153a21ac09900da) (w 0x10d405b80c300c6 0x112c24881b1030a 0xa7c11f824109aa 0xa5404482dd057a)) (q (w 0x15ea061c2eb043e 0x12dc061835f0cde 0x6e407a821f08aa 0x15bc21685910792) (w 0x9d42ca82d7044e 0x40c2b3815302b2 0x9d42ca86230ab2 0xe41b381068187))) (q (q (w 0x36408940398186 0x3d432985948187 0x11aa01cc03904ea 0xe20acc4890a7a) (w 0x72c1e140398566 0xe432b41cd839a 0x89e15985888073 0x44211fc25f0619)) (q (w 0x214249424188ea 0x8a411282bc84eb 0xeec09c81a0844b 0x106209cc13d081e) (w 0x148c2a042d786de 0xccc17d832c86bf 0xc6c1cc436787a2 0x3cc0d0431b872a))))))) (q (q (q (q (q (q (w 0xe02095c12b031a 0xddc2fe427984f2 0x150420d439586ea 0x13c221ac4f70a46) (w 0xd7c27b444b8a46 0x113628984f886bf 0xd162bd83450b21 0x1482227c07b033d)) (q (w 0x115e1ec84070c3e 0x17342d7445987da 0x5400b819e8913 0x13561ac840e802b) (w 0x13c62c8836f0b1d 0xcb227cc1550c1d 0x63427c45218066 0x6a610881a30352))) (q (q (w 0x15a61d683bf0341 0xc5a220c4410001 0x1294251457d85f2 0x153c0b685908947) (w 0xd7e1af841e8b33 0x4ba27bc52309ed 0xc9a0f1c1f103c6 0x129423241f185f6)) (q (w 0x7bc0d4820c88cb 0x6c0a080f28353 0x1a60e580688283 0x4e20e5c3cb0d01) (w 0xf241c7413983ee 0xe3e21f800083ef 0x221bc4370001 0x11240094001887a)))) (q (q (q (w 0x10f623b81268027 0x912093c479024d 0x1324122443f8986 0x11de26582448893) (w 0xe9a122c4cd0489 0x14641d344798a2e 0x118e29e8462874f 0x4a23cc53108f1)) (q (w 0x13a422e40138a26 0x10f6295843c88bb 0x10da21fc52b087d 0x14b409344378a5a) (w 0x129628d84a8824f 0x2254c51b0961 0x141422440018a0a 0x12ae26e84aa8893))) (q (q (w 0x136a258c4dd0965 0x13741c744b389ba 0x11de26e8476871f 0x4e2230c49708c1) (w 0xd040fb4139879a 0x151c33281ae83ef 0xf6c3018198892f 0x18dc1c544c3830e)) (q (w 0x5b4022828b022e 0x132604281ae82db 0x172265c0c50c99 0x68202ec15502ba) (w 0x4ae095818d003e 0x2ba253c4a70431 0x8ea266c19f0282 0x19c411d44db850e))))) (q (q (q (q (w 0x104409e860889bb 0x50c07944e98756 0xeec0d081a3003e 0x68a282c3ab0822) (w 0x4ba095c18d0256 0x19720bec17d02ee 0xb6c30a45138106 0x146607d857c8a2f)) (q (w 0x16ea28dc0830c59 0x19941708523810a 0xf8c28e85c30a52 0x18ba295c59307c7) (w 0x44c0d680db0312 0x10f424a81de8a5b 0x11dc27f835683bf 0x10c01f844086af))) (q (q (w 0x14f62ea82f08a63 0x11040c48083035d 0x35c07c80f708fe 0x175608b811501b6) (w 0x62e041818b035d 0x14c60c585310ba9 0x4540d582ff08f1 0x10420d5c09d022e)) (q (w 0x422942ff87f2 0x3c03a80870003 0x27c04e81170316 0x114e23a845f0cca) (w 0x11e621f84d70599 0x14c22eac2e1083d 0xe2a301c66508ea 0xa1c11d81170602)))) (q (q (q (w 0xe7c0d646098092 0x18561f9864a8c1f 0x144a30fc03f0cd9 0x170c2dd4513810e) (w 0x188e27584df0cca 0x19121f7c3ef080d 0x53c20d46298b6a 0x18de0a7841e8c5b)) (q (w 0xfc04e802b0225 0x198201fc47508be 0x13f41aa463b817a 0x120227ec133087e) (w 0x441844481887a 0xd5609983548c97 0x199404e810d0361 0x4404f410d88be))) (q (q (w 0x18d60ad86348ca7 0x6ca32ac3a30631 0x7541f746578296 0x6000807487df) (w 0x15f2016c02d0631 0xc5203ac14f0296 0x8622bec26f04e6 0x4256809f0092)) (q (w 0x10c32946598882 0x27403284408ca7 0x43e08780db013e 0x14a2016c02b0059) (w 0xbe4181465b88be 0x192e06d864a8cc3 0x19b612a82590611 0xe8c329851b0219)))))) (q (q (q (q (q (w 0x19b427e83050612 0x8e201fc45f007e 0x1402086c2190446 0x10721aac35508fe) (w 0x12d408644fd87e6 0xf82086c441095a 0xf3433b44ad8cb6 0xbcc13584188a03)) (q (w 0x194000451b85be 0x9b613682f28ca7 0xa9a32dc1d50409 0x3ec08942e985d2) (w 0x19be00781128cdb 0x19c606d8043022d 0x88a339c2e10911 0xe6c28d44b18962))) (q (q (w 0x19de1f9841a8a37 0xd4e23b84ff06a5 0x11f227fc50906f1 0x8ea284c16102ca) (w 0x196a268c2f309a2 0x4521f7c3ef0a5e 0x812297c2070ba6 0x3dc29745d38946)) (q (w 0x127421d83908cf3 0x19fe0ea867b840a 0x130433f85090c05 0xbb423b82450476) (w 0x12416382c905be 0x10c325801285db 0x1974126825301b6 0x139c0c5861f05ea)))) (q (q (q (w 0x14dc332845f0896 0x100c29c85330a6a 0x59423d85fd069e 0xd3c122401382c2) (w 0x16d423784030a62 0x126424d849d082e 0xb7c16d8013040e 0x1072009c3ef07da)) (q (w 0x181417a424d8a7a 0xfbe2ec820484a7 0x117c263818b0871 0x13ac10b82150cca) (w 0x10e602482f509ba 0x1422225c1850991 0x1214089447b871e 0x121617c80fb060e))) (q (q (w 0x10e224dc2370446 0x43221cc2db05be 0xa407d8255042e 0x1a0c0c5823b0472) (w 0x118c20b84bd016a 0x21404e845508b6 0x117c1c840298092 0x9c418c410d89d6)) (q (w 0xe4607d82f90a32 0xcb4193815b025d 0x10441b083b707f2 0x117c30f445b8756) (w 0x14c607d827489bb 0x1a0c299c48d0b65 0x14de1fc840e8a6b 0x15ea29cc4cf0315))))) (q (q (q (q (w 0x62c23d453d8092 0x128c332865b040e 0xcba23dc5af0a8e 0x84c11b45d986fa) (w 0x6b433284fa8c0b 0x62c30f86588c97 0x11ac239841708ba 0x1946328820488e7)) (q (w 0x11de16f82db08ed 0x107423d84dd0a8d 0x754284847709bb 0x45408983010ca2) (w 0xfb410b821508e6 0x4e176801288e7 0x142430f84b1046d 0x62422f84530976))) (q (q (w 0x18ac2a385410502 0x11cc009841d0a76 0x12340c5423787da 0x9141bc84410836) (w 0x11dc16f82db0a0e 0xfb410b821508f6 0xc2420082f085db 0x128c27784e7040a)) (q (w 0x151c29f854501b6 0xbb4009841d08f6 0xfb411b80f701f2 0x4c06d84dc846f) (w 0x8dc07d8473090a 0x43c089401387da 0x117c23a86030c3e 0x5860b08678821f)))) (q (q (q (w 0x8de16f82db098d 0x117c23a85090355 0x151c29f83a50312 0x131c1f885170c56) (w 0xe3c11b853b0502 0x20c10b82150a26 0x14b20d5c493010e 0x114c332847502ca)) (q (w 0x584141823b0982 0x6ac24980870106 0x36c260849a85db 0x9142548513021e) (w 0xb7c16d82ed046e 0x36e0d58493010e 0x13bc18380d70a59 0x14fc1d1866508ea))) (q (q (w 0x43e20e862b0a8e 0x17ac2f681310bf9 0x43c1cf83f307e2 0x36c29d82810506) (w 0x124c04180870356 0x14e404e408382c2 0x196206dc5130cba 0x151c332845f0316)) (q (w 0x9c41408626821f 0x43c28b841f098e 0x85c10a80db046e 0x170c33b850881b7) (w 0x193c26084b70c06 0x141c25483790446 0xb7c23b8237048a 0x42c01f410f85b6)))))))) (q (q (q (q (q (q (q (w 0x130425c845309de 0x43c14184390476 0x3ec0b082df05b6 0xfe04180f901b6) (w 0xdf409781c503bd 0x57c1cc839706c2 0x42e10282070262 0x139c28b847905e1)) (q (w 0x42c24c84a10b86 0x134413f82810506 0x163c19b80db007e 0x58404180fb01f2) (w 0x163400985950842 0xe0c29581950af6 0x18aa009c53d0ade 0x2d201fc3f30312))) (q (q (w 0x10ec23184e304da 0x20e042809d08aa 0x19f206dc5f508d5 0x19c4329410b8b86) (w 0x10ec237809d013e 0x1594297849d01f2 0x16042b6858502d6 0x43e29e8109032a)) (q (w 0x11bc25d85110c11 0x1634103849d093e 0x43c2b7859102d6 0xe0c1a240138026) (w 0xf240dc842d07d2 0x43e295801307a6 0x5860bf8179025d 0x43c02485310b1d)))) (q (q (q (w 0x6e421683e9066e 0x14ac1e983c90026 0x16640668210821f 0x114c28a417f82be) (w 0xef419641ab8716 0x20c01441c5854e 0x1644143804905c2 0xfb421c84e08053)) (q (w 0x16541a582870052 0x14ac2c685910846 0xa608780130af6 0x1241a5817f0355) (w 0xbd2041c591050e 0x165428282c5021a 0xf2408481950106 0x1644143858d0092))) (q (q (w 0x15ec0f6852b0372 0x4e08780130052 0x4a014c1830421 0x56c0834013817a) (w 0x17a2041c32d064e 0xabc009410785c2 0x88a009c5890a56 0x43611d82350082)) (q (w 0xc52087c57d05e5 0x43e087826b04ce 0x7fa0bfc4e70a4d 0x6a20c1c1fd025a) (w 0xd6420641a9879a 0x7f62a2841e8357 0xa6a0ffc0310a41 0xa1c2e84217873a))))) (q (q (q (q (w 0xd74076830c846b 0x99e1e883e8846f 0x9b619380390651 0x16b41b7861b03f9) (w 0x9fe17d830c83fb 0x197a141c33d07d1 0xd2414dc33305f6 0xa0e210828285db)) (q (w 0xf4419982fb04d9 0xf4419983e88613 0xd642e48282868b 0x177418c4283878e) (w 0xe5e17c830486bb 0xe661f685cd0835 0x17c214ec0890539 0x72427c43bd836a))) (q (q (w 0x14720e4c211041a 0x10061ee83f3882e 0xf0e1e382fb0785 0x1076247844d0631) (w 0x13220e4c1c9033d 0x61c1ee85290cca 0x90612084f28873 0x314042862305e1)) (q (w 0x11060c384c88877 0x81a229c0fb0c7d 0x199422044638176 0x11ee1ac830c88e7) (w 0xc0c242c50d0709 0x6760ce830c891b 0x6aa223c0fb088d 0x7b405541ab8796)))) (q (q (q (w 0x2ec10240cf819e 0x126e1ac85368927 0x135224ec2fb061d 0x5141b544a98796) (w 0x12de0b583888963 0xfa225cc5d7083d 0x2aa260c3c90372 0xfa2055c0c900f6)) (q (w 0xcdc268c3c50842 0x13762df81b089ab 0x682270c1570701 0x5ea271c0e7031a) (w 0x5d4090417b82e6 0x8c07844f98206 0xc3432f813f0a0b 0xd642fc840d076e))) (q (q (w 0xa1c129413f8842 0x100620081ac84a7 0xb461688369081d 0x103e04a82950579) (w 0x8721afc35f062d 0x40c2ec450784be 0xf3c0f084e28a13 0x13405041e1836a)) (q (w 0x98c0a38368809b 0x138e12782cc84c7 0x18fa286c6650c7d 0x872289c3db07e6) (w 0xf4413645218046 0x126e1e5849a84db 0xa0a1e1c3d10785 0xce427c42838842)))))) (q (q (q (q (q (w 0x2ae0f680aa89f3 0x41a284c3390a11 0xf1c09f41078182 0xcac1d9832e827f) (w 0x4fe19e813e8657 0xeac131c263015d 0x143607d850c865f 0x3ec03a80db0221)) (q (w 0xb4032838e80eb 0x66c18381b10022 0x11ac30884ef082e 0x36417c818708da) (w 0x95c10c401181f6 0xc1c182800d0466 0x44089850d09e6 0x3ec18c847d0956))) (q (q (w 0x3640c3807505f2 0xfd414783a6801b 0x131c25282188023 0x10cc253402d84ae) (w 0x4cc006802d0022 0xc1c182823304ae 0x4441c8850d09e6 0x3ec18c8113004e)) (q (w 0xb3c303400d85f2 0xd1c268401187ee 0xb612f83aa804f 0x6b203ac25d0a41) (w 0x18f418b40db838e 0x8ce11083148433 0x5fe1ec817f05e9 0x23c12bc2e50b61)))) (q (q (q (w 0xf6428e84130b86 0xa2c1448584851f 0xb3e16a84148517 0xbd60a581510711) (w 0xbc2183c5d705ad 0xc0a18ac2f3049e 0x156210ac5fd042a 0xc662c483038566)) (q (w 0xe462ca84210b21 0xe3e1c7846901fd 0xe9e271844909b1 0xbc4179831504d6) (w 0x145c10284a109ce 0xb8420f80c10b5e 0xbc42e9854685e3 0x29405642f18182))) (q (q (w 0x7e002801f0036 0xb2056c2870711 0x3640cd402d84ba 0x48400b811c8337) (w 0x51c0a280ae802f 0x10fc26b82ca828f 0x1064134838484bb 0x144428e85c306e2)) (q (w 0x8b419642cb8a4a 0xde21fac3d5020a 0x14841864379829e 0x8be019822e8827) (w 0x114a21fc0b90139 0xc12224c46b082e 0x112408842418482 0x106a088c0d901f6))))) (q (q (q (q (w 0x3d434144698b86 0xc34282830a8943 0xb74342829e894b 0x1474332810a853f) (w 0xa5c0d9410b8a52 0x4d409b8304852f 0x12ae1b78106894f 0x199407d86550359)) (q (w 0x131e28e84f50a52 0xa5a26bc049022d 0x14a4263810b0cca 0x125c20f410b81f6) (w 0xb7404486850b7e 0x7660ec82f0852f 0xa7c2df83130c55 0x22414b82dd0d0a))) (q (q (w 0xdbc17084b8852f 0x3ca189c287053f 0x16fc24b401f803e 0x2242d785bd01e7) (w 0xa6614c82d6892f 0x15041d084f70465 0x8841b782d70532 0xa6606c81968467)) (q (w 0x106616f83750831 0xe2613483710711 0x119a263c0490475 0xc5a26cc0ff024e) (w 0xdbc16b83178736 0xe6e13585fc85af 0x77621e849503b9 0x1aa138c2710bc1)))) (q (q (q (w 0x9bc138406b80f2 0x9c609881dc84df 0x6dc03d81ed0999 0x7bc2148210887b) (w 0x10f6064843c892b 0x45a266c00b0cdd 0x67a271c00b001e 0xcc41854505836e)) (q (w 0x14ae1b280f08a1b 0xe2a286c2fb0a19 0xfe4168452d82d6 0x4e40bd84e903c2) (w 0x7bc24a83bd02e6 0xea42f74139879a 0x78619a849c82f7 0xb460e981d708f9))) (q (q (w 0x105402b805906d1 0x39c0f04057815e 0x39c02b4059879e 0x7e40d1819f0776) (w 0x3740cb4057879a 0xeec2f940dd83ae 0x68c02b80e100b6 0xebc1e6819f015e)) (q (w 0x4e6214813880af 0x8ea0f0c3730835 0xde41014369849e 0xdcc1c343798836) (w 0xef613c832886e7 0x11f61a38175002d 0x186c226854505ad 0xcec133449589a6))))))) (q (q (q (q (q (q (w 0x72e07181ca84cf 0xa7224ec37d0651 0x7e4227429d86ba 0x113e283830c86bb) (w 0x134e03d81f5033d 0x5ea297c4a30a29 0xdca03dc07b03f2 0x84283417b8c5a)) (q (w 0x694010c30f061a 0x6ba1b9c3b3076a 0x38409743b38bee 0x7d40d1819f031a) (w 0x7de12181f6876b 0xe3a121c52f040d 0x87431842f585ea 0x4bc335849c871f))) (q (q (w 0xbb2283c3b707f2 0xfa2109c3850426 0x4d40ee42ed878e 0xe1427282f2826b) (w 0x139627a800c870b 0x13920aac15509d1 0xc1427984ed08ea 0x13960c382f901b2)) (q (w 0xeac1fc8143003d 0x50433a401f8a02 0xc2c295830e89db 0xdc19645018796) (w 0x11ee1e5847a806f 0xcb216bc54705ad 0x126c0b043bd877a 0xd861b0812e8a57)))) (q (q (q (w 0x114a297c1d105e1 0x179c30b44538906 0x111a241c5eb040a 0xb429044478442) (w 0x12a41db865f061a 0xcf41ac8421078a 0x9fe198827e805b 0x199a254c16b0955)) (q (w 0xd7e1af85470746 0xc255c21d0a01 0xb460b182d08a03 0x712099c13306a9) (w 0x6d409c41c587aa 0xd561d483728273 0x3202bc1f900ad 0x7e42ff400d81b2))) (q (q (w 0xf4426a4373879a 0xdbc1af860c8753 0xeac1fc836086bf 0x18920f4c1e90822) (w 0xa76044829d0746 0x4aa1afc0fb06bd 0x7a1b0c3cd03ce 0x7e416a86070022)) (q (w 0x2bc27682ce803f 0x7e416a83cd04c6 0x16e200fc01f084a 0x96c10e4263862e) (w 0xbfc097423d847a 0x1042167c3cd03f2 0x4ca17fc3b7075a 0x364191413383a6))))) (q (q (q (q (w 0x87e10f86048647 0x5de107817709d1 0x83e10282d1040d 0x55610681550421) (w 0x8360e0842304cd 0x95a133c1c104cd 0x19942a384910c36 0x212bc0890b82)) (q (w 0x5b42a7400181f2 0xeac1978349019a 0x95e12b856a82db 0x1ce219845100e5) (w 0x3dc31f406580ca 0x556214815485a3 0x9fa197c47f09fd 0x61c14c43ad8796))) (q (q (w 0x121c266819a8533 0x13941cb84f308ea 0x66e07d818701b2 0x18940d883a10839) (w 0x884044829d074a 0xa762c3822181f6 0x17e409f83b70339 0xcf41ac81ab0506)) (q (w 0x1cc13884e2833b 0x16f407985b080e7 0xe740fe408f811e 0xb9404740f38466) (w 0x7f60b385fc811f 0x3ca093c1d7024d 0x12040b840f385ba 0xa5c342821682e3)))) (q (q (q (w 0x45a10bc2dd0112 0x5ac26d852d0602 0x144425e8471050e 0x7c61bd81f0822f) (w 0xc9a063c0c705e5 0x152a119c3290886 0x15ea138c0bb0172 0x10fa023c54f008e)) (q (w 0xdc420f4045808a 0x2c04c428385be 0x34c031400b813a 0x26619c850680c7) (w 0x195a122c2c70489 0xa5e2e783dd07e6 0x2740c480250c5d 0xa5c0d781b30016))) (q (q (w 0x14a4332818b08be 0xccc187400b87ba 0x6ce00c8632804b 0x18e214bc33d05d9) (w 0xeb2172c0d908a6 0x170c1d942ed86b2 0x16d431043018cca 0x2b219cc3d90a3e)) (q (w 0x18a428f40ad8486 0x24c153424387c2 0xc9c0ad83808127 0x113416b4371865a) (w 0x10da16bc48f0cca 0x10240d1406f80de 0x7c21cbc3cd0776 0xbe4120439d8452)))))) (q (q (q (q (q (w 0xd6c185424181f6 0x4a41c0435b867a 0xe96024866c8743 0xae020802b0139) (w 0x29201bc0370105 0xbec01240418582 0x10d428c4025878e 0x13ec33280fb0c1e)) (q (w 0xb5c26e42c18a32 0x86216bc0fb092a 0xa210cc66509ee 0x2c42444029819a) (w 0x56434140b18136 0xc3c12f81b2819b 0x15020acc0e9061a 0x6ce20d85470432))) (q (q (w 0xe2a10cc2dd092d 0xf1c1a2416782ce 0x5e40f1852a868b 0x78e1ea839c82f3) (w 0x5e211ac2e10469 0xcc40f14179884e 0xbec19a83f483c7 0xbec19a81ca8717)) (q (w 0x74130821c8397 0x1be038806e803b 0x3b41868145034d 0xf3c11b4071879e) (w 0x8de1488646828b 0x98603c807f0011 0xc7623180bb0639 0xe7613c812d07f9)))) (q (q (q (w 0xd64286807505d9 0xde412c84c480eb 0xafc1f68459080a 0x14a425183ed080e) (w 0x14742e1851f0b6a 0xe64244827307b6 0x3bc33481a2857f 0x832176c19f079e)) (q (w 0xcc40f8420d878a 0xd6e1e3835a83e3 0x2620cec3c70339 0x61c00640998762) (w 0x93e12783a6801b 0xe4c19481530465 0x164073844e82a7 0x13021bcc2fb079e))) (q (q (w 0xe9e1a38393885a 0xeb610381690015 0x1e002800700a9 0x141202ac1c7035d) (w 0x8ac0f8407d80fa 0xf4417d835b0496 0x39c11e8152835f 0xbec1ea832701de)) (q (w 0xf3c198850d04fe 0x9ac13485e082a7 0x19942a183b2838f 0xb020f8c4fb089a) (w 0xdbc0d9422b86de 0x1134006423d81f6 0x6c4089848f0086 0x1102006c0d90892))))) (q (q (q (q (w 0xc1c74043882e 0xbec1b88083048e 0x22416e82d68007 0x35e06b82408113) (w 0x13bc1a884a70c41 0x87c01241138b6a 0x135c07a80d506ce 0x12425d846f022a)) (q (w 0x304170824c843f 0x12dc10f850e8483 0x5ac143830906da 0x9361b685d4843f) (w 0x9a604280bb0759 0xf340bc812b02c1 0xe6a095c18103de 0x13f418a82f30262))) (q (q (w 0x8142ea86370a2e 0x149c25185c309ce 0x3042e785290a3a 0x5e612a866282c3) (w 0x51617d83310289 0x9ae06285df0995 0x84216bc1ed0ad5 0x32095c1ef0256)) (q (w 0x23c2c4400d81f6 0x15ec108c2af03df 0xc561e982bc85bb 0x16221a8c5330881) (w 0x16221adc19504ae 0x61c006439b855e 0x1f6075807c801b 0x8ca075c63b0ab1)))) (q (q (q (w 0x1d40d543ad8702 0x67204cc1cb0132 0x7dc1bc407580ea 0x16619982fb00b2) (w 0xdb4143821309b5 0x67619982fb04da 0x67203ac3c700e9 0x15042a184bb0a22)) (q (w 0x72e10d824a833b 0x11fa0fbc477041d 0x127c324421383b6 0x15bc0b58049022e) (w 0x86e009856a822f 0x2a20b3c34d02cd 0x2ec2ae40418082 0xdec114832a8153))) (q (q (w 0xf4419b8392869b 0x20c123850086f3 0x9e617d82790702 0x12721bdc42100e9) (w 0x1621d8c2ff0206 0xf9419d82fb02b2 0xfe40c883c280b3 0x64615c855882b3)) (q (w 0xc6210ac4a70429 0xdfc13c43b3811e 0x127213cc33307a2 0x116c0f482ff0072) (w 0xcdc1e883c503e6 0x8fc0124039885a 0x129409f83a0847f 0xaec2ac413f878e))))))))) (q (q (q (q (q (q (q (q (w 0xdb425083288577 0xe86116832a85ff 0x72e07781cb0049 0xe741fe812d0465) (w 0xe3c0c782490786 0xf2400182fb0012 0x674126423387a2 0x8fa0cec3090092)) (q (w 0x162a11fc33305f6 0x12c40cf424d8556 0x3bc010823f061a 0xc150822d0466) (w 0x162c15581ee8007 0xf4400182bc8467 0xbac1e483b3012a 0xccc17d83790466))) (q (q (w 0x15ac0dc83450846 0x8cc1d981090026 0xe2b3856b0462 0x3541b684850609) (w 0x8b417b85690656 0xebc004810507ea 0xa1c1a581ed0bfe 0x1642c8858d0b2a)) (q (w 0xbac1d98095057a 0xde40dc82310466 0xf24133820d0676 0xe04780030ad6) (w 0xeca02cc28b0aa5 0x8c411982eb081e 0xfec0f182e883db 0x51409783c9031a)))) (q (q (q (w 0xdc184837d0ad6 0xecc04a82bd045a 0xf44118823305d6 0x9d201bc2fb066e) (w 0x29c02f854904e2 0x15e202fc0030766 0xc6c0af81070a6a 0x73c02f81a307ce)) (q (w 0x3d401a80370772 0xd9c00e825f04b6 0x8b40d781ff0496 0xdb40f183370006) (w 0xf240c683fb03ea 0xbac1d98095057a 0x15ac0a2812f0462 0xbec119830906fa))) (q (q (w 0x734035403587a2 0x20c15082a50012 0x6341fd81cb006a 0xcdc1e483d1025e) (w 0x78c2b5814505f6 0xbac1d98095057a 0x8cc184837d0462 0xde0098566806b)) (q (w 0xecc119856b006a 0xdec01b403583da 0x8c4119856b006a 0x164201ac3b303da) (w 0x15ac2b38013043e 0x4a01bc2330766 0xdc2b18575033a 0x8cc00183b30ad6))))) (q (q (q (q (w 0x15ba009c1ed006a 0x74433d40358006 0xf401980090bfe 0x40c28484f908fa) (w 0x15ac0de83d10792 0x4c01a83b3018a 0x4141d040378466 0x171202fc33b0012)) (q (w 0x27c0e2845505b2 0x8b4090803d005e 0xe34004802f820a 0x1e415e805f06da) (w 0xdc1da806d00fe 0x8c417583c9012a 0x15ac0de83d10c26 0xcec01a83b3018a))) (q (q (w 0xaf201ac2330026 0x10c201bc26107ea 0xdcc004403d83f2 0x4841178431045a) (w 0x55c1bf8017065a 0x5e01b83b50206 0xea01bc03d0345 0x13842db827d0102)) (q (w 0x684017815f0236 0x98415e85e303f2 0xc8418f803700da 0x2541b68017077e) (w 0xc11882eb0792 0xf442b58613037a 0x31401a80130676 0xaf200bc3b30466)))) (q (q (q (w 0x25403f807900be 0x8cc175856b0766 0x5c13683bf006e 0x8c411982eb0792) (w 0x15ac30981bd0006 0xd4009833b07a2 0xc0c180030ade 0xabc10c85888007)) (q (w 0xe00182dc8027 0x95c00bc39b0af5 0xbe1d98003032a 0x37c06c851105e9) (w 0xd61028445093e 0xde0a581510159 0xee1d9835b0005 0x10840f483b10385))) (q (q (w 0x2541e883370752 0xf1400181950766 0x17e12a810c807b 0xccc17d84130535) (w 0xd94335836680d7 0x186403584ab0546 0xbc11883c50492 0xf0419982fb0076)) (q (w 0x6540c9800500d2 0xbc42b740058006 0x103420a842303a2 0xeec002824b06c6) (w 0x11a422a4005878a 0x74c01584d880d3 0x81c10281ad0262 0x106c2a384a30cca)))))) (q (q (q (q (q (w 0x1a405e856f030e 0x52415083c307d6 0xe041b88109041a 0x8dc1258363027e) (w 0xecc1e88311000a 0xc241b68003032a 0xccc01782fb078a 0x1d2002c1fb0076)) (q (w 0x8c41e284210132 0x142c54069805e 0x1601d82ab00d2 0xccc17d83d10759) (w 0x7ec1614075825a 0xa440e683710546 0xccc17d83c507a2 0xec034800507f2))) (q (q (w 0x24149815880f3 0x1e4125823f01d2 0xf1400280750716 0x1042002c0690076) (w 0x17b40e8815f0c86 0xfe40c380c50bd6 0x1ac1b2815b025e 0x162c00c83c5048e)) (q (w 0xa4c00480e9004a 0x9e41b380f50716 0x2541558225064e 0xccc17d83d10766) (w 0x65401d802f0462 0x15bc03480050006 0x8941938279041a 0xf441d980950556)))) (q (q (q (w 0xbc118833305f6 0x1400181950076 0x5bc2a7407580d2 0x15bc06285ed0b22) (w 0x102c1a2811900c2 0x7400c858b00ea 0xa4c00480e9004a 0xf14123806b030e)) (q (w 0x9f413b836701ea 0xc9c13c838b041a 0xecc04a82ab044a 0x8c419982fb07a2) (w 0xc0ca8069005e 0x24a012c03b000a 0x4bc1c5802502b2 0xd940ad827904f6))) (q (q (w 0x8940358367064e 0xccc0348005048e 0x65404a83d105f6 0x8c41e283b30006) (w 0x1601d82ab005e 0x7dc14184b500bd 0x151c23f864d05e6 0x58c25e84e70932)) (q (w 0x105c33281d303ae 0x17ac2f6848f0922 0x31414381870c7e 0x8140e984d8804b) (w 0x117424c80dd0056 0x122c24884170c22 0x119c0e981268057 0x62c04380ff006a))))) (q (q (q (q (w 0x9401b802b0b82 0x424106856f018a 0x65412b81870622 0xbc14383b30006) (w 0xaac2c580050b1a 0x99411140258076 0x5b416281fb04a6 0x1b403781f3095e)) (q (w 0x36402485910646 0xc4407c80bd0b1a 0xc0ca8257030e 0x162c002802f0766) (w 0xae211803b0556 0xb4406d816703b9 0x184420b85150532 0x30c236846b08ea))) (q (q (w 0x12408b82010056 0x164414380250ace 0xbc1d9800307fe 0x142c682ab0b16) (w 0x10c23540258076 0x3aa015c0490186 0x17ac0e8803d058a 0xaac2c580c5030e)) (q (w 0x15bc31f849109ce 0x16340158567041a 0xecc04a802f000a 0x16001803b004a) (w 0x15bc0fd852f0079 0x3d41a682ab0b16 0xec0128337000a 0xac0fd80388057)))) (q (q (q (w 0xcdc00280f5069a 0xec155858b004a 0xb843118640800b 0xae1438025810a) (w 0x272017c4730a8d 0xd441d94035808e 0x142ca40038006 0x23c2c4824d0006)) (q (w 0x161a8858a8007 0x15aa01bc1bd0ad5 0xbc2ea40398372 0xee1708160805f) (w 0xc0428e403d87c2 0x63c2b540438a52 0x17e0db856a808f 0x1860bc82850475))) (q (q (w 0x15aa034c0e10ad5 0x6942b5406b8342 0x1d60d1856a80df 0x15aa03cc1eb0ad5) (w 0x67c2b5407f834e 0x1de03b856a8107 0x15aa043c3cd0ad5 0x6d42b54093879e)) (q (w 0x29e0dd856a8133 0x15aa061c0e50ad5 0x7942b540d9831a 0x3760f3856a81b7) (w 0x15aa06fc0e70ad5 0x3bc2b540e181da 0x39e0ca80f081cb 0x15aa074c1f90ad5))))))) (q (q (q (q (q (q (w 0x15a42b54015802a 0x3b60d4856a81d7 0x15aa077c6350ad5 0x7242b540cf819e) (w 0x3fe300856a81e3 0x15aa055c0ab0ad5 0x10f42b540118022 0x41e09c856a820b)) (q (w 0x15aa02bc0570ad5 0xd542b5410d89a6 0x4661ae856a822f 0x15aa08dc5ff0ad5) (w 0x1ec2b5401f803e 0x4861b9856a80f7 0x15aa093c3610ad5 0xe5c2b5412d859e))) (q (q (w 0x4fe1d3856a8273 0x15aa038c0710ad5 0xbb42b5414b84c2 0x54e0a9856a82b3) (w 0x15aa095c12b0ad5 0x1f42b5415b8726 0x5160a2856a80fb 0x57e2c980030b1d)) (q (w 0x5860e3826f0471 0x10e1ef80850085 0x36e06c80db00fd 0x9320b1c1d50425) (w 0x163c042800d0436 0xc6417e82950006 0x1418c400d852a 0x4fc15580270b2a)))) (q (q (q (w 0x161e982950382 0x2f40d884cf0649 0xe42c58085030e 0x163414b82ab0632) (w 0x142b380fb001a 0xf4c14a842d05ba 0x6c2002c0030b1e 0xc5a006c0f9011a)) (q (w 0x9e0d9839f0c96 0x1d2046c2270b35 0x144a07cc0e90c16 0xa24063413f82a2) (w 0xe1c09b8202818f 0x244050416782d2 0x3a4016404b8096 0x92c1468062805b))) (q (q (w 0xfdc1b1820902ba 0x3fc1d58177025a 0x34c1e5842902aa 0xaa40f7406383e6) (w 0x5560df8566825b 0x15640aec2ad03dd 0x5be110857a82db 0x7bc0bbc2ab0b25)) (q (w 0x6362e186768307 0x5b60c1843902d9 0xfe4052800700c5 0x33c00f8011028e) (w 0xb542a780ff0756 0x2dc0f98429008a 0x12404d806d013a 0x1e2ac857b0ace))))) (q (q (q (q (w 0x41c05b80d30069 0x5742568559000e 0x5b40f782ab0b26 0x39410e4007825a) (w 0x156404280068023 0x30c041400782ba 0x170c131401f8132 0x165201ac36f09ea)) (q (w 0xd423540458b5e 0x25e04b81f080c7 0x162a04dc1230acd 0x2962c4809d855a) (w 0x1d2061c42701d9 0x159a03ac08703e6 0x19cc05240cf81be 0x1dc023806e81a7))) (q (q (w 0x1e603c807c80df 0x10202cc54d00b1 0x48408c81050282 0x17c093860b0192) (w 0x106069859503e6 0x1054057836300b5 0xa9c16c82ef058a 0x149c05084e70066)) (q (w 0x16400483d90122 0x4e41e080e501c2 0x46403d80ed0186 0x182c064812101f2) (w 0x1040f9808700be 0x34c2ca80a50b12 0x106213812a8067 0x17c03b804700e9)))) (q (q (q (w 0x82c02e812e808f 0x5f400a80790036 0x46402580d90012 0xcc068860b01f2) (w 0x7cc043858900be 0xac40698595008e 0x1640bf401b8b12 0x12e33985948067)) (q (w 0x17c0648041014a 0x32407880aa8083 0x17c217860b05ae 0x15a02cc2c505d6) (w 0x24402640578c16 0x7cc02f801f0012 0x17c02b401f808e 0x3241eb8059058a))) (q (q (w 0x2dc0688032808f 0x7a019c2b1008e 0x10402580330c16 0x6e05285890036) (w 0x6c00fc2b30b25 0x172a00dc08f0b12 0x57c159808d01e6 0x3c032403387ae)) (q (w 0x10606080a8801f 0x159a023c3470acd 0x5cc2b3404b80d2 0x15e0c08566809b) (w 0x159a02cc3410acd 0xcd42b3405b867e 0x17e1a1856680bb 0x159a032c0990acd)))))) (q (q (q (q (q (w 0x14c2b3406982ea 0x146028856680a7 0x159a027c04f0acd 0x40c2b340758202) (w 0x1e6071856680ef 0x159a03dc0a70acd 0x4742b34037806e 0x21e08f856680fb)) (q (w 0x2a048c10901cd 0x2ec23184930262 0x2e29484a3010a 0x33c187409987ba) (w 0x408a40a58126 0xb8421d400189c6 0x5ac0318114814f 0x2a6142835680c7))) (q (q (w 0x1342029c0530141 0x55430e40a1808e 0x12c04d40ab80ae 0x12e03a8031025e) (w 0x24203ac0070add 0xd640a940238046 0x12e025807c8123 0xf2c1b280790619)) (q (w 0x4f40a1809a80f3 0x14e03680528177 0x12c04d80510011 0x182c08680db00d2) (w 0x1ec049806f00b6 0x3ac010404b819e 0x1a60a5815880a3 0x1a2036c0d907f5)))) (q (q (q (w 0x4dc201406985ae 0x19c051406f88ae 0x1642033c0b50166 0x2aa03dc57b046a) (w 0x4d426140a3884e 0x28c02240ab8bca 0x1564170803b0ade 0x1ec1ec851d0b86)) (q (w 0x4fc20f407b8872 0x153c04080528147 0x122405f85bb0156 0x13f42948665016e) (w 0xf6428e85c30146 0x304170856f02aa 0x1ec05e807b0ab2 0x1ee1ca841e80a7))) (q (q (w 0x19a040c2b30aad 0x17a42a3814d08ca 0x19e092837700f6 0xb7c14083750971) (w 0x151c28d810e80f7 0x5c2051c4eb09f6 0x81c06381d703a6 0x151425184e7040a)) (q (w 0x2ce16d85170a8e 0x83a05ac14f065d 0xb3405184b30946 0x93c01240a388f2) (w 0x57c062807b0166 0x7a400b83190292 0xb1414a83830842 0x962c985fb07fe))))) (q (q (q (q (w 0x28c16d83f1060d 0xb841c240a3850e 0x15ec14380a304b2 0x13c42c8815f07fe) (w 0x164c06080250006 0xfa2012c593055e 0x1652051c3c700b2 0x1642012c02503b2)) (q (w 0x2ce0af80250952 0x44417282590265 0xe440f481490336 0xb142ca83c50706) (w 0x11ec011830a816f 0x171c19e81ab076e 0x7a409480b70b1a 0xb142ca8391078a))) (q (q (w 0x164c0af80b30706 0x164c126802503b2 0x8c002856e8047 0xc278802e8047) (w 0x164c2c585590046 0xa042eb84188047 0x7c0bb8022804b 0x15ec05e8312803f)) (q (w 0x15642c785910047 0x164c155858b0006 0x164a017c5930566 0x164c002802f055e) (w 0x29c12640058ade 0x164c002801f0ab2 0x1232002c5930566 0x11e4127825904aa)))) (q (q (q (w 0x1600281ee803f 0x163a012c2df0049 0x12017c003088e 0x1652053c5590872) (w 0x2c404f407580ea 0x2c603a858a813f 0x1982059c2c90489 0x29a05bc179069e)) (q (w 0x5b42c540bf8562 0x30e15685888183 0x2540cb800f0331 0x2fc029400f814e) (w 0x29a029c00503de 0x14c060409d813a 0x162c01d856e80a7 0x29c156800507b6))) (q (q (w 0x22c039800e8077 0x16cc30a80ab0b82 0x11d40538095001a 0x61c28e85c3090e) (w 0xf6c294866505a2 0xec100800500a6 0x170c0b0400d813a 0x3e29384bf0a3a)) (q (w 0x14147800d0b11 0x36097806d000b 0x10a01dc04d025d 0x37424d404d86de) (w 0xdc0514053800a 0x14025406d800a 0x22e075830c80e7 0x40c482e303f9)))))))) (q (q (q (q (q (q (q (w 0x13242d7809f0316 0xfb40f0845f0cca 0x14742e1852908ea 0x3c030800507be) (w 0x9740bc83688003 0x9440bc84c680c3 0xfb4322806f06a6 0x12fc28f85b500c2)) (q (w 0xfb402483dd0a4e 0x1be17083ee80c3 0x754230806702c5 0x1bc16482c70166) (w 0x19e1f682e10482 0x1562012c3ed004a 0xf42c9406f80e6 0x15bc00d855880e7))) (q (q (w 0x22a039c073000a 0x26c049813b0176 0x1ca045c005019e 0x54004407387c6) (w 0xc400282d70236 0x19402b807d0136 0x1404980cf00b6 0x26c045803a8013)) (q (w 0x1a4035804f01b2 0x17c067809305ae 0x164a00ac00500ca 0x2f414f403180e6) (w 0x13e15d80308077 0x16242bd802f0095 0xc402780050566 0xc2017c5910ab2)))) (q (q (q (w 0xb42ca404f8422 0x144041402d800a 0xc4027802c80a3 0xbc0188013005b) (w 0x57c06280248027 0x56a027c57b07ae 0xcf42b78005062a 0x13c1758031012a)) (q (w 0xc40178013005a 0xcc2ac40138b22 0x142016c0310026 0xd2017c0050126) (w 0x164017403381f6 0xbe00280cf006e 0x5ac11e839f0bd9 0x85c2c4403581f6))) (q (q (w 0x163c018802d055e 0x10c2027c0310006 0x8041c182eb01d2 0xbc08b83e9000a) (w 0x24c067803700b2 0x1402780130062 0xb400980c5006a 0x13e01880030b1e)) (q (w 0x1400a82d7005d 0xabc0448588802b 0x8c00a83d702be 0x13c2b783d702be) (w 0x4e018802d0026 0x30a00ac00505ad 0x156402583db0216 0x8e009858b000a))))) (q (q (q (q (w 0x4bc1be809103dd 0x5142ca842500a6 0x74281402d800a 0xcbc057847501ee) (w 0x7540ed8529016a 0x12241ed827303a2 0x176c1188399057e 0xbec00d856f0126)) (q (w 0x32c2c8858f0662 0x1430580130b16 0x9fc008850c803b 0xb4c15b82430692) (w 0x162c049801d058a 0x142c8858f0026 0x8c2c7806f005a 0x16442c581910b26))) (q (q (w 0x1aa008c0130ab2 0x1401c401d800a 0xb6002807e8047 0x362017c0050125) (w 0x140ef4031800a 0x12e00280ee8073 0x45a027c0050435 0x140384051800a)) (q (w 0x15e002815a80a7 0xda02cc0050149 0x140674037800a 0x6e002801a80bf) (w 0x162a002c00500c9 0x10413a40658026 0x2642c94069812a 0x194155806b8022)))) (q (q (q (w 0x1c604c801080df 0x1b2039c2b50b25 0x17c215803700a2 0x1c4039859300b6) (w 0xad4035405b80ca 0x5bc2c4406b80ca 0x16c035815f0022 0x15ba02dc06f00e2)) (q (w 0x192035c05b0012 0x4c058406d8552 0xb8c030406f80b6 0x170c29486650a46) (w 0xf74024800f0a3a 0x1ac00982fd0af6 0x164c037801100da 0x1622007c0650556))) (q (q (w 0xb742c94061851e 0x166a035c0610462 0x3341d2406d853a 0x15c16e805101aa) (w 0x1ac036833d0046 0x1842b7800901f6 0x57c008805b001e 0x72004c00f00c2)) (q (w 0x1600280150896 0x2a2004c0090b21 0xe1c1f881670712 0x8f424c850b096e) (w 0x5ac019836f06be 0x15641568064801f 0x4402680088023 0x14a42518268803b)))))) (q (q (q (q (q (w 0x136008800907c2 0x7402680050ae5 0xbc1f085290cca 0xaac2c9801100be) (w 0xc4016400580ca 0xbfc021401d825e 0x441ec85290cca 0x1417d805d07aa)) (q (w 0x1dc006824a805b 0xf5419383290452 0x12c03b801c801b 0xef40ab8086803b) (w 0x16ac03c800d003a 0x841ea82ab005a 0xc3412f821d0032 0x194154802f00be))) (q (q (w 0x17402c80090706 0x164a006c00505f6 0xef40c280f50802 0xffc1b5812900a6) (w 0xc3402c825f001a 0xf54154805d0042 0x17c155800505f6 0x1940048383005e)) (q (w 0x1474019858e800b 0x36002800907b6 0x662ab82b90b0d 0x6200ec2ab0b51) (w 0x2417e800f0552 0x15da007c00500ca 0x7400780198556 0x340328595000e)))) (q (q (q (w 0x18c04b8316801f 0x3ec1b78035047a 0x3c00280090b1e 0x16540038018801f) (w 0x1e032800d001e 0x161c02480850639 0x14004816b0552 0x4402680650006)) (q (w 0x1e00980b1000e 0x1411e804d02bd 0x36004800707da 0x3e03282a90af5) (w 0x6c2ac80490001 0x16d400683ed0ade 0xf7c29384bf0a3e 0x3c0048005000e))) (q (q (w 0x40bb80648003 0x162a000c08f0b12 0x6c2ac4005807a 0x15bc0028592800f) (w 0x260278554800b 0xe40b2813701ad 0xddc2418067007e 0xb8416080fb00f6)) (q (w 0x141f18006801b 0x1632002c5930b16 0x9400b400f8002 0xf5c2b7815f0b2a) (w 0x141818005017a 0x157a008c58b03de 0xc2d182b30076 0x16941578581050e))))) (q (q (q (q (w 0x401b83d30142 0x5e16e80048027 0xffc1b782f9003d 0xe40c684de8033) (w 0xb6c00c826b0c9a 0x1ec05684b902d2 0x9c07e8017050e 0x3141ff859106de)) (q (w 0x28400982b30ab2 0xdc00881ef07a6 0xac2d34013800a 0xc00985610b06) (w 0xdc1e980a10566 0x1400881ef055e 0x15a008c58b0ade 0x4e1e98591008e))) (q (q (w 0x57c00d803b0ab1 0xabc1eb857b050e 0x162c00280110026 0xb7411882bc8027) (w 0x4c00280110036 0x4e15780048023 0x44009804f0101 0x32009c001000a)) (q (w 0x1584000855f0082 0x14008804f0006 0xacc002400d8002 0x24009800d002f) (w 0x260008011002e 0x24000804f000d 0x12403440098022 0x167c07d82af0afe)))) (q (q (q (w 0x5c2ae80050006 0x3600880090ae2 0xa42a880b90a61 0x124001859f002a) (w 0x6c2ae801105ba 0x1684006842d0046 0x42006c009000a 0x167c2ce800d0456)) (q (w 0x400280030012 0x234027855a8007 0xc2cb801107ae 0x60478001000a) (w 0xaa40004003855a 0x7bc0018558800b 0x2605b85fc8007 0x2e1ee800b0005))) (q (q (w 0x2c006c0750001 0x44c004832e8023 0xb8c0a883a30312 0x122434184c905ce) (w 0x13bc29486650086 0x3c1ed851f0b6a 0x5dc001801107da 0x2001c1ef0002)) (q (w 0x2c2c940098556 0x15bc004c1ef0012 0x26004800c8017 0xb8c02a83a30429) (w 0x15ec02280850992 0x14a433282cb07fe 0x14440bd851f09de 0x14742e183ed0a4a))))))) (w 0x1c1a58339000a 0x2c007800307b6 0x5dc00040038012 0x4785890006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2689477 : (runProg 5 (evenMask 217) (s2689477,get4 s2689477 0) p2689477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h42 h44 h52 h58 h59 h63 h64 h78 h91 h106 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1606,Z3178,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z512,Z2016,Z3545,Z512⟩,⟨Z968,Z2560,Z3817,Z968⟩,⟨Z1226,(R (R Z2856 u117 117) u127 127),Z4106,Z1226⟩⟩,⟨⟨(R u65 Z70 65),Z1773,Z3301,(R u65 Z70 65)⟩,⟨Z612,(R u108 Z2198 108),Z3618,Z612⟩,⟨Z1040,Z2633,Z3860,Z1040⟩,⟨Z1336,(R u57 Z2926 57),Z4137,Z1336⟩⟩,⟨⟨Z150,(R u108 Z1853 108),Z3327,Z150⟩,⟨(R u15 Z787 15),(R u101 Z2311 101),Z3660,(R u15 Z787 15)⟩,⟨(R u85 Z1108 85),Z2688,Z3883,(R u85 Z1108 85)⟩,⟨Z1438,(R u121 Z2944 121),Z1438,Z1438⟩⟩,⟨⟨Z402,(R u101 Z1938 101),Z3449,Z402⟩,⟨Z920,(R u63 (R u15 Z2392 15) 63),Z3759,Z920⟩,⟨Z1187,Z2794,Z3933,Z1187⟩,⟨Z1527,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1637,Z3188,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u27 Z522 27),Z2029,Z3572,(R u27 Z522 27)⟩,⟨Z989,(R (R Z2567 u52 52) u58 58),Z3825,Z989⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2884 u52 52) u64 64),(R (R Z4114 u42 42) u106 106),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z101 1),Z1808,Z3306,(R u1 Z101 1)⟩,⟨(R u78 Z718 78),(R u108 Z2254 108),Z3635,(R u78 Z718 78)⟩,⟨(R u85 Z1060 85),Z2642,Z3864,(R u85 Z1060 85)⟩,⟨Z1340,(R u121 Z2930 121),Z4151,Z1340⟩⟩,⟨⟨Z161,(R u101 Z1891 101),Z3334,Z161⟩,⟨(R u78 Z815 78),Z2343,Z3666,(R u78 Z815 78)⟩,⟨Z1129,Z2753,Z3900,Z1129⟩,⟨(R u85 Z1487 85),(R u121 Z2976 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1960 37),Z3505,(R u65 Z449 65)⟩,⟨Z925,(R (R Z2432 u79 79) u127 127),Z3763,Z925⟩,⟨Z1197,(R Z2802 u117 117),Z4024,Z1197⟩,⟨(R u78 Z1536 78),Z3100,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1658,Z3207,(R u1 Z44 1)⟩,⟨Z547,(R u121 Z2102 121),Z3578,Z547⟩,⟨(R (R Z1011 u28 28) u52 52),Z2594,Z3829,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1280 121),Z2907,(R (R Z4120 u42 42) u106 106),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1818,(R Z3314 u127 127),(R u65 Z117 65)⟩,⟨(R u15 Z731 15),(R u108 Z2258 108),Z3645,(R u15 Z731 15)⟩,⟨(R u21 Z1078 21),Z2674,Z3875,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2935 121),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z181,(R u37 Z1908 37),Z3412,Z181⟩,⟨Z820,Z2369,Z3719,Z820⟩,⟨(R u21 Z1142 21),Z2771,Z3909,(R u21 Z1142 21)⟩,⟨Z1500,(R u121 Z3027 121),Z1500,Z1500⟩⟩,⟨⟨Z473,(R u37 Z1970 37),Z3512,Z473⟩,⟨(R Z930 u81 81),(R (R Z2458 u44 44) u64 64),Z3778,(R Z930 u81 81)⟩,⟨Z1205,(R u63 Z2814 63),Z4070,Z1205⟩,⟨Z1541,(R u63 (R u57 Z3117 57) 63),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1734 u33 33) u42 42),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z65 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2191 u44 44) u59 59),Z3614,(R (R Z588 u28 28) u44 44)⟩,⟨Z1020,(R (R Z2618 u52 52) u59 59),Z3841,Z1020⟩,⟨(R (R Z1311 u28 28) u58 58),Z2911,Z4129,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1843 u44 44) u52 52),Z3321,(R u65 Z130 65)⟩,⟨(R u15 Z782 15),(R u108 Z2268 108),Z3653,(R u15 Z782 15)⟩,⟨(R u85 Z1103 85),Z2680,Z3879,(R u85 Z1103 85)⟩,⟨Z1433,(R u121 Z2940 121),Z1433,Z1433⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1913 37),Z3434,(R u78 Z288 78)⟩,⟨Z898,Z2382,Z3746,Z898⟩,⟨(R u85 Z1167 85),Z2790,(R (R Z3929 u42 42) u106 106),(R u85 Z1167 85)⟩,⟨Z1513,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z1513,Z1513⟩⟩,⟨⟨(R u78 Z491 78),(R u101 Z1996 101),Z3519,(R u78 Z491 78)⟩,⟨(R u27 Z944 27),(R u57 Z2490 57),Z3789,(R u27 Z944 27)⟩,⟨Z1217,(R Z2829 u53 53),Z4077,Z1217⟩,⟨(R u78 Z1545 78),(R u121 Z3138 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z3179 u58 58) u64 64),(R u65 Z19 65)⟩,⟨(R u27 Z515 27),Z2022,Z3563,(R u27 Z515 27)⟩,⟨Z969,(R (R Z2562 u52 52) u58 58),Z3820,Z969⟩,⟨Z1228,Z2859,Z4107,Z1228⟩⟩,⟨⟨(R u65 Z71 65),(R Z1791 u33 33),Z3303,(R u65 Z71 65)⟩,⟨(R (R Z643 u5 5) u14 14),(R u108 Z2201 108),Z3619,(R (R Z643 u5 5) u14 14)⟩,⟨Z1041,Z2636,Z3861,Z1041⟩,⟨Z1337,(R u57 Z2927 57),Z4141,Z1337⟩⟩,⟨⟨Z155,(R u108 Z1859 108),Z3328,Z155⟩,⟨Z795,Z2325,Z3661,Z795⟩,⟨(R u85 Z1109 85),Z2689,Z3884,(R u85 Z1109 85)⟩,⟨(R Z1441 u91 91),(R u121 Z2945 121),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z404,(R u101 Z1941 101),Z3460,Z404⟩,⟨Z922,(R u63 (R u15 Z2398 15) 63),Z3760,Z922⟩,⟨Z1191,Z2796,Z4019,Z1191⟩,⟨Z1530,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1653,Z3198,(R u1 Z37 1)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2031,Z3574,(R u27 (R u15 Z524 15) 27)⟩,⟨Z990,Z2588,Z3826,Z990⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2885 u52 52) u64 64),(R (R Z4115 u42 42) u106 106),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1810,Z3307,(R u1 Z102 1)⟩,⟨(R u78 Z720 78),(R u108 Z2255 108),Z3639,(R u78 Z720 78)⟩,⟨(R u85 Z1062 85),Z2643,Z3866,(R u85 Z1062 85)⟩,⟨(R u27 Z1355 27),(R u121 Z2931 121),Z4165,(R u27 Z1355 27)⟩⟩,⟨⟨Z172,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3337,Z172⟩,⟨(R u78 Z816 78),(R (R Z2351 u14 14) u42 42),Z3668,(R u78 Z816 78)⟩,⟨(R u21 Z1130 21),Z2764,Z3903,(R u21 Z1130 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2977 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z455,(R u37 Z1961 37),Z3508,Z455⟩,⟨Z926,Z2435,Z3764,Z926⟩,⟨Z1200,(R Z2803 u117 117),(R (R Z4039 u42 42) u106 106),Z1200⟩,⟨Z1537,Z3105,Z1537,Z1537⟩⟩⟩,⟨⟨⟨Z61,Z1712,Z3208,Z61⟩,⟨(R (R Z559 u79 79) u91 91),(R u121 Z2106 121),Z3579,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2613,Z3830,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2908,(R (R Z4121 u42 42) u106 106),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1822,Z3317,(R u65 Z118 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R u108 Z2259 108),Z3649,(R (R u15 Z748 15) u31 31)⟩,⟨(R u21 Z1080 21),Z2675,Z3876,(R u21 Z1080 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u121 Z2936 121),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z184,(R u37 Z1909 37),Z3417,Z184⟩,⟨Z823,(R u78 Z2370 78),Z3721,Z823⟩,⟨(R u85 Z1156 85),(R Z2776 u53 53),Z3914,(R u85 Z1156 85)⟩,⟨Z1501,(R u121 Z3028 121),Z1501,Z1501⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R u37 Z1972 37),Z3514,(R (R Z481 u14 14) u42 42)⟩,⟨(R Z932 u81 81),(R (R Z2460 u44 44) u64 64),Z3783,(R Z932 u81 81)⟩,⟨Z1213,(R u63 Z2815 63),Z4072,Z1213⟩,⟨(R u78 Z1542 78),(R u63 (R u57 Z3118 57) 63),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1757,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R u65 Z67 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2193 u44 44) u59 59),Z3615,(R (R Z589 u28 28) u44 44)⟩,⟨Z1027,Z2627,Z3854,Z1027⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2923 57),Z4130,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z139,(R (R Z1844 u44 44) u52 52),Z3322,Z139⟩,⟨(R u15 Z783 15),(R u108 Z2269 108),Z3654,(R u15 Z783 15)⟩,⟨(R u85 Z1104 85),Z2682,Z3880,(R u85 Z1104 85)⟩,⟨Z1434,(R u121 Z2941 121),Z1434,Z1434⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1932 101),Z3436,(R Z296 u69 69)⟩,⟨Z899,(R u63 Z2385 63),Z3747,Z899⟩,⟨(R u85 Z1168 85),Z2791,Z3930,(R u85 Z1168 85)⟩,⟨Z1515,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z1515,Z1515⟩⟩,⟨⟨(R u78 Z497 78),(R u101 Z1998 101),Z3521,(R u78 Z497 78)⟩,⟨(R u27 Z945 27),(R u121 Z2516 121),Z3792,(R u27 Z945 27)⟩,⟨Z1219,Z2838,(R (R Z4103 u42 42) u106 106),Z1219⟩,⟨(R u78 Z1546 78),(R u121 Z3150 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z3180 u58 58) u64 64),(R u65 Z21 65)⟩,⟨(R u27 (R u15 Z518 15) 27),Z2023,Z3564,(R u27 (R u15 Z518 15) 27)⟩,⟨Z972,(R (R Z2563 u52 52) u58 58),Z3823,Z972⟩,⟨Z1235,(R (R Z2880 u52 52) u64 64),Z4110,Z1235⟩⟩,⟨⟨(R u1 Z91 1),Z1797,Z3304,(R u1 Z91 1)⟩,⟨(R (R Z670 u69 69) u79 79),(R u108 Z2205 108),Z3620,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1044 21),Z2639,Z3862,(R u21 Z1044 21)⟩,⟨Z1338,(R u57 Z2928 57),Z4144,Z1338⟩⟩,⟨⟨Z158,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3331,Z158⟩,⟨Z796,Z2329,Z3663,Z796⟩,⟨(R u85 Z1111 85),Z2690,Z3885,(R u85 Z1111 85)⟩,⟨Z1447,(R u121 Z2973 121),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z408 1),Z1958,Z3467,(R u1 Z408 1)⟩,⟨Z923,(R u63 (R u15 Z2401 15) 63),Z3761,Z923⟩,⟨Z1193,Z2797,Z4022,Z1193⟩,⟨(R u78 Z1532 78),(R u108 Z3090 108),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1655,Z3205,(R u1 Z39 1)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2046,Z3575,(R u27 (R u15 Z529 15) 27)⟩,⟨Z995,Z2589,Z3827,Z995⟩,⟨(R u121 Z1268 121),Z2894,(R (R Z4116 u42 42) u106 106),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1811,Z3308,(R u1 Z103 1)⟩,⟨(R u78 Z722 78),(R u108 Z2256 108),Z3641,(R u78 Z722 78)⟩,⟨(R u85 Z1066 85),Z2644,Z3868,(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u121 Z2932 121),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z175,(R u37 Z1906 37),Z3339,Z175⟩,⟨(R u78 Z817 78),(R (R Z2354 u14 14) u42 42),Z3670,(R u78 Z817 78)⟩,⟨(R u21 Z1132 21),Z2766,Z3906,(R u21 Z1132 21)⟩,⟨(R u85 Z1493 85),(R u121 Z2979 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z459,(R u37 Z1962 37),Z3509,Z459⟩,⟨Z927,Z2437,Z3775,Z927⟩,⟨Z1201,Z2806,Z4067,Z1201⟩,⟨(R u78 Z1538 78),(R u63 (R u57 Z3106 57) 63),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1724,Z3209,(R u65 Z63 65)⟩,⟨Z565,Z2170,Z3598,Z565⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2615 u52 52) u59 59),Z3832,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1288,Z2909,(R (R Z4122 u42 42) u106 106),Z1288⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1839 u44 44) u52 52),Z3318,(R u65 Z126 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R u108 Z2266 108),Z3651,(R (R u15 Z749 15) u31 31)⟩,⟨(R u21 Z1081 21),Z2677,Z3877,(R u21 Z1081 21)⟩,⟨Z1431,(R u121 Z2938 121),Z1431,Z1431⟩⟩,⟨⟨Z191,(R u37 Z1910 37),Z3432,Z191⟩,⟨Z883,(R u78 Z2371 78),Z3722,Z883⟩,⟨(R u85 Z1157 85),(R Z2777 u53 53),Z3925,(R u85 Z1157 85)⟩,⟨Z1504,(R u121 Z3039 121),Z1504,Z1504⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R u101 Z1985 101),Z3515,(R (R Z484 u14 14) u42 42)⟩,⟨Z936,(R (R Z2461 u44 44) u64 64),Z3784,Z936⟩,⟨Z1215,(R u63 Z2823 63),Z4075,Z1215⟩,⟨(R u78 Z1543 78),(R u57 Z3124 57),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1760 u97 97) u106 106),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u65 Z68 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2194 u44 44) u59 59),Z3616,(R (R Z590 u28 28) u44 44)⟩,⟨Z1037,Z2630,Z3858,Z1037⟩,⟨Z1325,(R u57 Z2924 57),Z4133,Z1325⟩⟩,⟨⟨Z141,Z1845,Z3323,Z141⟩,⟨(R u15 Z784 15),(R u108 (R Z2271 u106 106) 108),Z3656,(R u15 Z784 15)⟩,⟨(R u85 Z1106 85),Z2684,Z3881,(R u85 Z1106 85)⟩,⟨Z1435,(R u121 Z2942 121),Z1435,Z1435⟩⟩,⟨⟨Z400,(R u101 Z1936 101),Z3437,Z400⟩,⟨Z901,(R u63 Z2388 63),Z3756,Z901⟩,⟨(R u85 Z1169 85),Z2792,Z3931,(R u85 Z1169 85)⟩,⟨(R Z1524 u14 14),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨Z499,(R u101 Z2000 101),Z3524,Z499⟩,⟨(R u27 Z954 27),Z2541,Z3810,(R u27 Z954 27)⟩,⟨Z1222,Z2839,Z4104,Z1222⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R Z3155 u117 117) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z3181 u58 58) u64 64),(R u65 Z25 65)⟩,⟨(R u27 Z520 27),Z2028,Z3570,(R u27 Z520 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2565 u52 52) u58 58),Z3824,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2881 u52 52) u64 64),Z4111,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1799,Z3305,(R u1 Z92 1)⟩,⟨(R u78 Z698 78),Z2222,Z3632,(R u78 Z698 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2641,Z3863,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1339,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4150,Z1339⟩⟩,⟨⟨Z159,(R u101 Z1889 101),Z3333,Z159⟩,⟨Z797,Z2332,Z3665,Z797⟩,⟨(R u85 Z1112 85),Z2691,Z3886,(R u85 Z1112 85)⟩,⟨(R u21 Z1452 21),(R u121 Z2974 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1959 37),Z3500,(R u1 Z417 1)⟩,⟨Z924,(R u63 (R u15 Z2402 15) 63),Z3762,Z924⟩,⟨Z1195,Z2799,(R (R Z4023 u42 42) u106 106),Z1195⟩,⟨Z1533,(R u108 Z3097 108),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1656,Z3206,(R u1 Z43 1)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u57 Z2083 57),Z3577,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1001,Z2591,Z3828,Z1001⟩,⟨(R u121 Z1271 121),Z2900,(R (R Z4117 u42 42) u106 106),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1813 u97 97),(R Z3311 u127 127),(R u65 Z116 65)⟩,⟨(R u78 Z723 78),(R u108 Z2257 108),Z3644,(R u78 Z723 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2645,Z3874,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u121 Z2934 121),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z177,(R u37 Z1907 37),Z3341,Z177⟩,⟨(R u78 Z819 78),(R u78 Z2365 78),Z3716,(R u78 Z819 78)⟩,⟨(R u21 Z1133 21),Z2770,(R (R Z3907 u42 42) u106 106),(R u21 Z1133 21)⟩,⟨Z1496,(R u121 Z2981 121),Z1496,Z1496⟩⟩,⟨⟨Z462,(R u37 Z1969 37),Z3510,Z462⟩,⟨Z929,(R (R Z2456 u44 44) u64 64),Z3776,Z929⟩,⟨Z1202,(R u63 Z2811 63),(R (R Z4068 u42 42) u106 106),Z1202⟩,⟨Z1539,(R u57 Z3112 57),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1728,Z3210,(R u65 Z64 65)⟩,⟨Z570,Z2188,Z3613,Z570⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2616 u52 52) u59 59),Z3835,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2910,Z4124,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1842 u44 44) u52 52),Z3319,(R u65 Z128 65)⟩,⟨Z777,(R u108 Z2267 108),Z3652,Z777⟩,⟨(R u21 Z1085 21),Z2678,Z3878,(R u21 Z1085 21)⟩,⟨Z1432,(R u121 Z2939 121),Z1432,Z1432⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1911 37),Z3433,(R u78 Z287 78)⟩,⟨Z896,(R u78 Z2375 78),Z3742,Z896⟩,⟨(R u85 Z1159 85),(R Z2778 u53 53),Z3928,(R u85 Z1159 85)⟩,⟨Z1511,Z3052,Z1511,Z1511⟩⟩,⟨⟨Z488,(R u101 Z1987 101),Z3517,Z488⟩,⟨(R u27 Z941 27),Z2488,Z3787,(R u27 Z941 27)⟩,⟨Z1216,(R u63 Z2824 63),Z4076,Z1216⟩,⟨Z1544,(R u121 Z3137 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1765,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u65 Z69 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2195 u44 44) u59 59),Z3617,(R (R Z591 u28 28) u44 44)⟩,⟨Z1038,Z2632,Z3859,Z1038⟩,⟨Z1335,(R u57 Z2925 57),Z4134,Z1335⟩⟩,⟨⟨Z149,(R u108 Z1849 108),Z3325,Z149⟩,⟨(R u15 Z786 15),(R u37 Z2278 37),Z3658,(R u15 Z786 15)⟩,⟨(R u85 Z1107 85),Z2686,Z3882,(R u85 Z1107 85)⟩,⟨Z1437,(R u121 Z2943 121),Z1437,Z1437⟩⟩,⟨⟨Z401,(R u101 Z1937 101),Z3439,Z401⟩,⟨Z903,(R u63 Z2390 63),Z3758,Z903⟩,⟨Z1182,Z2793,Z3932,Z1182⟩,⟨(R Z1525 u14 14),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨(R u78 Z502 78),Z2011,Z3525,(R u78 Z502 78)⟩,⟨(R Z959 u17 17),Z2551,Z3816,(R Z959 u17 17)⟩,⟨Z1223,Z2851,Z4105,Z1223⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z3158,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2689477 ok2689477)
