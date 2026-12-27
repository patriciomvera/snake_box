import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2639297 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030849705) (lf 1013431976446263456) (lf 86871887822876)) (node (lf 1220629) (lf 516143) (lf 132507191861423) (lf 1220629)) (node (lf 837756402579759250) (lf 14027448463) (lf 210014908956734) (lf 837756402579759250)) (node (lf 125906229502117) (lf 123709622509781) (lf 3162443) (lf 125906229502117))) (node (node (lf 4764803079) (lf 1387137825643986964) (lf 131407143297191) (lf 125355600674856)) (node (lf 83418980840616371454885892) (lf 125908377182341) (lf 1007699) (lf 83418980840616371454885892)) (node (lf 846764701413179532) (lf 132505178595473) (lf 3326211) (lf 846764701413179532)) (node (lf 11879653541) (lf 16846119067) (lf 3318163) (lf 11879653541))) (node (node (lf 2751668233) (lf 12819341499) (lf 827433) (lf 117661971955796)) (node (lf 47830433718291) (lf 663623) (lf 16577781975) (lf 47830433718291)) (node (lf 2214846493) (lf 14430134419) (lf 3522841) (lf 2214846493)) (node (lf 12685025453) (lf 68725718556701) (lf 3342703) (lf 12685025453))) (node (node (lf 927837190414786694) (lf 68723570810925) (lf 132507057627309) (lf 126459138850916)) (node (lf 1261025489527685140) (lf 14027432133) (lf 138555311210682) (lf 1261025489527685140)) (node (lf 123705863954585) (lf 1761367) (lf 3244337) (lf 123705863954585)) (node (lf 11745419407) (lf 123710025195679) (lf 3539325) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 132503030833297) (lf 194620404039779) (lf 125354795368476)) (node (lf 29139004465171) (lf 4228358177) (lf 1974385) (lf 29139004465171)) (node (lf 51129237069845) (lf 16040845519) (lf 141304224686305) (lf 51129237069845)) (node (lf 1026919682631073957) (lf 123709622509721) (lf 3342667) (lf 1026919682631073957))) (node (node (lf 13355786375) (lf 12148170901) (lf 1108012517094375590) (lf 1474612)) (node (lf 117110136283283) (lf 5839118407) (lf 2056439) (lf 117110136283283)) (node (lf 88521357615247) (lf 1080987069898670284) (lf 3514795) (lf 88521357615247)) (node (lf 163831125229612) (lf 53332555816989) (lf 3490145) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 12819325083) (lf 13282196226605658701864) (lf 131955623329876)) (node (lf 47830836371463) (lf 1477224662940811272) (lf 16712130777) (lf 47830836371463)) (node (lf 2214830105) (lf 51132995510293) (lf 3440925) (lf 2214830105)) (node (lf 15906218149) (lf 53332690034775) (lf 3408249) (lf 15906218149))) (node (node (lf 7674638247921714299016) (lf 139100906021021) (lf 139104127393965) (lf 136354877866086)) (node (lf 10268893333) (lf 15906480269) (lf 1711436586065559612) (lf 10268893333)) (node (lf 123705863938193) (lf 1540282755446259734) (lf 3506485) (lf 123705863938193)) (node (lf 16040452239) (lf 122610245099679) (lf 3441023) (lf 16040452239)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 59930162274341) (lf 138548935098396)) (node (lf 46731190542357) (lf 175926021586976) (lf 141303419363565) (lf 46731190542357)) (node (lf 88521223397525) (lf 7583965263) (lf 3162371) (lf 88521223397525)) (node (lf 127004935774343) (lf 136903762026649) (lf 3424597) (lf 127004935774343))) (node (node (lf 13356032135) (lf 12148088985) (lf 6913040425) (lf 1736788)) (node (lf 117108257235077) (lf 127008023109831) (lf 2056419) (lf 117108257235077)) (node (lf 122608365592731) (lf 6107603027) (lf 3178773) (lf 122608365592731)) (node (lf 12483674284) (lf 53332555767885) (lf 3211625) (lf 12483674284))) (node (node (lf 86321394720901) (lf 4094124085) (lf 68726792429645) (lf 126458199326806)) (node (lf 87421443301511) (lf 1794255) (lf 1024123) (lf 87421443301511)) (node (lf 53328528744465) (lf 12544200348022960848916) (lf 3227941) (lf 53328528744465)) (node (lf 1433647) (lf 6510338135) (lf 3539321) (lf 1433647))) (node (node (lf 3422740499) (lf 139100905906333) (lf 1957999) (lf 3422740499)) (node (lf 14563877013) (lf 7449747535) (lf 141304224653501) (lf 14563877013)) (node (lf 29140078370853) (lf 122609976631495) (lf 3408193) (lf 29140078370853)) (node (lf 7583703087) (lf 1843297) (lf 86871082516496) (lf 7583703087)))) (node (node (node (lf 13221666949) (lf 102266662445202) (lf 1062975421309026468) (lf 1376296)) (node (lf 29139004465157) (lf 6778691653) (lf 1085498367919390896) (lf 29139004465157)) (node (lf 720662262378037388) (lf 6510223377) (lf 3227907) (lf 720662262378037388)) (node (lf 10920688686960707141640) (lf 6376104027) (lf 3408215) (lf 10920688686960707141640))) (node (node (lf 1677795335) (lf 12080971928) (lf 843817) (lf 1884262)) (node (lf 6641530511650192507012) (lf 117661570228358) (lf 1728691) (lf 6641530511650192507012)) (node (lf 8191210140627843104910) (lf 14430150867) (lf 3375385) (lf 8191210140627843104910)) (node (lf 7315267629) (lf 53332555702301) (lf 3342701) (lf 7315267629))) (node (node (lf 87420906365063) (lf 4094074909) (lf 132507057823949) (lf 125359358771296)) (node (lf 118208171532423) (lf 6241787981) (lf 1007675) (lf 118208171532423)) (node (lf 88521357631641) (lf 118761551708308) (lf 3195179) (lf 88521357631641)) (node (lf 11879702695) (lf 6376087639) (lf 3391869) (lf 11879702695))) (node (node (lf 10403111059) (lf 1564735) (lf 7449927759) (lf 10403111059)) (node (lf 87421711769747) (lf 7449731087) (lf 139105000063164) (lf 87421711769747)) (node (lf 10773348923201055662084) (lf 9076798002144061571222) (lf 3547567) (lf 10773348923201055662084)) (node (lf 7583703081) (lf 1585320401323032608) (lf 1245208) (lf 7583703081))))) (node (node (node (node (lf 141838207991812) (lf 132503030849681) (lf 1153045214564909216) (lf 98966515908636)) (node (lf 15944596496403) (lf 516127) (lf 131407143362735) (lf 15944596496403)) (node (lf 981886983818403986) (lf 14966972615) (lf 210014103650366) (lf 981886983818403986)) (node (lf 125905692565637) (lf 136903762043093) (lf 3195211) (lf 125905692565637))) (node (node (lf 1543626759) (lf 1387141674136010772) (lf 1108016365720846534) (lf 126455112319016)) (node (lf 86321931657363) (lf 116561924366468) (lf 1007667) (lf 86321931657363)) (node (lf 86441664369572614550798358) (lf 132506252353741) (lf 3350935) (lf 86441664369572614550798358)) (node (lf 11342749833) (lf 1126021967331868826) (lf 3375457) (lf 11342749833))) (node (node (lf 84122371432583) (lf 12685107379) (lf 991345) (lf 123159530176596)) (node (lf 17044108140551) (lf 5436399625) (lf 2039929) (lf 17044108140551)) (node (lf 2214846489) (lf 14698569875) (lf 3277083) (lf 2214846489)) (node (lf 15906250925) (lf 105180088500219139439820828) (lf 3391859) (lf 15906250925))) (node (node (lf 1187857) (lf 68723570810909) (lf 139104127590605) (lf 131956697071716)) (node (lf 1261021641035644936) (lf 15906513101) (lf 2072701) (lf 1261021641035644936)) (node (lf 123705863954577) (lf 1540282755446358086) (lf 3375413) (lf 123705863954577)) (node (lf 16040452263) (lf 123710025162959) (lf 3359103) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 132503030800529) (lf 15504023779) (lf 126454307012636)) (node (lf 46732801122323) (lf 1441185969645944864) (lf 62129856946257) (lf 46732801122323)) (node (lf 85835946946058649289785356) (lf 16040714383) (lf 141303956250849) (lf 85835946946058649289785356)) (node (lf 1324114368627269638) (lf 136903762043033) (lf 3359055) (lf 1324114368627269638))) (node (node (lf 13355835527) (lf 12685058213) (lf 1108016365720617126) (lf 125356405981236)) (node (lf 86321931657349) (lf 6912925767) (lf 2023651) (lf 86321931657349)) (node (lf 105014166282395) (lf 1080978823360118928) (lf 3547567) (lf 105014166282395)) (node (lf 1433773) (lf 68725718605909) (lf 3514795) (lf 1433773))) (node (node (lf 92919001391241) (lf 12550824091) (lf 1941613) (lf 136353669906516)) (node (lf 10256524826167014998022) (lf 181425459019852) (lf 17249018073) (lf 10256524826167014998022)) (node (lf 53328528777241) (lf 1531274456545771588) (lf 3522845) (lf 53328528777241)) (node (lf 12684992653) (lf 6510338139) (lf 3424633) (lf 12684992653))) (node (node (lf 7674638256168252850312) (lf 103915996946589) (lf 1080994217999302828) (lf 138553901154406)) (node (lf 10805780631) (lf 1695823) (lf 1711436585126035516) (lf 10805780631)) (node (lf 123705863905425) (lf 119311441748167) (lf 3522869) (lf 123705863905425)) (node (lf 8781505959783715618958) (lf 122609976598687) (lf 3506559) (lf 8781505959783715618958)))) (node (node (node (lf 11074117765) (lf 3557187603) (lf 129757741859012) (lf 1294366)) (node (lf 29138736029701) (lf 175925887369248) (lf 132507192107217) (lf 29138736029701)) (node (lf 103914654638235) (lf 62128917192783) (lf 3187075) (lf 103914654638235)) (node (lf 127005338427527) (lf 136904298930329) (lf 3490133) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 16711590057) (lf 925799) (lf 1753174)) (node (lf 99516339626117) (lf 118211393151111) (lf 2056403) (lf 99516339626117)) (node (lf 7010483411371519295630) (lf 5704933395) (lf 3277077) (lf 7010483411371519295630)) (node (lf 1417261) (lf 68725987057749) (lf 3178861) (lf 1417261))) (node (node (lf 95118293082253) (lf 8389107771) (lf 68726792429613) (lf 131955757547606)) (node (lf 118208171548823) (lf 14631420108) (lf 8389615707) (lf 118208171548823)) (node (lf 6509830169) (lf 1531274456545656852) (lf 3326247) (lf 6509830169)) (node (lf 4228259887) (lf 53332690001951) (lf 3187075) (lf 4228259887))) (node (node (lf 10134659219) (lf 851282596235411612) (lf 7584211047) (lf 10134659219)) (node (lf 7969714099905612644488) (lf 7449731143) (lf 140754468946156) (lf 7969714099905612644488)) (node (lf 55528894308389) (lf 122609976533143) (lf 3440961) (lf 55528894308389)) (node (lf 3288703017) (lf 1585320401457348688) (lf 1179664) (lf 3288703017)))) (node (node (node (lf 13221798021) (lf 1482805) (lf 129757741613220) (lf 116559507521576)) (node (lf 46732801187861) (lf 5704818693) (lf 9445818464107209818288) (lf 46732801187861)) (node (lf 846764701413228692) (lf 62128917192721) (lf 3252619) (lf 846764701413228692)) (node (lf 11342766245) (lf 16846151899) (lf 3424599) (lf 11342766245))) (node (node (lf 22541666164741) (lf 16644473000) (lf 925797) (lf 1966192)) (node (lf 7822230218758660702340) (lf 126457663250566) (lf 1126035161941164210) (lf 7822230218758660702340)) (node (lf 8191210140627843072142) (lf 14698586323) (lf 3408153) (lf 8191210140627843072142)) (node (lf 7315234853) (lf 68725987057693) (lf 3211631) (lf 7315234853))) (node (node (lf 96217938927759) (lf 8389107765) (lf 132507057823917) (lf 126458870415456)) (node (lf 711652314142883974) (lf 7315529805) (lf 16980599003) (lf 711652314142883974)) (node (lf 88521357631633) (lf 972894631594852500) (lf 3244331) (lf 88521357631633)) (node (lf 12819243183) (lf 6376054863) (lf 3416479) (lf 12819243183))) (node (node (lf 12013756563) (lf 4228341791) (lf 13503521126143398363182) (lf 12013756563)) (node (lf 102815008792731) (lf 100949364644900102929432590) (lf 140754468831420) (lf 102815008792731)) (node (lf 125905692598437) (lf 9076770979996205891734) (lf 3408201) (lf 125905692598437)) (node (lf 7583703057) (lf 123710025179345) (lf 125354526933016) (lf 7583703057))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 1153045214564843680) (lf 1277980)) (node (lf 29138736029715) (lf 4228341791) (lf 131957436039342) (lf 29138736029715)) (node (lf 981886983952621714) (lf 16040714439) (lf 141304224751857) (lf 981886983952621714)) (node (lf 125906229436549) (lf 119311441764505) (lf 3244363) (lf 125906229436549))) (node (node (lf 4764917767) (lf 12685058227) (lf 1108016365720846502) (lf 131952670539816)) (node (lf 117108257235091) (lf 125358017388676) (lf 679987) (lf 117108257235091)) (node (lf 86441664369572614550798350) (lf 132505178579089) (lf 3416479) (lf 86441664369572614550798350)) (node (lf 792726454291169416) (lf 53332555817045) (lf 3408225) (lf 792726454291169416))) (node (node (lf 92918464454791) (lf 12685107355) (lf 925737) (lf 125358553464916)) (node (lf 47830836387863) (lf 5436383241) (lf 3080313) (lf 47830836387863)) (node (lf 53328528793625) (lf 981902380739747986) (lf 3326235) (lf 53328528793625)) (node (lf 12684992677) (lf 105181121517887267174711324) (lf 3252619) (lf 12684992677))) (node (node (lf 6493974569610265067656) (lf 103916399665309) (lf 139104127590573) (lf 136354743648356)) (node (lf 1261025489527685128) (lf 15906480325) (lf 1711436586065690716) (lf 1261025489527685128)) (node (lf 88521223381137) (lf 1540282755446358038) (lf 3391797) (lf 88521223381137)) (node (lf 12819226767) (lf 123710025162911) (lf 3383707) (lf 12819226767)))) (node (node (node (lf 2483101701) (lf 797232803100295312) (lf 1876069) (lf 131951865233436)) (node (lf 15944596496389) (lf 175926021685296) (lf 62129856946225) (lf 15944596496389)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 141304157569248) (lf 85837127663781805736280084)) (node (lf 96218610196615) (lf 136904298930389) (lf 3375445) (lf 96218610196615))) (node (node (lf 11208417415) (lf 12148056213) (lf 8121016421) (lf 131953475846196)) (node (lf 99516339658901) (lf 5839052807) (lf 2023635) (lf 99516339658901)) (node (lf 122606352326811) (lf 1728595) (lf 3383707) (lf 122606352326811)) (node (lf 1532077) (lf 51133398294557) (lf 3539297) (lf 1532077))) (node (node (lf 1155085) (lf 16845856923) (lf 68727060930661) (lf 138552693194836)) (node (lf 10256777031044682629126) (lf 1695949) (lf 140754200477912) (lf 10256777031044682629126)) (node (lf 6509830173) (lf 1531274456545771540) (lf 3359007) (lf 6509830173)) (node (lf 15906349229) (lf 53332690034719) (lf 3449251) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 139100905971885) (lf 1135039063399170220) (lf 138554572243056)) (node (lf 10805780629) (lf 5436465223) (lf 141304224768237) (lf 10805780629)) (node (lf 725166411895472272) (lf 122610110881991) (lf 3350935) (lf 725166411895472272)) (node (lf 1450033) (lf 1008928926708973774) (lf 3539327) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 12550840499) (lf 129757741858980) (lf 117658348077086)) (node (lf 46730922074117) (lf 1613893) (lf 132507057660081) (lf 46730922074117)) (node (lf 86322065875085) (lf 6510223437) (lf 3195139) (lf 86322065875085)) (node (lf 95668787273862) (lf 1008925627905638552) (lf 3539285) (lf 95668787273862))) (node (node (lf 1122313) (lf 16711590041) (lf 7584145449) (lf 1835104)) (node (lf 117110136348821) (lf 127007486173319) (lf 1859795) (lf 117110136348821)) (node (lf 8191075032088930599054) (lf 6107619411) (lf 3211543) (lf 8191075032088930599054)) (node (lf 3288703013) (lf 53332555767837) (lf 3244397) (lf 3288703013))) (node (node (lf 112710479126669) (lf 68723570860085) (lf 13429734148748914294828) (lf 136353804124246)) (node (lf 118207768879239) (lf 1679437) (lf 8389615675) (lf 118207768879239)) (node (lf 6509830161) (lf 119311307415701) (lf 3522857) (lf 6509830161)) (node (lf 7449485359) (lf 6510338127) (lf 3219847) (lf 7449485359))) (node (node (lf 10403094675) (lf 1135011022429913260) (lf 7584211023) (lf 10403094675)) (node (lf 10404369013426366930962) (lf 5302181903) (lf 1153060609606910140) (lf 10404369013426366930962)) (node (lf 55528894341157) (lf 9076798002144061571270) (lf 3506497) (lf 55528894341157)) (node (lf 7583703085) (lf 1585320401457348640) (lf 117657408552976) (lf 7583703085)))) (node (node (node (lf 1105927) (lf 1387141674136125476) (lf 1892455) (lf 117659019165736)) (node (lf 46732801122309) (lf 125908377247941) (lf 1153054011731607728) (lf 46732801122309)) (node (lf 846764701413228684) (lf 132506252353743) (lf 3260675) (lf 846764701413228684)) (node (lf 11879653543) (lf 14967070875) (lf 3178845) (lf 11879653543))) (node (node (lf 1677795333) (lf 16644472984) (lf 7584129065) (lf 2031736)) (node (lf 1237015) (lf 581701) (lf 16712130791) (lf 1237015)) (node (lf 8191210140077751713934) (lf 14295916691) (lf 3424537) (lf 8191210140077751713934)) (node (lf 7315365933) (lf 68725718556749) (lf 3285391) (lf 7315365933))) (node (node (lf 113810124972175) (lf 8389107757) (lf 139104396091597) (lf 131956428636256)) (node (lf 1253401) (lf 7315497029) (lf 16980598971) (lf 1253401)) (node (lf 123705863954589) (lf 117112082825364) (lf 3309867) (lf 123705863954589)) (node (lf 16040468655) (lf 6376054815) (lf 3441021) (lf 16040468655))) (node (node (lf 14161240211) (lf 516155) (lf 132507192058063) (lf 14161240211)) (node (lf 120407194837147) (lf 14027448519) (lf 210014909087838) (lf 120407194837147)) (node (lf 125906229469349) (lf 9076798002144061472918) (lf 3424585) (lf 125906229469349)) (node (lf 91882494582086001678942224) (lf 141302345490641) (lf 126454038577176) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1204357) (lf 132503030833321) (lf 1153045214162190496) (lf 123155772080156)) (node (lf 46730922074131) (lf 12819316910) (lf 131407076245678) (lf 46730922074131)) (node (lf 1286173) (lf 13893165199) (lf 141304224751841) (lf 1286173)) (node (lf 810742502202318980) (lf 136904298930391) (lf 3293515) (lf 810742502202318980))) (node (node (lf 11208302727) (lf 12148170917) (lf 1071983720075411622) (lf 136350717116456)) (node (lf 117108525670547) (lf 1630279) (lf 1666398938913718322) (lf 117108525670547)) (node (lf 88521357615255) (lf 132506252353681) (lf 3449251) (lf 88521357615255)) (node (lf 385069) (lf 68725987057755) (lf 3440993) (lf 385069))) (node (node (lf 84122371432581) (lf 16845873339) (lf 991273) (lf 126458065109076)) (node (lf 47830433718279) (lf 565257) (lf 17249018103) (lf 47830433718279)) (node (lf 6509830175) (lf 1744981) (lf 3391773) (lf 6509830175)) (node (lf 11611185293) (lf 1826911) (lf 3375481) (lf 11611185293))) (node (node (lf 7674566190327676371080) (lf 139100906021045) (lf 130307497500845) (lf 131956831289446)) (node (lf 1261025489527668744) (lf 13758931085) (lf 1711436586065690684) (lf 1261025489527668744)) (node (lf 123705863938201) (lf 1540278906820018198) (lf 3424565) (lf 123705863938201)) (node (lf 16040583343) (lf 123710025097375) (lf 3408255) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 7315693605) (lf 136349911810076)) (node (lf 29139004497941) (lf 175926021685280) (lf 62129856716849) (lf 29139004497941)) (node (lf 85837127663781805736230924) (lf 6510223439) (lf 141303889133792) (lf 85837127663781805736230924)) (node (lf 127005338443943) (lf 123709622493337) (lf 3391829) (lf 127005338443943))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 843877) (lf 136351522422836)) (node (lf 117108525703317) (lf 56630687948871) (lf 2023603) (lf 117108525703317)) (node (lf 87421577519247) (lf 5839167571) (lf 3178765) (lf 87421577519247)) (node (lf 1532079) (lf 68725718605853) (lf 3309923) (lf 1532079))) (node (node (lf 9887797121270329483268) (lf 1548349) (lf 68727060930605) (lf 125358687682646)) (node (lf 87421443301523) (lf 1794253) (lf 2056315) (lf 87421443301523)) (node (lf 2214797329) (lf 1531270608053633044) (lf 3326241) (lf 2214797329)) (node (lf 15906218125) (lf 53332690001999) (lf 3506553) (lf 15906218125))) (node (node (lf 1812127763) (lf 139100905971869) (lf 1135037413527748780) (lf 1812127763)) (node (lf 10268876937) (lf 6376005711) (lf 139105067180221) (lf 10268876937)) (node (lf 1351717) (lf 119311441649815) (lf 3375425) (lf 1351717)) (node (lf 3288719401) (lf 1004422578034032798) (lf 85771570872336) (lf 3288719401)))) (node (node (node (lf 11074183301) (lf 12550824083) (lf 125909249589412) (lf 123155906297886)) (node (lf 46732801155093) (lf 5704884293) (lf 1153054011731837104) (lf 46732801155093)) (node (lf 103914386186389) (lf 7584096337) (lf 3219847) (lf 103914386186389)) (node (lf 1384489) (lf 1794139) (lf 3359063) (lf 1384489))) (node (node (lf 22541666164743) (lf 16711491737) (lf 991335) (lf 1867876)) (node (lf 117110136283269) (lf 127008023044231) (lf 1859763) (lf 117110136283269)) (node (lf 8191210140627843104918) (lf 5839151123) (lf 3277079) (lf 8191210140627843104918)) (node (lf 4094042157) (lf 68725987057741) (lf 3309933) (lf 4094042157))) (node (node (lf 95118293049477) (lf 4094074925) (lf 139104396091621) (lf 138552827412566)) (node (lf 118208171532435) (lf 5436448837) (lf 1007707) (lf 118208171532435)) (node (lf 87046200935750735069642768) (lf 118761551708356) (lf 3162411) (lf 87046200935750735069642768)) (node (lf 7449600047) (lf 6510338079) (lf 3375485) (lf 7449600047))) (node (node (lf 12013707411) (lf 1135011022429847708) (lf 7584210991) (lf 12013707411)) (node (lf 10404369013426501148690) (lf 7449862223) (lf 140754468946108) (lf 10404369013426501148690)) (node (lf 55528894275589) (lf 8191327264458147414166) (lf 3522881) (lf 55528894275589)) (node (lf 3288670225) (lf 1585320401457250336) (lf 86871619387416) (lf 3288670225)))) (node (node (node (lf 1543577607) (lf 1387141674136125460) (lf 127008828350631) (lf 123156577386536)) (node (lf 83418980732527781374738436) (lf 125907840311429) (lf 1153054011597390000) (lf 83418980732527781374738436)) (node (lf 846763051944411276) (lf 123709085573265) (lf 3293443) (lf 846763051944411276)) (node (lf 11342766217) (lf 14698569883) (lf 3293533) (lf 11342766217))) (node (node (lf 1677860873) (lf 16644374680) (lf 991333) (lf 2064508)) (node (lf 17044108140563) (lf 4765294601) (lf 16712130775) (lf 17044108140563)) (node (lf 1318945) (lf 14698602707) (lf 3490073) (lf 1318945)) (node (lf 11879686309) (lf 51132995575837) (lf 3309935) (lf 11879686309))) (node (node (lf 96217938911367) (lf 8389107741) (lf 139104396091565) (lf 136354475212896)) (node (lf 18143619768341) (lf 7315628109) (lf 16846119099) (lf 18143619768341)) (node (lf 88521357598865) (lf 118761551593620) (lf 3326251) (lf 88521357598865)) (node (lf 12819226791) (lf 123710025195735) (lf 3506557) (lf 12819226791))) (node (node (lf 7748434236364146507923) (lf 4228243487) (lf 132507192058031) (lf 7748434236364146507923)) (node (lf 120409073901723) (lf 14966989007) (lf 210014909087806) (lf 120409073901723)) (node (lf 125905424130181) (lf 9076798001593970114710) (lf 3490121) (lf 125905424130181)) (node (lf 97318524493969) (lf 1153045214564909264) (lf 131951596797976) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a337c2ab06c5 0x169a157c2af079e 0x1402338c53d0b9a 0xcbc1b2467389a2) (w 0x19de25085008ceb 0x14e4296859706d1 0xf4c1b4467981ca 0x19f62f285968cf7)) (q (w 0x169433fc5db0bb1 0xedc1fa84e50d03 0xb9c08f445188a2 0x1860f480608d07) (w 0x1a1625784b70849 0xa92343c47309fd 0xd5c1ac84570032 0x1a2619d84db09e6))) (q (q (w 0x1a2e08880750201 0xd94346c67d0a71 0xf9c1f082d28d1f 0x1a4e25283648d23) (w 0xd6400c80a70015 0x130415d469586ae 0x178a34bc37706f2 0x1a6e2eb86998bca)) (q (w 0x1a7606780d10015 0xdde1bb84ad06f9 0x129412c808f043d 0x19ee062867a86fb) (w 0x1a7e29685e30a05 0x192432684570c89 0xa2c34f856e8c9b 0x159c2e685488517)))) (q (q (q (w 0x1a862ed85708d3f 0x168a351c5d50b05 0x1a9e2f186a58bca 0x178c28046a987ee) (w 0x159a355c56f0a5a 0x168c1fb46ad8b9a 0x176c2c746af8a5a 0x1312359c5a50d63)) (q (w 0x165a35ac5270b96 0x1ade1b186a58d4a 0x159235cc5ab0b51 0x134427e46bb8d42) (w 0x1afe2e685908d7b 0x43e08783510a92 0xd8c2a4c4a109f9 0x14942d283f88d83))) (q (q (w 0x1ad42d346c38b1e 0x1b1e2ed85a48d8b 0x15ca364c5e50add 0x1b2e14886b58d6a) (w 0x178c296856f0521 0x32e29a80ca8d9b 0x4d2367c1590265 0x115c27d46d182b2)) (q (w 0x15742d085868da7 0x2a36ac1a90596 0xbe436046d78152 0x93c27b42f585ea) (w 0x6a4291855e85f3 0x163c33b834e8abf 0x169429685250bc6 0x3ca360c3f70b46))))) (q (q (q (q (w 0x8c430c46d982b2 0x176c2b246db8c52 0x1b7e22e84fa8dbb 0x1b862c985ab0ad1) (w 0x140a364c6c90bc5 0x1b0c1a946e38d9a 0x1b962d585928d87 0x1b9e0b381590c2d)) (q (w 0x172e2b985cd0b95 0x13141a786b10b91 0x135c28046e9865e 0x1bb625185008dd7) (w 0xd3a377c4db0745 0x15740d446f1894a 0x1b061eb86c08abb 0x87c356c6ad0bb9))) (q (q (w 0x23c1dd826309d2 0x2de05b86d68de7 0x2a36bc3bb09d1 0x13a237ac0b1014a) (w 0x134427346f789a2 0x1bee07483588df3 0x138237ec6f506b1 0x1bf237fc1af0736)) (q (w 0x8d431447018672 0x1762382c5f90e07 0xe741f646a18d42 0x4ec099830307db) (w 0x1c2626f84ba8e0f 0x87a385c3d106c5 0x1cc005470d894a 0xd641bc80190e1f)))) (q (q (q (w 0x1a8c2dd471186ae 0xa042ddc47b0596 0x1c4e2e6859a8d47 0x1c5e1b187158bd2) (w 0x156c38cc5c50a31 0x724236471b8006 0x6c238ec413082e 0x1612133c26704da)) (q (w 0x1c6616580030e32 0x1c7e27e828108f5 0x139a390c68109d1 0x3f41d14723849e) (w 0x1c9e23184148e4b 0x6c410b84dd0975 0x105414f817b0016 0x6c214fc4630826))) (q (q (w 0xa1a134c26904e2 0x92609d81350492 0x652290c5230a41 0x89c11c45238062) (w 0x1cae1cf84ba8e53 0xfd427482890ce5 0x149c2d185d70bd2 0xd8c2cb859b0a5a)) (q (w 0xa261d984d1065e 0x12ea396c4d109c9 0x26c1a6472f89b6 0x11a40d84731876a) (w 0x13dc26d84dd05a6 0x1332234c26909f6 0x1b1c2b24733872a 0x139434083f88d8f)))))) (q (q (q (q (q (w 0x1ade35b83f48d03 0x1aee10f86bb051d 0x1332390c72107e9 0x7e414847358706) (w 0x7640ce81948e6f 0x1a8635084e68e73 0x187630e84450ca5 0x111430c473b893a)) (q (w 0xbf424e863a8e7b 0x76439e873f8572 0xfda3a0c031032a 0x16a427e84e70916) (w 0x149429485e30bb2 0x15bc2b885750a5a 0x113c273474389a2 0x1d162108740889f))) (q (q (w 0x139a2bfc5ab0afd 0x178c2ec84fd091a 0x168c2d2852d0a4a 0xc5c3a183f70526) (w 0x13440a9862904b6 0x8cc0ce873f07a2 0x108401886330e8a 0x150629585408e87)) (q (w 0x1d0c3a2c7350c61 0x3923a1c5f9097a 0xc6c1fb4747817a 0x1d2e14c83528e93) (w 0x18a23a6c0910c05 0x1afc2ee474f8466 0x112c14a84e506a6 0xd3235fc415082e)))) (q (q (q (w 0x17742c984e90942 0x159c2b485270a52 0x177c372874a8acf 0x96c35f84e90c6e) (w 0xecc20f819b09a2 0x164e1198629012e 0x146628d85190005 0x129429385910699)) (q (w 0x159c274821f0bba 0x134435fc25b0a37 0xecc3a8c0970e97 0x13841d0807e8ea7) (w 0x8b40c284bb0016 0x8e403fc1af044e 0x11ba113c4e3032a 0x1d5624b849d05c6))) (q (q (w 0x1d5e31084450cc5 0x1d5c0d581d90ea9 0x11343404759832a 0x54c3aa8625062e) (w 0x13440ca81ab03b2 0x138c3ac844109c6 0x89c20a444d8766 0x176426884e50896)) (q (w 0xc3424e46818766 0xa5417282c908da 0x6ac0ec8415082e 0xc41538195044e) (w 0x14942bd804109c6 0xe541b5836f0d02 0x11341f88347099a 0x107c3a185f90b26))))) (q (q (q (q (w 0x186425e80310842 0x89e2fc87430b26 0x6141b7c2e10545 0x139422584150932) (w 0x1fc29d8746889b 0xb4c2ec833f0a4a 0x105c225845909ca 0x1fe26884e30826)) (q (w 0x2f41e3832d0d2d 0x164407283f50696 0x1494293853b0b4a 0xa5422685d90bba) (w 0x8e430c804100fe 0xecc1a384d1032a 0xcfc384407f82a6 0x15ee00d8186889b))) (q (q (w 0x12f403f81d90329 0x132c1f884e30a1a 0x164614c862a80ff 0x17022c9c0970d7d) (w 0x110431b455f8abe 0x1262315c6190bbb 0x18da340c30d0896 0x1fc31546978532)) (q (w 0xac420f84210062 0x164c3a782270bf2 0x1fe2fc83b309a2 0xd4a16ec2dd09c9) (w 0x14ac2aa45938102 0x1afe0c781b08aab 0x6a2295c52b0ad5 0x111431d456b8e36)))) (q (q (q (w 0x1d0e22584e48e37 0x6a22b3c567043d 0x1104331455b8ab6 0xb2a3acc4450eab) (w 0x9940d845858b0a 0x1284274426b84d6 0x14942c785d90696 0x1d6e39c849c8b1f)) (q (w 0x1d762b285db0a75 0x13ec11581c5030d 0x1ca23afc4130036 0x11743aa47298336) (w 0x1d7a3aac44509f6 0x10ec312475f88c6 0x13bc3ab87550ec3 0x7140c444ef88ba))) (q (q (w 0x1d7c27784fb0456 0x1ca425d84db05a6 0x12f4266836b0336 0x18920c4c2b1083e) (w 0x1c6c30c44ef8eb2 0x624282819b0e53 0x1d5621d86368313 0x1a5a3afc0970441)) (q (w 0x125c18686c308ae 0x18140ce875b076a 0x54c31d850508d2 0xac40c78031012e) (w 0x1b0a3b1c4210bf2 0xed404884570b22 0x1d6c3018497061a 0x14140a98469033a))))))) (q (q (q (q (q (q (w 0x108401887630c5a 0x8cc0c785f90562 0x180e04b874c8b23 0x1b0203dc07b0431) (w 0x92c0d846c18506 0x13b423283a30976 0x1d5414f841505a6 0x1d3614a86c2853f)) (q (w 0xcfc16987270ea9 0xac420f8031053e 0x54c360429f831e 0x47c30183170c26) (w 0xb4c00c83e9073a 0x13c414a82a3002a 0x1d5420a84170e4e 0xd1c20f8233053e))) (q (q (w 0x164425e81890562 0xed43a6429f8bf2 0x180c3aa8605082e 0x8cc0a98469062e) (w 0x107c0c78591053e 0xa7e0c485f90562 0x1cf21cec0510241 0x119420a4469853e)) (q (w 0x8e411284f68b23 0x117416984db0976 0x12f4265863b092e 0x6540ec82b10842) (w 0x107c14f84690062 0x1334282863a8c07 0x180e23484bd0c06 0x1334393850509dd)))) (q (q (q (w 0x180c19f836b05a6 0x12f40c4829f08d2 0x14ea0c4c2b1083e 0x1444001429f8d62) (w 0x62431f436b8a26 0xcbc385407f80fe 0x11a61da83f48313 0xa9c144c3d10511)) (q (w 0x13be03f863f0c66 0x144629285d90ded 0x39c1a782c507ed 0x14b429c858d0b46) (w 0xcbc1e8870b0b2e 0xb1604b8153054e 0x14f22c6c0fd05a5 0x3842b9c5730b9a))) (q (q (w 0xb1616286328c07 0x1ac38380350e8d 0xc3418d85f302b6 0x14b429c85a307ee) (w 0x1c2c31d86130b2e 0x54c1f882a707a2 0x186414187368637 0x165c296856f0c76)) (q (w 0x76418d81530cf6 0x8cc0ca81e103be 0x18a401882a70c0a 0x1fc2778505058a) (w 0x1ada162c32f0bf2 0xb141da831b87a2 0x17e40a982a7065e 0x1812162c07f0c66))))) (q (q (q (q (w 0xb1439944ef876a 0xfc425e834700fe 0xbf4158873a80ff 0xb143a282b8858b) (w 0x12f403f84210062 0x1b061b087408d6f 0x10840ec818f0d6e 0x1cce01881950d6f)) (q (w 0x39a39bc31707ed 0xbf415c473b807a 0xd8439f4741893a 0xa5401f82c88e7f) (w 0x4440ad835d0be6 0x18141248111827a 0x184c19680bd04f2 0xd8c1b4867706fa))) (q (q (w 0x178c2b2857d0cf6 0x14b429285270b2e 0xfdc2d185a50b4e 0xf440a98629062e) (w 0xe5415c83070606 0x1cfc1b083f1054e 0xc43998233033a 0x12f426685f90842)) (q (w 0x1fc318419d8d6e 0x1adc1c186328d6f 0x67625e84cd033a 0x1c42399c3d10c65) (w 0xc425e83830672 0x1cce1e387330e23 0x1694149848f07ed 0x13f42b285250ae2)))) (q (q (q (w 0x178c38584a106fa 0x42a247c2590b2e 0x14d402780cd00de 0x144c28b82d50a5e) (w 0xfa42ab855905a6 0xa040fa86130352 0x7c01f828304fa 0x39c1478293001a)) (q (w 0x14f42ba822301c2 0x149c29485470aca 0x16942d385a90a4a 0x964047831707ee) (w 0x18a431d82b10e22 0x1ccc30281530c66 0xce4319404f8a0a 0x42e018804f0d2a))) (q (q (w 0x1c2c302832d0d29 0x168c2968597091e 0x18a431d831707ee 0xc4153810b02a6) (w 0x67435b87330a0a 0x444383410b8bf2 0xcb433b80bd04f2 0x19ec38583690c26)) (q (w 0x149c2cb85e30afa 0xfdc2d185a70a5a 0xa9c319863b062e 0x123a088c15307e2) (w 0x18a431d83170d5e 0x54c0888605009e 0xe0c15c83070606 0xc415387330216)))))) (q (q (q (q (q (w 0x1adc0ce85050bf2 0x42e282871a809f 0x1cf43124111833a 0x141402781110466) (w 0xb44270804f833a 0x105a088c0310572 0x1b0430e419d8542 0x67423784990a1a)) (q (w 0x44425d833d0016 0x108425e82250456 0xfc40278233083e 0xb340ec81af0356) (w 0x44601882b905fa 0xe0c19c869504ed 0x6ac02780310222 0xce41ac4111835e))) (q (q (w 0xc405b82258706 0x132c36082c484ef 0xb1601882b90842 0xcf4117801b0015) (w 0x2dc1ac835f0972 0x7641198031058a 0x39205bc2770222 0x2dc0ca41118082)) (q (w 0x1fc31880310466 0x2de222864880ff 0x1a0213bc09301cd 0xa4c1fb84e703da) (w 0x7b62b785a30bae 0xfd405e83c706f1 0x149429d85a501c2 0x23c1dd84e90bb2)))) (q (q (q (w 0x18fc12d86950c0a 0xe0c01881530672 0xb14268863e858b 0x1adc02785f9097a) (w 0x123e01882b8858b 0x13c1f884890a19 0x138403d84ba8973 0xc1c181813d01f6)) (q (w 0x1bcc302848f05a2 0xcb425280bd04f2 0x1c2c1b486730c26 0x14b42cb85e30cf6) (w 0x18ec0a9825b03da 0x134431983d10972 0x12f415382c50c7e 0x13c2fc841f0842))) (q (q (w 0x128c27442c580fe 0x15942ec832d843e 0x1a941fb448f8a4a 0xa841af44b986d2) (w 0x145e3b087568a27 0xc6e1d383350635 0x1fe03f82c50c51 0x13c03f82270c7d)) (q (w 0x1fe39a82b8809f 0x89e2ef85690659 0x12ea162c703009d 0x15ec209432d868a) (w 0x149e23187270a4b 0x1c0c382a3082d 0xb4c26d84bb0432 0xcfc16945298a4e))))) (q (q (q (q (w 0x1d64293c5270a52 0x86c0d581af0e02 0x13342828031032a 0x149c28b838b046e) (w 0x6540d581af0e02 0xac426682370a0a 0x107c01884bd0716 0x145e162821b009e)) (q (w 0x1272293c237009d 0x76438d85298a0a 0x108429381950c32 0xc428b82b905fa) (w 0x40c03e84ba8a2f 0x145e28b863e8a4f 0x14b6131809b0acd 0x40a297c38b0c65))) (q (q (w 0x18cc1bc833f0682 0x77c09d813d02b2 0x8dc0ca81af03c2 0x184c297c0310a5e) (w 0x13c25e83c707a2 0x14b436786048a6b 0x1bfc25d820f00f6 0x77c309852f06e2)) (q (w 0x8dc0ca81af03c2 0xecc10d84e30062 0x14b618182b886e3 0xc41b886150a5e) (w 0x75c2af847a86e3 0x6f4245825505e2 0x13a41f984fd0ce6 0x175c2d185e909ca)))) (q (q (q (w 0x165c2cd85e50b9a 0xdc41d984d10312 0xa9c25e841d0a6a 0x62628b804f083e) (w 0x1caa1b8c4e10a4d 0x5641b8c3710742 0x77c09e813b00f6 0x65430981af03c2)) (q (w 0xe8610d8031046e 0xae41c587010c61 0x65223dc3030062 0x11ec1d0448b846e) (w 0x138c027841f097a 0xde20c4c1890a2e 0x144c34e43a18672 0xbf424c846f0c26))) (q (q (w 0x1ce427182b9059a 0x1bea237c0e90062 0x14340d5846f0672 0xc41c88237032a) (w 0x138c02783f10842 0xcb2237c1890a2e 0x8641b880fd09c2 0x184c06980cf0272)) (q (w 0x6540d781e103be 0x86c271823701d6 0x93412584ba8273 0x12f4237813883c3) (w 0x145c027841f0062 0xdcc29641398312 0x4e60c481390062 0x51c280869903d9)))))))) (q (q (q (q (q (q (q (w 0xfc4286825b0506 0x10841eb84d109c6 0x9d209cc1390a2e 0x7dc1494189848a) (w 0x4e609c82c483db 0x7de02780310915 0x2da126c3910999 0x93401883610e82)) (q (w 0x19041c584cc816f 0x93430d824d016e 0xe2c144861c816f 0xe2c15c82fd093a) (w 0xc405b84cd054e 0x4e40fb81d9031e 0x145c25e8421009e 0x4dc183858c809f))) (q (q (w 0xa4a05bc6910276 0xce41ad41398c06 0xf74141850083ef 0x98c1e0851a8513) (w 0x12741718496858b 0xdc60488604865b 0x10a21b9c05b00d5 0xdd220fc4bd0816)) (q (w 0x1212210c33f07be 0x19f42e3446f860a 0xe861c083a088f7 0x13d2245c0fb0235) (w 0xa421444f588ae 0x145e29080028a27 0xa2e0fc84730515 0xd9228dc5790aed)))) (q (q (q (w 0x13441ee82890e2a 0x149e20584228a43 0x1812144c4d10511 0x1b32296c63f04be) (w 0x1062297c2890506 0x14d627984198962 0x1cd2030c30b00c1 0x92c03d430b897e)) (q (w 0x92e04d82c480f7 0xbd205bc15d016d 0x147c00142c587b6 0x145628a800285eb) (w 0x6a2001c51d0005 0x160416541a98aae 0x147e2c182ca8a3b 0xb2a29ec5870595))) (q (q (w 0x162c17d42cb8b12 0x10262d7840885f7 0x1532253c5c3094d 0x179417d45478bca) (w 0x129e2ed84a685f7 0x152a29fc5ab0a7d 0x174c0d4454b8af2 0x14762e9851c8353)) (q (w 0x147a28ac5d50a29 0x17142a8451f8baa 0xe2de80028a9b 0xbd22a8c5a10b3d) (w 0x168429e42f58b42 0x15162b685448a7b 0x153a2a9c56d0aa5 0xb3c344454f8ada))))) (q (q (q (q (w 0x96412d86108aaf 0x84c108856a8ab3 0xa4c24785708abf 0x159604d82590782) (w 0x127c26e820704e5 0x159e22b84fb09e6 0x11ae23581cd09ed 0xa0c26285cb051d)) (q (w 0xab428c456b84b2 0xda61b28369066e 0x19122b6c43f0c6d 0x11ac2794577887e) (w 0x76c0f2806488d7 0xccc19887188af3 0xed404886c28afb 0xa7e14f83528b03))) (q (q (w 0xed4048858381ce 0x1ac4378821e8b0f 0xf2c37545898dba 0xf361e683f48b17) (w 0x136c1f4833f0e49 0x33400185368b1b 0x14de1e583f4819b 0x3821e6c3a50799)) (q (w 0x13da05fc087017e 0x164005459789ba 0x14ce00185328b37 0xbd21d4c3a90a6d) (w 0x14c03240838106 0xa14280453780b2 0xdc06180e4850b 0x135626a84e8806f)))) (q (q (q (w 0x167e06b80d90015 0x16860e981d509fd 0x169e0e981d50a05 0x13522d4c1b709d5) (w 0x14cc05044d584a6 0xec04a80e68143 0x16ae2a085d08a67 0x16122b0c5190ac1)) (q (w 0xbc427e45af861e 0xa3a2dec3d507ee 0x6e42d445c384fa 0x171613f82908b53) (w 0x16de29e85b708a9 0x15722e1c2530b85 0x1bda2e5c1ef03e6 0x146c14745cd849e))) (q (q (w 0x1756355828e8ba7 0x39a198c3310695 0x137427c45738ae6 0x176e23884fc8bb3) (w 0x10a421181e30361 0x13dc22f84b109ba 0x9e433b45e389f6 0x180e282830a8bcb)) (q (w 0x1462308c47f0855 0xde01b80bf0a66 0x108a30ac4d10e41 0x1a84147461b8962) (w 0xf541e5853c8c3b 0x190617e83288797 0x1916073867107ed 0x652338c3b30c7d)))))) (q (q (q (q (q (w 0x656214842303c6 0xd6a33dc6b306a5 0x1acc1a640a98152 0x2a344c3f50d03) (w 0x1a9c27e46918682 0xb94152469587ea 0x1a9612d84e68d43 0x5460a8831907ed)) (q (w 0x13ca234c14d08d1 0x115c27946a78a12 0x1ace225841a8d5f 0xaea013c0270a25) (w 0x188a289c3790606 0x60420a4623886e 0x110c31246b788b6 0x28c055800a8c4b))) (q (q (w 0x108c02784248d83 0x51c1e983f6809f 0x1b0e205841487a7 0xdea366c40b0825) (w 0x102c02746cf8672 0x31c28b46eb897a 0xb2c1b486f38182 0xb1417d43698b0a)) (q (w 0x1a6433e84750552 0x9742d48292858b 0x11d623d84c485f7 0xd6223dc40b0975) (w 0x161a2d4c3570032 0xa7c07045878296 0xa7e048814b076a 0xd4a06dc12701b5)))) (q (q (q (w 0x11a2048c091076a 0x1b8410f446987a2 0x142419384048df7 0x144628885c88e03) (w 0x87a180c3010275 0x173c26247118136 0x11d623a83668e2b 0x61a1bdc4c106f5)) (q (w 0x1444262472b8392 0x1ace35984ea8a23 0x1cce25f838306f1 0x1a7e10f869f0219) (w 0xd6239ac4bd0999 0xbc1bc473f871a 0xce41c1874186ea 0xc242424745897e))) (q (q (w 0x1d1e21484230326 0x12fc1c3850b0999 0xe1c1bb87470e9b 0x12fc15b8429005a) (w 0x1d5e22b84148e8f 0x1052233c467030d 0x12b426647598456 0xfc072473f8e7e)) (q (w 0xe14057835881cb 0x5141fa475b8672 0x1c5629f87148ec3 0xd623b1c143051d) (w 0x1ad41494765867a 0x1d9e0e7846c8d6b 0x1bba3b4c40b082d 0x1bec1a7476b87be))))) (q (q (q (q (w 0x1db625984f28df7 0x1dbe17082e306ae 0x1332227c25d089d 0x134412547718a0e) (w 0xc9402a806c8ee7 0x1dde1e383f68eeb 0x125a3bcc16f0835 0x534147477b8902)) (q (w 0x1dfe19f83788efb 0x12d420b872b0825 0x1e0628486d28e57 0x61a2b5c1410ad5) (w 0x96c1474783838e 0xde415b86908f0b 0x1212348c4c106ee 0x80424b41dd83ba))) (q (q (w 0x1e1e27d826908fe 0x133223ac32f08e9 0x7142bd4789871a 0x12c420a857b8826) (w 0x141422b86d309e6 0xecc26886948f17 0x6c413485d88f1b 0x22c04e85168bb3)) (q (w 0x1e461d9858e8f1f 0x199a3b5c33f0ed5 0x6c23c9c4370886 0x8a410c47958482) (w 0x157c10f421980ee 0x157e06886d88453 0x98e26882630dad 0x9d236bc26109d1)))) (q (q (q (w 0x1c8213ac1ab035e 0x39a12fc3bb04be 0x3822d5c4c50b56 0x15241b246d98e2a) (w 0x1c5622b86c28a93 0x6042c8479782fa 0x1e6617282a28303 0x1e6e26883d109f9)) (q (w 0x18423cec31907f1 0xc1415c4611831e 0xdca3d0c4250f3f 0xbfc203437383fe) (w 0x1e96141828e8f47 0x1c2a1e2c2d90789 0xbb62de82ed0942 0x127a3d3c01b0545))) (q (q (w 0x12ea3d4c45d0646 0x78403d80fd09c2 0x1386174876683c3 0x13a399c3390e65) (w 0x52c2c0404f897a 0xb161ed82c48297 0x109e21384ab0855 0xb2a162c3110589)) (q (w 0x20a188c3a50762 0x111c3114083811a 0x10ae3708222811b 0xd9a2c0c2e509f5) (w 0x188e15583370182 0x1a36070868d0ce9 0x13ea0fec56103f9 0xd92136c45f04da))))))) (q (q (q (q (q (q (w 0xaac1b345618182 0x4f40ac81028dc3 0xb741a541038276 0x4f633f86b1077a) (w 0x198a16ec4430cd9 0x19aa336c443087e 0x10fc32c4767886e 0x1e8e3d184028f57)) (q (w 0x1e523d6c25d09d1 0x46408d81e50396 0x13f20e5c1370da2 0x1b520f2c4d707b2) (w 0xd7226bc3d907b6 0xb641fa4795896a 0x141426642d987ee 0xc3c36a47af897e))) (q (q (w 0x1d8e14187628f63 0x1aea3d9c25b0ded 0xa0c1eb86ed028e 0x18dc21686388f6b) (w 0x4940118516885b 0x26408480890246 0x48c01181248113 0xf14045878f01ea)) (q (w 0x14742a2859d0112 0xfdc16c82f10596 0x1ae42b7854707ea 0x140c0a3828f0aea) (w 0x140426c858b0ce6 0x8e3da828307ae 0xa0c01185d30bd9 0xe943444023828e)))) (q (q (q (w 0x4b409040898792 0x7340904099823e 0x16741e140f5839e 0xaa41b141098a3a) (w 0x1454065412387b6 0x50c062868c8197 0x6ac0d78272824b 0x64415b8428825b)) (q (w 0xb8c20041cf8982 0xf2612c8710878b 0xae228ac2970e31 0x134434340298052) (w 0x149629284148a8b 0x926017802b0491 0x19f434c86770cdd 0x167601882ba8a8f))) (q (q (w 0x88a2e9c3b30f65 0x15cc149468782de 0x1514364828c8ae7 0x1a2614c834e8a8b) (w 0x11e61ea847909f9 0x1c4604b82990b11 0xe061f283810801 0xcc614c83ab0661)) (q (w 0x1ba20d4c1a90b65 0x54c3c247b3852a 0x1ed61d883f88f0b 0x1ede140827d0ab9) (w 0x1b5209ec32f0279 0x129439847b985e2 0x14ac35887318792 0xd8c17986bc8f77))))) (q (q (q (q (w 0x114c27342f387b6 0x13e426784fc88a7 0x95c0ba82228f7b 0x114e12e845282eb) (w 0x1c6614d82a90e31 0xa12188c5170621 0x164019428589b2 0x1efe29e840889b3)) (q (w 0x1f061de83ab0b09 0x156a3e1c4570835 0x14d213dc27b04fe 0x1e04284824f0d0e) (w 0xab438c427f88ae 0x5843004297852e 0x4e00987828a6b 0x10522adc4b10825))) (q (q (w 0x17e2343c17b08b6 0x13aa38cc629012e 0x841b3478384b6 0x1f16251821c8043) (w 0x1f1e12882570ab9 0xd9a3e4c7c509d1 0x15c0054367855a 0x46c07d80f90362)) (q (w 0x14d430340578242 0x57c2f745358dce 0x5942f845ef82b2 0x1da22f7c5ef0c02) (w 0x7fc03245f182fa 0x48409782690dcf 0x6c2097c0510232 0x15a3e5c201040e)))) (q (q (q (w 0x3ec0d8405784d2 0x48408d80530f9b 0x3241b3405384d2 0x63402f80328193) (w 0x17e1b885f88067 0x33e06780f90395 0x145a08dc29b0a29 0x15a043c087012a)) (q (w 0x87202bc18f0322 0x1684146418d8376 0x1abc22b855a8397 0xdc63d0842886cf) (w 0x148228ac46f0849 0xed434040c5818a 0xd3a234c32f08d2 0x5ec2c845218236))) (q (q (w 0x164623f84248ab7 0x14da2d0c1550f39 0x14243574045808a 0x1a0623281b08a6f) (w 0x1e623cec7990829 0x1e6620b84150032 0x1c72022c2050089 0x5fc151471d8546)) (q (w 0x12c4209841505c2 0x1afc2c847a189e6 0x12c426e87cf8362 0x72e14081ca8fa3) (w 0x11a23e9c471084d 0xeac36a47d58136 0x6a422a47d7877a 0xfc0fd85728353)))))) (q (q (q (q (q (w 0xc8c2034573829e 0x3f607e81188fb3 0x1f4a1b8c4bd06e1 0x7fc0d847d3854e) (w 0x840714205840a 0x86063853b0b32 0x1d5a071c1f50525 0x4923edc5370962)) (q (w 0xc8c169412587ba 0x159c26d831d07bb 0x5543a447dd8a6e 0x1a74055812e8e93) (w 0xb14290412f8096 0xfdc2d285a30d62 0x2261978089062e 0x1844162c2690bc5))) (q (q (w 0xa5413f86968a43 0x9fe36e86b1069e 0x178e37d824f0bc5 0xda41df80f70219) (w 0x16542a585e30422 0xaa41538297069e 0xc2a1825906c6 0x14ec0a480e7007a)) (q (w 0x166433a80c10042 0x43a001c32f04fe 0xc1d682bf009a 0x58c105832700da) (w 0x39c01a803f0be6 0xb1430282590292 0x16641b182a70c22 0x18d4309827f0a76)))) (q (q (q (w 0xcbc31c84bd0c76 0x136c13984f68007 0xbc16981af016e 0xdc415a846f03ce) (w 0x118c0cd841f084a 0xa54366841708ca 0x12f41978361069e 0x31c044404d8816)) (q (w 0x2260a9868d0182 0x101205bc5db009d 0xae207bc30305fa 0x1e7c0ca410d8056) (w 0xa5e2958222821f 0x10a215ac4db09ed 0x1d74111402d805a 0xb1621c8668857f))) (q (q (w 0x127a181c20b093d 0x11fc0d843ad88ba 0x117c25884dd009e 0x150e22f81b0877f) (w 0x125a1dfc3bf09ed 0x1bb20ecc1e303b2 0x71420a454b8d92 0x14940df84148bb7)) (q (w 0x10542c087a68bc7 0x141427a84b10826 0x10e431c44f588ae 0x18643c585dc8b03) (w 0xab415483108ceb 0xd2c385809d0116 0x17a43588713069e 0x126423887bd0bce))))) (q (q (q (q (w 0xa5400d82a305c2 0x104c20a85e304e2 0xcbc1a3840b0a4a 0x183c16283d108ae) (w 0x1104332865f0faa 0xb1633a862f0c4e 0x142422086d30cc9 0x1abc25885248623)) (q (w 0x1104332845704e2 0x189c16283110a12 0x176c13942718cea 0x115c35784b109ba) (w 0xc4428484410cca 0x19d431382c504e2 0x12c426780b684e3 0x9ce1f383fe816f))) (q (q (w 0xa1a162c4dd0d01 0xa0c3094287835a 0x11cc37586388623 0x104322434b88e2) (w 0xb8c235447382a6 0x13dc16284fa88d7 0x11ac27942c584d2 0x111421c866688d7)) (q (w 0x2261e88088899f 0x1ca20f8c1f10f8d 0x2ac1ce427184e2 0x152e2a586ba873b) (w 0x1f603e839f0689 0xe021a2c5090f51 0x56c097438182ba 0x1160ad8044825f)))) (q (q (q (w 0x1972051c0a3019d 0x8ac36140cf886a 0xd1c2ee845709ea 0x9c430c871b0b02) (w 0x13ec26e854284e3 0x17e21cfc26909ee 0xfc0734543846e 0x58c38045db829e)) (q (w 0xc1e385db0be6 0x1414266839507e2 0x18e431d8613097a 0xd841a381250c52) (w 0x150421d842f01ba 0xe19786890b2a 0xe7c3d08201093d 0x181431d850508ae))) (q (q (w 0x2261a384690112 0x176c2f983270605 0x9fe13f84570a76 0x79c1b983fb0275) (w 0x107c2128027005e 0x12f40c7805b06e2 0x8a2013c1630816 0xa4c01e828103ea)) (q (w 0x52412c80e7051e 0x17cc01382c50c0a 0x150429580210bb6 0x1342ca86b10a36) (w 0x18ec21986390e6a 0x22431a850704fe 0x49431486370c26 0x150c001832f06c2))))))))) (q (q (q (q (q (q (q (q (w 0x18f4138823304e2 0x19a421786648007 0x9e0a480e08043 0x662017c54b051d) (w 0x11c079404d8b96 0x49621a860c8113 0x666314809b0c09 0x18f213fc4770dc5)) (q (w 0x141439a427184e2 0x8dc38c80028607 0x18f4138823304e2 0x111c21f86208007) (w 0x18921fdc00304e3 0x115c27c4469888e 0x1ce41b7849888ef 0x6c423f85910326))) (q (q (w 0x8ac23b84a909ba 0x104c00d823b0302 0x130c1a3840b0d86 0x2341fd84570006) (w 0x60600184690006 0x187a0c9c4a90b21 0x15ec361436f888e 0x3fc1d143fb8816)) (q (w 0x15ee2b680028a97 0x1c2c1b280250195 0x962e3867d07a2 0x9438582c107a5) (w 0x173c35c85c70cfa 0x22c04e80970c6a 0x18a419784c50dd2 0x115c2058413052a)))) (q (q (q (w 0x1e1a012c0030af6 0x14243ee850908ae 0x15ec0c080250197 0xf4e21b8638804b) (w 0x1ba2012c0250006 0xa5423b826f00be 0x5f43ab87c30962 0x604001857b0462)) (q (w 0x165c0d84025804a 0x9431d418184ce 0x18ea012c0030886 0x16f435144778886) (w 0x17b416c867709fa 0x38227ec4a10b5a 0x9fc2ae457b8d1e 0x3042bd427f8f6e))) (q (q (w 0x95c13f455d866e 0x5dc114427f84a2 0x9fa0bac1750446 0x31c1b2427f83e2) (w 0x165e28387888af7 0x12722f1c0a70ec9 0xc5c322449d88fe 0xcd4385460f8082)) (q (w 0xf418782c306d2 0xbb617683f68587 0x1edc14781f10521 0x4ec17f806a83e3) (w 0x1ae439b42ff80ba 0x76e0ed81b08c43 0xbd40f8827f01c5 0x19142d6803d0a36))))) (q (q (q (q (w 0x38e0a9831707ee 0x159c28b81770c6d 0xea4186830f0596 0x181431482d907ee) (w 0x6d401e81fc82ef 0xa4c2ed80e70b4e 0x168c28d85410d32 0x54c0cb81770b5a)) (q (w 0x5de31480e30c76 0xc3410583bf093d 0x5460a883f70be6 0x168c34c80b709ed) (w 0x18da05bc15302a2 0xe7c22b81d102ea 0x18ec11181770f0e 0xfda0a8c62901c6))) (q (q (w 0x39c0bbc2d90586 0x15a433e853f0d72 0x2dc12781510ac6 0x31c1e880e30c76) (w 0x2de0a986290182 0xfdc19a831709f9 0x19f42d683d106ca 0x54607085390a82)) (q (w 0x2de0a9841d016e 0x157431d80c701c5 0x14140a883d102a6 0x18a431a8153016e) (w 0x2de11c841d0c7a 0x18c4071c4bd0b2d 0x2de01280b70c7a 0x6720a8c1f50f6d)))) (q (q (q (w 0xa4a0fac40b02fe 0x1f1a0a8c28f02a2 0x5460f88151034e 0x32c23b41a785ea) (w 0xf440bb40cb8ada 0x173c35c85c70cfa 0x17442a0815301ce 0x2dc0658635098a)) (q (w 0x87a05bc5f90472 0x145420f40cb8422 0x88c0da829282ef 0xe7c30241f184ae) (w 0xb4a13fc18f03fb 0x11dc31e42c385fa 0x109418282d2877f 0xd7435f829d0852))) (q (q (w 0x12a425984dd09b6 0x7ec35a44fd8816 0x157614e82d28a2b 0x24c06380df034d) (w 0x110c30641a7810a 0xe415686788acf 0x38c31a4597818e 0x18ec1a587548c1b)) (q (w 0x19f430683d10a92 0x18842ba434b8d32 0x18d431d81a707a2 0x69e071834b01be) (w 0xf4431d81530e6d 0x2dc0d385a30c1a 0x1403f41a7847a 0x14a43ca82fd054a)))))) (q (q (q (q (q (w 0x8042c8845d08ae 0xe7c3c3852108fe 0x69c282827f0c0a 0x2dc04784bd0102) (w 0x1fe0128631047a 0x8e205bc4450c3d 0x53c072407f80fe 0x1fe03f862881cb)) (q (w 0xd720d3c4a90c35 0x8f617082e30eda 0x9fe1ec833506c9 0x27e1b58531013d) (w 0xfdc1d483130a79 0x5460a6815105b2 0x16ba189c15b00a5 0xd2e16c83f70752))) (q (q (w 0x197203fc07f0bf1 0x164033435d8886 0x184c2b5860480cf 0x1e8c2ab83dc86cb) (w 0xdae284838f080e 0xdac0b0816706c9 0x18d431e807f077e 0xa941ab43658c52)) (q (w 0x197411b80b6854b 0xd941c8830301c6 0x2de012863100fe 0xca43208483084d) (w 0x12c1898373047a 0x186430985f300ae 0x1d240a88605015e 0x174428d802307e2)))) (q (q (q (w 0xf4426285cf0d72 0x38e1f8850f0c76 0x1b7433e8693043d 0x546070853b0a72) (w 0xbfc09983ed0275 0x70424d423d80b6 0x96430242ff88be 0xdae23182d286cb)) (q (w 0x13cc2d486a106ad 0xf76252870a8753 0xea215fc2bf01cd 0xea625484ad0992) (w 0x1abc1b384db0ab9 0x157426d86ae86cf 0x115c37586cd08fa 0x1f2c3bd81b087db))) (q (q (w 0x115c25884dd0ab6 0xa962d482a488bf 0x2e21b3c45f06cd 0x12c43ac445f80e6) (w 0x115c35786d30f16 0xa9625982a48a43 0xa92139c31d04e5 0x1cfa152c46b0ede)) (q (w 0x9b40c0446b871a 0xc5418782ca8967 0xc541dc83f88a53 0xa040f782908773) (w 0x80e10181b083df 0xbb201dc03b0de5 0x171c176c6990cfa 0xf4426285cf0d72))))) (q (q (q (q (w 0x128438f86768a63 0x1862250c53d0b7e 0xcd42504549888e 0x15ae118862c8943) (w 0x109c0ff81e70479 0x15c0258313025e 0x2bc30986390be6 0x1814057805280af)) (q (w 0x145a029c5f302be 0x104a0afc093010a 0xca40f3c2e305c2 0xb04250836283ff) (w 0xf4429883f705b2 0x173c33e86990d72 0x122421b84c50b8e 0x8c42fc42c188ee))) (q (q (w 0x110c11885fe8653 0xa9c33b870a8943 0xf4413c867d0d32 0x14c11e85c700ae) (w 0x4bc025820b098a 0x1fc30286130be6 0x4fc2a483f106c2 0xb040a38155029a)) (q (w 0x54c19483d3083a 0x15aa029c2c10a92 0x13dc12780e30886 0x159c05784fd0a1e) (w 0x130c336840b0ab6 0x53409f819707e2 0x152402982c10f26 0x15c250807e80af)))) (q (q (q (w 0xb0402981530f26 0x80424e40538a92 0x58c20240578966 0x8f6058872a81c7) (w 0x14da160c3370ac1 0x10b4194c50906ce 0x14c32d808d0f26 0x14c05b808d886e)) (q (w 0xcde02987aa816f 0x20e041873b05e9 0x6921b3c1af0965 0xc7421380290456) (w 0x12cc02b87cb08fe 0x9b41b386bf09ee 0x16440c040298a12 0x1afc01484a90962))) (q (q (w 0x2dc284826d06ce 0x19b419b808d06c2 0x14c1b7402984e2 0x2dc3cb835c80af) (w 0x234014805300ae 0x15e3c0846880a7 0x14dc22b81d90325 0x99c23485090816)) (q (w 0x14c05b8029011a 0x15e014805300ae 0x15c029832908ed 0x96c30e40298052) (w 0x15e1c3877080a7 0xffa046c47d0a4d 0x1a9205bc31d0a16 0xa0c02941818d36))))))) (q (q (q (q (q (q (w 0x1c341a640538286 0x64e28283ec8287 0x27a0d2c44b0d49 0x14642c287c1075e) (w 0xd7c11e8356813f 0xf9c180840083b3 0xcac03a859a847b 0x100409b813b06b2)) (q (w 0x8f42ae83e10676 0xa1a133c2a1053a 0x1a9422585250356 0x15c431c867f0816) (w 0x134413c828d0a8a 0x186421e863703f2 0x58413381d884db 0x102c21a863884cf))) (q (q (w 0x5bc1a88295082e 0x14ac1e48223094a 0x1bdc11385e10dca 0x18dc30283c10332) (w 0xa8434e4227887a 0x89c31881d904ce 0x18ec21e86370ab2 0x2a0ecc6190c7e)) (q (w 0x102c05880a50e8e 0x18cc3188639044a 0xa0c29785650a8a 0x9b40ec86130282) (w 0x18ec0fc843d0c6e 0x181431f86350a16 0x8d426582370c32 0x184a052c7030ab2)))) (q (q (q (w 0x29438185590046 0x7660aa83f68163 0x7e621285230845 0x1e412281130201) (w 0x155c1954079824e 0x192c113c2cf05a2 0x14dc260802084cf 0x1dac093832b0efe)) (q (w 0xb4413380250caa 0x58c1ff84db059e 0x10bc32740218806 0xc0c29b87af0ca2) (w 0x136c16782d10656 0x1934217864684cf 0xcac11384890606 0xc27182cf05a2))) (q (q (w 0x136c01084f304ce 0xe201816307fe 0xa419585370aed 0x136c16782d1004a) (w 0x89e28a86528043 0x6c2136c43f0c9d 0xddc260859d03d6 0x124c13682d10efe)) (q (w 0x4a41958537092a 0xb4407f81270256 0x58c0018021059e 0x13dc0e683ff0806) (w 0x9b207fc4db09e6 0x1dac2fa82270a6e 0x136c27b824f01fe 0x58c09f80030042))))) (q (q (q (q (w 0xaea001c3ff0806 0x1e408083770012 0x15b2010c4f7048a 0x100c0b5832b0a6e) (w 0xb3c26d82d107fe 0x1dac08984f681ff 0x9b2080c4db0806 0x100c0b68101004a)) (q (w 0x136c29b80ff0006 0x194a07fc3ff064e 0x49e01281138886 0x13043bf807909ed) (w 0x49c3b580218042 0xb4407f832b02d2 0x100c1ff84db059e 0xb4401040798006))) (q (q (w 0x1dac001840309b6 0xc9c13340218202 0x1cd4219865081ff 0x8432a80ff0ca6) (w 0x8603c802507fe 0xd641d182450d15 0x13dc31884db0676 0x84001840309b6)) (q (w 0x10540e385248007 0xe1ef80028043 0x1e635e87d306c5 0x3fe12e825309ad) (w 0x15f2080c4bd0a4d 0xd4c1a6801f001e 0x18c2093c0e101ce 0x8a094c633004a)))) (q (q (q (w 0x96c011412b84b2 0x128c0d2841a82d7 0x96c111821f02de 0x19f41be86e082db) (w 0x9c29d85390dba 0xb7c08441a5811e 0x71e35c87768213 0xfca0e6c3cb0f6d)) (q (w 0x12f40bb41eb8cf6 0x7ec0a7829282ef 0xcd41ec857a83f7 0x23c04283c305ea) (w 0x89e2a88093012e 0x121207bc0f70571 0x78e214842303c6 0x1d02122c38306b5))) (q (q (w 0x26c378425387be 0x26e35886dd0792 0x1f220f6c15503d9 0x23212ec6dd0cfe) (w 0xc3c25c408d8562 0x5c1224267879e 0xdd2122c3390036 0x9b626084230612)) (q (w 0x9c6182830906ed 0x1ad2016c02d0329 0x2a20dec1bd0372 0x56405140a9867a) (w 0x4640c481208147 0x14ac33f816c82b3 0x15720b6c5d10b92 0x1eec2d2418987d2)))))) (q (q (q (q (q (w 0x172c2e242878b5a 0xc54187853d0daa 0x135417d83f9079a 0x150433f85750b5a) (w 0xc061d9853b0a7e 0x134c27287ad08a9 0xc5c18785850662 0x1ac42da83b3062a)) (q (w 0x9ec14843098cfe 0xfe42d6851b05f6 0x19fc26a85cb0612 0xf34294427b8766) (w 0x145c13d85a507f2 0x14cc08880c305ea 0x54c1808037017e 0x1b141fc40378766))) (q (q (w 0x30e1e88614817f 0xdda088c29d06bd 0x1e8c1ff80eb05fa 0x2ac07940eb87c6) (w 0xa46020858684f7 0xbf6266838b0471 0x1a42180c3250759 0x1405c43098b3e)) (q (w 0x109401880f68173 0xc625e840b0202 0x12ea03ec07d03c1 0x1cc03b83790736) (w 0x102c260833906b2 0x236260808c80e7 0x157407bc4590d99 0xf401c85188203)))) (q (q (q (w 0x78615786d48073 0xabe1eb82830a05 0x5161eb814507ed 0xfca18ec71f0a01) (w 0xdea192c3d5061e 0x1c3c3994329856e 0xf5c3b0432b8e8a 0x2e600480b88663)) (q (w 0x11401987cd0269 0xce0ad80d900b2 0xe0c2d4832b0449 0xe42c241358672) (w 0xcd6205855a8657 0xcde00a82e70545 0xf6c3db82df0a79 0x1af427f84e709d2))) (q (q (w 0x14ac34c85e103ca 0xbb20f2c4d10ac6 0x7040ed42ed87a2 0x53412f41c18482) (w 0x76e1a18708829b 0x1cba120c22d0f31 0xc7c034425f867e 0x1574209431f80ba)) (q (w 0xcf42338768867b 0x1b321a1c40b0aba 0x16ea173c2e905ce 0x75424682f70732) (w 0x146c146850109fe 0xb7c2e386990ba2 0x96c37b84d10d4a 0x1b520eac5c90cfe))))) (q (q (q (q (w 0xa3c27581d305b6 0xa3617d84d50526 0xfd41fb83a70f61 0x75c35e42e985b2) (w 0x10ac1a741d78ce6 0xbee0b2839c85ef 0x94a1a8c50708d5 0x12a43e84253867e)) (q (w 0x9b6158826c86b7 0xea2075c38901d5 0x102c0bb435d898e 0x99e154826682ef) (w 0x5b626287b302d9 0x1e0c12e844b0ef1 0x96c33f82950692 0x5640e281208693))) (q (q (w 0x3d40ac41c58026 0x163c2e440f589c2 0xdbe37982ca86cf 0x1e721bac7bf094d) (w 0xdee20585f102fa 0xb2c08d878f0dd1 0x1e409e82f307b2 0x172410984a3065e)) (q (w 0x13142e386990cfa 0x64400e80250c7e 0x1e41ec853c8737 0x19f434c84090246) (w 0x17242e3813d094e 0xe6c31f84d1098a 0x103420e832f004a 0xd1c1bd86290322)))) (q (q (q (w 0xf641654079800a 0x152218ec5c1063a 0x115203cc56d00f2 0x27c2dc872d0dae) (w 0x134404e808b0f1e 0xdd4038811a8117 0xd3415e83ab08ea 0x4f4358832f0dd2)) (q (w 0x1f2c24c4071887e 0xc34031806101f6 0xb240ab813b026e 0x112c22a81bd04f2) (w 0x92c0b683490332 0x1b6c11886a503aa 0x173c2bf867f081a 0xf1c23a80bd088e))) (q (q (w 0xc742a785f90c26 0x4f428e85b30912 0xd8c1ec85c909a2 0x171c34c867d05e6) (w 0x17e40b0832f098a 0x1e423b83f10c26 0x7c2a4856d083a 0xcbc15680c908ea)) (q (w 0x18626285c70cfa 0x18406382ad08e9 0x134403885c880c3 0x171c34c867d05e6) (w 0xc72031c32f098a 0xbcc20e8063010e 0xcbc2e386990cfa 0x13142e484d1027a)))))))) (q (q (q (q (q (q (q (w 0x1c603084770912 0x22c03cc6db0bf1 0x103420e848900c6 0x19f417984470cfe) (w 0x4f419785c70d32 0x18426285c909a2 0x18fc23b856d00e2 0x13a2030c3d3004a)) (q (w 0x1d8a031c4d30732 0x1ed2038c2890d92 0xa43234087862a 0x1aac3d2408b804a) (w 0xbbc35e409d8506 0x1438e409f85e2 0x102c0f18195059a 0x46e15c81948193))) (q (q (w 0x105419b817b02b1 0x4de20580f50d9a 0x39a0abc3e50611 0x75a01dc0e10076) (w 0x824101415987a2 0x6660ae840682db 0x75e0f786c902b1 0x15bc2ba86b905d9)) (q (w 0x82628687348407 0x170c008818b0099 0x154c0a9803b03ae 0x2ac04440018002) (w 0xfcc16d84e48023 0xe9c2dd403b876e 0x137c34387ce809b 0x12413d40898816)))) (q (q (q (w 0x12606983090476 0xb641fb81b70f71 0xabc2d3858b050a 0x146c34c86b90f4a) (w 0x1b2c2e885c70b9e 0x1ada0c5c283028e 0x1d4c31441b78816 0x35606a832883af)) (q (w 0x1c92118c4310cc5 0x6ec111427b87c2 0x1942142c2610df2 0x1a643cd408b8116) (w 0x18a412d82230ac6 0x13c0b7822d08e2 0xd5431986350ed2 0x102c040830b071a))) (q (q (w 0x241b842898996 0x1e6400b819b0176 0xab614480f10816 0x6ac004810f03f1) (w 0x12f400b81870176 0x102c15687990816 0xd84120828901e2 0x75a004c2890816)) (q (w 0xe1c3cc8635045a 0xa2431880090c66 0x2620580f10bf2 0xc6431f83b303d5) (w 0x12143a686350f16 0x1b434885f3078e 0x8e407680ef01d2 0xa5415182cd05c2))))) (q (q (q (q (w 0x6fc0e481f90826 0x5c00981870356 0x102c25e80810f32 0x3d430240138c62) (w 0x4d431887990496 0x1b40f183fd0572 0x7ec2f98163063e 0x6440cf85e10a36)) (q (w 0x14c0bb86a50c26 0x1cd425e850d09a2 0x138431d81ab0a86 0x10540e1844b0d0e) (w 0x156c31f825b02f6 0x5e11986290816 0x1da420a829d08d9 0x79431940538816))) (q (q (w 0x1bfc2f08135089e 0x864111847b0a56 0x18ec19d83590102 0x11bc0d7847102de) (w 0x107c20584bd084a 0x8cc314825b0336 0x88a036c63f09a2 0x112c04086a50d5a)) (q (w 0x1b4169833d0222 0x18a431f825b09a2 0x107c182816f0466 0x102c25e819b084a) (w 0x1cc1b5833c80db 0x1fc31981cf0016 0x107c212830500da 0x8dc20584bd0336)))) (q (q (q (w 0x12ea036c1f50466 0xce4112800b00ee 0x13b403f8633039e 0x7d4036841500a6) (w 0x8dc39a840b097a 0x9c2029c0170466 0x1ec12f82d301b6 0x52c302811f0242)) (q (w 0x1c00c8015062e 0x18d40e7804f0546 0x11b4283812909e2 0x1da420a829505ca) (w 0x8dc39a840b097a 0x18c431d80170a86 0x15a2003c23300a6 0x1ec11086ef038e))) (q (q (w 0x13b416984bb041e 0x191200ac62908c6 0x15cc01f87c70796 0xcdc16a80690be6) (w 0xc5c00a84130546 0x54c00581ff0682 0x141c0948635039e 0x1c6431d85430e6a)) (q (w 0x18a40298631046e 0x68c0bf816f0466 0x7a40e883050342 0x66c212841f08de) (w 0x5620584bd000e 0x184c0f281570c65 0x15c42f08763089e 0x134411186dd0a56)))))) (q (q (q (q (q (w 0x5431f850d04b6 0x5fc0cd842508e2 0x18c438c800702de 0x102c25e863b00a6) (w 0x18a42a182370e6a 0x1e6c31940078466 0x2c2b182b70d32 0x12ec1078217043a)) (q (w 0x66c044833b083e 0x105419e81f502de 0x11c4248847d0c62 0x18d412d804f0ea6) (w 0x141428587cf0c7e 0x150c3148017000e 0x1cd420584bd0466 0x1c06e8238800f))) (q (q (w 0x17bc07e833c802b 0xeec0f686310c0a 0x97428d80810766 0x17b42f381e50446) (w 0x1e6c0d9816f0c26 0x84292841502d6 0x96c104849108fa 0x13c23880150bf2)) (q (w 0x186439a840b0c6a 0x18fc3148633000e 0x3d40e28414802b 0x32200bc167015e) (w 0x102c25e81f908de 0x47200cc7350a16 0xb3c1e283ef00fa 0x1494270846d059a)))) (q (q (q (w 0x5c00c81ab04ea 0x142c11c80a502ce 0x102c25e801507e2 0x1cf200ac0070e6a) (w 0x6631d8017800e 0x8b41ac833b0679 0x11f43c684150c62 0x13c0a984710922)) (q (w 0x64285863507a2 0x18cc00a821b0e0a 0x5631f87350816 0x6615b802d0651) (w 0xb4c2ae80a90685 0x64136800b00e6 0x12f420580070672 0x64122819c8033))) (q (q (w 0x13c31a40198816 0x86205850b0922 0x11b40d5848503f1 0x1da420a82e50042) (w 0x140ca82b10e6a 0x5400384bd0816 0x1cd40108728805b 0x102c00381830a4a)) (q (w 0x1c6a010c02d030a 0x102c02786350a16 0xb600386190e6a 0x8ac029c0990611) (w 0x8e43098605045a 0x186406e80370522 0x184c029860480db 0x5ac3b9801307f6))))) (q (q (q (q (w 0xcdc03687050436 0x18d42098415052a 0x5c31d850b0922 0x643188021005a) (w 0x1cd4205863f002a 0x1c30c810b000e 0x8cc39e40078e6a 0x1fc0c980138c76)) (q (w 0x1c1c883830c66 0xcd41ad86ae802b 0x1da414a814a802f 0x10a4162819b0c0a) (w 0x13c25e82b10906 0xe2c2fc86310816 0x107a00cc0070252 0x1ec35f86ef06da))) (q (q (w 0xb4c12f833f0486 0x12f427b84f308c6 0x8619a80070816 0x1a412785730be5) (w 0x1c9c23181a309f6 0x77416981e905ce 0x7fc01084db090a 0x102c02783f10032)) (q (w 0x1c1c585f90e32 0x5c31d83170c62 0x5409484bd05fa 0x4a00ac0070996) (w 0x1c6a009c0150a0a 0x4c11986190a42 0xe1c0944013802a 0x1c0098635071a)))) (q (q (q (w 0x3fc0f981388027 0xeac1b487d706de 0xbcc0f785c30536 0x1a642ba834f069a) (w 0x14fc358813d0cfa 0xcbc073853b0a72 0x122a00ac4d10082 0x5e23f81b104d6)) (q (w 0x4fc0a480310c0a 0x184c35b80090a16 0x4c31f840b018a 0x18c41c38633065e) (w 0x1c1c985f9071a 0x57400b80308033 0x186400c801500be 0x8e435b80090a16))) (q (q (w 0x18fc20580c50c26 0xe1c319832f0026 0xe4c2fc838d0c62 0x5639480070c6a) (w 0x4da00bc4cb000d 0x1dcc2f9860502d2 0x18a438c825b0ae6 0x18fc31d82330012)) (q (w 0x17e41c686310026 0x5400386350726 0x11c438b86bc8013 0x147c01882a907b6) (w 0xef41d585b102ba 0x1dcc3a884490c0a 0x8cc31480c50c26 0x65c00484890a16))))))) (q (q (q (q (q (w 0x17e4319832f002a 0xe341c983870c62 0x103420e84c30c6a 0x26009863f000e) (w 0x18fc11981d70a85 0x5631880090026 0x112c26881810f35 0x87200cc6290c7e)) (q (w 0x17a4295871307ba 0x107c153879b0bda 0x6420a816f0336 0x18cc119862904b6) (w 0x18fc00380150706 0x2402784710026 0x6639480158816 0x13a4010c3b30c61))) (q (q (w 0x5c11c825b049a 0x12f43cd85e70cfe 0x54205804f08e2 0x18fc26880090c52) (w 0x1d4c31840178026 0xe2c1c185f9005b 0x1c31480170c66 0x5e00480130c7e)) (q (w 0x20413280fb0d05 0xa5414885830c0a 0x85422682d301ee 0x11f423f86b70362) (w 0x54c01b80190c26 0xe0c2fc86310082 0x18fc00384bd0716 0x102c004804f0026)))) (q (q (q (w 0x6600b80150c32 0xfc400382350729 0xc600c80170012 0x17e40a983d10d29) (w 0x11c400380310722 0x18cc2058009009e 0x4c31f84d10032 0x14f400082ca8033)) (q (w 0xfdc073830f0142 0x11f408d801d02a6 0x1ae416084450c76 0x146c2a085550e26) (w 0xf442f685e90bd6 0x17e431980410f36 0xedc31883910706 0x641d983bb074e))) (q (q (w 0x18fc00384bd083a 0x2402784710026 0x86c00a86190816 0x76c1694001802e) (w 0x141c1c38002800f 0x2625186a48007 0x4e38c8697069d 0x431b843b0c75)) (q (w 0x5e06c8328802b 0x177c004c009043d 0x96c2ca86e50a56 0x6420782f68033) (w 0x18a438c801304b6 0x18fc34b832f0c6e 0x1d3431886330252 0x54285878901ba))))) (q (q (q (q (w 0x4e00084bd0c6a 0x8cc00cc4410c31 0x4e00086370026 0x4c2fc82370031) (w 0x1772009c0010c6e 0x150c30c40198002 0xba201bc0190063 0xa0413e81750d8e)) (q (w 0x1e12029c25b005e 0xbd416587b70406 0x14c04980850a2e 0xf442cb84d108a2) (w 0x96c0a980c3074e 0xfd4228804c80a7 0xf443cd815905da 0x1ae42eb869909a2))) (q (q (w 0x54c02984530bbe 0x18dc00a8489083a 0x18a400980370002 0x134400c86190466) (w 0x29c0a68604809b 0xc241ac800b078e 0x184c2d48339002e 0xe0c19c84d102d6)) (q (w 0x1d4c318804d0c66 0x186401b82330c52 0x1fa00bc0130032 0x4a431583910466) (w 0x54181800106c2 0x8a00cc0170c7e 0x7c43db403785f2 0x15c429e852b051e)))) (q (q (w 0x26c19280870b2a 0xd941438091076a 0xdc309858d0c0a 0x17e426d839702a6) (w 0x1c6431486370532 0x14142ee86190466 0x18c41c580010026 0xc0c00c86330706)) (w 0x13600a80170c7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16711999717),(1,1139547610023682263),(3,74357276762474696936931475),(4,114859316620748507757060116),(8,65287897924442826694860933),(9,16711999584),(10,16712073447),(11,16711999613),(12,16711999575),(16,116556621946973),(17,53330340913183),(18,16979255381),(19,1261023840260243476),(20,139102516093015),(22,954831846989275161),(23,3468267142023198539796),(24,16710434840),(25,4503227306075627334214216531902599),(27,9445872513890478628895),(28,218254735982601),(29,114860939934234693262360653),(34,6383334645262242160775),(36,41210753655661502965764670314018742425),(38,16711999707),(39,1121527164602957921),(43,1139547611433017559),(47,85772108210197),(48,123703179010133),(49,1711436584253612092),(51,62870046294216368882516103),(56,562997786203906073),(60,3489988632),(63,1139537711398584407),(65,122414069556793613960232966),(69,1139537163924217958),(70,1085494519158989007),(76,8228094621026117386380),(78,549490835612499999),(79,210015110176847),(81,999886538988003475),(88,9482761497892609032345),(91,9187564039927511056591),(92,810733705035423879),(95,544988887400448032),(97,4612122918174616682528),(101,1387141674538803220),(102,3172975101312455720964),(103,1080987062784229417),(106,8523368657784918974599),(113,9445746397715199418513),(114,153933305790481),(117,1153045214095073433),(128,72846304058987637320040653),(129,4503234731298638596562915014361230),(132,32946770778245046251143196),(134,117661570228367),(136,1031443076219510932),(137,131955757621334),(145,188022327492687),(146,1080949679388434460),(147,6896712539471997906047565113270292),(148,16980295892),(149,53329870970909),(150,103915929854108),(151,76470793806280871812194449),(154,136904097587413),(161,102770058275970783923052564),(162,1585320400517324825),(165,3579051200253008257049),(168,232759023736076107084845989908),(175,1842001386330562566),(181,68725986730015),(182,132503634845841),(186,93091014622874453569339398),(196,69219231389185426411004063),(197,1697923586482487327),(198,11363685274753373192237),(204,9445746394416664535197),(206,1031448573777313925),(210,3800421121490753363990),(211,138004683088070),(212,33853944789819433645621292),(219,1085494519158710445),(222,66527768715296),(224,12819341489),(229,1720550987703746607),(230,436901395758047276),(234,1697925785841025077),(236,1585320401457250321),(240,56826586148181901351099326660969087020),(243,125909249695949),(248,11807303344999421444116),(251,972895731307806868),(254,1153060609002422300),(258,102266461036689),(274,136903627808916),(275,8215222669483448878810430521417749),(276,762589200042650530362150666244),(280,1080989262411522089),(286,68010047279112320812572822),(292,8191250680721137983623),(297,9076811514592278274183),(302,15385147558008749203492),(305,1711436584387518493),(307,436896997912608790),(308,139100905914525),(313,9445818456959042052255),(315,10330415389651463372805),(317,9224385467181551575197),(319,188022595969046),(322,14020912673427523215380),(325,34155954856764912213237792),(326,7708107968795103873711117114507296),(331,1950091627557322772),(335,3579051193653321211926),(338,77380587588826833606058193),(346,140754468692156),(351,18135842811238431282331656),(353,119860794851527),(357,224306412503116),(366,138554572243065),(377,14094852772111974023247),(381,846763051877277829),(383,77380587593335930254500013),(384,9445872508949925068945),(385,1139547611097522392),(389,140754200223957),(392,1294399),(393,9334836215053907296401),(397,4612122917624860950560),(405,3320765255821773914121),(406,1153054011731583152),(408,1585320401322631193),(418,1139543211977056432),(420,126038965866607537734197269),(421,14611406626779421736989),(424,1139547610023633044),(429,9335183037310157815977),(430,1139547611500150997),(435,13909408032113662918716),(441,62870599741582824055120008),(443,999917878962077846),(446,1387154318519672857),(448,8302003224201131188381),(463,1153060609002422429),(464,9076811516241478590614),(476,1585320400316006429),(479,2031856),(489,1884281),(524,1130533264211607716),(528,9076811514592278274246),(531,130857387475110),(550,9076816018191838306482),(559,6641530511650326749316),(569,3579091732647842619412),(571,1966201),(572,1720442134777831503),(583,15385147558008749203476),(615,16108011561),(620,59847953106111429574983815),(631,85768417288277),(634,9335174030110769184956),(648,68727597662268),(649,609136020532996765652402487430),(653,3547457),(661,3547445),(662,16912711741),(666,725163659088871452),(671,3514649),(672,3547417),(675,1860043277261791294),(677,9224371956382669693087),(678,3252517),(684,138548934582325),(686,1031444175731146949),(687,65287861030954679141466247),(694,1867897),(700,7047444454062500708488),(704,1884201),(708,15384967400829514850324),(710,1139531116677685405),(712,9076883578784056729766),(713,1531305793096949828),(715,423386195876323335),(720,193520556802065),(724,118761551708293),(725,544953148775759880),(731,33853944789827131569438764),(733,33854018585810625662386222),(734,14094897806459651350560),(737,175930249535520),(742,208919893876828),(745,1711436584387780661),(746,549490835746947104),(748,1139540459775164573),(749,153933305774097),(750,1867817),(753,118761551274131),(754,210019539468371),(759,725163654659670032),(769,1139547611097391317),(775,34155733495824480947347476),(776,9076883578782177681577),(785,1540287703248216083),(789,1867944),(802,29319919473846178935898120),(823,1540287703718486098),(824,138544975421525),(825,210015110283326),(830,3383639),(831,3416445),(834,130857387319462),(844,3383679),(846,87421443301508),(847,227799103071384259407772860436),(849,33854018585810625662386239),(850,1711436586065690677),(851,1139548160853377249),(852,1724931989905735712),(855,1153060609606951141),(856,3416405),(857,114856402354971225879183420),(858,66524480405536),(860,3514721),(862,210015110414430),(864,86321931657350),(865,129757876101284),(870,129757876101316),(871,9076770979996407218326),(872,67101249760377172994998414),(873,1153060609002873020),(874,3320765255823988736044),(876,544953148775776276),(878,3416373),(879,1153060609002676412),(883,52896740328292604724740232),(889,1842020078028251140),(890,117108257235078),(891,208915598639164),(892,208915598770236),(894,972894631594500230),(899,554661822473859659052858130574),(904,15385039467769401614361),(906,1139543212379906212),(908,98966247743509),(912,37783433305411993916112928),(913,1711471770639220844),(915,1139536614974398628),(918,208915598770268),(920,12545173132139743846429),(921,1121518367436087446),(929,1711498158918287452),(930,1121518367436087431),(933,563000536660877332),(934,136905372737751),(935,16711491636),(936,563000536660877337),(937,563003285439946777),(939,1139543212245663908),(941,118211795460249),(943,11363577184513824161817),(947,138553901154425),(952,1139547611433017560),(953,68725181423645),(954,72845344589573134576918664),(958,1441205211233746973),(961,1711436585126035509),(962,11806479210458009477145),(964,1153058410315129045),(968,15385147560759206117436),(972,1031448573710205077),(973,1720443784515035223),(979,116561924366501),(983,1139547611097399511),(987,27112497196),(994,1387176309222187044),(1004,9445818456959042035872),(1005,1139543212245655716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2639297,get4 s2639297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2639297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14e103835b09e5 0x17cc186803f0c89 0x11740298301093e 0xdc309403f82a6) (w 0xb4c23e83eb034e 0xde1e3836d007e 0xdfc05e829f03f9 0xac40278611096a)) (q (w 0x13401b829908fa 0x186411986290e32 0x17e400086370bba 0x18cc1c186310716) (w 0x141425e83030032 0x5400980170c7e 0x11fc0a581fc806f 0x14c24f832d061a))) (q (q (w 0x13401b82d308ba 0x17e414c85dd0c32 0x18cc1c1838b0c62 0x18fc28283030032) (w 0x540008637002e 0x10c00540018026 0xd5a009c0f30022 0xc2a00ac3390706)) (q (w 0xa9420340178a1a 0x661c9835101da 0x1a01bc3c70e65 0x1d40054007842e) (w 0x139a01fc5a90746 0xde2026c261031a 0x1082027c34101ae 0xfa42a54053897e)))) (q (q (q (w 0xf5c0c54069867e 0x18e031828c80db 0xb4a039c0b50c51 0xf8c05b40778fb2) (w 0x1f6311832a80f7 0x129410881d303c1 0x7c41d387850526 0x123c33e8575043e)) (q (w 0x14ec29c853f0dba 0x1e42042c15304b6 0x2b431440878692 0x2141db848e8113) (w 0xe9c39040858a76 0x704099409189a6 0x1b740ba4093822e 0x23c0f8409b8a76))) (q (q (w 0x6d43e240a18292 0x95c0de82930d4a 0x2a61178628814b 0x18a2056c0b30c51) (w 0x99431440b3842a 0x2de0be8628816b 0x8ea05dc21b0471 0x86c0c340c58436)) (q (w 0x35e13786288193 0x1fa06cc21b0259 0x86c22f407f8436 0x2e610d80b881b7) (w 0x18a2024c21b0091 0x12943af40e9836e 0x3e007800d069e 0x3b632580010c8d))))) (q (q (q (q (w 0x1942077c35d0999 0x2a2078c0ed004a 0x2205ac0b3016a 0x18fa004c6dd0cfe) (w 0xf940244025804a 0x50a024c3890002 0x1152079c6dd0d62 0x96c27486a505be)) (q (w 0x3de2de86d481eb 0xecc3a5825b010d 0x3f603684c4810f 0x1aca07fc33b05a5) (w 0x404169410b8cfe 0x43e18c81d88203 0xe9c0dc85c301ed 0x54c0e586b5076e))) (q (q (w 0x134412d86f70d4a 0x171c34c85d10a36 0x3de26285cf0d72 0x482071c32701c5) (w 0xaea056c051015a 0x12fc1c3805304a6 0x49a029c00105a2 0x18a08bc35305ae)) (q (w 0x2a2031c2ef04b6 0x12fc3b8411b8b26 0x1e44208825c823f 0x19fc1d9825b0f06) (w 0x4b621c80ec824f 0x47403280590209 0xb3c06481bf035a 0x154090811d00ea)))) (q (q (q (w 0x416338863080eb 0x18ca09bc4ef0c61 0x18631a863100c2 0x3ba09cc74f0c31) (w 0x3be25484c90d5e 0x131209ec05b0dcd 0x2dc30c414386ce 0x52e2bc81b0816f)) (q (w 0x8a20a6c4330c71 0x14ac14780a103a6 0x1ad42e8801f0a36 0x96426285ab0db2) (w 0x142436f4157811e 0x18cc014812882b3 0x4ec08a857882d3 0xac00980430da2))) (q (q (w 0xddc008800b0492 0x28c06981650716 0x77c15984d88057 0x154021810305a6) (w 0x48400581af00b6 0x35c04480ad0626 0x594051802b018a 0x15e2015c0d30b1a)) (q (w 0x46413486c10086 0x1540b28131023a 0x18dc20c84f880b7 0x22404980750882) (w 0xb8c02c8065000a 0x1540b2806705c2 0x312002c6190086 0x2642af80d70716)))))) (q (q (q (q (q (w 0x4cc07d8205000a 0x594021805900ca 0xb4c02d805501a6 0x312002c58d07d6) (w 0x11c1c580d7027a 0x34c0b2801105f6 0x4407c800a8023 0x1436083130232)) (q (w 0xfac169805502ca 0x4540a540058b1a 0x1b4409d804501f6 0x2bc09480050056) (w 0x16402180d102ca 0xdcc02a82c28023 0x140158033027a 0xc4c02181650b1a))) (q (q (w 0xe4431e40338022 0x157c019812902d2 0x18aa008c0430022 0x4c00582a1025e) (w 0x18f41c885e306be 0x5940948169015e 0x4f418940138022 0x2c02580ab00a2)) (q (w 0x4c00280a30056 0x1a2002c1650022 0x22c078401189be 0xae00086388027) (w 0x72a004c25b0011 0xcec01f403389a2 0x3e04a800e807f 0x1862021c2370c31)))) (q (q (q (w 0x82c30c4045840e 0x12e1008618808f 0x1862028c18f0c31 0x5fc30c405582f6) (w 0x16e0cd861880b3 0x832032c1970191 0x65c11f4067832e 0x1d60cb80ba80d3)) (q (w 0x105a042c25b0109 0x116c3614089816e 0x174400682968127 0x96426281570b56) (w 0x2560a4800d811e 0x116022804b0361 0x4a03dc38700f5 0x4e1b0807f0052))) (q (q (w 0x176203fc28303a9 0x266231872700aa 0x672051c5130d9d 0x7da02cc40b00b2) (w 0xce405140ab8542 0x2b612a80ca8147 0x1e9a05dc0510b21 0x1142098757068a)) (q (w 0x1b4c35782470962 0x19c24d404588ae 0x192033c48705fe 0x118424d401b8036) (w 0x15404940658646 0x119402a84148127 0x17cc002861280ab 0x15342da40058c0a))))) (q (q (q (q (w 0xb4a062c0f502f2 0x21c31b405d80ba 0x6a40044087824e 0x12dc08d40ad815a) (w 0x32620d8415052a 0xa5408540cb8896 0x34626281430b92 0x1132065c24f0195)) (q (w 0x3430240b38166 0xb4a006c6050292 0x1d6c30340d385d6 0x17403540f184b2) (w 0xb4a02ec15b0eea 0x11c3ba805d0642 0x41c002863e808f 0x2ec04c82d2800b))) (q (q (w 0x1304046840b0b1a 0x15b423b83d3020a 0x3f42d0800480bb 0x172433f80bf00c6) (w 0x146c2e786b907ea 0x184c02e84c50ba2 0x1202ec5f901fa 0x55426285c9010e)) (q (w 0x162fc805d028e 0xd3a02ac0550bb1 0x3c0668333058e 0x1b400f852b0d62) (w 0x1b642d585d10b92 0x25c1b08153098a 0x1cc43024005800a 0x17442e4852b0d62)))) (q (q (q (w 0x163188005098a 0x95c36f80d30da9 0x14ac0f8400f849e 0x56c023405d8a36) (w 0x176c07385f3006a 0x94415a800e806b 0x3e1cf81d1049e 0x11e22b840b00a9)) (q (w 0x12c424081e705a5 0x163402ac49f092e 0x18dc30984570d5e 0x18e4007842f0046) (w 0x14141cf804b0002 0x1ae0a6863a801f 0xec431e800f0002 0xc2c318400f874a))) (q (q (w 0x3e31e800f0a0a 0x1b607684330c91 0x18f4000800f00d5 0x28a035c137001f) (w 0x10c043c0db0172 0xce41c182250b52 0x18f400084bf00d6 0xfc400b400f801e)) (q (w 0x5c1d9806c802f 0x3c31f800f0c7a 0x7404d8636802f 0xfa4005855d006a) (w 0x181430980a707d6 0xf1c0a9802f0502 0x16a402185f90102 0x4d400a8383044a))))))) (q (q (q (q (q (q (w 0x840b5825b0672 0x18fc1dd80170c7a 0x16dc004400f801e 0xc3c29d817102e6) (w 0x183c23980e7057e 0x8941e380810082 0x4b40a9825b026a 0xecc1db83a70c7a)) (q (w 0x2bc2fe4017801e 0x2bc304401d8c16 0xfac0c440218bf6 0x17dc0578600805f) (w 0x10c4010816b005e 0x4d400a8225003a 0x18f400b81050002 0x5e00784e30776))) (q (q (w 0x18f400084cf001d 0x1d5c00d8412803b 0x198422b86af0962 0x182c1cf81ab0882) (w 0x141430180ed076a 0x5c007866b003a 0x3c21c863d0002 0x8942d48086801f)) (q (w 0x12fc00083390706 0x6e058830a802f 0x3c25f80570c69 0x861c3811e803b) (w 0x18d2020c29b0189 0xc442ea4057801e 0x4fc12d84d100d7 0xffc0cc8407078e)))) (q (q (q (w 0x142c02982d30646 0x18ea036c38700f6 0x431c806d0866 0x7600e863f00ae) (w 0x19200bc0170c61 0x13740d8848702da 0x56435380d900ce 0x1ec169845d0646)) (q (w 0x15e00185070002 0x8631a80210c7d 0x5c01083c10c09 0x6a00bc01d001e) (w 0xa0c145865d0f5e 0x196401786170282 0x432d838b0862 0x10c1e380f10c0e))) (q (q (w 0x6e3218135002a 0xc00a855d0031 0x3b2001c50701d6 0x15c0018649086a) (w 0xf9409f806a8007 0xc8c1ff8407078e 0x1ec285805305a6 0x157411840198716)) (q (w 0x4d400a83e307be 0x134400c84350c92 0xf7c2ae86608043 0x4d400a843d07c6) (w 0x6401086470cce 0xc31f855909a2 0xe021801b0002 0x18fc1c587af019d))))) (q (q (q (q (w 0xf0402180010cb6 0x27429a40158c0e 0xffc20383c7027e 0x156419183c109a2) (w 0x14c02b82d30c7e 0x541c5807b0a16 0x6e1c5811e8033 0x6c31f83c10249)) (q (w 0x10c0158019002a 0x3c00e80170006 0x115c02a40038c7a 0x3e35784db0d5e) (w 0x5618786a908f1 0x1df41fa83b90399 0x1b742ba85ad0142 0x54c29d853f0a82))) (q (q (w 0x1bc34f401784b2 0x7c01e80cd0426 0x4ac00b802701ce 0x5e047825902a6) (w 0x16b41fa806307f1 0x14fc2a0867f0aea 0x142402240198a76 0x18f4219802a8037)) (q (w 0x2ac005401d8c76 0xfd200fc745009e 0x3842d280bd006e 0x20400f4021891e) (w 0x184c3908021078e 0x5ac12d84d10032 0x54c1c184bf0c7e 0x1d341c187af0c6a)))) (q (q (q (w 0x163429d80348033 0x5c30980f30c0a 0x93c3188023012e 0xd8400c815309ea) (w 0x5c016863e802f 0x17e43a686350032 0x10bc31b401780ea 0x7400b80010c72)) (q (w 0x1602001c0030c7a 0x6631e80178002 0x18f400180170085 0xb2c0af81508007) (w 0x19ba00fc59704ce 0x14e436e867d06fa 0x1edc2a340218a76 0xd2c2d685a300ba))) (q (q (w 0x8407380830072 0x31c047815307a2 0x9da010c1a50182 0x1bcc0af803d010a) (w 0x165c1db82cb003e 0x13441e880c3002a 0xc6c00ac25b02a6 0x19f41be8362803f)) (q (w 0x8e29d85390dba 0x134437b810909cd 0x88c0dd8040804f 0x19fc00485890e22) (w 0x1af2004c25b0dba 0xcc33782f30b76 0xb62b885990bce 0xbe38383070219)))))) (q (q (q (q (q (w 0xa9c01785e506c5 0xd62017c6990cfa 0xac31e403581fe 0xe00186328057) (w 0x18da01bc0ef0f11 0xe7c025842f001e 0x18e400e80210c0a 0xc31a863d0002)) (q (w 0x24400a400f8c7e 0x431c800307a2 0x3c12d863d02a6 0xdc31e400f8c6a) (w 0x9cc03b4015803a 0x176a010c15d04f6 0x58c1e385f30046 0x8e047840707fe))) (q (q (w 0xc8c16983e1007d 0xd6413980230172 0x8430280dd0556 0x18e412d80710c26) (w 0xc00a863f0002 0xe343c484a9095a 0x3c318801d0c7a 0x943a98634801f)) (q (w 0xbcc03e40158006 0x14ec2cc85e701ce 0x134404b832f0012 0x943a883ab077a) (w 0xf1c07185f28043 0x24010802d029e 0xef41d586390c26 0x426880710ea2)))) (q (q (q (w 0xcbc00e84890c7a 0xc012825b012e 0x7a000c00f002a 0x142c31f86350556) (w 0xc00e80010a0a 0x18d2001c02b0c7a 0x4285800302a6 0x1d2000c63d003a)) (q (w 0x18f4018800101ba 0xe23b80018032 0x18e2007c08b0cd5 0x110c00040158982) (w 0x18e436186368033 0x360068000803b 0x2200fc0950001 0x2ec0234009812e))) (q (q (w 0x7c2b686050816 0xc31c84c10002 0x6c400881008043 0x8431f40118176) (w 0x4c31f40218c66 0x422380010042 0x102c04980108027 0x1a8a008c4c1011a)) (q (w 0x1af433983a7013e 0xf5c19881450076 0x1a642e4867f09a2 0x13142e786b90b8e) (w 0x442b640218002 0x1424480210c26 0x18e431a80010c66 0x6a2008c0130006))))) (q (q (q (q (w 0x111c0084021887e 0x3942f940118002 0xe041d08327017a 0x24318402387ca) (w 0x1224309800d0046 0x172400984d10006 0x426285d10a82 0x4c319807f002a)) (q (w 0x360088001098a 0x13142e484d10011 0xa1401040098002 0x174428d80330a56) (w 0x1a9416f85c70d32 0x13142e4867f09a2 0x46000825b0a22 0x3600084470019))) (q (q (w 0x172433f80f70c69 0x9a00ac001098a 0x37c252827f0246 0x89c3db80a5009a) (w 0x75400f827d0022 0x19f42e8852b0a36 0x96c28882df0b8e 0x172433f84d10d4a)) (q (w 0x541f88001098a 0x3422384890012 0x2600980010006 0x22006c1690c7d) (w 0x262fc8001086e 0x19fc2e8852b0509 0x14ac2e480ad0b92 0x15b400040118ba2)))) (q (q (q (w 0x2c08880068027 0xce40d880d50dea 0x2341c480590126 0x1e260840b0176) (w 0xa0c0b380490c25 0x13143b981d50c0a 0x1c31880010012 0x4c31a863b0012)) (q (w 0x6c31f400b8c66 0x18d431d8009000e 0x18e400986330016 0x20401a40078032) (w 0x1b34008823d053a 0x112c16f81610d3a 0xa0414186a50c26 0x17240ea867f04f2))) (q (q (w 0x134412d84c50a22 0xe3c2068361001a 0x18d424480010012 0xc0098059000e) (w 0xc03080008007 0xe31c800706c2 0xe1419c80d50df9 0x1052003c0090c66)) (q (w 0xbc225842700b6 0x1e6c2f786f908e2 0x1a74087825b04c6 0xf4407e8613001a) (w 0xfc400480590816 0x1ae42e3869906c2 0x13142e4867f0b9e 0x4003841d0006)))))))) (q (q (q (q (q (w 0x18c2003c0010ada 0x1c2e4867f0ba6 0x4262841d0006 0x1c0028001001a) (w 0xf4c000841d0006 0x600084470002 0x2242ae81b10166 0x102c074808d0176)) (q (w 0x1d9c001c0010982 0x1616e84470cae 0x1600283610019 0xe23b800307a5) (w 0x2dc38a8437001d 0x44c00080050006 0x111c00180050052 0x1600081388007))) (q (q (w 0x1f6a003c0030c7a 0x18f2004c001016e 0x5c00340038006 0x1a1405440038006) (w 0x1be4028847f049e 0x74049844b0362 0x2d4001840d0c72 0x14b400080b700e6)) (q (w 0x11dc00e844b0df2 0x13142e4867f086e 0xc271840d016e 0xe31e84470002) (w 0xc00b80010272 0x344065872c8007 0x2e0008078800f 0x18f2003c001000d)))) (q (q (q (w 0x13e2005c00b088e 0x115c3ab80d70962 0x414006c001016e 0x45a007c003026e) (w 0x18fc1ea800d00be 0x3c00383f507f2 0x1504358867f0d72 0x13142e885c90b9e)) (q (w 0x3740a980030c62 0x1a400080b70016 0x1e23b800b01ba 0x1ac433f87430191) (w 0x1c31e400b8002 0x360008139000f 0x1e0068017000d 0x3a2006c0010151))) (q (q (w 0x405a400f8002 0x600080b68023 0x1e6422587230019 0xc25584af082a) (w 0x19fc2e6800a801b 0x10dc31e400b89a2 0x1c31a863b0e9a 0x1e6400881b08027)) (q (w 0x18e4205800f0176 0xf04302800d0026 0x2431f84d10016 0x13142e4867f0002) (w 0x1d3431e80030c62 0x111c00386350c76 0x18d431d874d0c7a 0x5c0024001800e))))) (q (w 0xc00080610c7a 0x141df4001800e 0x422280010912 0x1431e856d0003) (w 0x10bba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h91 h92 h100 h110 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2639297 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1215,(R Z2483 u110 110),Z3940⟩,⟨Z459,(R u63 (R u32 Z1562 32) 63),Z2842,Z459⟩,⟨(R Z665 u69 69),(R u101 Z1988 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z665 u69 69)⟩,⟨Z927,Z2250,Z3661,Z927⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1312 u28 28) u58 58),Z2639,Z4026⟩,⟨Z484,Z1758,(R u57 Z2924 57),Z484⟩,⟨(R Z723 u110 110),Z2047,Z3327,(R Z723 u110 110)⟩,⟨(R u92 Z1026 92),(R u101 Z2322 101),Z3756,(R u92 Z1026 92)⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1475 85),(R u52 (R u36 Z2663 36) 52),Z4114⟩,⟨Z516,(R u52 (R u36 Z1824 36) 52),(R u121 Z3039 121),Z516⟩,⟨(R u32 Z780 32),(R u121 Z2106 121),Z3439,(R u32 Z780 32)⟩,⟨(R u85 Z1104 85),Z2348,Z3825,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1518,Z2795,Z4141⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1932 101),(R (R Z3155 u117 117) u127 127),(R (R Z588 u28 28) u44 44)⟩,⟨Z810,Z2170,Z3547,Z810⟩,⟨(R u85 Z1167 85),Z2412,Z3879,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1224,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3953⟩,⟨Z465,(R u32 Z1609 32),Z2859,Z465⟩,⟨Z678,(R u101 Z1998 101),Z3304,Z678⟩,⟨(R Z931 u81 81),Z2256,Z3670,(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1317 92),(R Z2644 u116 116),(R (R Z4034 u27 27) u91 91)⟩,⟨Z495,(R u36 Z1770 36),(R u121 Z2935 121),Z495⟩,⟨Z752,(R Z2058 u100 100),Z3337,Z752⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2333,Z3762,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,(R u85 Z1487 85),(R u52 Z2669 52),Z4120⟩,⟨Z530,(R (R u36 Z1840 36) u44 44),(R u92 Z3088 92),Z530⟩,⟨(R u32 Z789 32),Z2135,Z3454,(R u32 Z789 32)⟩,⟨(R u85 Z1109 85),Z2383,Z3859,(R u85 Z1109 85)⟩⟩,⟨⟨Z402,Z1536,Z2799,Z4151⟩,⟨(R u92 Z594 92),(R u101 Z1941 101),(R (R Z3181 u58 58) u64 64),(R u92 Z594 92)⟩,⟨Z818,(R (R Z2195 u44 44) u59 59),Z3569,Z818⟩,⟨(R u85 Z1171 85),Z2421,Z3883,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),Z2560,Z3959⟩,⟨Z472,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2887,Z472⟩,⟨Z698,(R u36 Z2017 36),Z3317,Z698⟩,⟨Z972,Z2265,Z3710,Z972⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1434 92),(R u52 Z2651 52),(R (R Z4054 u27 27) u91 91)⟩,⟨Z500,Z1808,(R u121 Z2939 121),Z500⟩,⟨Z766,(R u57 Z2070 57),Z3412,Z766⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2340,Z3794,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z284,(R u32 Z1501 32),Z2770,Z4126⟩,⟨Z543,(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63),Z543⟩,⟨Z795,(R Z2142 u58 58),Z3491,Z795⟩,⟨Z1129,(R u63 Z2388 63),Z3864,Z1129⟩⟩,⟨⟨(R u1 Z420 1),Z1546,Z2806,(R u1 Z420 1)⟩,⟨(R u92 Z607 92),(R u37 Z1961 37),Z3199,(R u92 Z607 92)⟩,⟨Z894,Z2207,Z3615,Z894⟩,⟨(R u32 Z1191 32),Z2435,Z3897,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1282 u81 81) u91 91),(R Z2592 u122 122),(R (R Z4018 u27 27) u91 91)⟩,⟨Z476,(R u36 Z1726 36),(R Z2908 u116 116),Z476⟩,⟨(R Z719 u110 110),(R u36 Z2029 36),Z3321,(R Z719 u110 110)⟩,⟨(R Z1010 u28 28),(R u37 Z2278 37),Z3718,(R Z1010 u28 28)⟩⟩,⟨⟨(R u36 Z150 36),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u52 (R u36 Z2657 36) 52),(R (R Z4058 u27 27) u91 91)⟩,⟨Z506,(R (R Z1813 u97 97) u100 100),(R u121 Z2944 121),Z506⟩,⟨Z774,(R u121 Z2093 121),Z3432,Z774⟩,⟨(R u21 Z1080 21),Z2344,Z3817,(R u21 Z1080 21)⟩⟩,⟨⟨Z331,(R u32 Z1512 32),Z2791,Z4133⟩,⟨Z556,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),Z556⟩,⟨Z804,(R (R Z2166 u110 110) u122 122),Z3519,Z804⟩,⟨(R u85 Z1156 85),(R u63 Z2394 63),Z3874,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1553,(R u63 Z2823 63),(R u65 Z443 65)⟩,⟨Z645,(R u37 Z1974 37),(R (R Z3209 u110 110) u122 122),Z645⟩,⟨(R Z906 u17 17),Z2219,Z3620,(R Z906 u17 17)⟩,⟨(R u32 Z1200 32),(R (R Z2461 u44 44) u64 64),(R (R Z3924 u27 27) u91 91),(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1218,(R Z2484 u110 110),Z3944⟩,⟨Z460,(R u63 (R u32 Z1563 32) 63),Z2851,Z460⟩,⟨(R Z669 u69 69),(R u101 Z1995 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z669 u69 69)⟩,⟨Z928,Z2252,Z3663,Z928⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1314 u28 28) u58 58),(R Z2641 u116 116),Z4027⟩,⟨Z486,(R (R Z1760 u97 97) u100 100),(R u57 Z2925 57),Z486⟩,⟨Z747,Z2051,Z3328,Z747⟩,⟨(R u92 Z1029 92),(R Z2325 u110 110),Z3758,(R u92 Z1029 92)⟩⟩,⟨⟨Z172,(R u85 Z1478 85),(R u52 (R u36 Z2664 36) 52),Z4115⟩,⟨Z517,(R u36 Z1825 36),Z3052,Z517⟩,⟨(R u32 Z783 32),(R u121 Z2109 121),Z3446,(R u32 Z783 32)⟩,⟨(R u85 Z1106 85),Z2351,Z3835,(R u85 Z1106 85)⟩⟩,⟨⟨Z353,Z1519,Z2796,Z4144⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1934 101),Z3158,(R (R Z589 u28 28) u44 44)⟩,⟨Z812,(R (R Z2191 u44 44) u59 59),Z3563,Z812⟩,⟨(R u85 Z1168 85),Z2413,Z3880,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1227,(R u121 Z2516 121),Z3954⟩,⟨Z469,(R u32 (R Z1627 u28 28) 32),Z2862,Z469⟩,⟨Z692,(R u101 Z2000 101),Z3307,Z692⟩,⟨(R (R Z962 u17 17) u27 27),Z2259,Z3680,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1325 92),(R Z2645 u116 116),Z4042⟩,⟨Z496,(R u36 Z1773 36),(R u121 Z2936 121),Z496⟩,⟨Z753,(R Z2060 u100 100),Z3339,Z753⟩,⟨(R u85 Z1060 85),Z2335,Z3763,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,(R u85 Z1490 85),Z2753,Z4121⟩,⟨(R Z533 u27 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u92 Z3097 92),(R Z533 u27 27)⟩,⟨Z790,(R (R Z2138 u44 44) u58 58),Z3458,Z790⟩,⟨(R u85 Z1110 85),(R u63 Z2385 63),Z3860,(R u85 Z1110 85)⟩⟩,⟨⟨Z404,Z1543,(R Z2802 u117 117),Z4152⟩,⟨(R u92 Z597 92),Z1958,(R (R Z3184 u58 58) u64 64),(R u92 Z597 92)⟩,⟨Z821,Z2198,Z3570,Z821⟩,⟨Z1180,Z2426,Z3885,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1245 57),(R (R Z2588 u116 116) u122 122),(R (R Z3965 u27 27) u91 91)⟩,⟨Z473,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2888,Z473⟩,⟨Z700,Z2019,Z3318,Z700⟩,⟨Z981,Z2268,Z3713,Z981⟩⟩,⟨⟨Z139,(R u92 Z1435 92),(R u52 (R u36 Z2653 36) 52),(R (R Z4055 u27 27) u91 91)⟩,⟨Z502,Z1809,(R u121 Z2940 121),Z502⟩,⟨Z771,(R u57 Z2074 57),Z3417,Z771⟩,⟨Z1076,Z2341,Z3810,Z1076⟩⟩,⟨⟨Z287,(R u32 Z1504 32),Z2771,Z4129⟩,⟨Z545,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57),Z545⟩,⟨(R u32 Z796 32),(R (R Z2143 u44 44) u58 58),Z3506,(R u32 Z796 32)⟩,⟨(R u21 Z1131 21),Z2389,Z3866,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1547 u96 96),(R u63 Z2811 63),(R u65 Z434 65)⟩,⟨Z613,(R u37 Z1970 37),(R (R Z3205 u110 110) u122 122),Z613⟩,⟨Z898,Z2214,Z3616,Z898⟩,⟨(R u32 Z1193 32),(R (R Z2456 u44 44) u64 64),(R (R Z3902 u27 27) u91 91),(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1288,(R (R Z2593 u116 116) u122 122),Z4023⟩,⟨Z478,(R u36 Z1727 36),Z2909,Z478⟩,⟨(R Z720 u110 110),Z2031,Z3322,(R Z720 u110 110)⟩,⟨(R u92 Z1017 92),(R u101 Z2316 101),Z3719,(R u92 Z1017 92)⟩⟩,⟨⟨Z155,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u52 (R u36 Z2659 36) 52),(R (R Z4061 u27 27) u91 91)⟩,⟨Z509,(R (R Z1814 u97 97) u100 100),(R (R u121 Z2945 121) u122 122),Z509⟩,⟨Z775,(R u121 Z2096 121),Z3433,Z775⟩,⟨(R u21 Z1083 21),Z2345,Z3820,(R u21 Z1083 21)⟩⟩,⟨⟨Z334,(R u32 Z1513 32),Z2792,Z4134⟩,⟨(R Z559 u91 91),(R u37 Z1908 37),(R u121 Z3137 121),(R Z559 u91 91)⟩,⟨Z805,(R Z2167 u122 122),Z3521,Z805⟩,⟨(R u85 Z1157 85),(R u63 Z2399 63),Z3875,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z449 65),(R u32 Z1556 32),(R Z2829 u53 53),(R u65 Z449 65)⟩,⟨Z647,Z1983,(R (R Z3210 u110 110) u122 122),Z647⟩,⟨Z922,Z2220,Z3653,Z922⟩,⟨(R u32 Z1202 32),Z2466,Z3932,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,(R Z2485 u110 110),(R (R Z3945 u27 27) u91 91)⟩,⟨Z462,(R u63 Z1569 63),(R (R Z2856 u117 117) u127 127),Z462⟩,⟨(R Z670 u69 69),(R u101 Z1996 101),Z3301,(R Z670 u69 69)⟩,⟨Z929,Z2253,Z3665,Z929⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1315 92),(R Z2642 u116 116),Z4030⟩,⟨Z489,(R (R Z1761 u97 97) u100 100),(R u57 Z2928 57),Z489⟩,⟨Z748,Z2053,Z3331,Z748⟩,⟨(R Z1038 u116 116),Z2330,Z3759,(R Z1038 u116 116)⟩⟩,⟨⟨Z173,(R u85 Z1481 85),(R u52 (R u36 Z2666 36) 52),Z4116⟩,⟨Z519,(R u36 Z1831 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z519⟩,⟨Z784,(R Z2112 u97 97),Z3449,Z784⟩,⟨(R u85 Z1107 85),Z2354,Z3854,(R u85 Z1107 85)⟩⟩,⟨⟨Z400,Z1532,Z2797,Z4145⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z814,(R (R Z2193 u44 44) u59 59),Z3564,Z814⟩,⟨(R u85 Z1169 85),Z2415,Z3881,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1229 u96 96),Z2541,Z3957⟩,⟨Z470,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2863,Z470⟩,⟨Z694,Z2011,(R (R Z3314 u96 96) u127 127),Z694⟩,⟨Z968,Z2261,Z3707,Z968⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1328 92),(R u52 Z2649 52),Z4046⟩,⟨Z497,(R u36 Z1774 36),(R u121 Z2937 121),Z497⟩,⟨Z754,Z2064,Z3341,Z754⟩,⟨(R u85 Z1062 85),Z2336,Z3764,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R u85 Z1493 85),Z2764,Z4122⟩,⟨(R Z538 u27 27),(R u101 Z1889 101),(R (R Z3099 u116 116) u122 122),(R Z538 u27 27)⟩,⟨(R u32 Z793 32),(R (R Z2140 u44 44) u58 58),Z3460,(R u32 Z793 32)⟩,⟨(R u85 Z1111 85),Z2386,Z3861,(R u85 Z1111 85)⟩⟩,⟨⟨Z405,Z1544,(R Z2803 u117 117),Z4163⟩,⟨(R u92 Z603 92),(R u37 Z1959 37),Z3186,(R u92 Z603 92)⟩,⟨(R Z824 u96 96),Z2201,Z3613,(R Z824 u96 96)⟩,⟨Z1182,(R Z2429 u127 127),Z3886,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1268 121),(R (R Z2589 u116 116) u122 122),Z3971⟩,⟨Z474,Z1712,Z2901,Z474⟩,⟨Z702,(R u36 Z2022 36),Z3319,Z702⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2271 u100 100),Z3715,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z141,(R u92 Z1436 92),(R u52 Z2654 52),(R (R Z4056 u27 27) u91 91)⟩,⟨Z504,Z1810,(R u121 Z2942 121),Z504⟩,⟨Z772,(R u57 Z2076 57),Z3424,Z772⟩,⟨(R u21 Z1077 21),Z2342,Z3813,(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1507,(R Z2776 u53 53),Z4130⟩,⟨Z547,Z1905,(R u57 Z3112 57),Z547⟩,⟨(R u32 Z797 32),Z2158,Z3515,(R u32 Z797 32)⟩,⟨(R u21 Z1133 21),(R u63 Z2390 63),Z3868,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1548 u96 96),(R u63 Z2814 63),(R u65 Z437 65)⟩,⟨(R Z643 u5 5),(R u37 Z1971 37),(R Z3206 u122 122),(R Z643 u5 5)⟩,⟨Z901,Z2217,Z3618,Z901⟩,⟨(R u32 Z1197 32),(R (R Z2458 u44 44) u64 64),Z3908,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1310 u28 28) u58 58),Z2594,Z4024⟩,⟨Z479,Z1755,(R Z2910 u116 116),Z479⟩,⟨(R Z721 u110 110),Z2045,Z3323,(R Z721 u110 110)⟩,⟨(R u92 Z1020 92),(R u101 Z2317 101),Z3742,(R u92 Z1020 92)⟩⟩,⟨⟨(R u36 Z156 36),(R (R u92 (R Z1443 u91 91) 92) u96 96),(R u52 Z2660 52),(R (R Z4062 u27 27) u91 91)⟩,⟨Z512,(R u52 (R u36 Z1821 36) 52),(R u121 Z3027 121),Z512⟩,⟨Z776,(R u121 Z2100 121),Z3434,Z776⟩,⟨(R u21 Z1085 21),Z2346,Z3823,(R u21 Z1085 21)⟩⟩,⟨⟨Z335,(R u32 Z1515 32),Z2793,Z4137⟩,⟨Z565,(R u37 Z1911 37),(R u121 Z3138 121),Z565⟩,⟨Z807,(R (R Z2168 u110 110) u122 122),Z3524,Z807⟩,⟨(R u85 Z1159 85),(R u63 Z2401 63),Z3876,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u63 (R u32 Z1557 32) 63),Z2838,(R u65 Z450 65)⟩,⟨Z648,(R u101 Z1985 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z648⟩,⟨Z924,Z2221,Z3654,Z924⟩,⟨Z1205,Z2469,Z3933,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1221,(R Z2487 u110 110),Z3952⟩,⟨Z463,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2858 u117 117) u127 127),Z463⟩,⟨Z671,(R u101 Z1997 101),Z3302,Z671⟩,⟨(R Z930 u81 81),Z2255,Z3668,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1316 92),(R Z2643 u116 116),Z4031⟩,⟨Z492,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z492⟩,⟨Z751,Z2057,Z3333,Z751⟩,⟨(R u21 Z1044 21),Z2332,Z3760,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,(R u85 Z1482 85),(R u52 (R u36 Z2667 36) 52),Z4117⟩,⟨Z521,(R u52 (R u36 Z1834 36) 52),(R u92 Z3085 92),Z521⟩,⟨(R u32 Z787 32),Z2117,Z3452,(R u32 Z787 32)⟩,⟨(R u85 Z1108 85),Z2382,Z3858,(R u85 Z1108 85)⟩⟩,⟨⟨Z401,Z1533,Z2798,Z4150⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),(R (R Z591 u28 28) u44 44)⟩,⟨Z816,(R (R Z2194 u44 44) u59 59),Z3566,Z816⟩,⟨(R u85 Z1170 85),Z2417,Z3882,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,(R u52 Z2554 52),Z3958⟩,⟨Z471,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2869,Z471⟩,⟨Z697,(R u36 Z2016 36),(R (R Z3315 u96 96) u127 127),Z697⟩,⟨Z969,Z2262,Z3708,Z969⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R u52 (R u36 Z2650 36) 52),Z4047⟩,⟨Z498,Z1782,(R u121 Z2938 121),Z498⟩,⟨Z761,(R u57 Z2067 57),Z3372,Z761⟩,⟨(R u85 Z1066 85),Z2339,Z3773,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1500,Z2768,Z4125⟩,⟨Z539,(R u101 Z1891 101),Z3105,Z539⟩,⟨(R u32 Z794 32),(R (R Z2141 u44 44) u58 58),Z3475,(R u32 Z794 32)⟩,⟨(R u85 Z1112 85),Z2387,Z3863,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z417 1),Z1545,(R Z2804 u117 117),(R u1 Z417 1)⟩,⟨(R u92 Z605 92),(R u37 Z1960 37),Z3193,(R u92 Z605 92)⟩,⟨Z883,Z2205,Z3614,Z883⟩,⟨(R u32 Z1187 32),(R Z2434 u127 127),Z3896,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1280 121),(R (R Z2591 u116 116) u122 122),Z3972⟩,⟨Z475,(R u36 Z1723 36),(R Z2907 u116 116),Z475⟩,⟨Z703,(R u36 Z2028 36),Z3320,Z703⟩,⟨Z989,Z2276,Z3716,Z989⟩⟩,⟨⟨Z149,(R u92 Z1440 92),(R u52 (R u36 Z2655 36) 52),(R (R Z4057 u27 27) u91 91)⟩,⟨Z505,Z1811,(R u121 Z2943 121),Z505⟩,⟨Z773,(R u57 Z2080 57),Z3427,Z773⟩,⟨(R u21 Z1078 21),Z2343,Z3816,(R u21 Z1078 21)⟩⟩,⟨⟨Z290,(R u32 Z1511 32),Z2790,Z4131⟩,⟨Z551,(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),Z551⟩,⟨Z799,(R (R Z2164 u110 110) u122 122),Z3517,Z799⟩,⟨(R u21 Z1144 21),(R u63 Z2392 63),Z3873,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1550 u96 96),(R u63 Z2815 63),(R u65 Z440 65)⟩,⟨(R Z644 u5 5),(R u37 Z1972 37),(R (R Z3207 u110 110) u122 122),(R Z644 u5 5)⟩,⟨Z903,Z2218,Z3619,Z903⟩,⟨(R u32 Z1199 32),(R (R Z2460 u44 44) u64 64),Z3919,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1311 u28 28) u58 58),Z2636,Z4025⟩,⟨Z481,Z1757,(R Z2911 u116 116),Z481⟩,⟨(R Z722 u110 110),Z2046,Z3325,(R Z722 u110 110)⟩,⟨(R u92 Z1023 92),(R u101 Z2320 101),Z3747,(R u92 Z1023 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R u92 (R Z1445 u91 91) 92) u96 96),(R u52 (R u36 Z2661 36) 52),(R (R Z4063 u27 27) u91 91)⟩,⟨Z513,(R u36 Z1822 36),(R u121 Z3028 121),Z513⟩,⟨Z777,(R u121 Z2102 121),Z3437,Z777⟩,⟨(R u85 Z1103 85),Z2347,Z3824,(R u85 Z1103 85)⟩⟩,⟨⟨Z343,(R u32 Z1516 32),Z2794,Z4138⟩,⟨Z566,(R u37 Z1913 37),(R u121 Z3150 121),Z566⟩,⟨Z808,(R (R Z2169 u110 110) u122 122),Z3525,Z808⟩,⟨(R u85 Z1166 85),Z2409,Z3878,(R u85 Z1166 85)⟩⟩,⟨⟨Z455,(R u32 Z1561 32),Z2839,Z455⟩,⟨Z660,(R u101 Z1986 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z660⟩,⟨Z925,Z2222,Z3658,Z925⟩,⟨Z1214,(R Z2482 u110 110),Z3936,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
