import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1925283) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 8707854109071898083468) (lf 1040507)) (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 1540282755446358038) (lf 3178789)) (node (lf 83417800140907063963435012) (lf 136901614280857) (lf 140202833862863) (lf 3359067)) (node (lf 828750302635262088) (lf 56630151028807) (lf 8121098313) (lf 9664495632))) (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 1712209) (lf 140203773386943)) (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (lf 7583703081) (lf 14967070875) (lf 3244337)) (node (lf 6641530511650192507012) (lf 4228341815) (lf 141302345474257) (lf 3228009)) (node (lf 1279072873654419468) (lf 8486466157489704943750) (lf 7315693645) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 123709085573265) (lf 3227907)) (node (node (lf 44531361882121) (lf 139652339056726) (lf 44531361882121) (lf 44531361882121)) (lf 169328347856932) (lf 123709890978005) (lf 3408193)) (node (lf 5838659591) (lf 139650796044470) (lf 6778560549) (lf 3408249)) (node (lf 88521223381137) (lf 745549) (lf 140203907735759) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 5704933395) (lf 3178773)) (node (node (lf 84672462880915) (lf 131956831289446) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091735) (lf 69825498701911) (lf 3342667)) (node (lf 1261021641035644936) (lf 1613893) (lf 7584145509) (lf 3441023)) (node (lf 29139809902597) (lf 5436448781) (lf 1153054011731837136) (lf 1335363)))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 6375989319) (lf 208915397443676)) (node (node (lf 110512261111943) (lf 17046683715) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 122609976533143) (lf 3326245)) (node (lf 117108257235091) (lf 1116994424628740248) (lf 1144037465621479630) (lf 3318163)) (node (lf 6107144219) (lf 56630687883271) (lf 13282196226605658701864) (lf 139647641436176))) (node (node (node (lf 4630618117) (lf 136350717116456) (lf 4630618117) (lf 4630618117)) (lf 101716168319113) (lf 53331750412305) (lf 1153061708313116862)) (node (node (lf 86321394720901) (lf 14227955796) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 6510321755) (lf 3473717)) (node (lf 30238247673875) (lf 516151) (lf 1153045214564942032) (lf 3309933)) (node (lf 8117288054694580748428) (lf 4899528713) (lf 130307833036972) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 132506252353741) (lf 3350935)) (node (node (lf 10035389090457605750796) (lf 15772418144) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 169328347742228) (lf 123709890928797) (lf 3522881)) (node (lf 118207768879251) (lf 21475344432) (lf 6913024039) (lf 3539321)) (node (lf 88521156264080) (lf 1679555) (lf 8855513644349823500462) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 14228676692) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 51132995625029) (lf 3408153)) (node (node (lf 46730922074131) (lf 16108052592) (lf 46730922074131) (lf 46730922074131)) (lf 104465954168998) (lf 8523620447) (lf 3342673)) (node (lf 153933305774088) (lf 55531042086981) (lf 8121098343) (lf 85771570872336)) (node (lf 55528894275589) (lf 7315628109) (lf 1153054011597390000) (lf 14227767331)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 100949364644900102929432590) (lf 2089087)) (node (node (lf 92919001325701) (lf 123158724870216) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 14430027926) (lf 3408169)) (node (lf 86321931657349) (lf 12685107355) (lf 1585320401457348688) (lf 3490145)) (node (lf 102265051635858) (lf 127008023060679) (lf 876643) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 62128917192777) (lf 141304358904033)) (node (node (lf 112710479093893) (lf 139652204838996) (lf 112710479093893) (lf 112710479093893)) (lf 1080961229026328720) (lf 6510321749) (lf 3408183)) (node (lf 5838675991) (lf 1040447) (lf 1153045214564843680) (lf 3482023)) (node (lf 4228079639) (lf 114912455614601) (lf 69826572574767) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 123709085524113) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 15435874404) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 1008927827197329564) (lf 3293509)) (node (lf 118209782145171) (lf 2621488) (lf 13208364209366475784230) (lf 3391869)) (node (lf 303139) (lf 1925327) (lf 7584211053) (lf 11274616867))) (node (node (node (lf 40133315338245) (lf 15033983072) (lf 40133315338245) (lf 40133315338245)) (lf 3288719399) (lf 1531270608053633044) (lf 3440925)) (node (node (lf 29139004497941) (lf 17047576702) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974313) (lf 69825364418639) (lf 3490133)) (node (lf 101715094462601) (lf 112713432342661) (lf 8121016361) (lf 98965710602256)) (node (lf 99517145063557) (lf 15906513101) (lf 1666398938913718322) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 14966972615) (lf 1720444884026638398)) (node (node (lf 110511187435657) (lf 15772221512) (lf 110511187435657) (lf 110511187435657)) (lf 3288703017) (lf 6376087635) (lf 3309867)) (node (lf 117108257235077) (lf 103915996946589) (lf 193520556802128) (lf 3342691)) (node (lf 1286173) (lf 127008023044231) (lf 1941613) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 123709085573321) (lf 141303889133792)) (node (node (lf 5301739535) (lf 14362173526) (lf 5301739535) (lf 5301739535)) (lf 3959873587) (lf 6241820749) (lf 3522871)) (node (lf 3691175955) (lf 8523341879) (lf 7315693667) (lf 3506547)) (node (lf 1288081172219478030) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 8855378520966094717072) (lf 3293453)) (node (node (lf 1204243) (lf 16643981412) (lf 1204243) (lf 1204243)) (lf 1396149973036711958) (lf 53332690034775) (lf 3162443)) (node (lf 963870386017198214) (lf 680003) (lf 130857387475110) (lf 3539325)) (node (lf 1351843) (lf 1679437) (lf 7583965233) (lf 12214255651))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 120960574849172) (lf 3408159)) (node (lf 46732801155093) (lf 136901614297257) (lf 123710025195735) (lf 3424599)) (node (lf 720660063086346376) (lf 954873085387358340) (lf 7584129065) (lf 109960827043856)) (node (lf 30239724216359) (lf 13758931085) (lf 2039929) (lf 15435874339))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 5436465223) (lf 1007707)) (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 1540278906820018198) (lf 3195173)) (node (lf 83418980732527781374738436) (lf 136901614182553) (lf 140202699612375) (lf 3391835)) (node (lf 1269787) (lf 56630687899719) (lf 8121098281) (lf 126453501706256))) (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 53331750412361) (lf 140754603065566)) (node (node (lf 15944059559941) (lf 123159530176596) (lf 15944059559941) (lf 15944059559941)) (lf 7583703057) (lf 122060556427418) (lf 3375413)) (node (lf 7822230220957683957892) (lf 516155) (lf 123709890896033) (lf 3309929)) (node (lf 88521223397525) (lf 1646665) (lf 7315693613) (lf 10201366552))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 123709085556937) (lf 3252619)) (node (node (lf 44533509398541) (lf 15033204832) (lf 44533509398541) (lf 44533509398541)) (lf 169328347856916) (lf 123709890977949) (lf 3440961)) (node (lf 5838921751) (lf 139650796044462) (lf 59930162274341) (lf 3424633)) (node (lf 123705863938201) (lf 745551) (lf 140203907735727) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 6107619411) (lf 3227925)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 6510338135) (lf 3359055)) (node (lf 153933305790484) (lf 46734412161093) (lf 8121016421) (lf 3506559)) (node (lf 55528894308389) (lf 6241755205) (lf 1153054011731837104) (lf 1597603)))) (node (node (node (node (lf 1204357) (lf 17046683683) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 7449731143) (lf 25502367852)) (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 14899929286) (lf 3211559)) (node (lf 99516339626131) (lf 4228341787) (lf 1144036915530088654) (lf 3375457)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 13282196226605658472488) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 101716705222793) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 95118293082253) (lf 15772319828) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 6241869909) (lf 3506485)) (node (lf 47830433718291) (lf 8523341879) (lf 1013431976714698912) (lf 3342701)) (node (lf 8117414157133615939732) (lf 12101424440460528091144) (lf 1957999) (lf 131951596797976))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 123709085556881) (lf 3416479)) (node (node (lf 10035389090457605750792) (lf 131956428636256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103916265447589) (lf 123709890863261) (lf 3547567)) (node (lf 100615582834823) (lf 2621502) (lf 7449927751) (lf 3187075)) (node (lf 123156108116112) (lf 1794253) (lf 9372026984762365821102) (lf 131951865233436))) (node (node (node (lf 22541666164743) (lf 14362001475) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 51132995624981) (lf 3424537)) (node (node (lf 29139004465171) (lf 16643981419) (lf 29139004465171) (lf 29139004465171)) (lf 104465954168982) (lf 69825364451415) (lf 3375445)) (node (lf 88520954929301) (lf 55531042021381) (lf 7584145481) (lf 9663963152)) (node (lf 88255274378863047984037892) (lf 7315496973) (lf 1007699) (lf 14228414548)))) (node (node (node (node (lf 1335431) (lf 11274838056) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 14027448519) (lf 1720444884832075870)) (node (node (lf 110511187370117) (lf 13422592072) (lf 110511187370117) (lf 110511187370117)) (lf 3288719401) (lf 122060220711062) (lf 3162411)) (node (lf 99516339658901) (lf 12819325083) (lf 193520556818524) (lf 3514795)) (node (lf 119857237680274) (lf 118210990497927) (lf 1007723) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 828755251310133384) (lf 53331750363153) (lf 141303956250849)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 53332555767837) (lf 3424567)) (node (lf 30238247673863) (lf 4228341815) (lf 1153045214430625952) (lf 3539313)) (node (lf 6375563287) (lf 114912455598217) (lf 69826438291535) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 132505178546321) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 876644) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680295) (lf 995415378645057692) (lf 3227975)) (node (lf 118209782145159) (lf 1597507) (lf 131407143297191) (lf 3416479)) (node (lf 319523) (lf 1794243) (lf 62129856946225) (lf 11275624488))) (node (node (node (lf 22541666164741) (lf 819267) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 12544200348022960848916) (lf 3490077)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 6376054863) (lf 3539285)) (node (lf 101715631349909) (lf 117111478853765) (lf 6912811049) (lf 100065222246416)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 2040021) (lf 15033720928)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 16040714439) (lf 141304358887647)) (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 3288702993) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 99516339626117) (lf 103916332548268) (lf 141302345490653) (lf 3457381)) (node (lf 51129237069845) (lf 8486466157489772093634) (lf 7584194661) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 12080414772) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 132505178595529) (lf 3162371)) (node (node (lf 5301723143) (lf 15772336214) (lf 5301723143) (lf 5301723143)) (lf 3691405331) (lf 6241820701) (lf 3391803)) (node (lf 5838659603) (lf 140200551866551) (lf 6778806309) (lf 3539315)) (node (lf 1288081174635429910) (lf 110514207752328) (lf 140203907735783) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 3020201997) (lf 8855446076609906966672) (lf 3326221)) (node (node (lf 1543675923) (lf 17046683748) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 69825498701915) (lf 3195211)) (node (lf 963870385950048390) (lf 811075) (lf 15503769766) (lf 3359103)) (node (lf 1368227) (lf 5436448837) (lf 13577312605488510795824) (lf 12215148598))) (node (node (node (lf 40134926082057) (lf 876611) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 1761367) (lf 3440927)) (node (lf 29139004465157) (lf 136901614297241) (lf 140202833862875) (lf 3473751)) (node (lf 828750302635278484) (lf 954875284410613892) (lf 8121000009) (lf 116557896908816)) (node (lf 30239321546759) (lf 15906611405) (lf 3080313) (lf 15436374118))))) (node (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 6376005711) (lf 1007675)) (node (node (lf 92919001325703) (lf 16643981379) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 1540282755446259734) (lf 3227941)) (node (lf 86321931657363) (lf 833265998702641304) (lf 140202699579599) (lf 3490139)) (node (lf 1946378259) (lf 47833655336967) (lf 7583899689) (lf 131951059927056))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 44535523123217) (lf 140754603065534)) (node (node (lf 42333143965709) (lf 14227898452) (lf 42333143965709) (lf 42333143965709)) (lf 91882494582086001678942224) (lf 1810525) (lf 3391797)) (node (lf 1237015) (lf 8523341883) (lf 141302345474209) (lf 3178861)) (node (lf 121506840682651) (lf 40136939708425) (lf 110016382146554406048989228) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 132505178579145) (lf 3293443)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 1387137825643986964) (lf 121510733455517) (lf 3473729)) (node (lf 47832446984199) (lf 139650796011694) (lf 13134568224772871192612) (lf 3449251)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 140203773452495) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 5839151123) (lf 3293461)) (node (node (lf 15944596496403) (lf 139653412798566) (lf 15944596496403) (lf 15944596496403)) (lf 105015642742935) (lf 69825498701903) (lf 3178833)) (node (lf 1261021641035644936) (lf 55531042054213) (lf 6913040457) (lf 3539327)) (node (lf 29140078338053) (lf 7315497029) (lf 1085498367919390896) (lf 13422362659)))) (node (node (node (node (lf 1335429) (lf 17046986878) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 7449862223) (lf 25502367836)) (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 122060220711062) (lf 3227943)) (node (lf 117108525670547) (lf 11585104751532957909018) (lf 1843297) (lf 3408225)) (node (lf 120407060603027) (lf 118211393167559) (lf 893035) (lf 10200834072))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 62128917192781) (lf 141304358969585)) (node (node (lf 112710479126669) (lf 131955623329876) (lf 112710479126669) (lf 112710479126669)) (lf 797232803100295312) (lf 6241869853) (lf 3522869)) (node (lf 1677910023) (lf 516143) (lf 1153045214564941984) (lf 3211631)) (node (lf 8117414155484147122316) (lf 114912455614661) (lf 69826572574823) (lf 136349643374616))) (node (node (node (lf 1543626759) (lf 109963377180726) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 132505178579089) (lf 3449251)) (node (node (lf 97317584773257) (lf 136354475212896) (lf 97317584773257) (lf 97317584773257)) (lf 101716973625493) (lf 121510330736797) (lf 3178821)) (node (lf 118207768879239) (lf 21475344432) (lf 7449927719) (lf 3219847)) (node (lf 123156108083344) (lf 1695939) (lf 9372022478413690945710) (lf 136349911810076))) (node (node (node (lf 40133852209159) (lf 14362894422) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 1531274456545771588) (lf 3490073)) (node (node (lf 46732801122323) (lf 16644923512) (lf 46732801122323) (lf 46732801122323)) (lf 101167352037526) (lf 6376087639) (lf 3391829)) (node (lf 84122774184073) (lf 97926681079912863791333380) (lf 7584145449) (lf 10939924496)) (node (lf 99517413531813) (lf 14027432133) (lf 1007667) (lf 14362001443)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 14966989007) (lf 1720444884832075838)) (node (node (lf 110512261111941) (lf 126457259802696) (lf 110512261111941) (lf 110512261111941)) (lf 3288719377) (lf 1794139) (lf 3195179)) (node (lf 117108525703317) (lf 104466222637210) (lf 1585320401457348688) (lf 3539297)) (node (lf 119859250954395) (lf 127007083520135) (lf 1941739) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 828759099802173576) (lf 62128917192721) (lf 141304291852528)) (node (node (lf 918828892453707908) (lf 14362116182) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 6510321741) (lf 3473719)) (node (lf 47830433718279) (lf 4228309039) (lf 6913040483) (lf 3359091)) (node (lf 6375530511) (lf 114362699792580) (lf 69826438291503) (lf 92369446043676))) (node (node (node (lf 10134560903) (lf 12214632502) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 132506252353681) (lf 3178761)) (node (node (lf 7674638256168252850312) (lf 1925220) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437260579116744491030) (lf 1008927826794610844) (lf 3342663)) (node (lf 819738705199775878) (lf 565315) (lf 15973802182) (lf 3441021)) (node (lf 417827) (lf 1925339) (lf 7584194609) (lf 12080021539))) (node (node (node (lf 40133852209157) (lf 1597540) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 1531274456545656852) (lf 3522845)) (node (node (lf 29138736029701) (lf 139654083887216) (lf 29138736029701) (lf 29138736029701)) (lf 136901614297269) (lf 8523604055) (lf 3359063)) (node (lf 101715094446217) (lf 117111747289221) (lf 8121098341) (lf 9664225296)) (node (lf 810742502000967812) (lf 14832738501) (lf 2039989) (lf 819235)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 3288670217) (lf 13893165199) (lf 141304358887615)) (node (node (lf 110512261243017) (lf 136352864600136) (lf 110512261243017) (lf 110512261243017)) (lf 7583703085) (lf 14967087323) (lf 3178801)) (node (lf 117108525670533) (lf 103916332482716) (lf 141302345490641) (lf 3457383)) (node (lf 1279072873654468628) (lf 7896134315035445444742) (lf 7584194637) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 114912858284177) (lf 3187075)) (node (node (lf 113261375774854) (lf 131955757547606) (lf 113261375774854) (lf 113261375774854)) (lf 1482805) (lf 6241755165) (lf 3350935)) (node (lf 47832446984211) (lf 140200551833775) (lf 7315693637) (lf 3252619)) (node (lf 1288081174635429902) (lf 114362699792520) (lf 132507192058063) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 5839167571) (lf 3457297)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 6510338139) (lf 3244363)) (node (lf 1253401) (lf 1614019) (lf 130857387475110) (lf 3383707)) (node (lf 1351717) (lf 6241787981) (lf 141303419363505) (lf 548899))) (node (node (node (lf 79791760533807327459983364) (lf 1925187) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 52232641372183) (lf 3490079)) (node (lf 46732801187861) (lf 101716973658265) (lf 123710025162959) (lf 3490135)) (node (lf 828746454143238280) (lf 1630279) (lf 8120999977) (lf 117657408552976)) (node (lf 56628540153895) (lf 14832738445) (lf 17249018041) (lf 1925155))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981347) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 7449747535) (lf 8523833435)) (node (node (lf 110511187370119) (lf 16644595832) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 12617996332616565440534) (lf 3309861)) (node (lf 99516071190675) (lf 1116994424628740264) (lf 1008928926708973774) (lf 3178845)) (node (lf 3959660571) (lf 56630687948871) (lf 8120770601) (lf 136349106503696))) (node (node (node (lf 2483134469) (lf 131952670539816) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 62128917192783) (lf 140754602934462)) (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 53332555817045) (lf 3424565)) (node (lf 1677910035) (lf 4228309039) (lf 141302345375905) (lf 3244397)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 132507057627309) (lf 10201423896))) (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 114912724066449) (lf 3326211)) (node (node (lf 10035389073414974177288) (lf 15033262176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1387137825643986964) (lf 123709890928845) (lf 3506497)) (node (lf 100615582834835) (lf 21475344432) (lf 1892455) (lf 3506553)) (node (lf 123705863905425) (lf 1695949) (lf 140203773452463) (lf 10469802012))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1744981) (lf 3375385)) (node (node (lf 29138736029715) (lf 16107044971) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552431766) (lf 6510338127) (lf 3293521)) (node (lf 153933305790472) (lf 46734143692805) (lf 6913040425) (lf 83572547584016)) (node (lf 55528894341157) (lf 5167947789) (lf 1153054011731607728) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 7449731087) (lf 25502253148)) (node (node (lf 110510650499205) (lf 117661166649416) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 14899929238) (lf 3309863)) (node (lf 117110136283283) (lf 12819341499) (lf 1585320401457348688) (lf 3440993)) (node (lf 120409073885339) (lf 127007486189767) (lf 909419) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 828759099802173604) (lf 53331750395921) (lf 141304358969569)) (node (node (lf 112711552868493) (lf 136353669906516) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026328744) (lf 53332555767885) (lf 3359031)) (node (lf 3691192343) (lf 8523341871) (lf 9445746397716005126304) (lf 3342703)) (node (lf 8117414157133615890572) (lf 110514274869385) (lf 69826572574799) (lf 139648178307096))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 132506252353737) (lf 3514795)) (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 1008927827197329612) (lf 3227973)) (node (lf 118209782161559) (lf 21475344432) (lf 6912794663) (lf 3375485)) (node (lf 1335331) (lf 1794255) (lf 1974385) (lf 139648446742556))) (node (node (node (lf 13745036271621) (lf 15033172035) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 1531274456545771540) (lf 3522841)) (node (node (lf 15944596496389) (lf 17046683755) (lf 15944596496389) (lf 15944596496389)) (lf 104465886920854) (lf 8523604059) (lf 3424597)) (node (lf 101715631349911) (lf 117111747322053) (lf 8121016393) (lf 92368640737296)) (node (lf 95119098552453) (lf 14832771277) (lf 679987) (lf 14362632278)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 16040730831) (lf 1720444884831944766)) (node (node (lf 92919001391241) (lf 13422649416) (lf 92919001391241) (lf 92919001391241)) (lf 7583703087) (lf 6376104027) (lf 3244331)) (node (lf 99516071190661) (lf 103916399665309) (lf 193520556818512) (lf 3195235)) (node (lf 119859250946194) (lf 127008023109831) (lf 1958123) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 828759099802157192) (lf 101553901283135817486237712) (lf 141304291786976)) (node (node (lf 3154255887) (lf 126458199326806) (lf 3154255887) (lf 3154255887)) (lf 3557187603) (lf 6510321693) (lf 3506487)) (node (lf 47832447000599) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 6375858199) (lf 936859236700815496) (lf 61029808201775) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 8855446076609906966728) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 16107044964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 1826911) (lf 3457353)) (node (lf 963853893275631750) (lf 581699) (lf 15973802150) (lf 3506557)) (node (lf 811043) (lf 1053962173398220994) (lf 62129722499121) (lf 12080930868))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 14832804037) (lf 3359007)) (node (node (lf 46730922074117) (lf 139654620758136) (lf 46730922074117) (lf 46730922074117)) (lf 101717107875993) (lf 8523604047) (lf 3408215)) (node (lf 6789122479188201341064) (lf 918844288368394372) (lf 7584129097) (lf 13087408144)) (node (lf 1368103) (lf 15906480325) (lf 1745077) (lf 1335396)))) (node (node (node (node (lf 872488965) (lf 11275108392) (lf 872488965) (lf 872488965)) (lf 10920688686960707141640) (lf 16040845519) (lf 141304358756543)) (node (node (lf 6198790635083801870468) (lf 139651399532616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288670225) (lf 14832853147) (lf 3211569)) (node (lf 117110136283269) (lf 1564735) (lf 141302345490593) (lf 3211625)) (node (lf 1279072873654468620) (lf 8486430125394151096454) (lf 7584194605) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 132506252353743) (lf 3195139)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 3375425)) (node (lf 3691175943) (lf 105015844192430) (lf 7315693605) (lf 3375481)) (node (lf 1288081174635397134) (lf 114362699776136) (lf 132507192058031) (lf 109961632350236))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 7315234829) (lf 6107603027) (lf 3522833)) (node (node (lf 10403111059) (lf 15772467302) (lf 10403111059) (lf 10403111059)) (lf 105015777091751) (lf 53332690001999) (lf 3293515)) (node (lf 1261021641035644936) (lf 1630403) (lf 130857387475110) (lf 3408255)) (node (lf 29140078370853) (lf 7315529805) (lf 132507191877809) (lf 1597475))) (node (node (node (lf 79791760605864921497911300) (lf 1597547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 1540282755446358086) (lf 3522847)) (node (lf 46732801122309) (lf 136901614280873) (lf 140202833862871) (lf 3539287)) (node (lf 828750302635278472) (lf 47834058006599) (lf 6778593321) (lf 123154966773776)) (node (lf 56628540203047) (lf 15906480269) (lf 17181909176) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa47cc3290695 0x1c3a47dc38709be 0x185a387c66b0e8a 0x23fe19c88fd8c02) (w 0x11b2480c45d0901 0x185a481c6090bd6 0x24c00d49058bd6 0x1bd42424907810e)) (q (w 0x24260b386670ca6 0xb0a485c4e30909 0x243e159890d81f2 0x1bd2488c5050915) (w 0x1d7435749138eba 0xb6448bc667122b 0x246607c82b302c6 0x1d4248dc4e911fd))) (q (q (w 0x247e386891d8ea6 0x6b2490c5130c12 0x58a491c3f907ea 0x16b430a4925826e) (w 0x6bc1888196924f 0x244c33349298352 0xb62496c4811257 0x1adc497c6170bda)) (q (w 0x1bf4326864f0ec2 0x17bc24049318df2 0x140427d83d69267 0x24de15982d8926b) (w 0x117423749398286 0x24f63ae875a9277 0x183430b893f8e9e 0x250e30084f51283)))) (q (q (q (w 0x11744a2c1430905 0x13d44988480928f 0x12324a4c45d0286 0xb0a4a5c4fd071a) (w 0x253e2f7894d81e2 0x85a485c1311215 0x1cfa4a8c28505be 0x254e2fd875b0eba)) (q (w 0x255637a875d0dd5 0x68435387450ce1 0x1d4c36042bf857e 0x1b6e3a686da92af) (w 0x1d6c4acc75d0e15 0x25764aa847092b7 0x1cd632987350be1 0x257e17e83011051))) (q (q (w 0x1a9a4b0c62f0bfd 0xbfc2ff49638e8a 0x259e48a86a292cb 0x1bb24b4c5bb0c49) (w 0x25b6386896b8ea6 0x25be32687430bf5 0x1a8a4acc9590de9 0x82c2ad49718ca6)) (q (w 0x156a4bac39112e7 0x25d43c849778722 0x1e543d2879f0f36 0x25ee389871092f3) (w 0x25fe28b897d8d8e 0x255c3524981869a 0x14524c2c3471307 0x12424c3c76312f6))))) (q (q (q (q (w 0x1d1437749898722 0x68423986711317 0x263e2f58612931b 0x2112288c96d0a21) (w 0x257e4af880f0606 0x1afa4c8c32b0c2d 0x158c46149938eba 0x265e48a86be932b)) (q (w 0x266636189630591 0xc0c3da499b868e 0xdbc23c499d8f9a 0x26862278532933f) (w 0xd3a4d1c2b30589 0x193c33949a5932e 0x17ec32787468ce7 0x1c2436f49a78e22))) (q (q (w 0x26a611f83c50d32 0x20ca4d5c20905d9 0x26be44e89ad8bea 0xbaa4d8c3930035) (w 0x192434d49b3863e 0xe4c248469b847e 0x1a943a98740936b 0x268c4dcc5fb136f)) (q (w 0x26f6482847e9377 0x20b24dfc31f069d 0x20424e0c80f05ee 0x27064e082fd05e6) (w 0x270e3da82f70f71 0x27161dd83ed0779 0x6a4e3c7530d49 0x217a443c809110e)))) (q (q (q (w 0x1aaa4e4c2f70606 0x273637889cb8e26 0x25b428c49cf858a 0x1334086847893a3) (w 0x15d43d149d386de 0x15724ebc7ab13ab 0xcec12949d98416 0x264e4c9875a93b7)) (q (w 0x260c1a849dd869e 0xb1c2f7847293bf 0x278e38986f093c3 0x8ca4d8c35f1361) (w 0x1d0a4f2c1d903b6 0x1d024f3c6c30e8a 0x27a62fd847112d6 0x17bc23849eb88ba))) (q (q (w 0x1a6634c823e93db 0x17324f7c20d0469 0xfdc2f049f18836 0x27d610582ec93e7) (w 0x106424e83f507ad 0x128a4fbc5310a66 0x264c49349f9831a 0x27f6482848093f7)) (q (w 0x27fe0a681490035 0x1a9416c864b0d61 0x280e4d182b31403 0x1f6a502c4b70341) (w 0x6a503c1db05da 0x2184504c14b028e 0xe3c4474a0b9116 0x265c1a54a0d872e)))))) (q (q (q (q (q (w 0x1d52508c2db141f 0x1d143aa496392c6 0x28564b1860c9427 0x166c3074a178592) (w 0x286e25b860c9433 0x5e250ec4cd133d 0x18b44604a1f8132 0x1d543064a21917a)) (q (w 0x1a9c460864d0c02 0xacc14282c10c4a 0x206c428821303c6 0x76c18182fb0bfa) (w 0x12c445a85f5106e 0x2882511c5f31142 0x183430786010b36 0x289614883509443))) (q (q (w 0x1d3a513c067077d 0xcac30682d7122a 0x18b43d54a298c02 0xbd43ca4a2b8f5e) (w 0xc044164a2d8f26 0xd22516ca2d05f6 0xcac16b4a2f8652 0x28ce35f834a9463)) (q (w 0x28d608881050035 0xcac51bca0f05ad 0x28ee4ab87509473 0x28fe3078a3d8696) (w 0x5f2520c2a306a1 0x602521c12501c6 0x28244838a458222 0x4144834a09828e)))) (q (q (q (w 0x241e504817f02f6 0x1ae424386510dfd 0x291e10c83049413 0xb0a524c5790f55) (w 0x1b6c3964a4b8bde 0x26f236dc5b9078a 0x193432787610dfa 0x138416b86b30d6e)) (q (w 0x1d1437c472d8656 0x11fc526c761137b 0x17b42f78991149f 0xd3a396c4e10e5a) (w 0x1d143594a518662 0x185c16b8a538ec2 0x295e39e864094ab 0x1b7252cc0070d2e))) (q (q (w 0x295e1e2800714ae 0x296e32587510c19 0x146452ec91f0c19 0x298615982c094bf) (w 0x28aa531c73d0db9 0x183430786010b36 0x2996270847e9457 0xb5a533c32b069d)) (q (w 0xa1c05e4a698566 0x29ae4ad8616850f 0x29b619884e90a2e 0xb5a323c6490c8d) (w 0x261a324c46d0bde 0x144a537c91b09d2 0x1d44274864b0e1a 0x1eac31687af1456))))) (q (q (q (q (w 0x1e7425887a30aee 0x1c4c37e4a2b8be6 0x144a539c6b714e3 0x29de2588a758e16) (w 0x29dc32986f508fd 0x138c1be8a7788ba 0x1e6c1c8879f14f3 0x28ae2f9879d1456)) (q (w 0x29d253dc5790f45 0x11fc53ac6f50ca6 0x29fe1958a6894fb 0x2a0625980fd08dd) (w 0x12c4541c6010c19 0x11fc37a86530e9e 0x1e7422e837d09c2 0xce452a4a858be6))) (q (q (w 0x1462543c60109d2 0x82c3c84a89923e 0xb0451481e30f2a 0x1d5432686a703ee) (w 0x11b42f786010c1a 0x18343aa864d0dde 0x1e8c25883650c02 0xe443cd85f50f26)) (q (w 0x1e743d78a850f3e 0x1d3c3064a858be6 0x193c35b8a689517 0x2a3618f847f0dfa) (w 0x144c547c97d0695 0x189426b831f1523 0x1e742a984b10c46 0x28ae5428a2b0be6)))) (q (q (q (w 0x1bf432786b705b9 0x20dc22e813708fe 0x1bf618f84d706fa 0x1bb416a85ef08d9) (w 0x1c34329864b0d5e 0xd9409785130e16 0x20ec37e83911066 0x12c40fb85f5105a)) (q (w 0x243a16ac31f09ae 0xb5c35786530d46 0x144a542c5ef0dfb 0xd9423a8a9392da) (w 0x2a562588855109a 0x1bc432786ab121d 0x2a54542846f152f 0x135c25881f70722))) (q (q (w 0x2a1616a80f9063e 0x2142549c4b11525 0x11bc2f7845d0dfa 0xc7c26b84b11526) (w 0x7dc16a8a8501f2 0x1bf622e847e85ab 0x28ac2a982d50c49 0x2a1651e860c85ab)) (q (w 0xb0c54ac9830695 0x2a6e21885189533 0x178c20985a707ad 0x188a54ec35f0bce) (w 0x144a16ac55305aa 0xb7c3124a9f94ba 0x179c13285e09543 0x2a9653a890a9547))))))) (q (q (q (q (q (q (w 0x154c16a8aa10bfd 0x2a9e2f988a085ab 0x20d409782b31421 0x84c17f85f3109e) (w 0x189418f828505be 0x1940fb81db0bfe 0x2aa6150834e9423 0x16a2508c5531421)) (q (w 0x84a555c5e11546 0x2842556c27d0446 0x182a16aca2b05aa 0x2abe1a88a119476) (w 0x20dc558c2b31471 0x76c428821305fe 0x29cc16d4ab383ee 0x4dc1598485156b))) (q (q (w 0x182a55cc4e1156f 0x174c3054abb8b3e 0x213c5588834957b 0x2afe0fb820b05fe) (w 0x179c536c42114d9 0x19be328866e9583 0x2aba560c6011581 0x2282561c2a10b36)) (q (w 0x145c26b84e1091e 0x178432784210e22 0x2abc1a885990d8e 0x2b0c4568ac10522) (w 0x2afc40c830505c6 0x17cc45888a50c02 0x17fc16a85530bea 0x21441c8884c957f)))) (q (q (q (w 0x11bc23a845d06ca 0x166c2f188429583 0xd942364ac38b32 0xe442f789af158b) (w 0x1cb41958ab305ae 0xdf42fc86b30bfe 0x81c258806503ee 0x1ace10585f5105a)) (q (w 0x1824561829114cd 0x299e30086c30eaa 0x1aca559c0f30f6d 0x211c533864d0dde) (w 0x12c42a985f5105a 0x1d52359c83b0416 0x17ac2374a679316 0x1d543788ac38c1a))) (q (q (w 0x1a9c355864d0c9e 0x2b02564c90f158f 0x183442a875713c6 0x180407c84b11562) (w 0x190c32080069583 0x82c0fb8ac08c83 0x190c56488608c87 0x82c2fa86b301f2)) (q (w 0x78c46d46438962 0x1ace2588ac70592 0x17bc32686ef08dd 0x2b1c30682c30eaa) (w 0x190c359882a9583 0x2afc51580f905aa 0x3e42588ac08d67 0x1acc3008abf1456))))) (q (q (q (q (w 0x2b262bf883a8d67 0xfc42d44acb901e 0x209a566c5e30bce 0x1ec0b44acf8afe) (w 0x190c2fa8aca95a3 0x1acc51582d5157e 0x138453a8a648c87 0x211c1c8883708ba)) (q (w 0xdf42fc85f5135e 0x138453b49af8962 0x2b4e03b816694ef 0x26ba324c6ef0c91) (w 0xb5455f86b30c86 0x1934357864885ab 0x190e3a787550ca6 0x19264078ac91065))) (q (q (w 0x1ace41983651075 0x17924d7c0f91581 0x182455fc4210b32 0x1c343aa8ac98a32) (w 0x1bb4377864b0c9a 0x1d3c564464d8962 0x2132564c4b10e16 0x182256ac85506ca)) (q (w 0x17d43594ad787ca 0x2b6e148834e95b3 0x2b62564c6bf1592 0xe4430084b1135e) (w 0x1ae632886b895b3 0x12c44d783910c91 0x1b041a74add8c02 0x1bb4326864b0522)))) (q (q (q (w 0x1abc16b85ef08da 0x20b41958ac90ca6 0x154c0fb8add0416 0x2b6428686110c6e) (w 0x17d430084b1135e 0x226a326c2d51456 0x3e44d14ac9959e 0x194632886ac95b3)) (q (w 0xb0a356ca59047d 0x2b762f68a59958e 0x203c4d7c9af01f2 0x2b8625889ae95bf) (w 0x23d4571c57711b5 0x12c44d78a2a95cb 0x1a5e34b823e95cf 0x1822574ca6708dd))) (q (q (w 0x235a575c46f0bd6 0xf12576c5850afe 0xc5c12946dd8dba 0x28ec30743198632) (w 0x2bc62f5860c95df 0x192c376875108da 0x236c2bf882a95e7 0x15dc4214af5913e)) (q (w 0x211c57bc83b0c5a 0x2b9c32685f51066 0xcfa326c39105aa 0x19c0b44ae7848a) (w 0x1a943a9866895f3 0x224c2bc889a95f7 0x226c576882695fb 0x28c64b38a3095ff)))))) (q (q (q (q (q (w 0x2462580c0f90589 0x2152581c12f0672 0x1b5a582c84d0aee 0x3e455946d78e62) (w 0x2c1e2bb883a9567 0x1b0c1a74b099066 0x2c3609782dc9617 0x59a587c5ed0c2d)) (q (w 0x25ac3344b11922e 0x2c56257846c9627 0x18ee31e863b000d 0x19a432586ed08dd) (w 0x2c5e49584828c7b 0x249622e8137124a 0xacc55acab50905 0x4942424b19826e))) (q (q (w 0xdf42718aa49637 0x26bc41b4aa58962 0x2a962fa84b1154a 0x2c4e2378b1302c5) (w 0x2c760e881d51601 0x22d258fc4d70a25 0x28aa510c7511442 0x19aa326c64d154a)) (q (w 0x2a96361866b8e8a 0x2c8e1a78b2182c6 0x2ab2592c32905b9 0x255c3764aad83b6) (w 0x2c9e03a816892af 0x2352594c2b305b5 0x17bc16d4b2b8af2 0x17bc2414b2d8906)))) (q (q (q (w 0x1abc37a8b2c965f 0x2cc65528166965b 0x2a12599c07b06a2 0x1d5a59ac6010656) (w 0x166c452464f8c9e 0x18b43a788ad0c16 0x17ac59688b10ca6 0x2ae658c81371572)) (q (w 0x1afc32986f51215 0x82c40c82a106a2 0x7dc16a8ab9109e 0x19342fa883506fa) (w 0x17f41754b2d9456 0x2ce607a8168966f 0x22c447e831f166d 0x2afa59dc8ad0c5a))) (q (q (w 0xd4428b860b0522 0x2afe35f870b0e9e 0x1d6c24281251675 0x138455f86530dea) (w 0x22b431688b10c02 0xdf455c884f165a 0x20d4515855303ee 0x194e32682d50bea)) (q (w 0x28ae446857f1149 0x193432988a10722 0x18b455888b09573 0x2cb65078a68957f) (w 0x2afc45685771149 0x2ae440c820b109e 0x194c4508391111a 0x19340fb883505aa))))) (q (q (q (q (w 0x135c24742d58bea 0xb52329c1250c9b 0x17b430642d58be6 0x1d4455fc2c31573) (w 0xd2a325c64b0d4a 0x272c1614b3b8d82 0x145a4e5c1630cda 0xd4259ec48512b2)) (q (w 0x15fc3e3421d843a 0x2d06018801a967f 0x2d0e447857f1169 0x2d1644f857f11b5) (w 0x2afa5a3c4e31679 0x14625a4c7570d56 0x1614419497d92fa 0x2d362c2880e9697))) (q (q (w 0x33a5a7c4311679 0x15dc45a4b518116 0x2d562bc88a496a7 0x2b225abc5771099) (w 0xa844d24ac98af2 0x235c1958a7f16b3 0x22b2564cac910aa 0x25225adc8a50af2)) (q (w 0xca453449498672 0x12cc4e88a8096bb 0xc0c2ff49d188ba 0x296607e8a5896bf) (w 0xdf40fb81431569 0x23025b0c45d0566 0xacc0fb8b61150e 0xdf40fb872c96c7)))) (q (q (q (w 0x2d8c2f988a11162 0x22c41598a868e5b 0x2d725b1c5f303ee 0x1bb45b2c7530d62) (w 0x236c44f836508da 0x2d9e25885eb0c02 0x1d443a983291675 0x2d8c2588b670c1a)) (q (w 0x1cb60fb872d0722 0x180425884e9153d 0x1cb442788610ea3 0x2a54160472d8be6) (w 0x236c0f185ed1677 0x2b1c1634b63863e 0x138c24788c096cf 0x2cdc5b18a9f09ae))) (q (q (w 0x2d8e2f988b10962 0x29d62718a750909 0x2d8c092814f1182 0xdf4458882b0962) (w 0x180454f4b638be6 0x185a5b5c4e916d3 0x1d143b08b6d8662 0x12c445084850df2)) (q (w 0xdf4092814f16d6 0x6b25b7c4e90c02 0xc4c18780e11682 0x1f0451a817d0686) (w 0x2a7c25284b1096e 0x17f42f9835f166e 0x17cc5b784e90c02 0x166c3044a3596c6)))))))) (q (q (q (q (q (q (q (w 0x82c1078a349683 0xb5403281db0e5a 0x28d61598a288e5b 0x28da5b1c33111f9) (w 0x11fa51bc2b30652 0x138c53e4b6f937a 0x183c2eb835096e3 0x70417d890696e7)) (q (w 0x3f45ae87c310a2 0x1d543a286ef08ea 0x2641df836116e6 0x10c421a888f0efa) (w 0x1ac438685190842 0x22f451087530d82 0xd7c0ed81f714f2 0x12c4396862d05aa))) (q (q (w 0x288604e8180920f 0xa7c1a84b738606 0x2dde151877296eb 0x11fa5bcca730905) (w 0x7dc51b4b7b8bd6 0x20642f98b5496fb 0x17cc42788ad0416 0x241c396862d16fa)) (q (w 0x23e459b884e920f 0x145c38887130d8e 0x2df626b84890c3e 0x123c0928a0f05b9) (w 0x7dc5bfc62b063e 0x2e0e0a7848e9703 0x10c45be8b81109e 0x2df631688ad111a)))) (q (q (q (w 0x2174247814f1609 0x2c160fb8b8316fe 0x1c4438986b716b9 0x135c25881f70a26) (w 0x11b459b8ad496ff 0x1d5c376860d0bd6 0x1c4438687130ea6 0x122430f8b7f0a26)) (q (w 0x18b42588b0509ae 0x241c1c885f316fa 0x1cb616a85530e5a 0x20ca483cb071085) (w 0x11b257bc5f515ee 0x1d4c3b186ed120a 0x144c388870d0e26 0x12c435984e90662))) (q (q (w 0x1c4657b85f5108e 0x1c4457bc5f31069 0x1c4639683910bea 0x20dc2f98a791069) (w 0x1c462fa872d0e22 0x1940ed8b5f0425 0x2062396c71105aa 0xbec2ff4a798afe)) (q (w 0x2df638882d5160b 0x2d6a5bfc4e111fd 0x17cc40c85f3159a 0x166c321860896b7) (w 0x210c41d86b30656 0x18042588ac9105a 0x203c51a88108c87 0x29dc51183910c86))))) (q (q (q (q (w 0x7dc2ff85f5159a 0x1945ad84b106fa 0x904126827d040e 0xb543888b7d0e5a) (w 0x15e447a42d58aa6 0xb544158acd11b6 0x9f414282070c4a 0x2df43968241049a)) (q (w 0x23d216ac5530e22 0x236c1208579159a 0xc0c55682131056 0x76c47885ff05f6) (w 0xbec18182128c87 0x190c31282850bfe 0x1892321c06503b6 0x1940ed8213050a))) (q (q (w 0x20ec22e8b188d67 0x1e8c45a88a510aa 0x11c44ab834e8e23 0x21743b9845d0546) (w 0x1174546472d909e 0xc7c3968ab70f3a 0x11c42f58aae8e5b 0x1df454b859b0546)) (q (w 0x1e7c45088bd10a2 0x249441b472d8e5a 0x1cb43c98835105a 0x259c16147118e22) (w 0xd3c4cb82dc8e5b 0x38407187108ee7 0xdc41fc801b01a2 0x24d422183bf06c2)))) (q (q (q (w 0x9141288313159a 0x7dc0ac833f017a 0x135c312837d03b6 0x188c20c839d0be6) (w 0x1acc2fa8207044e 0x1941af8553155a 0x22cc55b883882b3 0x135c0ac87a110a6)) (q (w 0x17d41be81f70c46 0x58a0acc55305aa 0x4bc07c82dd122e 0x13fc42988391146) (w 0xc7c2f981f70c46 0x13fc31142278c4a 0x17d40ac82270f42 0x154c55082d50aa6))) (q (q (w 0x2d9435241598bfe 0x17cc458890f044f 0x1c462fa88468d67 0x7dc3d788610d66) (w 0x1ace2a9864302b2 0x87a49ac57f113d 0x2aac14883f7144e 0x24d422785e70bc2)) (q (w 0x1d4c348857911ea 0x78c07c82c90d4a 0x23c42f988db1162 0x82c41585f5108e) (w 0x5643d788cf0d66 0xb542a981f70c86 0x20ac2bc88da82b3 0xb54467863311ea)))))) (q (q (q (q (q (w 0x17cc458464382b2 0x1d74351890f0d4b 0x230409b82db0d5e 0x218415981f70722) (w 0x11c2357c6430416 0x1d54378860b0bd6 0x1a9c35587450e26 0x166c07c890f06ca)) (q (w 0x227c2f988db1162 0x190c10588610d5e 0xb54467863311ea 0x7dc113464382b2) (w 0x230422e8ab4844f 0x5ec048812513fe 0x3f43e781c30302 0xacc11382c301c6))) (q (q (w 0x15e4415820b10c2 0x17cc2fe88db1162 0x76c0fb86430f5e 0x18cc47a835f06fa) (w 0x1c440ac82d5119e 0x232c2bc88c2844f 0x18bc16a862d0bfb 0x228a321c159044e)) (q (w 0x2c841a846a78be6 0x1ace25d8a588d5f 0x1c461c885771121 0x214c3888b611165) (w 0x228c321881d0416 0x18b446588c30be6 0x89c31785f51072 0x2db20acc2d502b2)))) (q (q (q (w 0x299c306422789ea 0x3f425d86439276 0x179c1f885e28e23 0x4bc5888b0c87e3) (w 0x12ec49d49358656 0x184a4cbc0f312af 0x12ec23749ff8b5a 0x61c0c489a89447)) (q (w 0x9041228342944f 0x17d4174882c946b 0x2a3627e848a94b3 0x124254bc4f90915) (w 0x5444434aa182a2 0x24044aa846e955b 0x1d74375846e956f 0x240455986f50976))) (q (q (w 0x1edc2f9883508ba 0x18f631e81609593 0xbb2566cae90c19 0x172a574c06300ca) (w 0x16d44d44b0d8836 0x12942944b118b66 0x2c8614282149633 0x2c825adc05702fd)) (q (w 0x124417682eb15d2 0x25542414b21829e 0x2d8622e83831276 0x27825b2c4f511fd) (w 0x14ca4f0c0fd0976 0x6240ce4b6d8886 0x1d6e4b8875a8313 0x14c238ec7310e39))))) (q (q (q (q (w 0x53c5034971887e 0x14c2590cb2116fb 0x14b25c0c43f09fa 0x29125c2c4f90986) (w 0x2dc5134a458126 0x2e262cd860a970f 0x1c6a5c5c9cd08e5 0xcc0bd471b8e62)) (q (w 0x18cc2ff4b8d82fe 0xc7c09282ea971f 0x2e4e1be855a9723 0x18343a1ca130e85) (w 0x2e56489873e9427 0x2e5e0198035059d 0x2e662c385711129 0x2e6e45685ad114d))) (q (q (w 0x2e76453845d116d 0x179a5cfc0590ab5 0x191c0034ba1889e 0x160c2be88d68c8f) (w 0x2e9610882ec9747 0x6725d3c14310b9 0x1bdc338847f0366 0x1bb437787530e8a)) (q (w 0x19c619889428367 0x1832376c33d13b5 0x66c0dd46ef8976 0x1bac33d847108da) (w 0x1bd437c875d0e8a 0x19ee22e83650902 0x1bd6175828505d9 0x123a37cc9930c31)))) (q (q (q (w 0x29c4243474589fe 0xa7c3c249438ec6 0x12ec33849db8542 0x1b2636586c89753) (w 0x1bb41754bab869a 0x2ebe22a80d6975b 0x13d41138a4d0901 0xef25d9c6011763)) (q (w 0xb445be4bb5889e 0x2ede07e8a2296fb 0x2ada5dcc56d11c5 0x13d45b74ab788ba) (w 0x2bbc1a64b6f8ec2 0x27741134bbb8b36 0x183a5dec3310c02 0x19fa327c6f10c9e))) (q (q (w 0x180430a467f8d96 0x2efe1ca8bb48de3 0xd3a5e0c601044d 0xcc45e1c5fb13ce) (w 0x2f1e18f8626978b 0x1b3a5e4c5ed05b2 0x1b3e1b683c514c6 0xa1a531ca230f95)) (q (w 0x165c2e6405d80ba 0xe861af83a0850f 0xe6a2e4c5970b91 0xd7c1cf439b86be) (w 0xe761af839c873f 0xdda1bdc35d06f5 0xd741bc437786ba 0x84e0ed821286f3))))))) (q (q (q (q (q (q (w 0x85210bc1db042d 0x165c2e5421583b6 0x16a62ca85a88b97 0x7d20f9c1d903e5) (w 0x76c4a841f583b2 0x25462cb89f08b9b 0x16924f8c5971619 0x74c10145a58b1a)) (q (w 0xdb61aa836c8407 0x16e21c5c3570715 0x164429b45b98b1e 0x7ae0e881ea8a6f) (w 0x282a4f7c08913dd 0x50c5924a0b901a 0x27de1ae89f6961b 0x2a7a54ec2471539))) (q (q (w 0x163c5884bcb896e 0x2b262fa8ac89623 0x1a590c2d11641 0x18fc00346458c8a) (w 0x18fe349823e800f 0xc3211fc695047d 0x1b641e2430d8d76 0x1a5636f83c48d27)) (q (w 0x10421e2c6e10789 0x1c0424d44118dc6 0x1b66381849a8d77 0x14da24dc7050935) (w 0x1c5c29b46df8e32 0x1b8639b85f08a6f 0x17c2371c73b0be1 0x1d7433b45f18e72)))) (q (q (q (w 0x10463ae84108cef 0xc3235dc75d0d75 0x1d4c36c430d8ea6 0x1b863a986e08db3) (w 0x19b232ec7310cb9 0x1c4c33e466d8e26 0x126e389849a8cfb 0x197a33ac6cb0ce9)) (q (w 0x1d2c31f465f8d96 0x1a4e3a586928c7f 0x1a341c74d0d05 0x1d3411f40078e9a) (w 0x14de3a68536847f 0x1a12331c73d0cc5 0x1cf434646858e7a 0x1b2e39e86d28d1b))) (q (q (w 0x1962369c73d0e41 0x1c2433246598e12 0x1b4638486d08ccb 0x1912373c7090dcd) (w 0x1c2434a46458e12 0x1a2635e86888d2b 0x6a32dc6bd0cb5 0xd7400d43cd879a)) (q (w 0x1af63ef801a86bb 0x6a380c87f0035 0xd7c00d435386a6 0xf261e4801a86bf) (w 0x6a1e9c3d30035 0x21d400d4703902a 0x1c26432801a8e0b 0x6a389c8690035))))) (q (q (q (q (w 0x220c00d47179116 0x1c86436801a8e33 0x6a398c84b0035 0x1e6400d473790f2) (w 0x1cee438801a8e73 0x6a39ec8310035 0x1ef400d474b8eee 0x6600c83d68037)) (q (w 0xf5a3a6c7e307ad 0x541eb400f801e 0xf5e400874c802b 0x1c0235ec1cf0d79) (w 0x1f841a947018ffe 0x1b7e0eb86de86a7 0x1c0a29bc1d70a6d 0x1fdc38247038fa6))) (q (q (w 0x1c263f387088e0b 0x1c5a389c7eb0e25 0x201438c4717901a 0x1c863f787208e33) (w 0x1cda398c7db0e61 0x1e3c39c47378ff6 0x1cee3f9873a8e73 0x1d2a39ec7d70e79)) (q (w 0x1ecc00d474b8eda 0xca44d289388037 0x1d4e0438bbe8e9b 0x161c3aec57d1125) (w 0xadc15a86ac8edb 0xb2416181e10eef 0x5400c88868f33 0xd723d9c8ed001e)))) (q (q (q (w 0x1b023dec14b028e 0x12ec1a887df8c96 0x51c44347e381fa 0x50c16c47ff8296) (w 0x1ae416c48018652 0xce45b288158eca 0x2d82418c1430566 0x117407e8bb70366)) (q (w 0x520d9c4bb0706 0x7d2425c4fb0a02 0x8344f7823304c2 0x21a619c893890cb) (w 0x21b62fd89e70695 0x46438148718662 0xe0c41e48758212 0xe1432048799066))) (q (q (w 0x21fe240848508ca 0x220e27984ed0d29 0x222e46d8365113d 0x2696198832910c1) (w 0x21744f7c2b31001 0x1ef41af83ba96c3 0x20ea5b2c1470296 0x23d25e6c8430aea)) (q (w 0x21725e7c8db0aea 0x236a5e8c8550aea 0x224a5e9c89f0af6 0x21325eac5750b02) (w 0x22325ebc8550af6 0x22b25ecc8a50af6 0x23825edc8a50aea 0x14a25eec5630aea)))))) (q (q (q (q (q (w 0x21325efc501087e 0x15ec41d4be18652 0x2e1c0df4be39066 0x6fe0df80b90376) (w 0xca4159872d1271 0x279e4f385fa8e5b 0x51c39e4b8791f2 0x82c2ab4be58296)) (q (w 0xb025f4c5bb17cf 0x16ac30a4beb93be 0x118422f8a5697db 0x183c48f8a9a88c3) (w 0x25ac4f682c2923f 0x2b7456049ed938e 0x2b06094864094af 0x2b76213842d0789))) (q (q (w 0xd425f7c4dd0a25 0x256c2894bf18542 0x2fd615d82d897e7 0x15e446c4bf78252) (w 0x144a5fdc58317f3 0x2fba5fec4a709b6 0x49c0b14bff894e 0x24142374c0181d2)) (q (w 0x1c34385896b127a 0x140c3d94c038a26 0x11bc2f782d8980b 0x19a4333896b122a) (w 0x2d2603c12f02c6 0xe3448840b587f2 0x39607286449813 0x23c400780150e2d)))) (q (q (q (w 0x2a404780d69817 0x303e2168518981b 0x1ac608c12d02cd 0x2b060998ac09827) (w 0x1c5a60ac07b02cd 0x4bc16c4c1782a6 0x306e33f81ba9833 0x1ae4497c93d125d)) (q (w 0x146260ec7150e16 0x164c3054c1f8962 0x18045c44c218b1a 0x1822612c8a51847) (w 0x18143064c278b26 0x2ab60a98aac9853 0x30ae13982750c29 0x30b61ac835508d9))) (q (q (w 0x1b92617c63f0d39 0x122a618c4370d26 0x9c416e4c338722 0x16346134c3584e6) (w 0x1cc07b8168984f 0x30e63378748986f 0x179a350c6410d41 0xf0421b4c3b8b76)) (q (w 0x163c30943c18786 0xe442aa43c38b26 0x184a61fc5bb187b 0x31062728517080e) (w 0xd2a621c5a30c15 0x10c1ae4c45864a 0x3126191834a988f 0x3c00c80150e09))))) (q (q (q (q (w 0x313612c860e9897 0x189c31585bb0c71 0x31463368162989f 0xdea629c5bb0ab9) (w 0x7646234c5587f2 0x315e196834e988f 0x29c21b865b0dd1 0x4bc16d46e987c2)) (q (w 0x316e2e0862298b3 0x240a62ec01906bd 0x169262fc3db07be 0x16e2630c6950e52) (w 0x30043564c638e5e 0x19bc6248c371826 0x319614c82930d92 0x30a462f84051351))) (q (q (w 0x1d6428c851317fe 0xa4c63286f30e2a 0x234c632c4b10532 0x17dc45288730fea) (w 0x1b241a84c678afa 0x12c4634c5130e2a 0x31b62dd855498d7 0x319c6368bc511b5)) (q (w 0x15c446883911746 0x59a633c57d0eda 0x16ec2ab4c6f8e1e 0xa4c14c869898e3) (w 0x16fc107855698e7 0x31d62be88b4841f 0x543904c6798ce 0x31de45d8019001e)))) (q (q (q (w 0x31e635f893d0c2d 0x201c2fb8c65115d 0x3122632c88511d6 0x22ba63dcc291476) (w 0x2fcc4c84c7d8bee 0x30fc27488f697e7 0x31946358c7c98ff 0x22742b388e318fe)) (q (w 0x23cc45f88d90afe 0x1242632cc6717f6 0x31ae1c98c6782a6 0x1ecc222836f076d) (w 0x122c248850300aa 0xd2a63ec3931812 0x31e41a54c7f8d92 0x19ac361834a98f3))) (q (q (w 0x320e55281689903 0x24ba37cc6f9069d 0xe441de492f922a 0x321e51e8a82990b) (w 0xba2632c5f518c9 0x2bcc3604c898686 0x4945984c8b8696 0x300461b8640991b)) (q (w 0x15fc42a4c139826 0x324600a8c46991f 0x18b4649c5bb0c45 0x2a1625b8a84992b) (w 0x1a52508ca110695 0x157226dc4e509b6 0x302a64bc5bd141a 0x2bf2605c8f10032))))))))) (q (q (q (q (q (q (q (q (w 0x104c22b4aed95da 0x3266335815e95fb 0x146264dc4b10a25 0x12dc2894c9d885e) (w 0x32863878516993f 0x31761c6839318b9 0x23a400c80150e31 0x1afc48a82d89947)) (q (w 0x329e1a585ed194b 0xefa087c10f06bd 0x32ae2238ca986e2 0x167c656caef06a1) (w 0x32c61c8848c995f 0xeea659c0830779 0x24ba65ac9c506f6 0xa24109492f8656))) (q (q (w 0x2c2a65bc55b0aaa 0x23c6554b0b8cd6 0x20c22983bc811f 0xef401b83b49957) (w 0x32ee1bd83b49973 0x25b6289896d08dd 0x189c311828d0b91 0x32fe4bd8512997b)) (q (w 0x27ec1a74cc18966 0xdec1db49fb8c02 0x331621085149987 0x2aaa663c6010c25) (w 0xcc437c4cc98b82 0x159c45b4ccb89d2 0x256e4ad88fc999b 0x333e40f82f110a9)))) (q (q (q (w 0x11b2668c29518ad 0x269c289453d8a7a 0x33564d3851899a7 0x30b44334cd78842) (w 0x336e19482d899b3 0x1b443944cdd825e 0x240a66fc5a506da 0x24744b585a106d2)) (q (w 0x30be61782a49207 0x338619381ff05ad 0x1914560820105b5 0x8d2671c6990d2e) (w 0xcf41744ce58522 0xa6c1a84ce7840a 0x33ae273851699d3 0x144a676c5030915))) (q (q (w 0x1d042fd4cef836e 0x2c92679c96b19e3 0x5642ab4b25825e 0xe7267ac6110aaa) (w 0x33de03184190912 0x134267cc0df032d 0x1d1a268c4d50796 0x10e429844d592f6)) (q (w 0x33f6370875e99f7 0x2e2267fc5c90c49 0x340e3af8d01923a 0xd061a0824b0689) (w 0x1c0a1a2c4190741 0x45c0c04d05810e 0x135c23f4d078126 0x29c43b186149a13))))) (q (q (q (q (w 0x343602c839e9a17 0x343e247849109fa 0x2e7a688c08b08b1 0x15c0be4b9f80ae) (w 0x17ac2404d1385da 0x144c4ac84809a2b 0x135626a851692b3 0x345e40f8575104d)) (q (w 0x296e3008a5b0ebd 0x25ac5db85eb153d 0x346625885130e1a 0x44468dc08b0301) (w 0x347e0a784909a3b 0x29a690c62d0bfd 0x138c4ac465b8cb6 0x349620c839e9a47))) (q (q (w 0x2402693c491091e 0x15bc4104d298286 0x1540c04d2b902e 0x17ac4ac4d2d82f6) (w 0xdb2698ca9f1a5f 0x183a699c63b0d9a 0x4443814a899512 0xb542ab4d35820a)) (q (w 0x138c28b4d378aaa 0x846108855a9a73 0x144a69dc5f31031 0xe441da4a6b94d6) (w 0x34fe37686269a7b 0x25026a0c44f0bd1 0x25626a1c6010976 0x351625484d908c6)))) (q (q (q (w 0x247e25a859d123d 0x1852626cc4d06a1 0x14c26a3c60112a6 0x12642374d49889e) (w 0x75416b4499892e 0x4dc2414d4b83a6 0xeac03c87749a9b 0xd541ab842108aa)) (q (w 0x353e5ca85fa8757 0xd541ac80f913d1 0x17ec48a873e93d3 0x354e15982d91aa3) (w 0x204c6aac57f10e5 0x354c4428d578606 0x188a6acc8630652 0x16ac44488810c5a))) (q (q (w 0x6ec2a884e90ada 0x204c38e867d03fa 0xb6418186b50d6e 0xd6c1ab832902aa) (w 0xb0a35ac849024a 0x60c35a4d5b8566 0xe4443b848f01be 0x212415984a10916)) (q (w 0x357662886aa8d6b 0x357e2508155091d 0x356624781251ab1 0x222435886010dc1) (w 0x21bc296862f05b2 0x5bc1948d590d6a 0xd6424781251abe 0xacc24f84a106b6)))))) (q (q (q (q (q (w 0x128424780df1092 0x128406f848e8d6b 0x1ad441783011abe 0x35566aa88628d6b) (w 0x5526acc4bb1669 0x128424780df02ba 0x358664388889abf 0x189c6b04d638c5e)) (q (w 0x64418983291ac6 0x358625081990976 0x14ac045863308b1 0x70c0c08a450a5a) (w 0xf3c6b087bb0222 0x17cc43384a10796 0xe444314d63893e 0x25ac2364d6590ee))) (q (q (w 0x19fc19c81ba9acf 0x35a648d84e90eca 0x12840c1848f024a 0x37c0aa4d6b9092) (w 0x357c6b187969adb 0x21bc24780df06a6 0x1ad425088491ad6 0x15dc2b08d649abf)) (q (w 0x17fc316888110e6 0x222435a84a10916 0x19bc0b146b59abe 0x358e2bb88729abf) (w 0x58a6b2c4b11859 0x17cc4334d6b81e2 0x20bc0b180f91adf 0x353437f866f0bea)))) (q (q (q (w 0x21ac09b835906ae 0x138419589309ae3 0xd641ab89449ae7 0x25ac6b28d6e9aeb) (w 0xd641ab89450dee 0x35de42486b510d6 0x359437589131289 0x18524a2c35906ae)) (q (w 0x1d3c1a48abd957a 0x1b8439a86c10ebe 0x18041ad83590566 0x34440c04d798656) (w 0x1eea683cd070a56 0xc0468381c31752 0x22244408d79105e 0x1cb2683c62f0c66))) (q (q (w 0x12844fc87bb01fa 0x35843dd4d11893e 0x14b26b0c5f310ce 0x35840e181111a0e) (w 0x17d44178d1106a6 0x17cc4338d7710de 0xf3c4248d710f2e 0x21ac24f84a10796)) (q (w 0x13d44a146b58d6a 0xd641ab81431782 0xd641ab8d4c9287 0x121c60d86fe9a0f) (w 0x30b625d8c2c9837 0x348a688ccf31ac9 0x1cfc2fd4d618286 0x113c2944d718e6a))))) (q (q (q (q (w 0x4741b984789aef 0x35f62bd88729af7 0x218a297c4550a5d 0x113c4314d7f8af6) (w 0xcac39a8a329b03 0x14a431888890c02 0x28ce159835b06b2 0x22146c1cb871091)) (q (w 0x321a35ac6b51b0b 0xca46a94d878976 0x1cfc4898d749b13 0x120a6bac86b0bf6) (w 0xe3c2aa4d8b9a9e 0x1d242fd4d8d8b8a 0x36462fb882e9b1f 0xd6415987351515))) (q (q (w 0x2c44944a8b86b6 0x364e0e181928163 0x365627e84390a55 0x306e1ac83571835) (w 0x365e1ac83570905 0x36662e085010c51 0x366e00c800f06a5 0x12946434d9d887e)) (q (w 0x2e2c1614d9f8656 0x17ec6b387409717 0x368e07e82c29b43 0x36726d2c09d02f9) (w 0x26244314d9d8892 0x32e465d4da790ee 0x36a635c8cdc9977 0xeac6c04dab8e92)))) (q (q (q (w 0xacc6d585fa8757 0x24ac0b14d81905e 0x123c20c84909b57 0x36ae6d584829b5b) (w 0x144a6d7c0f91249 0xca40978db1983a 0x1cd435182c29b67 0x30661598c189b6b)) (q (w 0xd541ac80fd1715 0x36e61cb89109b6f 0x360c6ddc5f31109 0x36fe282848e9b7b) (w 0x3594375893d1235 0x22226dfcdbf1112 0x60c4248c091ad2 0x246c4444d69824a))) (q (q (w 0x18aa6e1c9111b83 0x37c35a81970626 0x370c67b841b1b82 0x35a46b286eb127a) (w 0x219c43788491b7e 0x32941a54d699b7a 0xacc6e0c3291b7f 0x37162b588809b87)) (q (w 0x218a6b4cd6910d5 0x172428c84311866 0x189c315862d1102 0x123a6e3c24b0626) (w 0x246c4448dc719f2 0x1bac49e886b0962 0x21bc6b2896b0e1a 0x2a4c6b2491b90ce))))))) (q (q (q (q (q (q (w 0x219c48d84d710de 0x2a4e14f834e9237 0x246a6e3c3911389 0x221435a88491ad2) (w 0x204a48dcdbd1b06 0xc0c4398d698ace 0x18b464a85ff10ee 0x219c4a2891a9b93)) (q (w 0x246e424886f1b7a 0x189a4a2c87d1b39 0x70c0ca8d9d8626 0x28ca6dec9450a62) (w 0x2a2c44084a5128a 0x20ba519c6011af2 0x28ce5198dcb8bea 0xc0c43985791025))) (q (q (w 0x18bc6de85ff1102 0x24e2519ca331112 0x21ac19481431412 0x135c1ac835709fe) (w 0x180467e88fe9b7b 0x135c6de888919fb 0x36f6159835b06b2 0x360c4428a331235)) (q (w 0x20ba35ac8490d6a 0x212435a85f51b7a 0x1ad66c188851236 0x28ce19c84f51835) (w 0x306260dc32b0c29 0x1b8c35c8c198672 0x18041ad83590566 0xacc2f84dcd9b96)))) (q (q (q (w 0x17c6300835b06b2 0x360c4428dcd1091 0x1d126e6c6b50f2e 0x25746834dcf9ada) (w 0x219c07c8dcf10d6 0x21241aa83590be6 0x373444486b50f2e 0x20bc6c188851236)) (q (w 0x1ad66c188850bea 0x246e2458063091d 0x1ada4aec651121d 0x19f619481bb0cfa) (w 0x33726e6c56710e5 0x135c159812f0cfa 0x68c091467d9b96 0x2142f9817d02fe))) (q (q (w 0x1e5c0a685f50606 0x60c6e688130cfa 0x212448d80090022 0x161443141a38d6a) (w 0x373603084908cfb 0xe646e7c55b0732 0x68e35a81a310ee 0xcfa6e8c1c30a59)) (q (w 0x367431186270b8e 0xca40dd4d9d8c5e 0x50c24386ff0cfe 0x60c1ac835709ae) (w 0x21ac4248d9d1ba7 0x166c3274d9d8346 0x219c4398d650962 0x375e4378dd58be6))))) (q (q (q (q (w 0x325664a88811b3a 0x219c37e89551ac9 0x135c37ec3570be6 0x21ac6ce886f192a) (w 0x16ac2ae49558346 0x22046bc8dca992b 0x17cc5cf8cb49b3b 0x251a6ecc009072a)) (q (w 0x20bc43385f114e2 0x255444485f50be6 0x68c435884906ae 0xacc19582d88be3) (w 0xd6407c847092ab 0x18cc6e24ddb86aa 0x377e6ed8dca9bbb 0x526f0c4d70a51))) (q (q (w 0x14cc25084150892 0x244c4a34de38a5a 0xd5c2338cd90dd6 0x379603c816699b3) (w 0x336443384c90325 0x21bc00884a5093e 0x92c1898cfe99b3 0x128420a81970a16)) (q (w 0x4429685331bc6 0x250c3138888832f 0x70c25081910626 0xeac6e24cff9b26) (w 0x1bec36b8dd30a52 0x65c67f87971a9a 0x21f41ab8ddd19b2 0x21dc437801106b2)))) (q (q (q (w 0x28cc444419790d6 0x14a421c844f197a 0x218c43781831ba6 0xeae4358143032e) (w 0x212c36bc9431111 0x69400a84390a62 0xeac24f81930996 0x218c437801110fa)) (q (w 0x1b5a0c9c86b032e 0x21bc43581930c5e 0x17c442481a30d6a 0x341c6e487968327) (w 0x135c6b286eb1226 0x65e2f986fd10ce 0x2c320d2c1fd14a9 0x121c37f86b903fa))) (q (q (w 0x50c1ab835909c6 0xbfc4f7882e8757 0x1ae41d588130bfe 0x50c27184870dfe) (w 0x68c435835906ae 0x64c2f888771092 0x18b45bf88888757 0x18b44448a65149a)) (q (w 0x22022f8c35906ae 0x64c1d585f11baa 0x361442481a310d6 0xd641598d708327) (w 0x8342ad41a386b6 0x1b822f8c3950757 0xe641d546b58566 0x1bf6221852a8757)))))) (q (q (q (q (q (w 0x25124a1cd7d10c5 0x1d1c2fd4945802a 0x293649e88fe9467 0x33660a4810701c1) (w 0x204a67fc4ff0a51 0x546cd4d078afa 0x279e4f383509ae3 0x251621f887d1289)) (q (w 0x13f46b8c87d1ae1 0xca45e14d7d89f2 0x105420b86289b0b 0x2a2e3008a8a9b27) (w 0x132c6cdcdb70f75 0x2741de4dc5894a 0x50c50488689b93 0x15761c8855c90d3))) (q (q (w 0x18bc3198d9d1111 0x22246bc88809413 0x219a6cec62f0c66 0x14a26e2c4c71b8a) (w 0xacc6ce8dc51b7a 0x372c4248d83110a 0x366a6cecd83110a 0x22226cdc4a50986)) (q (w 0xd5c27d886990d2 0x21a26dec4d706b2 0xd5c6de8d710a02 0x35f443584d706b2) (w 0x2a2c44448699b96 0x219c07c8b8a9b8b 0xd541ac87970be6 0xacc2528d83110a)))) (q (q (q (w 0x219a5c5c849105e 0x70c3dd85f31b6e 0x12946c188851716 0x17d4424882f0566) (w 0x367443485290a62 0x28244248d83110a 0x21a66c188851092 0x251421c867d1101)) (q (w 0xacc6cd467d9ae2 0x17cc251882f10ce 0x212433e85f51717 0x21a46c188850326) (w 0x35c427d86d68cfb 0x19f46be841510d6 0x20ba33ec8691092 0x21ac2ff82ff1b7a))) (q (q (w 0x2e2a36bcd7d0a3a 0x21a436b819305fe 0x204c4248d83110a 0x360c44285ff0cfa) (w 0x360c44288491412 0x1b5e6b188628cfb 0x251421c8a099102 0x19f6434867d1ae2)) (q (w 0x19f422484431411 0x21a66eb867d90d2 0x25161c88dcf196d 0x35a2504c62d1b89) (w 0x26bc3cb4b8b8606 0x222461f88771716 0x28242ff88731516 0x20bc33e886f0962))))) (q (q (q (q (w 0x21a444088490bea 0x138467e4a8b9ade 0x19f4437835b06b2 0x22225c5c8490566) (w 0x21bc4248b8b032e 0x21ac43488810cfa 0x35ba0cbcdcb1516 0x17d44178a090962)) (q (w 0x220433e886f1092 0x355c2ff4a0990d2 0x28260cb88631412 0x35a545c1971aa9) (w 0x5a25c5c44d015a 0x377c379866f01f2 0x28243cb85f310ce 0x7dc5924cfd9b96))) (q (q (w 0x20bc56c81dd0462 0x1e43ba82ab0bea 0x1ae43288cfd00ce 0x17cc4338ddf0de6) (w 0x28243cb8a8b1026 0x21a4440819710c6 0x344443741979092 0x1dd60cb88850cfa)) (q (w 0x2212434c43b0bcd 0x1f746174a098bf6 0x158c10147dd90f6 0x1dd42fb886690f7) (w 0x22144248d810eeb 0x15d44424a8b832e 0x33f604e8d06985f 0xd4a6aac38f0779)))) (q (q (q (w 0xd4a6abc14d0292 0x355c24880e10726 0x64e54587970326 0x358e0cb85631109) (w 0x135c315831f0695 0x16ec2fd87490d92 0x15d44408d6310ee 0x22140d186011112)) (q (w 0x21bc2898849032e 0x1d1c4bd84a50cfa 0x21cc0cb88850bf6 0x35a604381789ac7) (w 0x144a6b1cd631b21 0xe7c2454d6f89c6 0x358c6d088669ae3 0x22141aa8359094a))) (q (q (w 0xdcc0c94d63832e 0x2d720c9cd6308f2 0x1ae42dd855703ee 0x21dc30087491112) (w 0x15bc0d185fb1102 0x21243ba882f0b02 0xd4a0d1c197110a 0x4246ab8775936a)) (q (w 0x2a2c3cb81930232 0x344443381a310c6 0x65c442867d10de 0x21240cb88851aea) (w 0x65e195886c8327 0x262404e81751641 0x33141df4175829e 0x82c17b82ec8347)))))))) (q (q (q (q (q (q (q (w 0xbb41058d0e8cfb 0xefa424c193029e 0x138c23f4a8b889e 0xd5c2fd873f1226) (w 0x343e4358cc586b2 0x5fa6abc20b0465 0x35d60a58d63810e 0x324a689c14b1a25)) (q (w 0x29dc4444d7d8c62 0x21cc6ea8c2e9b03 0x17fc3168d80985f 0x36061ab85f310ce) (w 0x30bc4408cc5110a 0xbdc6838884985f 0x64c6178cc585f6 0x33140c94c2f90e6))) (q (q (w 0x15ec2b18da6998b 0x204a683c193029e 0x158c2be88770416 0x341c4354d838326) (w 0xbaa6c8c873185e 0x68a6cdc193029e 0x8544b5809d0e1a 0xb546b284b1073e)) (q (w 0x124426b841915d2 0xa140c9814f091e 0x33146c888851b36 0x219c617886b10e6) (w 0x33140c9814f05da 0x68e617886b10e6 0x68e0d18d911b75 0x15e40ba88491025)))) (q (q (q (w 0x147c440817b02fe 0x123c43985ff0c66 0xbec0a781a310de 0x24f45e041758326) (w 0x18045c4874f1093 0x18bc4408889185f 0x5d443585ff0c66 0x21bc439819305f6)) (q (w 0x2741df41758346 0x204c6b2c44f198b 0x15ec2be888110c6 0x68c43788730aea) (w 0x5f20bac175110a 0x347a0d1c0370082 0xf2c2844d9180b2 0x17cc2ff837b0c3e))) (q (q (w 0x2a84175848f071a 0x366e17d814f0346 0x22144398d8305d9 0x21ca6c1c1930be6) (w 0xbdc44288130afa 0x64c6c18d9d85f6 0x1ef41b989429b07 0x5d43f081931b06)) (q (w 0x366c3ba49439b76 0x5d40c9814f0346 0x3604319886e8eeb 0xba413f89f09b07) (w 0x82c11a89730aae 0x204c431862f013a 0x37542bc857710de 0x64c43985ff0b9e))))) (q (q (q (q (w 0x366c6c188809b37 0xde26c1c8770bfe 0x21ac0a789890346 0x250c0ba88771b06) (w 0x36044354d838326 0x218c319886f0eea 0x360c2b085651102 0x5fa3bac5ff10e6)) (q (w 0x1dd45044d81813a 0x38c238896b0e82 0x360e1488bc29413 0x21cc3ba8d071109) (w 0x341e3ba88851a1e 0x70c4b58c2d0f75 0x10424181810dee 0x53c3de886b006e))) (q (q (w 0xd643f08357024a 0x250c43381750326 0x5f201bcd0710de 0x21cc3ba888519fa) (w 0xd541ac8a09006e 0x21cc6bf894310ce 0x7ca01bc775110a 0x367401b417584d2)) (q (w 0x63407040378326 0x7ce04a8232831b 0xed465c83f706f5 0xf1c21f8cc88eeb) (w 0x24cc16d47bb8c62 0xc7418782e89287 0xc7616782630632 0xb6c19080db0d59)))) (q (q (q (w 0x172a356c2d719c2 0x11746c54a098506 0x106c02c83a0985b 0xf12664c3b5077e) (w 0x17fa67ec3e9092e 0x3fc3234d0785f2 0x12c45794d0f81da 0x5400c87389aff)) (q (w 0x526c5c7a9001e 0x23826cdc4390886 0xb626cec56f0b02 0x244c48a81371266) (w 0x23a40078ca29b4f 0xac3238cfc9947 0xb0430682c30c16 0x1dde3bb82c29b6f))) (q (q (w 0x123250dc6011435 0x9743074dbb829e 0x36f648e89c70582 0x244c16d80530905) (w 0x5143a4873f0d72 0x7440ea82c09b8b 0x1adc53889009b97 0x1f6249cc9390286)) (q (w 0x7540e9814f150e 0x1f5454a8dca950f 0x373e19885f5152b 0xa843b580970fa1) (w 0x277c6e54dd38546 0x375e2fa8dd58faa 0x202c31688031ba6 0xc046ea4ddd9b9e)))))) (q (q (q (q (q (w 0xc0c0be4dd582fa 0x37746ea82a10fa2 0x373c405862d1006 0x17d43ea4dcf81c6) (w 0x377663f87649bab 0x89e3008331044e 0x1fc44058a870fda 0x374c40186330c5a)) (q (w 0x271c6e54a879bae 0xca416e86b11ba7 0x74c17d87d91baf 0x375e0e98dd69bbf) (w 0x12dc30785d70a29 0xa8c3b581c10f62 0x18b43f8880309c6 0x2f041a8880b0c5e))) (q (q (w 0x24f44bd86c10eb2 0x1a8c35589c70ca2 0x1f640a787ed1b96 0x377c54381811bae) (w 0x32fc35545d7824a 0x37523b5cdcb0962 0x175e0718dcf0bae 0x353c24089531209)) (q (w 0x1fd24a9c4f50662 0x82c1744a878ac6 0x32066408162997f 0x2f0a4d5c1531355) (w 0x51c35e4dcf863e 0x158c3fc4dd58296 0x7c40488d571baf 0x201c17887f51baa)))) (q (q (q (w 0x82c6eb4d578bea 0xbc43fa8d5705da 0x21b26abc5f5100e 0x37562fa8807063e) (w 0x30e62fd8c3902d1 0x37561788dd505d5 0x58c519c66d1465 0x201c6ea81251baf)) (q (w 0x38c6ab878d0bea 0x254e09889529bab 0x58c07985f70fd1 0x1ec42fd87490cde) (w 0x4c43fe81cf0632 0x355c3c685f5100e 0x82406f81568f63 0x1bb412982e9062a))) (q (q (w 0x1ec416781ed175a 0x375417887fd039e 0x201c4a9880b08f6 0x339c6ab878d0bea) (w 0x17d440389531016 0x1ec66ab878d05e2 0x9fc35e81f1045d 0x81437a82e902a2)) (q (w 0x8ba673c2f11356 0x54435e81f1063a 0x37543fe81cf05da 0x73e67382f11356) (w 0x73c1058a870ff1 0x17d440387b10fda 0xc7622785e4839f 0x73c3e8857d0fe9))))) (q (q (q (q (w 0x300a0e7c5f5100e 0x263c24046bd89d2 0x1ff603b81688f63 0xb6a4c7c4ff0c4d) (w 0xca46a54a87826e 0x1852673cd511807 0x74c5434d4b94a6 0x13843094a8783aa)) (q (w 0x12c449d4d518c02 0x73c67387d89277 0x14620e7c5f5100e 0x106c1ce4ce78866) (w 0x2140bb4d578aae 0x374c3ea4dd58296 0x372c3ea4dd3839e 0x355c4b94ddf839e))) (q (q (w 0x21a62e088689bc7 0x1d042fd85f3100d 0x33c26f3c7e91ba6 0x16ec67a4de99ba6) (w 0x377e3288dde9bd7 0x1ac26f6cde9100d 0x2d9a601cc031ba6 0x73c3ea81d103aa)) (q (w 0x37a4582880696cf 0x2e22601cc030fb2 0x200c30087350e9e 0x75431786331016) (w 0x175c5b34dd383ae 0x11746e987f10962 0x300c6f38de9100e 0x259c54345d78fea)))) (q (q (q (w 0x73c3ea81d115b2 0x2a1e2eb878d1bce 0x200c2b38deb0ff1 0x1cd4300880b0af2) (w 0x75c0ea8b1d0d46 0x1fe63fa81cf0faa 0x11ba56ccdd30bfd 0x2b643f884b1139e)) (q (w 0x1fd43fc87d105f2 0x3e422e81d103aa 0x175c3c681cf0faa 0x75654387d91bce) (w 0x75440389b91639 0x1f546f385d70f1a 0x82c6f141d5839e 0x1e362578c0e8baf))) (q (q (w 0x5e23fcc9b90581 0x10542994807813a 0x2a1e198834a939f 0x2a5256ccddf0eb1) (w 0x1dac3f84a95839e 0xc7c31384d709fe 0x1fa40ea87ed152a 0x1dae0e787d50be6)) (q (w 0xb8418f82dd0fb1 0x1d142ff8627024a 0x7543f681d309fe 0x1dae316876a83ab) (w 0x1f943f6ca251a81 0x17fc17c87d10afe 0x1f6425885990fe2 0x1d6453f8a830c16))))))) (q (q (q (q (q (q (w 0x271c32889150d82 0x1fa40e98dcb0d46 0x73c3ea87f50be6 0x74e3b5880b0c02) (w 0x1fc42588ad90c19 0x202c30081d30c66 0x74e2f987e90ed6 0x1dae30087590c19)) (q (w 0x7523e8c37d0775 0x18043f8880b1ba6 0x151430584b108d2 0x7443fa859b0c1e) (w 0x1fa40e9880303ae 0x1c6c35189150be6 0x372c32887590d52 0x14b20e7c1cf0faa))) (q (q (w 0x5244c441d189fe 0x71c22a853083a7 0x73e0e78dec83ab 0x75e247861f05d5) (w 0x11a60e284511819 0x1b7a01bc0370f2d 0xd6c29b454586b6 0x14de6ed803686b7)) (q (w 0xda354c63117bd 0x163467e46df93d2 0x1e5e17b8dd48e37 0x349a3eac4b91205) (w 0xf443dd47d98022 0x1f9600488648f77 0x1f923f4c29d195d 0x12e462f47e58112)))) (q (q (q (w 0xeec0208cb48fe3 0x15c42be88d08feb 0x20a404d87869007 0x20a404488869017) (w 0x73c07780e490cb 0x3be00c8c9081cb 0x34ca481cb991a55 0x18c429749e9839e)) (q (w 0x2a564e682c88a5f 0x250e48a89131285 0x24ae0b1892b1201 0x17bc3068a671445) (w 0x1f743504a238bda 0x2a22350c1cf054a 0x299e21887dd8b36 0x75256cc8d51895))) (q (q (w 0x4ac2404b1d89fe 0x5340a4871696cf 0x2f7e2be882a9733 0x300e00880090245) (w 0x43a607c3830905 0x2b5c236410f823e 0x47e48e896b0972 0x73c31d86610201)) (q (w 0x2b5e08b8d1a8203 0x312e0a4810702f5 0x317e27484e31181 0x2f5446b857b1135) (w 0x273e4e7852c9923 0xd22509ca130bf5 0x329619582b3194a 0x184a657c391152d))))) (q (q (q (q (w 0x120267ec60709d6 0xe2a695c13109da 0x2eac3ac46d58daa 0x372e15a890c9a67) (w 0x144a6e9c13102cd 0x289a1eec51707ba 0x73c5884a27839e 0x1e660e787989623)) (q (w 0x1a31dc1cf0c75 0x73c2304007839e 0x191e0e7864688c3 0x1912320c1cf0c81) (w 0x73c34c4645839e 0x6fe0e781be8d33 0x1a5a34dc1cf0d35 0x73c31f4697839e))) (q (q (w 0x8fe0e7823e8c7f 0x26a243fc1cf10fd 0x73c63949a9839e 0x304e0e78c1298e7) (w 0x338a560c1cf1581 0x73c3564ce3839e 0x1dde0e787768d5b 0x343a6dbc1cf1b6d)) (q (w 0x108c4d441cf839e 0x41408888869a1f 0x191434782029bab 0x21542b188568d1f) (w 0x6ec02681bc9bb7 0x377e24e8508809b 0x26a26f1c6450d31 0x2d8a6f3cc310536)))) (q (q (q (w 0x53c33e4de989d2 0x37be07c8a989bdb 0x37c645a81e31035 0x37a61988ddd1bd1) (w 0x37ce13582610bc9 0x37d603f863b0ca9 0x37de0f586450d0d 0x129e26c84a712d9)) (q (w 0x6400780150e75 0x191c1e24df99192 0xcdc6a58a689bf7 0x123a19bc1ff0b6a) (w 0xd411745b582a2 0x3c43e04035846a 0x1aca6ffc0f91bfb 0x12fa388c7110bda))) (q (q (w 0x37da25fc6930e0e 0x1a4e16082c30056 0x104c1cf85bb08b1 0x37de098892a8e0f) (w 0x2afa080c0db0201 0x24744e384bb01fa 0x3806376862a957f 0x380e1b9811908f1)) (q (w 0xdcc23c8033076d 0xacc09b82d89c0b 0x382609884809c0f 0x1552705c1f70aad) (w 0x38362cb855700ca 0xe2e36e86cb0715 0x602365c14f05d9 0x29a2707c17f01ba)))))) (q (q (q (q (q (w 0x18044934e1183fa 0x23f42778b109c27 0x167c4d44e158c2a 0x386631288f09c2f) (w 0x23a270dc1e30591 0x19b46b54e1d8ac2 0x4640c04e1f8d56 0x388e01782c89c43)) (q (w 0x1b52712c1370909 0xdf458d46d58c8e 0x17bc6a64b1b85de 0x4f42404e2785b6) (w 0x2d6e0308b5a9c53 0x38ae0a4810902f9 0x21045348d010d61 0x23542fa88e90c02))) (q (q (w 0x38b622a85e09a03 0x165c69b88c90c66 0x53c0bf4e2f8b2a 0x216c1958bc29c63) (w 0x38d62cb85549c67 0x38bc476857d11a9 0x444082835e9c5f 0x209271bc1c102f2)) (q (w 0x91c15782ad1c5e 0x373c3154e2f849a 0x38ee2cb8be69c73 0x34dc47688f11c66) (w 0x38bc46482910b2e 0x232469b88ed1c72 0x23c2719c2910b2e 0x165c18f832b0c56)))) (q (q (q (w 0x34026c1cd831c73 0x23c40fb8223171e 0x360c4768cf50aae 0x38cc71785971c72) (w 0x360e71d885a9a03 0x3612680ce2f1a02 0xacc52a4d858522 0xcac2fa88410c02)) (q (w 0x7dc6c288ed02b2 0x340426b85970aae 0x340671a8e2f1b06 0x237c6c1c56311a9) (w 0x22aa717cd011b0b 0x25ec2f984d71936 0x188c18f83490d8e 0x38ce14885970c4a))) (q (q (w 0x38d646f856111a9 0x38cc31688e91a02 0x37da719ce2f11da 0x341c19f4df781f2) (w 0x232471cc62f0c4a 0x94412685971c66 0x38e2719ce2f11da 0x38e6128824d0b2e)) (q (w 0xbb271ec5651131 0xbe46444e3f824a 0x243a720c251049a 0xa442fa8841130a) (w 0x23243198e1c9c87 0x39162f988aa9c3b 0x390442d832b1c86 0x38bc4768e3311e2))))) (q (q (q (q (w 0x390e0e7871a9c83 0x182c54182010b66 0x29a430a89910586 0x245449e89c7123a) (w 0xacc1a486bf0d82 0x3222723c6010656 0x32261818251049a 0x21f42fa8e471081)) (q (w 0x216c68088df0522 0x1ea42f988ab1912 0x23c471788ed1c82 0x2641de487d9c66) (w 0x237c2b388d49913 0x21f643e88251a02 0x178422985731131 0x390648d8d709c67))) (q (q (w 0xbba724c1e10581 0xa444df4e4b8686 0xf440a78506937f 0x5e21eac62b07aa) (w 0x852283c4911a1a 0x3732112c057044a 0x1941cf462b80ca 0x38bc2fa88ec9a1b)) (q (w 0x1afc48a8b5c9b9b 0x3734420887d03ee 0x187c1a14e4d944a 0x9440a78b37091e) (w 0x23b4726885b049a 0x1fd471e42519c5e 0x93411288df02fa 0x9441d082230be6)))) (q (q (q (w 0x23541e88d010412 0x23b4726885b10fa 0x38e41ea42259c5e 0x8941728bbd11e2) (w 0x216c43e82910b2e 0x22ec71788ed1c9a 0x38bc47685ff04a2 0x23b2112c87d0446)) (q (w 0x21f41118e2f0bfe 0x22ac5708e1c84a3 0x1ea412888d50be6 0x237c6e68841044a) (w 0x89671788ed1a02 0x18cc4788de91191 0x89412382af0c5a 0x38cc71788ed049a))) (q (q (w 0x209446f85950b2e 0x89412382af055a 0x237a112cd01049a 0x2cac41242478ada) (w 0x8942f188e905f2 0x1892128c5950b2e 0x383410942af867e 0x93612685970aae)) (q (w 0x38621e8ca0f1c0d 0xf562cb831f0656 0x1ea41ea8def1c89 0x210442d82b30606) (w 0x91a1eac25105fe 0x9441ea8825049a 0x165c11285e311d2 0x237a123c5ff0b2a)))))))))) (q (q (q (q (q (w 0xa744d4424d8ac2 0x165c69b8e3484a3 0xf56123862d11d2 0xf561ea8de911e1) (w 0xb0c16c80db0d25 0x2e2410082b31c22 0x1ae43008a7f1576 0x1d7c48e87650ca2)) (q (w 0x29fa2f1c32b1c26 0x38ec2ab885b03ee 0x1d6435c824d0b2e 0x18bc47886011712) (w 0x18cc47485f51082 0x93612383d51192 0x23a412685791049 0xf5446482470c66))) (q (q (w 0x244c607424791aa 0xf5622e846c849b 0xd423d4c0f913d9 0x24cc40a48419906) (w 0x4dc40ac8ff1262 0x78c160487d8656 0x23c66998b889157 0x338a498c05f073d)) (q (w 0x2b0434b4a0f81ce 0x338e2708e249657 0xb5a680c2b50581 0x16cc30942d78572) (w 0xd944f644e589ca 0x36c6f14d3381f2 0x18fc3924dcd8056 0x37be63983508e4b)))) (q (q (q (w 0x10842fd84e309a9 0x1c34f4e079176 0x3836152807500da 0x14aa70cc2790d35) (w 0x7ec3204e1d88a2 0x12a456e4e258d2e 0x191a717c5130a2e 0x182a719c12b026a)) (q (w 0x18044ff4e358c0a 0x38f64fa839e9c73 0xc32722c29d0691 0x12bc28c4e4d856a) (w 0x12c0248e26895f 0xc9434c4e4f826e 0x117408f4e51865e 0x394e2bd88d4823f))) (q (q (w 0xc7272ac24711da 0x232411285950b2e 0x23a42ba88d4863b 0x23b472a8899063a) (w 0x198c081431d848e 0x24cc40046638d2e 0x3272464c4e30286 0xc8434b48d5896a)) (q (w 0xd2410d8a68993b 0x395608c817c8437 0x334472bc4291351 0x396e218850e9cb3) (w 0x381a72ec1f50461 0x237c44c85e5187a 0x160c2b8858711d2 0x8942ca8597104a))))) (w 0x89618e824711da 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(26,828759099802173573),(27,548888),(38,1288081174635429895),(46,13825794191),(71,112713431916677),(88,544759511306622050728527675525),(90,887303695062114436),(114,14942159953224739758086),(119,8634058124478226407589),(128,163423802254450953630540414980),(135,7859209291242790887558),(143,1878068120661958733),(172,1121523314164293758),(186,810740302977540228),(196,1279072877815242772),(198,986374640124461203),(201,1491011),(203,8523817015),(209,887310291930628229),(210,314473646016437487651898409001),(217,3800421139085892427805),(223,47522051017484428944849675546773340177),(231,15089819494550180372486),(232,9445881507354093740192),(233,1040449724912705683),(234,9445818456959444263057),(235,9482774990001538523286),(245,10773348923201055662084),(249,7416419872882549883013),(250,98967590576260),(257,10847144907794660253702),(263,132506654793903),(264,127006882062471),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(269,96725502829749450922336293),(270,21475172361),(274,1925288),(275,1040471),(287,1769972931565568044),(291,2040043),(294,15237474523479968129046),(296,2292174755704676234238832587186222),(323,1144045712428351662),(343,9445881514498637349038),(351,27807249431208058754859020),(362,1121523314164293729),(363,1396149973305188390),(390,15385134030717125541914),(396,8633927506343123763357),(398,1925216),(411,4686022490505305563183),(416,17047216310),(418,1035950524204638342),(425,80273342496835),(429,216060880781411),(430,887298196832829572),(431,896305396087570564),(438,11953940561512800755716),(443,112163609419908),(444,116561655931012),(445,116561924366468),(453,2150187984958800258232302042628102),(461,1035945575865450695),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(469,127008022798471),(480,12396716470724299653136),(481,210015244607582),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,391847256133115929),(489,986377388634980484),(490,1531274456680013892),(491,119860593524899),(494,193520556818509),(504,1153054011731583152),(520,124825649582289029129879566),(560,262468981064678267941168398340),(564,8301940153461960220805),(588,1531276106215890964),(589,129661795582611912733114394),(595,3579078225700204462100),(599,1585320400853270605),(607,2150173130585465956269840052797468),(616,123160135106716),(618,207264452165712),(621,122408425186410819356295234),(626,14093884496543895789647),(643,569517405435038579036746072212),(648,1535780805556273232),(663,77077913344508114605703313),(667,186922681524277),(670,12544276918013390397522),(674,224307217989731),(686,1071983719337238694),(722,13429734148748914294828),(724,15906472108),(730,122060220588179),(732,13503521126143398363182),(740,1080995317645164718),(741,1144046262788145326),(742,1035932930072174726),(747,8523359642337515217030),(753,4685981958109397442613),(760,127007083274375),(766,131956428505129),(789,14429773959),(797,1751936540138848260),(798,27808430166937916458303496),(799,1751958533056086060),(800,1787965337157812228),(801,549489737913245716),(802,1823994134176776196),(803,1842008532686258180),(804,109963243749428),(805,229254348840980),(806,14429634655),(807,22885007452),(808,3547445),(809,14429184023),(812,3318029),(813,15089778950056423038980),(814,3481873),(815,3547409),(817,17613974810171790883760327713186004996),(818,3318037),(821,3449113),(822,3514649),(823,3547417),(824,8523579479),(825,3514653),(826,3547421),(827,3383583),(829,250092300902524074245352562710),(830,1040432130579177622),(831,3547423),(833,3219749),(834,3252517),(836,3350821),(838,3252519),(839,252559716987521837668862312452),(841,6247229765881803170348101124898822),(842,14942340130748496445506),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(848,18610368442077862137924355328336510980),(850,139654687866964),(851,136904230830164),(852,1148550411231920335),(854,421967749342159458715783104809592705564676),(855,26389956968468),(857,46732801359901),(858,15385134050509878386741),(860,3547447),(861,124826092304153396034289690),(862,4685909894469320687636),(868,3547457),(869,968375087236694169),(871,2150183033198643116711202311913476),(872,3318085),(873,3252585),(874,252563344724350999821138575364),(875,13422698563),(876,126035018123768025208995866),(877,2271904730338006202848682145497134),(878,14610298737421724516418),(879,66526158282805),(880,1878068121400131634),(881,1945622115810689074),(883,3318097),(884,277323052425788736680382013444),(886,9408893424920318804130),(887,208915397255197),(888,210015244632126),(890,101167352111254),(892,572017632124321840),(894,8302034753246612496544),(896,80273342496875),(897,756685010740740136),(898,80273342496868),(899,631421661064923781390836826246),(900,900800198816596040),(903,2892057),(904,47834460495901),(905,954843394345042004),(907,1143994578694602878),(908,1080944183911415920),(909,15053034108739421585474),(910,3481959),(912,963850593599782998),(914,1643872141999194156),(918,47832447229972),(920,819735405523927094),(922,1860053722890649650),(923,1035908187637710950),(924,684627416702812184),(925,1008886589873487968),(926,810728206269186100),(929,3121529),(930,140202833797270),(933,657604719426961424),(934,47832447230000),(936,8523620437),(937,8892371098750474723463),(941,3137845),(942,109959283540009),(949,28992069724),(950,13422764073),(953,279253416688271382),(954,1067469673879642310),(955,6247244621162274576897000062631940),(966,1585329197751640141),(971,6752269527285920596103),(972,6247244621162274576897001472032774),(980,1878047778421514265),(984,115465033918161135642271766),(985,1117012568181407864),(989,140203907621071),(990,7268841412844082880644),(1000,110514073043015),(1002,229254953082957),(1004,1035946125218201747),(1006,508962289740382288),(1007,176477790707732),(1009,46732801343517),(1010,8523301086746065051783),(1012,7584055341),(1014,11807069261185710563529),(1016,1711554781082427469),(1018,954873635209912456),(1020,66524010659876),(1022,1261030437329993745),(1023,9150409303414520447096),(1024,170430141227058),(1025,15436029993),(1027,7416352313939464470676),(1029,9150490359409638965264),(1034,4685896380920115945494),(1048,69824827285557),(1056,26389956952072),(1060,27717001303),(1061,9408893443614701092999),(1074,74960817064825511073480744),(1076,9445881516149314232496),(1078,991294),(1080,1040505),(1082,7859069664260307075112),(1084,8486403092793753395252),(1085,88860512308629935868928006),(1086,572008835561480217),(1087,983027757818548728225922727940),(1089,14942340133497879494722),(1091,1116972980930379896),(1093,1144024264971296837),(1109,1387164214124494889),(1124,1540401503373287479),(1130,193520556679185),(1144,549501283724673072),(1148,2621495),(1149,12618036870511105556559),(1150,210015244501054),(1151,210015244501047),(1152,1540282755446382614),(1153,126457260343417),(1154,1720444882952806462),(1155,131953475526708),(1156,3468379737509561810952),(1157,1540284404713701401),(1158,1387155418031472665),(1159,1387155418165714969),(1160,140202162643142),(1161,3383639),(1162,3383607),(1163,2547993),(1164,3136225745947647483926),(1165,14899929223),(1166,3416445),(1167,62128917160009),(1168,549498534677430364),(1169,7564052382712138514580),(1170,3210116313280386637844),(1171,14093884496544566927422),(1172,66498963579883003948712076),(1173,3468379745755899019284),(1174,1265563178176757782),(1175,1860056471401062422),(1176,1035941177416278159),(1177,1540282755446104086),(1178,571987391796158472),(1179,1396149973036736534),(1180,3468379745758382317621),(1181,1531277205459083284),(1182,3383679),(1183,3137917),(1184,572024229194334270),(1185,15237433991081509568534),(1186,1040449724912943272),(1187,1540278907021344823),(1188,69824827531319),(1189,1013428127551529110),(1190,1387137825643929625),(1191,1387154318519672857),(1192,1144045712428294318),(1193,69827109249049),(1194,1396185707164639254),(1195,1531271707766267924),(1196,3579091739247999860758),(1197,194072325898302),(1198,1950105371587026969),(1199,833250051756556328),(1200,140204444491960),(1201,3121461),(1202,140754199945385),(1203,2548021),(1204,1153061708514517182),(1205,3416405),(1206,3579091739247865643028),(1207,3448953),(1208,9445818456959444705440),(1209,127006882062505),(1210,1040449724912951465),(1211,127008023060646),(1212,45942944668496099384033304),(1213,3514721),(1214,176478126571600),(1215,176478126587984),(1216,436900846270660656),(1217,2629941),(1218,20737146928),(1219,1724931989905834064),(1220,127008023060630),(1221,3449173),(1222,27808430166961556428062732),(1223,1153061707440644286),(1224,1720444884831944759),(1225,3137857),(1226,123153423327328),(1227,1531271707766267929),(1228,176475173322772),(1229,279252317176627220),(1230,6825997952935096811548),(1231,990909029768831124),(1232,9445818456959310438560),(1233,1387138925356941332),(1234,17047142463),(1235,2891897),(1236,262470492037476332793191841836),(1237,968375087236718727),(1238,136902620020788),(1239,50583239565337),(1240,7933005284632488460420),(1241,101167351906367),(1242,118210990096519),(1243,3088693),(1244,2531449),(1245,544965795038658580),(1246,3449175),(1247,21476401329),(1248,833250047327371304),(1249,6825997952930667626524),(1250,112713432350856),(1251,3416373),(1252,833258850064728118),(1253,238718269719232532),(1254,2793781),(1255,1153045214430617760),(1256,3579060210201847570461),(1257,959379434061930643),(1258,83571004809240),(1259,131951596871704),(1260,1071983718196240553),(1261,131951059410985),(1262,25703202864),(1263,2531376),(1264,102770058244436240212721693),(1265,3514709),(1266,101166412488840),(1267,991280),(1268,247610980104290664207699984388),(1269,544983389372448788),(1270,1878047778421514260),(1271,170430141227061),(1272,1144046262788087982),(1273,9445818464105330745541),(1274,1040432681274646678),(1275,77379886544987041975279776),(1276,999920078253432979),(1277,572019281995743280),(1278,115465033918152339079282710),(1279,14093884496544566927454),(1280,1391646373409341462),(1281,2287643992258964013076),(1282,1279075622433488908),(1283,101166009729078),(1284,1144046262788145329),(1285,9371635123209427206198),(1286,1040445326731427912),(1287,28317776302989068642130713966038496449290116964356),(1288,8188166206),(1289,8188272732),(1290,20737638492),(1291,549489735631142932),(1292,208914793406556),(1293,208915732897821),(1294,959379434061930644),(1295,7416311777694326096017),(1296,7416419872882147139732),(1297,414377898385055764),(1298,2621617),(1299,262466865186185465618499870747),(1300,572007733902327846),(1301,116561655005225),(1302,1121498015665127448),(1303,21475287088),(1304,1391682107537244198),(1305,2302073),(1306,17047216301),(1307,3691421734),(1308,69822679760934),(1309,3121473),(1310,3121214),(1311,7248511038),(1312,21475762193),(1313,828746453202690069),(1314,7416419867934143488133),(1315,833265998702510121),(1316,1080947480230961176),(1317,169330361147412),(1318,227057674731575),(1319,1724930340168548422),(1320,21475876912),(1321,3137847),(1322,38387896201690914952200230),(1323,50583239565332),(1324,9187334333802767368244),(1325,25703735388),(1326,23690428508),(1327,67076719607888),(1328,169328482099236),(1329,102767549807021980660678676),(1330,12618144956902162448454),(1331,508962289740382281),(1332,1396149973036736550),(1333,4686022487209388245054),(1334,114907488927841),(1335,572010485164671031),(1336,3514711),(1337,2810167),(1338,436899747228860438),(1339,572010484829167686),(1340,954855486757961801),(1341,83570467348504),(1342,3579091739247999860806),(1343,1396185707164639270),(1344,12544222866021097578525),(1345,25502408796),(1346,67076719362077),(1347,2621567),(1348,59380138213456),(1349,1085491218744901768),(1350,123709488226502),(1351,2891838),(1352,53332622934078),(1353,175926021529617),(1354,187470289600532),(1355,123709756727494),(1356,34088417640468),(1357,1585329197751697481),(1358,77380144857956366622785709),(1359,67076719624284),(1360,118210789040275),(1361,1153054011731607725),(1362,2629913),(1363,136903559659604),(1364,175929444253737),(1365,9445818464107075600588),(1366,9150553435095270719608),(1367,8188166192),(1368,69822679785510),(1369,810733700538114069),(1370,26297162157928486757777430),(1371,3468402264857574031380),(1372,25502122035),(1373,208915397484589),(1374,115466435870717335912824881),(1375,229253879078941),(1376,14647012062339038109700),(1377,1711554781552222228),(1378,12544240884268099321929),(1379,169880721203220),(1380,75261388078547860724064278),(1381,98967321387060),(1382,549489737779003412),(1383,1080956277062672457),(1384,1261048030589820948),(1385,1261030437330010129),(1386,900819986737045558),(1387,6789217058628868120709),(1388,119860593524836),(1389,21476286526),(1390,123314603042287727034376258),(1391,6641584521856076283929),(1392,53332018634777),(1393,139646433370185),(1394,139654083887177),(1395,105015575691437),(1396,109413756493959),(1397,14021056779272367808532),(1398,16107765801),(1399,21542830172),(1400,25502122067),(1401,229254349103172),(1402,139651399876734),(1403,136901277941812),(1404,153940822007828),(1405,2531609),(1406,8855446076609772716231),(1407,131954818482288),(1408,11363577184513824161817),(1409,572003885611655193),(1410,140754199961753),(1411,98963630399540),(1412,109963243298868),(1413,18858098736),(1414,170430141227046),(1415,1720444882952634419),(1416,314470321470415540720478142508),(1417,3394583760612538630164),(1418,12544222866021097775172),(1419,1265559329550417942),(1420,1153045214564843613),(1421,103370500236976676494098519),(1422,77380661380305078736593041),(1423,193529012559964),(1424,8486470648993630453913),(1425,279249566853939220),(1426,170427993604121),(1427,1261048029516038149),(1428,1396146124611698710),(1429,2150098843603716468584700197396484),(1430,34088551882790),(1431,1540278906014556182),(1432,176473294159880),(1433,328789163828781078),(1434,8523579447),(1435,1157562006184059030),(1436,1261037034399662085),(1437,34088417640484),(1438,3579091736498750930966),(1439,85766806249500),(1440,1711434936194211932),(1441,117661166649385),(1442,139651399532585),(1443,436896997980028950),(1444,235301662793748),(1445,900818889104326697),(1446,810740299487322164),(1447,34155733495849772466618390),(1448,62870046267194771252543621),(1449,117655328178249),(1450,116555816534057),(1451,900819988616355894),(1452,170981641928745),(1453,828754151395762311),(1454,170427993727014),(1455,140754199847065),(1456,11438062289673565954101),(1457,25636626526),(1458,60755274673633356132974724),(1459,12617996332616565071891),(1460,69825498693724),(1461,8523620444),(1462,9445746396615486808224),(1463,1724948482110406726),(1464,436899747228958790),(1465,9187383865151929393300),(1466,21475172369),(1467,819734304602374193),(1468,1400667318371532822),(1469,1540298698834763846),(1470,968375087236669593),(1471,1720444883154165815),(1472,9445818456958974943392),(1473,122060220588185),(1474,9445746396066401747101),(1475,991287),(1476,208915397484645),(1477,72845344589573134576918664),(1478,828750302635278469),(1479,136905372737720),(1480,101167351193623),(1481,15503507527),(1482,3088727),(1483,846777897163235461),(1484,9371914347487110922366),(1485,8855473099851636269140),(1486,1035945576267300947),(1487,15503270023),(1488,9445818464106471563440),(1489,16107118633),(1490,1040432681274491015),(1491,1080963973643952151),(1492,69824827531293),(1493,29058646064),(1494,77077654905422054251839638),(1495,72846082459336082153635976),(1496,572024228724490262),(1497,69824827506710),(1498,1085491218744918152),(1499,1531270608053510173),(1500,1117019159479066665),(1501,508962289404592176),(1502,8523538480),(1503,8892371098750474584199),(1504,25636626519),(1505,8120680496),(1506,8523817008),(1507,140754602934335),(1508,93701196901639459355156502),(1509,67076719624221),(1510,131953475919924),(1511,139654083887225),(1512,131953610137654),(1513,139651399532665),(1514,13422764145),(1515,109963377582134),(1516,116561655308372),(1517,131955623403604),(1518,131956831363173),(1519,1144006672785547365),(1520,109963377180735),(1521,109963243364404),(1522,6752319063033396625460),(1523,130857387352233),(1524,1148550411634270377),(1525,29140413972516),(1526,1720506457818873918),(1527,193520556802139),(1528,21475762217),(1529,4686022487209388245047),(1530,1396149973036482579),(1531,1396149973036507155),(1532,136347495833641),(1533,16643924009),(1534,1585336894333083733),(1535,193520556793941),(1536,153937332346899),(1537,954862087519248519),(1538,77078171589914098054824056),(1539,3394583749619435642900),(1540,140202162643145),(1541,1144034165945630846),(1542,62871559003799854209179781),(1543,12618036865013211799574),(1544,153933305675783),(1545,14647975849154721423385),(1546,1261048030589820950),(1547,76774722469722402436710526),(1548,1396185707164639257),(1549,1720444884832075831),(1550,13023973324872827199510),(1551,193520556744784),(1552,3113067),(1553,208915733028965),(1554,1711484415157084244),(1555,25502244956),(1556,25502122043),(1557,1720444884831576111),(1558,544983389372465174),(1559,69826572492887),(1560,2271892346101135253292025345753104),(1561,127008492937417),(1562,1396146124343336982),(1563,1261054627659587589),(1564,66522131365896),(1565,9445881516150924902576),(1566,130857387614409),(1567,1148550411634532553),(1568,14094897809210108289103),(1569,208915397386285),(1570,21475876923),(1571,108312969494662),(1572,2621499),(1573,7932928713543084351635),(1574,208928684867629),(1575,9408956497308086419646),(1576,235846922059796),(1577,1148550411634393254),(1578,116561454145668),(1579,21475229743),(1580,1396146124410372121),(1581,1153061708514443471),(1582,579421832775745762476176982148),(1583,139652338819167),(1584,2271899778577775274351287710793772),(1585,15053047628335000698926),(1586,815204864639705113),(1587,118210789040263),(1588,53332622934064),(1589,118210990366855),(1590,140203907670214),(1591,194065480204296),(1592,140203907670182),(1593,1819512527466668073),(1594,117655865049129),(1595,981902380337037398),(1596,69827176415294),(1597,753723),(1598,631424382328659081766752018552),(1599,3547198),(1600,34086538362900),(1601,176473294143496),(1602,1040449725382860936),(1603,8523579454),(1604,936859236700463249),(1605,50583239688254),(1606,176481749901320),(1607,100060457517097),(1608,16107765881),(1609,1153061708514517214),(1610,127006881923183),(1611,8892371088852520714312),(1612,1896029188494884872),(1613,193520556818517),(1614,14610298722576773791788),(1615,193520556818461),(1616,154487894032464),(1617,1080983771162443888),(1618,571987392802979862),(1619,67624126308374),(1620,936861435924906117),(1621,1085478024403624071),(1622,7248511024),(1623,1040455223679312073),(1624,1040453574143320214),(1625,936859236700397703),(1626,954873635209805956),(1627,1040440377788924038),(1628,114362699792517),(1629,954877483903688902),(1630,9445881515601102094542),(1631,1040435979876753577),(1632,1932097572764819485),(1633,64080743203954847623741572),(1634,936859236566376601),(1635,210015244632158),(1636,8818579612809165349060),(1637,69826371133488),(1638,1035945568818085929),(1639,833265443577184296),(1640,21475221521),(1641,66526963810396),(1642,66526963794000),(1643,114907086069852),(1644,968373436022988947),(1645,170427993702422),(1646,170427993702425),(1647,277331515718200808123054522372),(1648,1396172513025081391),(1649,103367843486942513972305945),(1650,828755251309903921),(1651,1585320401322975249),(1652,21475205137),(1653,193520556703823),(1654,140202431144134),(1655,1585320401322893335),(1656,3407993),(1657,2793593),(1658,140204444598503),(1659,122608969900183),(1660,119859250946199),(1661,9445746397715132653728),(1662,1720444884026613847),(1663,9445881507354093740240),(1664,169328750534692),(1665,210564664926309),(1666,60754721230774898969837608),(1667,140754199961769),(1668,1540353673946349638),(1669,1544804499364626494),(1670,1035941177416278183),(1671,17614238560735380151456110419145769004),(1672,66526963736643),(1673,828762947018981511),(1674,1540298698834763798),(1675,131952670613544),(1676,436900846606131229),(1677,6789122479188067098757),(1678,6789122481387425898629),(1679,118210789040281),(1680,140204444623032),(1681,436899747228958742),(1682,1035950523265114246),(1683,1035946125218201734),(1684,1540282755446382647),(1685,1540281106178916377),(1686,828750302635262087),(1687,4538335942979625869334),(1688,436900847076171798),(1689,15385039467770274029593),(1690,6198813158030546354216),(1691,136905171460193),(1692,193520556761168),(1693,136900472635432),(1694,1040449725382860996),(1695,77380661348778229930229922),(1696,9445818463006959935664),(1697,572008835427319837),(1698,53332421566486),(1699,69827109437502),(1700,9445818456959444656288),(1701,1400689311288770622),(1702,12617964804669589348377),(1703,2809977),(1704,1720444884026662999),(1705,544969643463712790),(1706,1040445877025054856),(1707,8523359642338588934278),(1708,69824693067805),(1709,169328482099220),(1710,169876224393236),(1711,238045945315348),(1712,436899747228958775),(1713,7416419867933875028103),(1714,8892344063958235553945),(1715,1878051627853299780),(1716,7416311777694326096007),(1717,1261037034668236822),(1718,819740354534367366),(1719,193520556802135),(1720,8486502191234996043910),(1721,12655038445049581330454),(1722,7416419880578728534151),(1723,9445818456959444811977),(1724,572019279579766837),(1725,990909029500035205),(1726,1148550411634614494),(1727,229254684647492),(1728,7416419872882147139734),(1729,15771574375),(1730,15772467321),(1731,69824693125149),(1732,66524144902166),(1733,981897982155882520),(1734,140203236384969),(1735,3539065),(1736,968374535467376775),(1737,1153061706366836926),(1738,8302025743298712903840),(1739,188022327369750),(1740,9445881516150522241214),(1741,8634089656273023344775),(1742,131956831363145),(1743,14832099383),(1744,544986138151632964),(1745,1387155418031472669),(1746,7416419872881677353108),(1747,15237433991081979469849),(1748,238047958810649),(1749,3210102802479491235860),(1750,14430101654),(1751,3210116313280386867225),(1752,38386973864503722618839062),(1753,4685909895569302020121),(1754,4501446951832146821140),(1755,517280375472380627374134697397609155411974),(1756,140203236450511),(1757,999917328065290393),(1758,1878051625705553965),(1759,34088551858198),(1760,3691397142),(1761,3691421718),(1762,13909236889828251287559),(1763,1040449725181534344),(1764,936859236700594329),(1765,1387155418434150425),(1766,2150098843603384418180325745795078),(1767,12818784304),(1768,9445746397716004708505),(1769,153937466564616),(1770,9150292209824074612856),(1771,66522131382292),(1772,136904701452423),(1773,126456051998774),(1774,3137598),(1775,1144037465621504206),(1776,1153045214430625887),(1777,262463237744553761983627837444),(1778,1261048029516054545),(1779,152464114477142015958780081212700852887598),(1780,1040481),(1781,140204444623079),(1782,1040449723704877209),(1783,1819630178432139305),(1784,963862685005815845),(1785,1085498366040055973),(1786,178283314408939000453610389508),(1787,423386199433322521),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1790,7822122094977765023765),(1791,954848886466486293),(1792,77077802704576066511798434),(1793,990909029500002437),(1794,8117526773515532419205),(1796,1540282755446358041),(1797,15973802023),(1798,152458630924802334858062705820768063848457),(1799,828750302635253896),(1800,11437445230550093045801),(1801,1720444884228038718),(1802,7748194942240954458372908090081324),(1803,2292182188181057955849465059819566),(1804,15089936610131060293671),(1805,1387164214124421140),(1806,8302034753246343725201),(1807,1391641423861981206),(1808,7859141725702904152197),(1809,1387146621938204677),(1810,17613609726801645310645872814238875652),(1811,846844681832268992830538719254),(1812,12617996332616565317651),(1813,7933059319581075726472),(1814,9445818464107209957521),(1815,123323420617485105863835714),(1816,7932928714642595979400),(1817,15089828501747556081668),(1818,25502253115),(1819,492749102924242514252317917318),(1820,1720444884228038750),(1821,129208119910569),(1822,510091749819190309001668771974),(1823,101167352037399),(1824,1035949974515990728),(1825,2211017883516157902312198535028742),(1826,175929444253741),(1827,38387195184885916366184496),(1828,1387137825644027909),(1829,9371783759592135377046),(1830,15385134030717125566490),(1831,103374594950219900188172295),(1832,1819524075560099884),(1833,15771574345),(1834,7859141721854412128389),(1835,17614238560735380151424580822902341649),(1836,53171270007002193434237173107114999825),(1837,12987016787982040137801),(1838,54408155911284314405404804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c4768e3b1b09 0x232445d4225844a 0x1cfc48987490d72 0x23b4112885b0bf6) (w 0x1902112c31d048e 0x394c44c431d81fe 0x360c46f8225187a 0x8962cb824711da)) (q (w 0x91e035813502c9 0x13c423f840b198d 0x4d403581668817 0x12ac3018a1280d7) (w 0x165e1b4846c8b2b 0x209601283a513d1 0x102401283a50d9d 0x240424c848302ca))) (q (q (w 0x1174237847107c6 0x12660258166874b 0xed242dc1e70591 0x31cc1a34899889e) (w 0x237e17982ec9177 0x23a61b3837f1bf5 0x23b62c985910e69 0x2682303c6070789)) (q (w 0x12ac36e4d838386 0xcb434b4d858972 0xf8c4f44e078646 0x182271dc46f08e2) (w 0xe144744e538bda 0xec0ba48e986c6 0x397e0ed82e882eb 0x1a1a730c2b70c8d)))) (q (q (q (w 0x4f45fa46d18da2 0x94e1128252827b 0xc624fbc22513ed 0x8945554319844a) (w 0x1bb611286ec9557 0x3a5d6c2251759 0x89400a400f844a 0x661128018802b)) (q (w 0x3172425c2251095 0x89469f4bf5844a 0x34fe1128d9a98bb 0x3802077c22501dd) (w 0xae439a4225844a 0x201463887fa8e6b 0x1cd26cdc1db101a 0x3c39e47358c0a))) (q (q (w 0x398e19386989c03 0x399622184391815 0x3802733c2b31b89 0x1c0a700c019002a) (w 0x1e52734c00f0032 0xb02735c82d01f2 0x16ec5554e6d8bda 0x39c60e18a209cdf)) (q (w 0x39ce3d080f91071 0x2ed273ace6d0c19 0x3e44214e77813a 0x3f43c94e798f56) (w 0x1e8a73dcab30f16 0x1f442414e7d81f2 0x25c0c047d1824a 0x3a060e287709cff))))) (q (q (q (q (w 0x58a741c06902cd 0x44439d4e858262 0xaa41294e87820a 0x35aa744c231054e) (w 0x1a040f54d6b8262 0x3a364bd8c9a9d17 0x1064747c41b0c45 0x180c36c4e918742)) (q (w 0x3a4e09887928db3 0x38ea74ac3611ac9 0x79c1604e3b805e 0x70c0e387689d2f) (w 0x3a6612b83508ed3 0x80a734c0151cd1 0x100c1e2420384ee 0x145c5fe83dd1c66))) (q (q (w 0x9de1ab84e101ee 0x2ff607480f70c8d 0xe9623883650749 0xd2274dc5b10c29) (w 0x7d41174e9d9856 0x70c4034e9f806a 0x39c60898e709d43 0x155a6abcd570ab5)) (q (w 0x3cc3d64ea393e2 0x70c0bd4ea58f9a 0x240413b847e9d4f 0x9de22e8a7112f6) (w 0x20f4754cdeb1085 0x256609289589d57 0x397a756c1311765 0x2dbc5e04eaf8686)))) (q (q (q (w 0x3ac62df855696df 0x1eca759c4c30f65 0x1eca75ac4410896 0x3ade28084fb0996) (w 0x348a75cc4550a65 0x3af62588ebb88ba 0xa8c5dd4ebf8286 0x171e2e38cf49777)) (q (w 0xf1c209837b077d 0x1b243994ec1996a 0x249e49e89268e67 0x2cf2761ce4f02cd) (w 0x3b1626f8427070e 0x7d270bc59d1c2d 0x8d41308d570012 0x132c00c4ec78466))) (q (q (w 0x393c0b24ec98986 0x3b2e4a4885e9c9f 0x11c2766c66f1ba5 0x59a767c165004a) (w 0x2c2e03c82a31616 0x3aca768cc9311c5 0x14043d94eb38996 0x135c6494ed389f6)) (q (w 0xb242a1860a9dab 0x3b5e4e3891d13da 0x193a74ec32f1d39 0x1d62327cbb70976) (w 0x104c1d04d5f9abe 0x1f3a76cc3bb077e 0x38c07e8b730386 0x49450082c29db7)))))) (q (q (q (q (q (w 0x3b762e2839c9403 0xb0a76fc4430f65 0x15143714ee19266 0xbc4f641cf839e) (w 0x3b96574835e9dc7 0x3b0420981a3077d 0x27346d14ee78742 0x85e13e8216939b)) (q (w 0x24e213ec2370466 0x258c30749398652 0x26a2774c4bb1b46 0x1692775c4b90956) (w 0x21a41d047258e4a 0x27364e68bb690d3 0x19047034eed8566 0x3bc615188409ddf))) (q (q (w 0x14ca288c51108dd 0x11142f44ef38892 0x320e641834a9deb 0x362a77bc303171d) (w 0xdf46844ef98996 0x31460988c509df7 0x24ca77ec7751a81 0x244c29482c309ae)) (q (w 0x19a433384a5138e 0x1c1277fc1631626 0x3c060bf8e0f0296 0x251e4a38a731001) (w 0x82c2eb8b9f1d8d 0xca448c45d785f2 0x29ce6f588609233 0x76c1174b9f90ae)))) (q (q (q (w 0xe1c6fd4ec783b2 0xdf464a4dfb8712 0x3c0e151834e992b 0x2ad2782c29d06a1) (w 0x398a55ac2010712 0x38ec1644e638642 0x38ee4e3896b13da 0x24e2783c2f913e9)) (q (w 0x51455a4f0989ae 0x3c2e5c78842956b 0x15dc4794f0d9072 0x1842ad4f0f91b2) (w 0x3c4e2be88c29e23 0x236a78acba31a2d 0x160c6cd4bdf97be 0x15d44614d9b8fa6))) (q (q (w 0x2744f24f179196 0x1e8a78cc7e713cb 0x15f44074f1b8afa 0x156a78fc83b1e3b) (w 0xe3c2ac4ea39d46 0x3c00a87089e43 0x2e544804f238032 0xb225cac1370bf6)) (q (w 0x15a44684f2595f6 0x15041644f2791ae 0x1bdc32889ed1e53 0x1dd42f44f2b8dfe) (w 0x3cbe62886aa9e5b 0x2392798c18f0945 0x1e8a799c8db0ace 0x159c41e4f358ace))))) (q (q (q (q (w 0x3ce64c98b0e9e6f 0x236479dc56711c5 0x3cfe0fb8c949e7b 0x185c30983251621) (w 0x20841c189469e83 0x3d0e2b988e2928f 0x159c7a2c57911c1 0x3d262b388e09e8f)) (q (w 0x235c7a5c56d11a1 0x3d3e2bc87c69e9b 0x20827a3cf471e99 0x3d2446b4f4d8ac2) (w 0x25b622e896c9e93 0x3d4644d856d1129 0x5fa7a9c5791075 0x3d560e08a4517ca))) (q (q (w 0x26a27abc57311c1 0x15ac4104f59856a 0x3d760e185329eb7 0x21027abc5851ead) (w 0x2ee4479484180f6 0x3d7e2b688f29773 0xb024bfc97f06a1 0x24f45874f6183be)) (q (w 0x3ce679c8a98961f 0x26141614f638692 0x3d9e159832b1ecb 0x27d201ec03d0169) (w 0x18c458e40b585e2 0x39c617e8e70963b 0x35227b4c3031b01 0xd642304f6b8c66)))) (q (q (q (w 0x34ae2318d2a88c3 0x4024f4c35513d1 0xd5c36a4101806e 0x20961ab88248dab) (w 0x1b3a511c4bb1445 0xd5c1c5435586aa 0x1b3e1ab88e88717 0x37ea474c58d1c2d)) (q (w 0x4bc48c4dfb86ae 0x129e23184a69233 0x20923e8c1710fa1 0x4dc58948258096) (w 0x3db62bf87a29c2f 0x1e8a7b7c1c10301 0x15844724f718aca 0x21542b0885c9ee7))) (q (q (w 0x3dde2b0889a9eeb 0xbe43ca4f79912a 0x1e40b44f7b8606 0x3dfe1b589ec9efb) (w 0x3e062218439001d 0x234279ccf390695 0x19c1dc4f838afe 0x348a7c3c1671f0b)) (q (w 0x25f47814f89824a 0x3cc3da497d886a 0x3f43dc4f8b8f22 0x4c45d84f8d905a) (w 0x3e3e6d386be9763 0x2454489866b1d85 0x236a761c6bf0d86 0x15944614f919ee6))))))) (q (q (q (q (q (q (w 0x3e562b288d69f27 0x3e5e3d280f30f91 0x3e6614e82970d35 0x20827cdc76d102d) (w 0x200c7cec81f0ac6 0x3c6e78d87909f3f 0x9de27083c304ed 0x1db47cd857b103d)) (q (w 0x34a66a78d289f37 0x3e86411858311cd 0x11c27d1c0f902c5 0x158c4724fa59e52) (w 0x158c41e4fa791b6 0x26544624fa99076 0x244c5c98a64932b 0x2c6626b8b189727))) (q (q (w 0x3eae3d185630f49 0x1fea7d6c5630f8d 0x22527d7c7f70ac6 0x23427d8c57b0ac6) (w 0x3ece7d888930ade 0x3ed60ed8c711019 0x3c9a7dbc35f0aa9 0x1bb41744bdd97ba)) (q (w 0x1f1c2ba87ca9e4f 0x3c9e1058f269f73 0x20f27ddc5750fed 0x300a7dec8430ad2) (w 0x4944aa4fbf8386 0x1eac04e889a9f83 0x226c2b488949f87 0x3f1e1988f389f8b)))) (q (q (q (w 0x24b27e4c5f30e25 0x23da496ce850262 0x15fc4614fcb8d4a 0x3f3e3348e849f9b) (w 0x3f463d1857f0f35 0xadc0958d5d0589 0xb240f487768257 0x1c3c0b142c590b6)) (q (w 0x357632c86988e1f 0xbb27e9c03f08f1 0x9fc1294fd583b6 0x3f5e2f9884e84ff) (w 0x15627ecc29d1ca1 0x184c18f85ab1636 0x13845c985eb120a 0xd42482c93d1226))) (q (q (w 0x241258dc34b1fb2 0xad416149058416 0x121464a87b09727 0xefa64ac913127a) (w 0x3cfc3d84fd988a2 0x221a3d8cce31286 0x3a641644943821a 0x244c49e87b099c7)) (q (w 0xf423d8c4e1026e 0x1ae440043d18652 0x20062fd82b30e92 0x51416d80530909) (w 0x3a662f9879c80a7 0x11fa79fc57f11b1 0x24227edc35706b2 0x22727eec06d070a))))) (q (q (q (q (w 0x4d47ee4fdf8b0a 0xd5c1ac8a649fbb 0x299659f87be86b3 0x27f210fc1df043d) (w 0xcac4aa8d7314a6 0xc9463949fd89c2 0x22b259fc3510696 0x27e400c4d738b02)) (q (w 0x3f8e1598cdc9fc3 0x3f96177861d0aad 0x40a650cca102cd 0x3f9e01b863b0cc2) (w 0x3fa6320814110fd 0x1dba714c4651c51 0x27d27f5c2a10546 0x527f6c2f7028e))) (q (q (w 0x318a7f7c3ed082e 0x26144554c638d36 0x3fc615988aa930b 0x24b433489c7129d) (w 0x356a496c0f11ad6 0x234a57dc16315f6 0x10641ce4ff38ac6 0x271c4898ee09feb)) (q (w 0x3b860b186690cce 0x232648a89131191 0x3fde3c380791139 0x5a2573c24115cd) (w 0x3fe60788f259e4a 0x374a7fdcdeb0ff5 0xf40684ffd80f6 0x2bee09b8afa807b)))) (q (q (q (w 0x3ffe3d1857b0f35 0x3f12800c0791ba5 0x3740904d9d9b3a 0x3fe60f18ff89f8b) (w 0x205a7a8cf571ea1 0x3d467a888271eb6 0x3d5e21584230789 0x20527adc293069d)) (q (w 0x35ba40ac3390286 0x3d6a801c8c90e16 0xdbc6fc432f865e 0x401e464870aa00b) (w 0xeda714ce291fcd 0x2641df50098132 0x21fc09d8fe8a017 0x3fa60398e3290ff))) (q (q (w 0x23ba806c0731671 0xa641a843c38786 0x184c13d85b8a01f 0x1204028838a84f7) (w 0x45423c45b988fe 0xdf423e8f86a023 0x11e43de817c88fb 0x404e190823e9f0f)) (q (w 0x191a21ec43d1aa9 0x13526aac0f501ce 0x1f1a26ac5fb0842 0x15bc44f50158af6) (w 0x15bc419501791ca 0x15bc3cd5019907a 0x1641da501b8f4a 0x50c497501d877e)))))) (q (q (q (q (q (w 0x1114007501f89ea 0x3d432250218876 0x4d41c48484a047 0x2d9e2328b66a04b) (w 0xe7270ec1c51c39 0x409e2aa855700ca 0x3960728b270c89 0x2c9e10582f105d1)) (q (w 0x40a63fb857b0fcd 0x1a72815c0db1fcd 0x2362816c2a50c7e 0x401c69c502f8aca) (w 0xd444c188aaa00f 0x205627a88149307 0x217a818cfdf11e5 0x7a4160474d8e9a))) (q (q (w 0x4f416c81450d1e 0xacc35c865114d2 0x7a60a78988828b 0x3e842c08975112d) (w 0x161c44b4fa191ce 0x16ec5f48c3d1046 0x18842ac4fa19f42 0xb8431350338926)) (q (w 0x40de27f85ff206b 0x26244738577112d 0x40e647788d31bd6 0x40ee2f98ae11151) (w 0x225c6f5857711cd 0xbe42bc8822a07b 0x30f430d848aa07f 0x4084473903f0bfe)))) (q (q (q (w 0x40f41c88cb919da 0x5440a9870111a6 0x40e647788592072 0x22e281ec5f5107d) (w 0x3e844755039a072 0x22e447788dd2072 0x13fc6194fa190b2 0x39560498e54a073)) (q (w 0x18bc27f90350e89 0x40fe7f98fa0a06b 0x41063a0891d0c15 0x12c450950438bf6) (w 0x231c81d903ca08b 0x23bc81f88eb12c2 0x40fe2f988a8a07b 0x40ee17a903b107d))) (q (q (w 0x40f481d8ff311d5 0x3e863d38fa110b2 0x163481a904311d5 0x3e8446388590b26) (w 0x23bc45c87a7207a 0x40d60a787449f43 0x40ee2c9858d2085 0x248281ec4b1207d)) (q (w 0x40f42c9858d09ae 0x53c81d88eb091e 0x23bc7d09035118e 0x1d527d0c8b910b2) (w 0x4940b2496f92de 0x40f61988a10a077 0x3e867d085930b1a 0x145281fca4b08dd))))) (q (q (q (q (w 0x7e4712504389ce 0x36142568fe69c4b 0x411e01b86410dba 0x194449e87591579) (w 0xacc1618f670d46 0x13c3474abd8c02 0x260e1508982a093 0xbba1f5c3eb014d)) (q (w 0x286c451504b829e 0xd3415188ad1dee 0x229250dc6bf0e9e 0x413e453904d8aca) (w 0x214389888d1fda 0x22327f6c091013a 0x2232827c67d209e 0x24fc61250518aee))) (q (q (w 0x29c41d250539782 0xe9622e866d13c6 0x22d22edc7330bb5 0x246c1cf47338aea) (w 0x223c2bd88b4a0ab 0x17bc15b8e3aa0af 0x29e6ae80a69c77 0xbba6aec8f910c1)) (q (w 0xe34245505980ca 0x13f467d505b89fa 0xd745fa889899f7 0x5400c800f1946) (w 0x31be03d8c6ea0bb 0x417e0a9815106b9 0x41862cf859b0d25 0x18c46368ff50c51)))) (q (q (q (w 0x59c01081628c53 0x19ac5fb86471feb 0x418e35f86c3122a 0x3134832cc290d2d) (w 0x31b40328c70a0cf 0x41ae25483c4a0d3 0x11bc023802508c1 0x11860b1816908ea)) (q (w 0x41b614a82971861 0x122a837c15101c1 0x1b04543507186be 0x185283acd3320e7) (w 0x78c160875b8eb6 0x1cc438182b30656 0x41d439c82fb0606 0x16ac300873d0e12))) (q (q (w 0x17d438287130722 0x2e3c2f9855b0aae 0xcac30088f0a0ef 0x187465f881891e3) (w 0x22942ff8cf50af2 0xbec4588deb115a 0x175e2fa85d6a0f3 0xbb283dcde920f1)) (q (w 0x228283ec49105aa 0x15e482988191bda 0x228a83cd079114a 0x41e44568b8f20f6) (w 0xbec690507985f6 0x41fe11388b0a0f7 0x41ee0a788a120f6 0x2d6a840cde91161)))))))) (q (q (q (q (q (q (q (w 0xa1410a8d131f7e 0xbec77b82eb05da 0x17fc316908096b7 0x41ec5ad88a305f6) (w 0x1fd25adc5f520f2 0xbb482782091dce 0x17fc59b861f091e 0xbec7f6817d20f2)) (q (w 0x286a773cde91162 0x2e6c1988615127a 0x286e5ad90790c02 0x286c5cdc9611161) (w 0x70c0e387c10ef6 0x3fb40bf8ee71146 0x15b440c4a1b85f6 0x229c5ad88ad1436))) (q (q (w 0x29144464a1ba0f2 0x12042f5860a9dcf 0xc8c48e891311d2 0x2604386870b065a) (w 0x138c15184350a2e 0x34bc5e549819a8a 0x1dec0e087c1096e 0x138c09288671302)) (q (w 0x3b9c6fd8b4e9303 0x2f2c54f87c1096a 0x7445485eb08ca 0x3b9a232cd4509c6) (w 0x1c2c3e08d390862 0x12046918913096e 0x2d3a232c4e308ca 0x26042324b4f8706)))) (q (q (q (w 0x229c17d81251d8a 0x22845ad88ad20f2 0x51c0a58713029e 0x414c5cd44659436) (w 0x27ee15089fa9303 0x228a5cdd0511149 0x53c45084651302 0xbec5ad88ad1436)) (q (w 0x260606e815688cb 0x413445385d714f1 0x175e23d88a50746 0x271c489894f181d) (w 0x3c40b186690cce 0x29e60ed855a9437 0x38025adc7ef0722 0x2cea5e5c5050a06))) (q (q (w 0x34be1598c0f83c6 0x130c1eb4ec58656 0x3efe55887309dcf 0x4c2fa873d16fa) (w 0x3efa7f6c017001a 0x17d439e8fed05f6 0x3efe009800d002e 0x93c124862d055d)) (q (w 0x3fb62b68804855f 0x1c0c4a282af0e6e 0x3400b830305f6 0x25dc13e504f8026) (w 0x20142bc87d3013a 0x2df4157870520a3 0x5c0ed81d9209e 0x1c0a157c013001a))))) (q (q (q (q (w 0x1c14762cf191d8a 0x3400b8b7d0e62 0x3efa827c3a30026 0x2514398873703fa) (w 0x5c18182fb0e06 0x1cf27dfc013001a 0x3efc827c5f5209e 0x5c2d582af101a)) (q (w 0x413a157c013001a 0x3efe009800d002e 0x1cdc1958d4b1c21 0x1c0c4a2873d0e62) (w 0x3efc181830105f6 0x4c00680170c02 0x1c12157c80d055e 0x3efe39b8d4b8ace))) (q (q (w 0xc0c17d8703128a 0x413e009800d002e 0x2df43828d2120a1 0x76c0ec82af209e) (w 0xabe009800d002e 0x8bc13e80970561 0x76c0ec80130486 0x15dc3fb4b7d8492)) (q (w 0x41462c28702a09f 0x1c62829cd4b0e05 0x4c006904f1a42 0x341578709002e) (w 0x1fda827c0170026 0x41ee40290798af2 0x1c247fd85851009 0x413c1818703055e)))) (q (q (q (w 0xabe00b800d0026 0x1ac44e388ab0fed 0xacc15781fd16ba 0xbec381873d0e62) (w 0x5c82783030602 0x414a157c013001a 0x1f842f187191dee 0x3400985f50e7a)) (q (w 0x41dc7514585802e 0x1fcc39885850ff6 0x76c1a18de92096 0xabc406824f0492) (w 0xabe009800d002e 0x5c39882fb1d5d 0x93c1248013001a 0x3400b8ec48b0b))) (q (q (w 0x159c38147e18026 0x15943f08ea38606 0x1614009800d002e 0x4c2fa873d101a) (w 0x3482757c017001a 0x340098eaf1d46 0x1d6c5304ea3802e 0xc0c38181e30c02)) (q (w 0x16f41ce83a30fc2 0x156c2ab832b0b56 0x1fec7fd880d0b0a 0x1cf415781db1d46) (w 0x3400988090bea 0x2df23adc7f7002e 0xb442a387e18606 0x1d6c40486110b0a)))))) (q (q (q (q (q (w 0x16142b687028b0b 0x201400b800d0026 0x1d6c7f645858eb6 0x1f843e94b7d8f1e) (w 0x151c3ad82d116fa 0x1c0a3f0c8090f1e 0x2d7c5bec7050af2 0x3a8e009800d002e)) (q (w 0x1c142bc8f190fa5 0x18bc3f984e3169e 0xbec7ea81251d46 0x161438b87e10e62) (w 0x4c40482af0fde 0x1d6c4028017001a 0xc0c4f245858f1e 0x1f860ed80131aae))) (q (q (w 0x1fec3f0907b0e05 0x2024157875b0b0a 0x4c00680170f1e 0x16162c08804855f) (w 0x412c3adc3290e61 0x4c0068017063e 0x132c77347e183b6 0x351c7da858493cb)) (q (w 0x1f840ed85570b56 0x5c009800d0e12 0x4c6ab45858ff6 0x16163fd858503b6) (w 0x8c23f0c3e9097d 0x351c6cd809d15b6 0x1d2436481db03b2 0xbdc3ad4adb8bf6)))) (q (q (q (w 0x2b6c1988d9b1e32 0xe8c009800d002e 0x1fec2ab85ab0b0a 0x1b24512458583b6) (w 0x1f4c3a4809d0462 0x76c0ec85710bf6 0x15bc38447fb8b0a 0x4c00680170ff6)) (q (w 0xabe157878f0b0a 0x53c5c18d250921 0x1bf626586fc8b0b 0x124a18ec0ed0639) (w 0x104c1cf4493873e 0x1fee2638b6c8f1f 0x5c0068581110d 0x12c47e44adb8026))) (q (q (w 0x16044048a8f1536 0x2a3e009800d002e 0x5c72f82f920a1 0x2b6c18f8013001a) (w 0x3400b875b151e 0x332a3adca8f0026 0x247457545ad8b5a 0x2a3e2fd874112d6)) (q (w 0x3456dcfbb110d 0xac2575c013002e 0x90c1198ec70136 0x76612481db03b2) (w 0x1faa158c5f315d5 0x1cc439e82b11232 0x5c0ec82f905fe 0x2bac1578013001a))))) (q (q (q (q (w 0x7662e7875b0fce 0x5c0ec90790e05 0x5520ecc013001a 0x17fc313848f05c2) (w 0x156c4f8862f09fe 0x9240ed85cf0aae 0xabc0ae8013002e 0x29e2158c1d90fe6)) (q (w 0x9242e7862f13e2 0x2df20ecc1d90fe6 0x1d6e009800d002e 0x1fac39880f90e59) (w 0x17d42f98d070e7a 0xac43f782af0eb6 0x4c006801703b2 0x1cda0ecc1db0aae))) (q (q (w 0x3400b81d90ac2 0x14b20ecc7f70026 0x2b6a158c4f90982 0x4c00b800d03b2) (w 0x131c26083d683b3 0x25dc11083ba8eb7 0x1fbe2ba8ad88fcf 0x7641e483cd07a6)) (q (w 0x1fde1598dbe8fe7 0x221a53cc4b11fcd 0x1fcc44347ef8fde 0x3dc32247f38be6) (w 0xa242e54adb81d2 0x143a144c55b0aaa 0x15e43824aeb8962 0xeec04d845a969f)))) (q (q (q (w 0x2b8439c4b6d876a 0x1d2c07c8ef096fb 0x19c04e809b0e72 0x1c0c3f987130776) (w 0x3c8c1af835d169e 0x7641e483cd07a6 0x1d2c2fa873c8e97 0xf241e683d30fde)) (q (w 0xf3456c857703b2 0x1d2e0ec83d30792 0x284a3f7c5650e6d 0x13f448d47f38bda) (w 0x332e27c891a969f 0x1c82692c5eb0905 0x1d2a6abc1470296 0x646cdcca3001e))) (q (q (w 0x13ec69fc4431a7e 0x18bc29689cf0a66 0x3a8e2b688f49cbf 0x28ee3078a3b17e1) (w 0x39d2757c38f1975 0x1c343288e75923a 0x17bc5664ec58e2a 0x2b1e56382c70bda)) (q (w 0x271c48e8ab91155 0x2b364e38e749573 0x4ae07381e30255 0x227a73ac9151619) (w 0x12d428c4ec78ae6 0x3f4a78cc42b1dcf 0x269459d4f238086 0x2cf27ddc8610566))))))) (q (q (q (q (q (q (w 0x387a7e9c4df0846 0x387e07889a3025e 0x3c8c2528acd19e1 0x107c2454fd583ba) (w 0x13c0b34fed8aaa 0x54460b4ffb80da 0x3c467888cb6982f 0x412e26684c5001d)) (q (w 0x3a827c3971519 0x414679184c70982 0x123a829cbdf1f95 0xdbc5e9507789f2) (w 0x1244247841901de 0x26247d340efa0ee 0xf2c284848ea0f3 0x41e41bb8509878e))) (q (q (w 0x1f3a077c04301de 0x33e483cc1ad1c3e 0x203482f886103ba 0x33e60218b990f5e) (w 0x37c250891b0e2d 0x99c1348cf920f2 0x11dc42381f5048a 0x2e643d781dd0bee)) (q (w 0x10c406905f10c2 0x82c72540ef81de 0x9041228e1f10c2 0x211c0fa87af0f9e) (w 0x1c5c0878109021a 0x77440684910732 0x414c7d380ef0086 0x3162087c8b11f96)))) (q (q (q (w 0x1a5c48a868d10f6 0xccc19a86a304aa 0x280c4d182b303ea 0x1562199c1dd057a) (w 0x3e9c11a83bd0bbe 0x211c1668bd3179e 0x18c03080550666 0x21843d78717008a)) (q (w 0x49482f8b9901ba 0x10c07780e3021e 0x3f2c45888ef101a 0x3be829821911b6) (w 0x2f4c7d383910fcd 0xb362638ef2821f 0x3f2c82980ef021d 0x43e12c89e681df))) (q (q (w 0x69e06e80df034d 0xee2199c0f10591 0xe2a041c3950106 0xacc3fc43358812) (w 0x1a362fb88468943 0xa923f3cc5f0a2d 0x191434f81351d06 0xd2c1398699047e)) (q (w 0xb2407a887b86a2 0x23bc34682b7056a 0x19bc36481dd1112 0x23042fd87490ca2) (w 0x22c42cd85a30afa 0x182c46d8fcb01de 0x17ec3a0891d0bda 0x1fe434649a39f96))))) (q (q (q (q (w 0x3f2c0ee89a30d1b 0x101421b49a39162 0x11fa21bc5190a26 0x1a644d48883070e) (w 0x239412c83e9095a 0x17bc65f860b1426 0x247444488ef0bda 0x17ec39f89130e82)) (q (w 0x218417b8c490d1a 0xc7c4d187af03ba 0x1d24364834b04e6 0x230445889e70bf6) (w 0x3572346cfcb01de 0x17ec3a486c905a2 0x3f2c5ef868d1f96 0x220e62f85128d1b))) (q (q (w 0xd2c430831f05d1 0x1b242fb88470942 0x1f9a501c5fb0e92 0x2e6646787e78866) (w 0x2f7c11482211405 0x1284505422183ba 0x70c2fb8179108e 0x1d1c4bd87e7119e)) (q (w 0x3eea114c1150bf6 0x6b406f8da505ee 0x211c0fa826704d2 0x9a608a81dd0bee) (w 0x17ec3a3897b1105 0x1f9e25284c9119e 0x774114889f04d2 0x282c33e42298442)))) (q (q (q (w 0x1cfc7d388c910c2 0x3eec42342698bf6 0x3a8473887bd1107 0x20348088269119e) (w 0xbf44414269822a 0x4540e181810f2e 0x17ec3a3897b1732 0x1c5c3f38269113e)) (q (w 0x88446081dd0452 0xa5433182c88453 0x194415a82b70536 0x17ec3a487f913ce) (w 0x8a400e81f1108e 0x268c3d781dd11de 0x1f3c7e588b101de 0x3f5442342298d1a))) (q (q (w 0x9a64588fcb03e2 0x218450582f702ed 0x211c17e81808cc7 0x70413486630942) (w 0x4540ee82290f12 0x1ebc34687cf0442 0x8a64588fcb1346 0x11e43de85f7060d)) (q (w 0x2034264818102f2 0x23244304269822a 0x5d446788c105e6 0x198e4648a0a82eb) (w 0x233c331817502ed 0xc6a0bac1151182 0x6bc18882670596 0x198c0bb81750352)))))) (q (q (q (q (q (w 0x5d608a88c1119e 0x233c0ba84a51add 0x1e220bac8c104d2 0xc6a134c1c116ea) (w 0x6bc18882670bee 0x25ec6b784a50352 0xee01d85fb0e8e 0xec46784c91e45)) (q (w 0x1b244bd826902ea 0x17ec3a4873f0e8e 0x45411082291056 0x1ebc2fc868d0f9e) (w 0x22c407788c11346 0x18cc294403b9f96 0x150446d40ef887e 0x27ac3a486510592))) (q (q (w 0x5d607c88f70bf6 0x9f20d4c3911131 0x2a620d7c2330c56 0x1852110c2b301e2) (w 0x24f482388ff081a 0x1afc01580eb009e 0x2cec54c8dbf097a 0xacc51c8b350696)) (q (w 0x88619582210c02 0xcac114c2b31531 0x9a63188c3a84cf 0xb2e31790370e89) (w 0x304c34b8e071eb5 0x19bc48e8c49189a 0x326c38a870d0d92 0x12c441f882f09ae)))) (q (q (q (w 0x189c170848e8623 0x28b440783110637 0x20e416885ff05f2 0x18ae2f988350596) (w 0x1a544d48c7318ad 0x14645ff842b0846 0x1b1c38a8c29189a 0x19a4336866f123a)) (q (w 0x180c30646638962 0x12c421584230dba 0x381c1a7468d923a 0x146438a86c9189a) (w 0x24746148c730d1a 0x2ffc7ab468d8962 0x191c346870d0a32 0x30dc60a812d0c8a))) (q (q (w 0x12c43318c131802 0x1a360988eba8cc7 0x1e5e25887f119a9 0x3bd23f3c5fb1089) (w 0x52424848838b4e 0x280e2708b689347 0x2da65fa838d001d 0xa241e384171d5d)) (q (w 0xfbc70044178aaa 0x20ea20ac49d082a 0x186c31b4b998ac2 0x30de637851697eb) (w 0x5745168a5b11fd 0x112c2208e009877 0xf2c26580b08883 0x53c517882c8163))))) (q (q (q (q (w 0x60262bcbc1106e 0x8dc3b8803f038e 0x316604882910546 0x1d3c364893d18ad) (w 0x18042cd860b0eb2 0x3d4c407895f18b2 0x257a62bc83b0bf2 0x18bc62cc5ff0af2)) (q (w 0x17e462b8c6f908e 0x25143244c579076 0x3bdc5c782fb02b6 0x240058c571086) (w 0x23fc326883698af 0x30ea326c93d203e 0x14cc61dc4d7094a 0x1dc422a81c703aa))) (q (q (w 0xca432686bf1526 0x37ac4078a2d108e 0x57477b8633171e 0x3d4c4af464d98ae) (w 0x2ef267cc5f919ab 0x123c3b888370546 0x17fc5c6851f038e 0x19344218c5719f2)) (q (w 0x33e6088817898af 0x19344218c5718dd 0x257a326c83b0bf2 0x193441e85f90ace) (w 0x15844214c579076 0x315c2ff863318df 0x1936326883d1076 0x211c62bc331190d)))) (q (q (q (w 0x1edc25d8a3a990f 0x12ec62b4e1f8386 0x7f473a86be9d07 0x37ac194883d068e) (w 0x1dc414f85ff145a 0x11244078533038e 0x39d6317815d1dee 0x166c70f8e5f1695)) (q (w 0x17cc2ff883512be 0x210c317883b0bf2 0x329e6538a109697 0x39d45a54e1f8b36) (w 0x33225a5c837108e 0x210c41985e11bd6 0xca40a18e1f0cf6 0x20ec0ae85ff145a))) (q (q (w 0x20d43db88370c5e 0x131c26583f507f6 0x14047008b4b082a 0x135c42384fb09fe) (w 0x146c2ff8c3b0cf7 0x2d2e62b867a8a37 0x35d40428b4d1065 0x3a9c0bf81050e7a)) (q (w 0x2f940ae8a2d0386 0x2bda5a6c64d105a 0x2d2c5a687b70976 0x180468188fe9697) (w 0x2d2c33d84d71076 0x2d360e38eb89697 0x2a4a61dc29f1779 0x135c19c88ff1326))))))))) (q (q (q (q (q (q (q (q (w 0x1dc477b880f0cf6 0x2d2c4218633169a 0x28b45c7451b8a36 0x5745a588430a36) (w 0x19ee0b7848e8a37 0x20ec42185f918b1 0x2d360a4873c9697 0x31665a585cf1e15)) (q (w 0x146c41d8c931e6d 0x340e5a58ef7101e 0xa7c6818bbd108d 0x203c28d81d50ee2) (w 0x3daa681cb4b1dee 0x1eec1cf467b8cf6 0x39d62458c931236 0x340c41b867b0c91))) (q (q (w 0x146c5a58ef718b2 0x2d2e0a68b4c8cf7 0x123a5a6c5611079 0x30bc41b4b4b9696) (w 0x210c31788471696 0x193428d867b0c66 0x414753451b9076 0x19ee60e85148c9b)) (q (w 0x38025a5c28d04a5 0x241a60ec43f0892 0xe4465e4c599bd6 0x18bc27f848b071a) (w 0xe4482d82889a07 0x2d2a753c8330b9e 0xc3c2f485e704da 0x25b6258896c84db)))) (q (q (q (w 0x3aaa52eca5d0a1d 0x2c1e41d8b070aca 0x20d422e8e7b1625 0x3a7a5a5c793106e) (w 0x13fc6be4e9f8482 0x32bc1b78e009d57 0x2f8c7d4904f0352 0x1c3e38785189d77)) (q (w 0x1e4c779ca3302cd 0x4946428067013a 0x30cc26b84d51312 0x13565f18fa91e3e) (w 0x135441c8ebb1799 0x3aee1cb8fec89ab 0x3bd641985811085 0x33b2785cbcb091d))) (q (q (w 0x1b43204f23a0aa 0x113c7de4f5780ea 0x115477a4f5ba032 0xecc1bb4fbb88a2) (w 0x335a1d9c47907da 0x40266bc839094a 0x2404016805180a2 0x244c237846d08fe)) (q (w 0x143c386870b12d6 0x29ba080c45d09c2 0x41a41ce4fbd8842 0xa8c4f34fcb98da) (w 0x3eec3b8844f1086 0x18045094fbb99ae 0x210c6be88471fab 0x12947dd88330b02))))) (q (q (q (q (w 0x335e66b8f5b082a 0x10e4584cb091085 0x3d6e1f78e01183a 0x130c41a8e7b0c85) (w 0x146c2528f5b0982 0x190e66b88450c02 0x39ec0928d5f0c19 0x1304261848f106a)) (q (w 0x180428d8793094a 0x3804209848a9abf 0x105432188371abe 0x190e66b884507de) (w 0x1e4c0988d250c19 0x1bac48988390a36 0x117423789e30eae 0x20ec5dd87709abf))) (q (q (w 0x12947b584511086 0x211c313831f0a46 0x211429084150c86 0x316443c452399ae) (w 0x39ec6af85231066 0x129426084c3106a 0x20e432188470a36 0x2c2a6afccd7108a)) (q (w 0x1dc4419831f0262 0x110421c8d931086 0xfbc6af8e01183a 0x211c28d87930a42) (w 0x335c42288390c86 0x148620989108883 0x1e3e1d18c590f1d 0x33b43c785231065)))) (q (q (q (w 0x20dc2908e011236 0x20e432188470882 0x335c42283ef082a 0x18242f7853c8883) (w 0x25ac48e8bc905b2 0x146438a870d0d72 0x18ac41a882d1076 0x110425284210be6)) (q (w 0x123c0928627063e 0x148e66b8845082a 0x2d1c0928e371d25 0xec46ec85f309a2) (w 0x1f5c6f5845708b6 0x335c42283ef0842 0xec61be84410a1a 0x30a462682950d35))) (q (q (w 0x24743ea83c5069e 0x1c3426f853d8d92 0x117428c8a7d0e2a 0x1dc441d88350c13) (w 0x32f41cd84530be6 0x20fc417837d0762 0xf3c22084a50842 0x2114313831f092a)) (q (w 0x148c41b841519ae 0x114c2b288328737 0x20f465e86090ee2 0x1294210883f105e) (w 0xc7c24a83cf0882 0x1e4a1d8c4150c4e 0x20b465b81370606 0x18266ec855b05be)))))) (q (q (q (q (q (w 0xec46f58457168e 0x110428683ef0842 0xe6c20a8627079e 0x148c41b8cd7108a) (w 0xd846b386b08763 0x84c4168b6d05ba 0x18242ad81f705be 0x12946f584571bb2)) (q (w 0x2114220850d07de 0x84e22e831f19ae 0x146438a853d0e19 0x32f41c384530ee2) (w 0xec4109883d10f2 0x1294210883f105e 0xc7c24a83cf0882 0x10543138623051a))) (q (q (w 0x2bdc1cd8523106e 0x20ec2ff8cd7108a 0x1452109ccd7108a 0xe6e274833112b6) (w 0x211c3008a6d0881 0x17cc26742138426 0x14341f782130763 0x84e66b88450882)) (q (w 0x12942f9868d1069 0x133e47d89a8892b 0x335c42284950881 0xfbc1e783b0892b) (w 0x335c42284410a1a 0x148e04c8f548763 0x116c29185f309a1 0x110428683ef08ae)))) (q (q (q (w 0x40222bccd7108a 0x17cc41a84d10332 0xec422b862d108e 0x20b424a8793145a) (w 0x110428684a50842 0x4061098cd7108a 0x1294270898716fd 0x12943ee883a8763)) (q (w 0xec4423862d1086 0x335c42284210202 0x122a080c4410426 0xe6a1d8c3ef15fa) (w 0xec43168847094a 0x105408088370426 0x143466b88450842 0x2e6442143b18882))) (q (q (w 0x21141cd88470c5a 0xec42458391107a 0x11041098101106e 0x1084252841519ae) (w 0x84e26a88448203 0x1232016c02d06a9 0x311c1dd439b96d2 0xd8e1b18b148763)) (q (w 0x14b213dc27b0c2d 0x124220ac5310202 0x54417643998732 0x115e258868c8883) (w 0x26a222dc5f31089 0x135422d448d89ba 0x13462748db0892b 0x135627c84fd1c01))))) (q (q (q (q (w 0x33aa291c1c50a55 0xa2c05e453d8846 0x182601983be8517 0x194407e8a4b1501) (w 0x18ae386896b0e2a 0x14a429681c50e0d 0x172a321c6210c3a 0x417c4c4428d851a)) (q (w 0x444058468d86e6 0x1e6a383c1c30016 0x1e3e41987bf0226 0x1f7604e83911969) (w 0x13c472883e90d29 0x331c30a860b0c1a 0x194449e875919fa 0xec247dc6010d46))) (q (q (w 0x1c4a1d8c1d30722 0x9fa4adc14b028e 0x26ea13fc30f04c6 0x261e59c80f50046) (w 0x26ee093812d1ddd 0x292e093812d0c81 0x29b619683230c7d 0x155a108c3950421)) (q (w 0x1d2c38c4a81851a 0x2bf60ec88048e33 0x2fc2420c2a11081 0x277430a4b0b9662) (w 0x2c565988a5093bb 0x288a598c0630ab5 0x2732511c6b301fa 0x22b43e588bd08ba)))) (q (q (q (w 0x22b473d8a62968f 0x117c25586d894c7 0x103424b86da8db3 0x185c30a82750ba6) (w 0x24f43a486c90692 0x182c1f48c210e7e 0x1d0448e8a830c02 0x13042638e6896db)) (q (w 0xd7c1ae83ba98b3 0xdbc22283be99af 0x9cc1ef89a899fb 0x30a41a8834b0c1e) (w 0x3c40b443df989a 0x7647da88049abf 0x14a460489e49acf 0x2014318844f09fe))) (q (q (w 0x359c7d741d983b2 0x71429748058c22 0x145c2548d0e9b27 0xb6a687c3dd0a26) (w 0x2a82101c2d90406 0x36c64d581511c7a 0x37661a482590c15 0x1eca54aca9508e1)) (q (w 0xb7271ec4c1098e 0x2de622e813716f2 0x355a12fc25f07d5 0x35e42f143eb829e) (w 0x2c600580b08bc7 0x318a136c27f04d9 0xf5c82e458f8b1e 0x355e1e38eae98c7))))))) (q (q (q (q (q (q (w 0x21fa6bcc37f1fa5 0x41a4314487f9fb6 0x8f611e906c8c53 0x379a283cdad0a0d) (w 0x309c833423d847a 0x39d63178e749bcf 0x2f21efcc2707bd 0xa0606b80cf0502)) (q (w 0x215a749c44f04d1 0x30b2757c84d0ade 0x1d243378165104a 0x1d044b5846f07c6) (w 0x20964f5845d0bf6 0x2404000840906a9 0x1cfc4898c2d104a 0xf944f440018bf6))) (q (q (w 0x2f344f78bd0904b 0x1d2435c8a2105ee 0x27a678a8e710bf6 0xd841dd839517b9) (w 0x41408889eb0e32 0x3c5404e89e901c6 0x201c1b087d093d3 0x12ec071846d1442)) (q (w 0x1d044b5845d12ae 0x3c542fd873f1226 0x27023e8c9e91f72 0x120c0928da50286) (w 0x11b41b083bb06fa 0x2afc4ab84bb01c6 0x244c3a0896b08ba 0x27410c85fb0e7e)))) (q (q (q (w 0x70c7dc48079e2a 0x23e8c7d1100e 0xf8c2a08e3b026a 0x308416482c313d6) (w 0x275c07c89af0b2a 0x1d2432883a30dbe 0x1f442fd8741123a 0x4dc05a8bd08003)) (q (w 0x375c1f1cbdd024a 0x1f444eb8001179a 0x126436a45419e2a 0x10242a080f701d2) (w 0x151c1f18c2d1202 0xe8c4eb8bdd179a 0x1cfc48987490cde 0x478a87d10bf6))) (q (q (w 0xf8e27d8d7c8003 0xb224cc175108d 0xb6236846f184e 0x31b21e1c3c30b71) (w 0x6400a800f06be 0x212439f45419816 0x201437647d18bf6 0x5941b08f84900b)) (q (w 0x17ec3a4866f13d6 0xf12403cc2d06fa 0x12c5fe86d51fe6 0x11b425584b91de6) (w 0x3dc074847d06c2 0x24041ab8409100e 0x113c1d1845d185a 0x25ac3a4866f0002))))) (q (q (q (q (w 0x17ec39f89130e82 0x50c4e140e98262 0x4940718ea11b4a 0xdf41b08c2d13d6) (w 0x3a47d58e771aca 0x3a67cf88030002 0x265c2368e951f55 0x1d044b580e90976)) (q (w 0x422e8f9f0bf6 0xbf40a18f8c81d3 0x38c7508da50cfa 0xd8461689eb024a) (w 0x473b8d6506fa 0x168c728435781d2 0x1d0448e8b6d0c16 0x117420586950c02))) (q (q (w 0x244c01b80e90a8e 0x16543d3873f127a 0x17ec3a087a30faa 0x373c312447d86ae) (w 0x18c413488078522 0x1eba424c44f0b76 0x4074884908fa 0x13d41e1435786ae)) (q (w 0x1654300840b023e 0x3a42a383a308ba 0x1cfc49e89130e82 0x14a21e1c6110bf6) (w 0x1dd41fd837d1a12 0x16ec3188aab0bc2 0x244c1ab83c317be 0x117423385fb0e7e)))) (q (q (q (w 0xd5e0748001089e 0x2152205c9f31555 0x189426b86ed172a 0x16ec3188aa31926) (w 0xd5c000844f11b6 0x11f607483c31ace 0x212626b81311201 0xd5c00086311926)) (q (w 0x3a42fd873f1226 0x12c279838a8003 0x4946e98c2d1202 0x1d243378547016a) (w 0x23bc2fd873f1226 0xd042fc8175108e 0x16545ef80e906ae 0xf0c00087d50746))) (q (q (w 0x2d62fd874108fa 0xf0c3a486c91ab9 0x2c9c24c41758bf6 0x45ef80b502ea) (w 0xf0c1ab80e90bf2 0x10fc22485408003 0x18442dd83e31546 0x2d67d982430c62)) (q (w 0x20147d985bb0c51 0x2d600080b508f6 0x3f2c0008d291d5d 0x423d84d70a02) (w 0x35f47d940b5816a 0x46488001016a 0x2d43e88bd2816b 0x13ac13d40018002)))))) (q (q (q (q (q (w 0x2d6303872f078a 0x3a630184970c19 0x12ba0bac6331d71 0x169c200427b8856) (w 0x92c2e482248683 0x544249424b848a 0x130c6e840118022 0xe2e17d8b8e86af)) (q (w 0x246a1e1c5611125 0x2fb42f2447d89fe 0x284435f8599127a 0x1202249c6010696) (w 0x4dc6a68335866a 0x15346858d4c8933 0xcc463c44af8a9e 0x14b41f785308a83))) (q (q (w 0x18bc3198a808a9b 0x341c17c820b197e 0x172676083a08b2b 0x306a303c1c71cfd) (w 0x33e2314c5570b56 0xfd465d472f8126 0x27dc5454957876a 0x27a62648d7a9387)) (q (w 0x86a4f5c6fd16d1 0x32da10dc6b90d92 0x1fd468949f3873a 0xa1410a8ae900ae) (w 0x15e17d8b3705da 0x27de08b81071dc9 0x8dc2efc5df1879 0x9f2540c27d1972)))) (q (q (q (w 0x358a540ca810722 0x5243a24b27829a 0x17cc1098834972b 0x3fa40b44213906a) (w 0x116c41a4bdf82c6 0xa642d18cac97db 0xf1456e8ee6985b 0x324e71784df09b2)) (q (w 0x9be13783ff0b51 0x2c2a1ffc6311aed 0xe546594b0b8262 0x33e66098e069967) (w 0x129425890111069 0x383c03187189a13 0x84a685c17f148a 0xae46df42138962))) (q (q (w 0x34a609b8ec29a27 0x2cbc16c4d5d8696 0xf12597c9151226 0x24742ce840901d2) (w 0x418c5088da7165e 0xd2c2f686bf0d82 0x20bc41f8d5d1b7e 0x11e2204c82d026e)) (q (w 0x3d4c407437586ea 0x10243178d071abb 0x211a204c51b0f26 0x11742048d639d5a) (w 0x146c3c985f3106a 0x155c20d85948813 0x20f22cac20b12e6 0xca44164b999732))))) (q (q (q (q (w 0x35745cc84090b2a 0x152c3b28c1a8813 0x12bc16e8b790d72 0x12be195813708ba) (w 0x162c1c28bfd0749 0x1d9405a86950e46 0x1ac435b86b9023e 0x7dc2ad43858c02)) (q (w 0x20bc1be838505ba 0x13c419581370432 0x12bc41e887d09d6 0x17e441f882d0c02) (w 0x306c15c8e18870b 0x1d8c6ec82d9016a 0x1afc3a786b9023e 0x2de437f86f714e2))) (q (q (w 0x12bc1c28483165e 0x180443e832b09e2 0x20d422e8409105e 0x1e4c09b883f0be6) (w 0x3aa205ac82d0a36 0x47e05a88470812 0x1a643208adb1d9d 0xae41698dd90d2e)) (q (w 0x7fc2a486e10576 0xae648e896b0402 0x2c9415c85ed19b5 0x1ae4337811f107a) (w 0x353437f86f70d92 0x17cc41a845d105e 0x146c3c98137107e 0x8ac6a0411f905a)))) (q (q (q (w 0x113c5da87750573 0x14342a388791e1a 0x17cc20488430c66 0x37ac41e42bb86fa) (w 0x47c20488430576 0x3c3205ac0b5108e 0x102428680b505f2 0x47e22e8bb0816b)) (q (w 0x211c41a82bb8c02 0x146c3c98deb0be6 0x374a169c4091086 0x20d422e8131162e) (w 0x146c3c9807b0be6 0xe8c43c80b5101e 0x130c00a42d385a6 0x33245a583a107ea))) (q (q (w 0x14a431184a512ae 0x14cc5698e80870b 0x380437f84cb0cde 0x135c27d8ac90902) (w 0x37ac3dd8131070a 0x203c3c9844f08f6 0x116c41a845d0c66 0x1024421851b016a)) (q (w 0x358c16988330bf2 0x17e422d883508ba 0x2aaa05ac51b0f26 0x18cc24582d38836) (w 0x135429484c31c02 0xe1605a88370c66 0x2e3c1829037190d 0x18cc05a88370a36)))))))) (q (q (q (q (q (q (q (w 0x16a41558d40874b 0x189c73a8ae70392 0xbe44168b35108e 0xe1424783a5171e) (w 0x135420a8529094a 0x18cc05a88370a36 0xfec15c8a8a870b 0x377447f42b987ea)) (q (w 0x13fc42383a58662 0x18cc15c852909ae 0x2e3c17c882d070a 0x1a821fdc0b5106e) (w 0x3fd46218c351ff6 0xd3c16e8bf71bca 0x1ae4337891d1a26 0x1d943af812f0d92))) (q (q (w 0x146c3c984d711fe 0xb7619586010b9e 0xb74204cd9f0a51 0x159441e8deb108e) (w 0x20ec41683fb1066 0x18cc10c8b8f05f2 0x15021fdc64905bb 0x1206300845b89ae)) (q (w 0x132c39e808f0391 0x120420a85290b6a 0xc141658c6b108e 0xe1416e83fb171e) (w 0x18cc05a88370a36 0xbe46b684a285bb 0x135483b8ccb171e 0x11240808c1d0c92)))) (q (q (q (w 0x20dc28d82dd089e 0x4bc70f42dd816a 0x341c41d882d0652 0xb74421851b0f26) (w 0xe1616e88431aba 0x2c221fdcadb0d31 0x3a9c5cc441585ba 0x20dc16e88430746)) (q (w 0x10541c2862f016a 0x1c542f68da8816b 0xb762588c9b1242 0x1dc404d8dc71699) (w 0x17cc41a84b112fa 0xca405a88391076 0x105604a8ca8870b 0x3aec2458bcb0511))) (q (q (w 0xe145a685cf0722 0x8ac1df43859076 0x128c2d481010bd2 0x189c06f837b15ce) (w 0x34845e58f0b0be6 0x49426841018c5a 0x125441a84b10656 0x29aa257c0b51072)) (q (w 0x12bc24784d189ae 0x125419588350962 0x2da408088470c02 0xb4405a88390fae) (w 0xe4c39e83851086 0x211c25785088203 0x38226ac101016a 0x6ec07184eb8306))))) (q (q (q (q (w 0xca40978c070cfe 0x135c2448b1f0e2a 0x6ee05a88390962 0x7342f4826f034d) (w 0x248c1df809b0456 0xc7c1368c071566 0x123c31380dd01be 0x2d7c25887930376)) (q (w 0x13543168bed1a42 0xe4c39e8101088a 0x2d441c85f90fae 0x3cb2080c3851086) (w 0x32d45e5822b088a 0x18b469085f30916 0x20d47468762834f 0x180424a84e91322))) (q (q (w 0x4040d388470377 0xe1442180b51072 0x12c47de8cb88203 0x2d441c8495106a) (w 0xcac30084d0834f 0x20e424a88350962 0x108466241cd816a 0xc0c0d7804314de)) (q (w 0x125441a84b105a2 0x69c1c880b51072 0x123c0aa8101012a 0x734004800b05a2) (w 0x408420a41a78202 0x55478541cd801e 0x2d7c60481cd0796 0x240d388470c5a)))) (q (q (q (w 0xe1442181010016 0xe7c676410185a2 0x20e20d3c3cf1bd6 0x349a0ddc0b50376) (w 0x37ac690830302aa 0x40441982d1120e 0x6ec42380090016 0x2d410988388377)) (q (w 0x18b45b58846839b 0x73405a88390bfe 0x20ec2bb884305f2 0x84e41981bb105a) (w 0x73405a8b6b1071 0x211c6908c6e84db 0xbe44ba883d04da 0x84c0dd882d1076))) (q (q (w 0x211c30089408377 0x2cdc26b831f0c3e 0x31ac39e81510b6a 0x734080882d1a0e) (w 0x10646d841018376 0x26ac39e8aa10b6a 0x6ee08081bb05f2 0x37ac3168c5b1c81)) (q (w 0x20b424784af108e 0x20ec2bb88430376 0x20ca109c1011066 0x2fca080c101160e) (w 0x73408088470c02 0x6ec41680b51072 0x2a42080c21309ae 0xca405a8839039a)))))) (q (q (q (q (q (w 0xc4441c41bb89ae 0x7363c98af7016a 0x6ec4168a2d1641 0x20ec2bc88431bd6) (w 0x734080880f02ba 0x38da0ddc101101e 0x211a0e6c3930132 0x3cda0ddc1bb04da)) (q (w 0x203c41d848b0722 0x210a0ddc1bb0202 0x40456542139ea6 0x2962080c1bb1066) (w 0x2f9c10586370c3a 0x6ee16882f91a0e 0x20e42f984571069 0x9b60808837016a))) (q (q (w 0x20d2188c46715ed 0xe1605a88390ea2 0x1056181895902f9 0x8cc130803f03e9) (w 0x12563fa82d5046a 0x20f40dd8d611059 0x211c69088430ac2 0x2d441c84b1070a)) (q (w 0x9b43c9830308ba 0x20ec41a8101106e 0x211c6f58f368377 0x20e42588a03070b) (w 0x210c0808837016a 0x33543c944af8af2 0xf52268c5f904da 0x342480143d58962)))) (q (q (q (w 0x20dc51680b51072 0x135613687930202 0x1bac49e8b7f0709 0x20d4258845d08da) (w 0x20ec26a83610622 0x40441b80b51072 0x28b42fc879312be 0x1edc268884304da)) (q (w 0x84e69082128623 0x11bc480836b00a1 0x29dc4b589bd08da 0x1d7c3b084b108ba) (w 0x9b42f98bc1106a 0x20dc05a883909c2 0xc4410988470202 0x17cc0dd40519076))) (q (q (w 0x203a028c051101e 0x280c42382130376 0x12dc08088370be6 0x14605a883900a2) (w 0x17cc41a84af1075 0x1e4c02885f912be 0x7bc0f9405184da 0x40602887e6816b)) (q (w 0x2f9c2d583311a8d 0x3c7c0288845108e 0x36ea0ddc051108a 0x21120f9c39709fa) (w 0x3392109c05117c6 0xc7c7798bc300ce 0x2d45f28793197e 0x27d409282131e4e))))) (q (q (q (q (w 0x6ec02888450fae 0x12c69240b58416 0x381c43d8b890c82 0x20bc41f883b0696) (w 0x247477982550432 0x312439f89130e82 0x1d243378ff50d92 0x14442288370bf6)) (q (w 0x9b603486408427 0x1e4c09281510425 0x2d410c82d11382 0x21b442240b581b2) (w 0x40ca06cc31f00a2 0x36417742138722 0x2f3205ac20b016a 0x1cf40f780951d12))) (q (q (w 0x1f5c12280b50be2 0x2d602888450416 0x12241be8485106d 0x49411289d909ae) (w 0x2d4376820b05de 0x16ec6a781bb0fae 0x2d60dd8051108a 0x2d40288bcd1089)) (q (w 0x21146388ef4816b 0x6ec10580b500a2 0x2d602888451e3a 0x20ea06cc4b70a31) (w 0xa4c34b40b5816a 0x211405a8fa88377 0x269c64d405180a2 0x59c0968bfc816b)))) (q (q (q (w 0xf1436e8f5702d2 0x108c28b42259802 0x9ec29e82248623 0xdf453a422597fe) (w 0xe161ef851884f7 0x3fd46fd4397896e 0x12be1b98ed888db 0x11b2268c7f11861)) (q (w 0x138c485813116ce 0x1356193863e88db 0x1b2402888f91059 0x32f2028c1010e92) (w 0x10744984101879e 0x146e1eb8b688a13 0x25c2284c41d0a12 0xacc7b245498a02))) (q (q (w 0x140463b454b81fa 0x158445a458b89f6 0x22cc2588a3e8b2b 0x17cc45085ff0c5e) (w 0x22fc46088b50b36 0x192645f83030652 0xcac370c6011421 0x52324c59b0c92)) (q (w 0x30da391cccb169e 0x4fc7f3473d89c6 0x2a646df802b0272 0x1dc619482b31676) (w 0x3272114c3290451 0x1994081813d064e 0xac0f586870d0a 0x19964dc890e827b))))))) (q (q (q (q (q (w 0x19f65ee867d1e29 0x10344d48e9b18c1 0x142343c8fd0c2a 0x86c530479395c2) (w 0x1414602421b8ca2 0x1a3634683ba8f6f 0xdd23ebc3990e31 0x5341cc47e7898e)) (q (w 0x203e258846e8733 0x26c2416c4b11405 0x23fa417c50313f2 0x337a419cc1914a6) (w 0x183c2a1883587ca 0x368448e8dbd159a 0x295c2f5874101fe 0xacc25890450bf6))) (q (q (w 0x20e6281848e906f 0x267a41dc4bb1429 0x12dc3f9483d898e 0x11b436a47f3929a) (w 0x145c1ee84030096 0x244c2718d451216 0x59c3a3897b0e7e 0x1b563a4866f1fea)) (q (w 0x2e3438c81d31641 0x20fe0a78b271b02 0x1fca421ca331abd 0x1f9a3f9c5fb136e) (w 0x18261b984430c12 0x21160a981510e31 0x32e2423c4ff18b9 0x2acc6fe486d8722)))) (q (q (q (w 0x24c545487980a2 0x1274299487d86e2 0x43e049078a62 0xd7c1da49318f86) (w 0x25060a9815120be 0x2da24acc35d0769 0x25d60a88aa120ee 0x229a4bec4f91aed)) (q (w 0xb224c8c8b70002 0x9dc49d499f84ba 0x12c425b87c084ef 0x182c4b182c89357) (w 0x25ac48e802c936f 0x1b0426c84df0b3a 0xa845f88c691476 0x331a016c4b108ba))) (q (q (w 0x2b843ca49b9949e 0x176e2ed83509383 0x144a4ecc4650f39 0x2b8445649f59d8a) (w 0xb8c2484a158f56 0x28ce07c893a945b 0x26da51dcd190f9d 0x223444f80f90c02)) (q (w 0x28fe2f6860a936f 0x182a52cc6012079 0x41fc450496392c6 0x29be61d876694d7) (w 0xa3253bc2271165 0x155c20d85ff0c3a 0x82c17c82e912e6 0x106e2bb879a851b))))) (q (q (q (q (w 0x25ce45a82bb11b5 0x2c6a2ebc5d71119 0x2fd424544db89b6 0x2b843ca8b5f1a6e) (w 0x214c2fa839100a2 0x25ec6b74ab3851a 0x166c564c60f0eae 0x2acc42884b110aa)) (q (w 0x2d5c146885310ba 0x3f5c146885d10aa 0x2b542384ab3851a 0x166c81e4acb9cd6) (w 0x215457bc60115b7 0x1aba583c28d10ba 0x397c09881c516ee 0x193c4d787b9094a))) (q (q (w 0x21444278e6b08ba 0x2c1c4308d030be6 0x21542cd82ff00a2 0x574146885d1566) (w 0x19444c58fa48c9f 0x182c22e87590eaa 0x39ac1c8860110a2 0x213c20b886100a2)) (q (w 0x193c2f989610bea 0x2acc42a859b02ba 0x2142327c28d10ba 0x105c4308391185e) (w 0x193c7bd85f312c2 0x2acc146885d10aa 0xa3442a885d16ae 0x20442bc8854851b)))) (q (q (q (w 0x14ca327c85d051a 0x13644904ab38896 0xaf418249218c06 0x20ac18f86e0960f) (w 0xa340a7874505d6 0x20aa370c64f05f6 0x1b8440d8c2f12c2 0x193c17d859b051a)) (q (w 0x15dc40b46e18af2 0x15e437087909613 0x17d402846e1851a 0x2e34326874a9637) (w 0x2c7e0e182fb174a 0x1c1c0bf8d910e09 0x1f8c3e381c30c9a 0x7cc0a7907715b2))) (q (q (w 0x51c58f464d85f6 0x70c5228d750e96 0x2ea43e34b1f85f6 0x17fc31788db163e) (w 0xbec32688b515da 0x17cc4ec8b1b0542 0x193c37087a3103e 0x28fc161464d851a)) (q (w 0x278c32887570dc3 0x314440d4a3f8de6 0x20ac1618d030d56 0x205c3058c230bda) (w 0x15e407c859b0aee 0x163f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(3,1769950938648330244),(7,119860593524869),(8,69521425950597087592112275),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,34155844189825014411362345),(26,828759099802173573),(27,548888),(29,139649050722388),(30,515042602433362833698198765704),(38,1288081174635429895),(40,1474612),(41,103374594981762691779411975),(43,5213195831799100370983915430813846),(46,13825794191),(53,1261055727171215367),(65,8523332621290379026567),(71,112713431916677),(83,262466260059102798556430442500),(88,8301958159064376705157),(90,66526963810389),(108,193520556703773),(114,1002816059322052934992117514246),(116,25502146651),(119,9187564039927511089359),(128,9445881515601102094555),(135,8121065517),(143,572024228724514841),(149,3726634145196720463891),(158,3456759802112935789784061863175748916099612693),(162,71946534327728328598774704618162470952),(172,1121523314164293758),(186,9187564039927376380049),(196,1279072877815242772),(198,986374640124461203),(201,1491011),(203,8523817015),(209,887310291930628229),(210,314473646016437487651898409001),(211,77078208564469238393798790),(212,8892371098751414640836),(215,69521167556555270989840520),(217,3800421139085892427805),(221,14610298719827592052777),(223,47522051017484428944849675546773340177),(230,532374972757682964120619630737),(231,588028202835370778104799794103038349844486),(232,9445881507354093740192),(233,1040449724912705683),(234,9445818456959444263057),(235,9482774990001538523286),(236,9408852905719019888797),(244,1040449724912951449),(245,10773348923201055662084),(249,8523409190181364228249),(250,98967590576260),(257,767611684168060962188527058950),(263,132506654793903),(264,127007083389063),(265,77077544364579097322766486),(266,1035923583082487942),(267,1035927981732978822),(269,1950092727203307561),(270,21475172361),(271,89462466222551896017911816),(272,572015430483746845),(274,871594416375427377095636434969),(275,1040471),(276,3691421716),(286,18611342099260499994968271632409772081),(287,1769972931565568044),(291,10330568516986596392967),(293,631421964071223004234954236066),(294,15237474523479968129046),(296,2292174755704676234238832587186222),(297,102266259734690),(303,1207024624592855044),(307,69822679785492),(308,9408924972110761820336),(310,119988322679569562680238084),(311,1941645),(315,1062268018666987453556957290521),(317,896269658335404054),(318,69520023849408354581545094),(319,105016045478050),(320,62871743399174749788635270),(323,1144045712428351662),(324,1144046262251274438),(325,113262516625542),(326,1121528264114118710),(343,1335320),(344,9445746396066402181280),(348,633898146196776723556507001001),(349,69824827531289),(351,27807249431208058754859020),(354,762603104460553606615871422470),(357,1148554809278390455),(358,9445818456958840709280),(361,9445818447612589211847),(362,1121523314164293729),(363,1396149973305188390),(366,3984933620767869296665),(390,15385134030717125541914),(392,1585320401457242185),(396,851279847053607069),(397,9445881505704490508471),(398,14647097636781151133702),(407,175930383654953),(409,1387137824704405529),(410,465523892287816603229916375061740881362950),(411,4686022490505305563183),(416,72845898136035275568423052),(418,1035950524204638342),(425,80273342496835),(426,262473514794756239832910438404),(427,9445746397715937599641),(428,1540300898059345987),(429,216060880781411),(430,887298196832829572),(431,896305396087570564),(433,12544222866021097775177),(438,11953940561512800755716),(442,990909029768396933),(443,112163609419908),(444,116561655931012),(445,116561924366468),(450,940940827135368203212251840578),(453,1121528813467394201),(459,940940827135368202111934808093),(460,127008022667399),(461,67103426737414140121596054),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(466,8523595831),(469,127008022798471),(472,69823399088010775026008198),(473,8117526774061730963588),(480,12396716470724299653136),(481,109958746923080),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,47832447229977),(489,986377388634980484),(490,1531277205459083332),(491,119860593524899),(494,193520556818509),(495,114859759193977594887913538),(497,1148550411634614491),(501,824242854582845526),(504,1153054011731583152),(509,2150145887743171632728846970822662),(511,9408924968812025708745),(516,9445746397715199156279),(517,1153054011731607749),(520,124825649582289029129879566),(522,41375649474882910971036036131363414098),(523,9372026980362842874054),(525,900803495941939224),(539,871611341558262914637089013776),(542,1040445326866129032),(544,968375087236694163),(555,53332153114649),(557,14966317178),(560,6896712543703496560642099014475796),(562,1121512867729973332),(564,8301940153461960220805),(566,6937277362911205783909408464011289),(574,140202833797255),(576,1826943),(582,2150175607069564678944540112306220),(585,1085481871217778750),(586,41376907130371282048648358216305016929),(588,465523892287816603229916375061739807645702),(589,129661795582611912733114394),(592,66524144902180),(595,436899197473169428),(599,69521130793681955910107269),(607,2150173130585465956269840052797468),(615,3813571725788089097428966604677465285943738412),(616,517285692181539669490210655852863011962896),(618,14352044305545041469484),(621,792320012706857735963286274114),(626,14093884496543895789647),(629,82473305399323),(643,69521167628600769326006420),(644,8486484176836352336015),(648,29319919527918515348176916),(653,8043748803320638677191),(656,140202162659535),(657,8302034753246813462673),(663,77077913344508114605703313),(667,186922681524277),(670,193520556695625),(672,8523825246),(674,224307217989731),(676,9445881516150522241184),(677,3136225745947647672349),(678,1153045214564819104),(686,1071983719337238694),(706,8486470657789723353222),(709,9408852910117939150934),(711,33854018585804027250196524),(714,117655328317526),(715,12544240884268099321933),(722,13429734148748914294828),(724,15906472108),(726,572019281996030000),(730,122060220588179),(732,56826647007791321735487001621160362056),(739,140204444541103),(740,569517103424949129302930145412),(741,1144046262788145326),(742,1035932930072174726),(747,9187433421791803662420),(749,508967238280806448),(751,8892371093253453848753),(753,572019281995685941),(760,127007083274375),(766,131956428505129),(771,8301863588419735814289),(772,1013427027905683589),(788,14094352895096008949815),(789,1589824000480419869),(797,1751936540138848260),(798,27808430166937916458303496),(799,1751958533056086060),(800,1787965337157812228),(801,42373990418678982323712513161905283206),(802,1823994134176776196),(803,1842008532686258180),(804,529889419575265656379049426999),(805,229254348840980),(806,75264487748621263274688536),(807,1121528264114225206),(808,3547445),(809,14429184023),(812,3318029),(813,15089778950056423038980),(814,3481873),(815,3547409),(817,32040113270984077713154073),(818,544982287847432217),(821,3449113),(822,3514649),(823,3547417),(824,8523579479),(825,3514653),(826,3547421),(827,3383583),(829,314466089898014505589604278294),(830,1080964526151745657),(831,3547423),(833,3219749),(834,3252517),(835,4259615216634682837613041472982907440985489452),(836,3350821),(838,571993285771868281110839705736),(839,252559716987521837668862312452),(841,6247229765881803170348101124898822),(842,14942340130748496445506),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(848,18610368442077862137924355328336510980),(850,139654687866964),(851,136904230830164),(852,1148550411231920335),(854,421967749342159458715783104809592705564676),(855,26389956968468),(857,46732801359901),(858,15385134050509878386741),(860,3547447),(861,124826092304153396034289690),(862,4685909894469320687636),(868,3547457),(869,968375087236694169),(871,262470492369558262365773406226),(872,2662693),(873,3252585),(874,933438829734456717998400126994),(875,13422698563),(876,1878052727767605274),(877,2271904730338006202848682145497134),(878,14610298737421724516418),(879,66526158282805),(880,1711537190439657492),(881,1945622115810689074),(883,3318097),(884,277323052425788736680382013444),(886,1148522920622260386),(887,208915397255197),(888,210015244632126),(890,101167352111254),(892,572017632124321840),(894,8302034745000006516893),(896,80273342496875),(897,756685010740740136),(898,80273342496868),(899,1013422626637553797),(900,900800198816596040),(903,3579082725447514112020),(904,47834460495901),(905,954843394345042004),(907,1143994578694602878),(908,131951194325124),(909,15053034108739421585474),(910,3481959),(912,963850593599782998),(913,123709488201863),(914,277331515939669825596911108140),(918,47832447229972),(919,7416311779893550694533),(920,819735405523927094),(921,117655865270358),(922,1860040527677186103),(923,1035908187637710950),(924,684627416702812184),(925,1008886589873487968),(926,29319661219451688064327702),(929,3121529),(930,140202833797270),(933,80273342496881),(934,9150404781668655603760),(936,8523620437),(937,8892371098750474723463),(941,1013431426489106595),(942,109959283540009),(948,1013398437112283152),(949,28992069724),(950,13422764073),(952,378332608825884696),(953,279253416688271382),(954,1067469673879642310),(955,6247244621162274576897000062631940),(966,1585329197751640141),(967,7379368705414207340568),(969,98962556755993),(971,14021056786419528933453),(972,6247244621162274576897001472032774),(980,1878047778421514265),(984,124830113842983000930181145),(985,1117012568181407864),(987,9408956492909435781240),(989,140203907621071),(990,7268841412844082880644),(1000,8523817047),(1002,229254953082957),(1003,8855477605102074871940),(1004,1035946125218201747),(1006,69823399137570163210264708),(1007,176477790707732),(1008,2211045119104011747347490360803356),(1009,46732801343517),(1010,8523301086746065051783),(1011,1013427027905249413),(1012,7584055341),(1014,11807069261185710563529),(1015,8486159873128128094281),(1016,1711554781082427469),(1017,544988884782784537),(1018,954873635209912456),(1019,34088551882774),(1020,66524010659876),(1021,9445746392767196111008),(1022,1261030437329993745),(1023,9150409303414520447096),(1024,66526292402229),(1025,15436029993),(1026,1148522920622260345),(1027,1153061708312748153),(1029,9150490359409638965264),(1031,1531277205324840980),(1034,8523538487),(1042,32946918257610494450909188),(1046,69825498636373),(1047,5172559208745083154613084496306308),(1048,69824827285557),(1049,572008833413980185),(1050,33853944789817235360546820),(1051,36574138550910941405831221),(1052,140202431144086),(1053,169882734469149),(1054,1013427027905683604),(1055,72543482182154138043023513),(1056,508946892818948116),(1057,544964693916327944),(1058,1080982120351064196),(1059,77380661308241984993198242),(1060,1540353673946374169),(1061,1148541615004549255),(1069,1387164214124453908),(1074,74960817064825511073480744),(1076,5192928280801130270406843584348294),(1078,1040449725382860933),(1080,1040505),(1082,7859069664260307075112),(1084,954862087518232597),(1085,3568500366627193245553119452602600813567819780),(1086,8892344066157594222725),(1087,14648255077280830267396),(1089,9445818445962918887597),(1091,1116972980930379896),(1093,1144024264971296837),(1100,1085491218744918212),(1109,1387164214124494889),(1117,14906410421716353761321),(1124,227055661408311),(1130,193520556679185),(1135,824258248752439446),(1140,34156176199688194714189870),(1142,227056332455986),(1144,572019281861468208),(1148,2621495),(1149,93394205533679064938201132),(1150,210015244501054),(1151,210015244501047),(1152,1540282755446382614),(1153,126457260343417),(1154,124830114095224165166227543),(1155,1153045214363517088),(1156,3468379737509561810952),(1157,1540284404713701401),(1158,1387155418031472665),(1159,1387155418165714969),(1160,140202162643142),(1161,3383639),(1162,3383607),(1163,2547993),(1164,46732935602201),(1165,14899929223),(1166,3416445),(1167,62128917160009),(1168,486442092244721751),(1169,7564052382712138514580),(1170,3210116313280386637844),(1171,15237582629114559127614),(1172,66498963579883003948712076),(1173,3468379745755899019284),(1174,423386197285642265),(1175,1860056471401062422),(1176,8301998720048258031644),(1177,1540282755446104086),(1178,571987391796158472),(1179,1396149973036736534),(1180,423386199433338933),(1181,1531277205459083284),(1182,3383679),(1183,3137917),(1184,64987437555145122602213508),(1185,74961259836229473207877752),(1186,1040449724912943272),(1187,569503196165815055808589086760),(1188,69824827531319),(1189,1013428127551529110),(1190,1387137825643929625),(1191,1387154318519672857),(1192,1144045712428294318),(1193,69827109249049),(1194,1396185707164639254),(1195,995412079841714374),(1196,62871559102880144784670852),(1197,7822243730107432730708),(1198,1950105371587026969),(1199,833250051756556328),(1200,140204444491960),(1201,20737638508),(1202,140754199945385),(1203,2548021),(1204,1153061708514517182),(1205,3416405),(1206,436900846740611092),(1207,3121273),(1208,9445818456959444705440),(1209,1144031959807860761),(1210,68010010372119423368839315),(1211,127008023060646),(1212,45942944668496099384033304),(1213,3514721),(1214,77380144799410672321093833),(1215,53332622835760),(1216,963853893275656326),(1217,508962286787248169),(1218,3726521555206640369705),(1219,10330721647072387473413),(1220,127008023060630),(1221,3449173),(1222,27808430166961556428062732),(1223,1153061707440644286),(1224,8486515701484524347494),(1225,3137857),(1226,126458870571104),(1227,1531271707766267929),(1228,176475173322772),(1229,279252317176627220),(1230,6825997952935096811548),(1231,1387168612170965012),(1232,9445818456959310438560),(1233,118210788794515),(1234,17047142463),(1235,2891897),(1236,262470492037476332793191841836),(1237,116558702321757),(1238,136902620020788),(1239,50583239565337),(1240,7933005284632488460420),(1241,101167351906367),(1242,118210990096519),(1243,628937620404596812824566857753),(1244,4685968442364122513478),(1245,32038969473756370248589316),(1246,3449175),(1247,21476401329),(1248,6715299443305655746613),(1249,633898146196718174562193506440),(1250,112713432350856),(1251,3416373),(1252,833258850064728118),(1253,238718269719232532),(1254,382851051860410397),(1255,1153045214430617760),(1256,3579060210201847570461),(1257,959379434061930643),(1258,83571004809240),(1259,131951596871704),(1260,1121512867729408024),(1261,131951059410985),(1262,572024230267830320),(1263,2531376),(1264,102770058244436240212721693),(1265,3514709),(1266,1013431426018992285),(1267,991280),(1268,1013427027636887685),(1269,4564091872093458728512109260570781),(1270,1878047778421514260),(1271,170430141227061),(1272,1144046262788087982),(1273,69823362217059869143662726),(1274,436900847075893284),(1275,60150848751905175040630933),(1276,999920078253432979),(1277,572019281995743273),(1278,4685909891718528278550),(1279,14093884496544566927454),(1280,5571195963677308502036),(1281,69825498677335),(1282,1279075622433488908),(1283,101166009729078),(1284,1144046262788145329),(1285,9371635123209427206198),(1286,1040445326731427912),(1287,28317776302989068642130713966038496449290116964356),(1288,8188166206),(1289,8188272732),(1290,8855392002071988019253),(1291,549489735631142932),(1292,208914793406556),(1293,31133049917337438513209366),(1294,959379434061930644),(1295,7416311777694326096017),(1296,7416419872882147139732),(1297,5704687645),(1298,2621617),(1299,262466865186185465618499870747),(1300,572007733902327846),(1301,116561655005225),(1302,968382783952445607),(1303,21475287088),(1304,1391682107537244198),(1305,12544222867120810532889),(1306,17047216301),(1307,3691421734),(1308,69822679760934),(1309,76772545497186835645505589),(1310,3121214),(1311,187473980727316),(1312,21475762193),(1313,828746453202690069),(1314,7416419867934143488133),(1315,833265998702510121),(1316,1080947480230961176),(1317,1787965337627713540),(1318,227057674731575),(1319,1724930340168548422),(1320,21475876912),(1321,3137847),(1322,38387896201690914952200230),(1323,50583239565332),(1324,1040492),(1325,25703735388),(1326,549492487162134608),(1327,67076719607888),(1328,169328482099236),(1329,841871770085465685639771848786),(1330,109961632096284),(1331,508962289740382281),(1332,1396149973036736550),(1333,139652339761236),(1334,213862125658156),(1335,5608458786578872213528),(1336,3514711),(1337,9187564043223360847926),(1338,436899747228860438),(1339,123159664648288),(1340,240188476179795579523613900804),(1341,83570467348504),(1342,3579091739247999860806),(1343,1396185707164639270),(1344,40047354588792888876169521137840078981),(1345,25502408796),(1346,67076719362077),(1347,2621567),(1348,59380138213456),(1349,1085491218744901768),(1350,123709488226502),(1351,544994934714441748),(1352,53332622934078),(1353,175926021529617),(1354,3136315825087020564500),(1355,123709756727494),(1356,34088417640468),(1357,1585329197751697481),(1358,77380144857956366622785709),(1359,67076719624284),(1360,118210789040275),(1361,1153054011731607725),(1362,2629913),(1363,136903559659604),(1364,175929444253737),(1365,1153054011731607756),(1366,9150553435095270719608),(1367,8188166192),(1368,69822679785510),(1369,9445746396615486472337),(1370,3800421137435417001991),(1371,3468402264857574031380),(1372,1878056576125149225),(1373,208915397484589),(1374,4685981935568670859284),(1375,229253879078941),(1376,14647012062339038109700),(1377,1711554781552222228),(1378,12544240884268099321929),(1379,414377898519330836),(1380,59380138213463),(1381,841859679720464892721931894838),(1382,229254348840996),(1383,1080956277062672457),(1384,1261048030589820948),(1385,1261030437330010129),(1386,900819986737045558),(1387,6789217058628868120709),(1388,119860593524836),(1389,69827176570981),(1390,123314603042287727034376258),(1391,6641584521856076283929),(1392,53332018634777),(1393,139646433370185),(1394,139654083887177),(1395,12819284141),(1396,109413756493959),(1397,1585320401457291344),(1398,16107765801),(1399,21542830172),(1400,25502122067),(1401,229254349103172),(1402,139651399876734),(1403,8523751525),(1404,153940822007828),(1405,391843407707971604),(1406,1966243),(1407,131954818482288),(1408,11363577184513824161817),(1409,572003885611655193),(1410,140754199961753),(1411,833265997897203765),(1412,900812292034961448),(1413,508954589400342536),(1414,170430141227046),(1415,1860056471401119795),(1416,314470321470415540720478142508),(1417,3394583760612538630164),(1418,571983542633021448),(1419,1265559329550417942),(1420,1153045213624393821),(1421,2039860),(1422,9408924968811555397777),(1423,63143380714054040361817224126887534617),(1425,279249566853939220),(1426,170427993604121),(1427,7933005276386017091719),(1428,1396146124611698710),(1429,2150098843603716468584700197396484),(1430,34088551882790),(1431,15237402456538739040278),(1432,127004734316679),(1433,328789163828781078),(1434,8523579447),(1435,1157562006184059030),(1436,1261037034399662085),(1437,34088417640484),(1438,3579091736498750930966),(1439,1819630179841818665),(1440,1711434936194211932),(1441,117661166649385),(1442,139651399532585),(1443,72543445338190188596600882),(1444,235301662793748),(1448,62870046267194771252543621),(1449,117655328178249),(1450,116555816534057),(1452,170981641928745),(1453,127007083225174),(1454,170427993727014),(1455,140754199847065),(1456,11438062289673565954101),(1457,25636626526),(1458,60755274673633356132974724),(1459,1540282755445891091),(1460,8043748802220925706402),(1461,8523620444),(1462,1697926885352685630),(1463,69824827506758),(1464,436899747228958790),(1465,9187383865151929393300),(1466,21475172369),(1468,26297272838396777641328665),(1469,1540298698834763846),(1470,45944568198180356173242421),(1472,9445818456958974943392),(1473,122060220588185),(1474,9445746396066401747101),(1475,991287),(1477,72845344589573134576918664),(1478,828750302635278469),(1479,136905372737720),(1480,101167351193623),(1481,169328750534676),(1482,1148541614467260563),(1483,846777897163235461),(1485,116561655242836),(1486,1035945576267300947),(1487,9187564016281567674422),(1488,9445818464106471563440),(1489,16107118633),(1491,1080963973643952151),(1492,69824827531293),(1493,29058646064),(1494,9408668240540165488790),(1495,72846082459336082153635976),(1497,69824827506710),(1498,1085491218744918152),(1499,1531270608053510173),(1500,1117024664419237929),(1501,508962289404592145),(1502,8523538480),(1503,8892371098750474584199),(1504,25636626519),(1505,8120680496),(1506,8523817008),(1507,140754602934335),(1508,93701196901639459355156502),(1511,139654083887225),(1512,131953610137654),(1513,139651399532665),(1514,13422764145),(1515,109963377582134),(1516,116561655308372),(1517,131955623403604),(1518,16108011641),(1519,123622995624126564679229460),(1520,109963377180735),(1524,1148550411634270377),(1525,29140413972516),(1527,193520556802139),(1528,21475762217),(1531,1396149973036507155),(1532,136347495833641),(1533,16643924009),(1534,15089819494548301324294),(1535,193520556793941),(1536,153937332346899),(1537,954862087519248519),(1539,3394583749619435642900),(1540,140202162643145),(1541,1144034165945630846),(1542,62871559003799854209179781),(1543,454897650782060585),(1544,153933305675783),(1545,14647975849154721423385),(1546,1261048030589820950),(1547,9371914363979785339006),(1548,1396185707164639257),(1549,1720444884832075831),(1551,193520556744784),(1552,3113067),(1553,208915733028965),(1554,1711484415157084244),(1555,25502244956),(1556,25502122043),(1557,1720444884831576111),(1558,55531511586857),(1559,69826572492887),(1560,2271892346101135253292025345753104),(1561,127008492937417),(1563,29319919473868719998050326),(1564,66522131365896),(1565,69824827170833),(1566,130857387614409),(1567,1148550411634532553),(1568,14094897809210108289103),(1569,208915397386285),(1570,21475876923),(1571,108312969494662),(1572,2621499),(1573,7932928713543084351635),(1574,208928684867629),(1575,9408956497308086419646),(1577,1148550411634393254),(1578,116561454145668),(1579,1040476),(1580,8302030245798761267240),(1581,1153061708514443471),(1582,9445881505702342918306),(1583,139652338819167),(1584,2271899778577775274351287710793772),(1585,68010121102126211715899504),(1586,815204864639705113),(1587,118210789040263),(1588,53332622934064),(1589,118210990366855),(1590,140203907670214),(1592,140203907670182),(1593,1819512527466668073),(1594,117655865049129),(1596,69827176415294),(1597,753723),(1598,631424382328659081766752018552),(1599,3547198),(1600,34086538362900),(1601,34086538346504),(1602,1040449725382860936),(1604,936859236700463249),(1605,50583239688254),(1606,176481749901320),(1607,100060457517097),(1608,16107765881),(1609,123323420617485105863778370),(1610,124830114018639879542071318),(1611,8892371088852520714312),(1612,1896029188494884872),(1613,193520556818517),(1615,193520556818461),(1616,3579091732646768853000),(1617,1080983771162443888),(1618,571987392802979862),(1619,59377789100054),(1621,1085478024403624071),(1622,7248511024),(1623,1040455223679312073),(1624,1040453574143320214),(1625,1040445876621942919),(1626,954873635209805956),(1627,1040440377788924038),(1628,114362699792517),(1629,954877483903688902),(1630,9445881515601102094542),(1632,1932097572764819485),(1633,64080743203954847623741572),(1634,936859236566376601),(1636,8818579612809165349060),(1637,123709756727431),(1638,1035945568818085929),(1639,833265443577184296),(1640,21475221521),(1641,66526963810396),(1643,7416320781044350500996),(1644,968373436022988947),(1646,170427993702425),(1648,1396172513025081391),(1649,1441321209106374676),(1651,1585320401322975249),(1652,21475205137),(1653,193520556703823),(1654,140202431144134),(1655,1585320401322893335),(1656,3407993),(1657,2793593),(1658,140204444598503),(1659,122608969900183),(1660,693278461670276506360238907417),(1661,9445746393866841956512),(1662,1085484621943611528),(1663,9445881507354093740240),(1664,169328750534692),(1665,9408961005855583166665),(1666,60754721230774898969837608),(1667,140754199961769),(1669,594271974722051058706913894536),(1670,1035941177416278183),(1671,7139670653093635932187386523795500),(1672,66526963736643),(1673,34088820334614),(1674,1540298698834763798),(1675,131952670613544),(1677,6789122479188067098757),(1678,6789122481387425898629),(1679,118210789040281),(1680,140204444623032),(1681,436899747228958742),(1682,1540298698364862486),(1684,1445703312832929799),(1685,188022595969049),(1686,828750302635262087),(1687,454897650916302889),(1688,436900847076171798),(1689,15385039467770274029593),(1690,6198813158030546354216),(1691,136905171460193),(1692,193520556761168),(1693,136900472635432),(1694,1040449725382860996),(1695,8855450585157538005193),(1696,9445818463006959935664),(1697,572008835427319837),(1698,53332421566486),(1699,69827109437502),(1700,9445818456959444656288),(1701,657599221734367273),(1704,1720444884026662999),(1705,544969643463712790),(1706,15089733919008555704326),(1707,1040448076115468489),(1708,69824693067805),(1709,169328482099220),(1712,436899747228958775),(1715,15503483006),(1716,7416311777694326096007),(1717,1261055727976554521),(1719,193520556802135),(1720,8486502191234996043910),(1721,1080980466922324041),(1723,9445818456959444811977),(1724,436896997912944662),(1725,990909029500035205),(1726,1148550411634614494),(1727,229254684647492),(1729,77380144799410671112659097),(1730,14610298739071461736514),(1731,69824693125149),(1732,66524144902166),(1733,981897982155882520),(1734,140203236384969),(1735,3539065),(1736,968374535467376775),(1737,77077913344508114605678737),(1738,8302025743298712903840),(1739,188022327369750),(1740,9445881516150522241214),(1741,8855419053362740609158),(1742,131956832010361),(1745,1387155418031472669),(1749,3210102802479491235860),(1750,14430101654),(1751,3210116313280386867225),(1753,4685909895569302020121),(1754,4501446951832146821140),(1755,517280375472380627374134697397609155411974),(1756,140203236450511),(1758,1878051625705553965),(1759,34088551858198),(1760,3691397142),(1761,3691421718),(1762,13909236889828251287559),(1764,936859236700594329),(1765,1387155418434150425),(1766,2150098843603384418180325745795078),(1769,153937466564616),(1770,9150292209824074612856),(1771,66522131382292),(1772,1711543788449021997),(1773,126456051998774),(1774,3137598),(1775,1144037465621504206),(1776,1153045214430625887),(1777,262463237744553761983627837444),(1778,1261048029516054545),(1779,1783634381123584046),(1780,1040481),(1781,140204444623079),(1782,1040449723704877209),(1783,1819630178432139305),(1784,963862685005815845),(1785,1085498366040055973),(1786,178283314408939000453610389508),(1787,423386199433322521),(1788,1008926177124515936),(1789,262474421489161483201370275844),(1791,954848886466486293),(1793,990909029500002437),(1794,8117526773515532419205),(1795,217710416355372),(1796,1540282755446358041),(1797,15973802023),(1798,152458630924802334858062705820768063848457),(1799,828750302635253896),(1800,11437445230550093045801),(1801,1720444884228038718),(1802,7748194942240954458372908090081324),(1803,27808503967456348474646548),(1805,1387164214124421140),(1806,8302034753246343700625),(1808,7859141725702904152197),(1809,1387146621938204677),(1810,2150098843603716459575852614696964),(1811,846844681832268992830538719254),(1812,56826403581734853130793640006887981060),(1813,7933059319581075726472),(1814,9445818464107209957521),(1816,7932928714642595979400),(1817,15089828501747556081668),(1818,25502253115),(1820,1720444884228038750),(1821,8458012418422933938065183636357126),(1822,9150598491986426708088),(1823,101167352037399),(1824,1035949974515990728),(1825,2211017883516157902312198535028742),(1826,175929444253741),(1827,38387195184885916366184496),(1828,1387137825644027909),(1829,9371783759592135377046),(1830,15385134030717125566490),(1831,6937351691901245574964989965533191),(1832,1819524075560099884),(1833,208914457788467),(1834,7859218300090709098629),(1835,17614238560735380151424580822902341649),(1836,53171270007002193434237173107114999825),(1837,12987016787982040137801),(1838,54408155911284314405404804),(1839,77078208559968937636864160),(1840,15089733919010300411908),(1841,1819512527802261548),(1842,9371959419221405409406),(1843,13909236889828251312135),(1844,981897982156013608),(1845,6715425574331791884309),(1846,169333045501988),(1847,9445881516150924902604),(1848,8301940156211544694937),(1849,8264952076524132671509),(1852,8855247886883912065045),(1853,810733705034899477),(1854,684602124646391829),(1857,8523522077),(1858,153937466564628),(1859,8264848494286016135264),(1861,14315123785353289572356),(1863,1153061707239252167),(1864,9445881510102470025350),(1865,9408924972110761762992),(1867,1387164214124494893),(1868,136899398893592),(1870,1720550988039798831),(1871,6789212563826810364070),(1873,1144046255203999785),(1874,9150287705672744869909),(1877,1148550411634614487),(1880,132506654728358),(1881,9150598491985956544632),(1882,9150598490336890331256),(1883,77078171598925696362324088),(1885,15503909071),(1886,53332153114646),(1887,53332153114679),(1888,954876933946015876),(1891,1144024264971444265),(1892,1013431426018943123),(1893,9150404785519161172053),(1894,238050106089480),(1896,77380661411839072690700390),(1897,9408956494009484279928),(1898,1153061708514517087),(1899,15385134052159347138580),(1900,8486466154740724072582),(1901,42208039743296160667176812781859414037),(1902,77077839584549018143350918),(1903,74961702832839809687953528),(1904,3468379728163712974868),(1905,15384967392581633867781),(1908,486435492557373469),(1909,262471398990104467996261335084),(1910,382851051994652701),(1912,508920503130529800),(1913,66522131382280),(1915,1121528813467279513),(1916,68010231796101449700802584),(1917,1540353681462583378),(1918,633898146196736192809128214704),(1919,42539859922287483174377843441900109844),(1920,55617339931263981879066724),(1921,175929444253713),(1922,21475762221),(1923,1121523313090568342),(1924,1004350551364132917),(1927,136355548954697),(1928,1040440377788924055),(1929,123153423269929),(1930,16107503737),(1931,131956428709984),(1932,193520556679241),(1933,92369178271768),(1936,1071983718800367782),(1937,77077507502626044510847176),(1938,238710573137821704),(1940,1387164215198261268),(1941,1544790203229970452),(1943,169880385167380),(1944,999920078253678749),(1945,139653412798505),(1946,83569796259864),(1948,572008833883742228),(1949,1117019159478968361),(1950,136354877866025),(1951,136347495505961),(1952,7748194942240954539450896461873196),(1953,1117019159478738985),(1954,1080990361252044841),(1955,16108011561),(1956,131956831289385),(1957,126451421315113),(1958,1035920280856076328),(1959,85769490604060),(1960,131956832010408),(1963,14647043593583743614985),(1964,2150158270771006118239079124811820),(1966,9445746396615687774361),(1967,1117024657037123625),(1968,1387137825644060713),(1969,4685896367175616561172),(1971,571987392802979860),(1972,9187383865151929393302),(1973,9187564039927510933664),(1974,83567782993944),(1975,6789108968389184987272),(1976,83569796522008),(1977,1144040757645942885),(1978,131953609990198),(1979,1080973868644737096),(1980,1080990367828713544),(1981,1121498023382663192),(1982,1261048029516038161),(1983,15385039467768931581957),(1984,1013429776953188485),(1985,126450682896425),(1987,4462657530877443005536684248989828),(1988,680096876221620306),(1989,6198808653876867432469),(1991,11843233081519421972505),(1992,139653412798577),(1993,123152215310409),(1994,131948912369737),(1995,8486204919017993052181),(1996,1842034377115516977),(1997,13423149177),(1998,126455112474664),(1999,15436415097),(2000,7181353014),(2001,1261054628464893974),(2003,139653412798585),(2005,126454038732824),(2006,85770027982876),(2007,15436374137),(2008,126457259958373),(2009,15436677241),(2011,8781690599669909995652),(2015,1035908187637710889),(2016,1396198906136027189),(2017,8855198339041673674776),(2018,6641530511650326749316),(2019,69825297031188),(2020,1121476580557750356),(2022,123151745359913),(2023,228704257253396),(2024,109961363660824),(2026,8523817052),(2027,136901412159542),(2028,1013420430231478408),(2030,423386198627786759),(2031,1117002666804650025),(2032,8191345273908451582099),(2033,170427993727001),(2034,9482774998797564297366),(2037,92368641335345),(2039,1076480171736342663),(2040,1387164214258737193),(2042,153933305790469),(2043,9150485859658302169097),(2044,3726481016211514793992),(2046,1261055729318830105),(2047,109961364316184),(2048,1261055729318699025),(2050,67707889638215354966122592),(2051,53332153073719),(2052,7674750867053080682641),(2053,936859236566245521),(2054,1261037035473543173),(2055,21475205161),(2057,14499618258134516482092),(2058,85770027737116),(2059,1144040762612105337),(2061,1035937875659530264),(2062,114362699776135),(2064,1085487370991116421),(2065,122406174444903459155230726),(2066,12618036868861837647879),(2067,1071983719270170824),(2068,13423108217),(2069,25388475337674377253666820),(2070,277330607474187983474303238160),(2071,136347495751753),(2072,1117024662405972009),(2074,1148541614467506329),(2076,1148544913673740489),(2077,1261090910469521416),(2078,8523825260),(2079,12545173129390964776980),(2080,25301041260),(2081,1585320401323032655),(2082,67078330261589),(2083,2150165698411241641351949769031684),(2084,252559716987521837669197955076),(2085,995412629462950021),(2086,116555145445449),(2087,127008694264015),(2088,1013427027972497541),(2091,117661166936150),(2092,896320791733518471),(2093,123709488226505),(2096,6247261965319256779952525995556870),(2098,14611532732516656332844),(2101,123314344747336098625716290),(2103,968374535534575763),(2104,8191322731717166416004),(2105,3407999),(2106,4685927905018734092313),(2107,123709756727446),(2110,75264155635147807174869089),(2112,139652204601428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a590c0f91d09 0x206c5a5c3911a06 0x2c7c3ac866f1642 0x15e42338577102e) (w 0x2c2a58fc5791a76 0x397c4b94b0b80f6 0x71423d8b0b1126 0x32e4550874a9617)) (q (w 0x2c8622883911966 0x22d459088411125 0x17cc45280f91616 0x2c2e03b8ef09083) (w 0x1e0442084a5135d 0x17cc45280f91616 0x193c1468b1f103e 0x2062326cb1b0c9a))) (q (q (w 0x1f8c45248419446 0x210642085790542 0x17cc4208f4f0f69 0xa3432685f500a2) (w 0x1da404c8d0a8c9b 0x2ea461d87cb0f0a 0x17fc317841711ea 0xed2420c8ad05f6)) (q (w 0x714228852b1df6 0x298c2378785094a 0x244c33689e30ffa 0x2a5435186ab06c2) (w 0x21043d58e790592 0x22b446b81e308ba 0x2d2c45e446f80a2 0x17cc4138aff08de)))) (q (q (q (w 0x193c146864d0bea 0x19362f98a1488df 0x17d402888cb02ba 0x2ae438647fd88de) (w 0x210627184b11936 0xd4414c82931a1d 0x17cc2324a639892 0x235c3fe87ab1082)) (q (w 0x17d402888271196 0x1ff6146864f08de 0x1f5a531c4e314c5 0xa3456747d7908a) (w 0x347c50a4acf91ae 0x2b3c44d85f30722 0x11bc2fa80511196 0x1ff63fe88bd0c9e))) (q (q (w 0x324a567cae11a75 0xe4420b4aff8c8e 0x1e4453d87fc882f 0x29ee146864f05f6) (w 0x2b3c2f98ae116a9 0xbd402887fd051a 0x2c6a17ac64f14f6 0x186c20b4a7b959e)) (q (w 0xe4469b848b0bfe 0x53c4c48b08882f 0xa3440f8a7b0f22 0x142327c7fd0c9e) (w 0x17cc20b4a7b98ca 0xbd632782f515da 0x1d2a327c1310e79 0x60469681470116))))) (q (q (q (q (w 0xe8c016408b82f6 0x15e445a85f3114a 0xb63fe82f515da 0x17cc40c84b11591) (w 0xb440f881b0b36 0xb617a87fd051a 0xb446185791039 0xb6146846f0ffa)) (q (w 0x32ac2298cb90e75 0x271c3608b750efe 0x22441c88aa10592 0xa360f1857f01f2) (w 0x53c4c4857f1121 0xb4353828d0f42 0x2dd2146c8c310a6 0x233a17ac0f91332))) (q (q (w 0x17fc237c62d1876 0x228c17a87a105f6 0x2244229877f0be6 0x3540e087c48e7b) (w 0x2ef414880bd1752 0x844107877f0132 0x37ac6ab846f119e 0x22443d082fb0bfe)) (q (w 0x214c46181e30e7a 0xa3445988a3005a 0x83e79782c8817b 0x228c05e821181f2) (w 0x230c0f1828d1166 0x1e8205ecfcd0be6 0x25dc448428da0ea 0x17cc4518ded051a)))) (q (q (q (w 0x29dc6f588cf0416 0x20746f588cf1186 0x2c6c0168853017a 0xa362eb88a0817b) (w 0x3202237cb8f0059 0x3f442ebc0f90662 0x14409285f31456 0x1cf623782fb0bea)) (q (w 0x2c227886d02ad 0x130c007474b8012 0x1d2c39e477f8996 0x11be23782fb005a) (w 0x213239ec44f1385 0x5bc39e87fd8afe 0x32dc2ff8a4702e2 0x18cc23788550bea))) (q (q (w 0x11be10c8009005a 0xbe43c885d71031 0x14409285f305f6 0xb45c7846f0bea) (w 0x204477b81548baf 0x2c016846f0bae 0x29cc016446f8012 0xbe45c745d788de)) (q (w 0xb44cccdeb1056 0x227a4e1c5d708de 0x37ac17d857f0e96 0x270c6f588db171e) (w 0x11be016846f0bae 0x78c46082110f5d 0x236c4588c171416 0x11bc2f989991bd6)))))) (q (q (q (q (q (w 0x2e7c01685f500a2 0x2a52108c02d0a8e 0x39ac5658a3f0a7e 0x2b5422e885500a2) (w 0x39ac4d28c808a7f 0x184409287950bea 0x2f42f9884f0422 0x27cc67b89708baf)) (q (w 0x18c1af873d0292 0x2e3c0b8816f1e22 0x18cc3ed85d71dee 0x175e05e846f005a) (w 0x3b245358e7b14ad 0x55c25280510c22 0xbec31985f50a52 0x55e031839d089e))) (q (q (w 0x35043a5c5992079 0xdec1df809f019a 0x55c28583cb120e 0x18cc308839d089e) (w 0x180403182f905f6 0x1c0c2bf8708813f 0x27c0a883910e0a 0x156c2ab80630b7a)) (q (w 0xb4108846f0be6 0x175c5c782e305f2 0x2f204fc0bd005a 0x3f3a0abc02d171e) (w 0x206c40f88171a66 0x37ac57a421181f2 0x18444b9446f805a 0x55c17c828d08de)))) (q (q (q (w 0x16ac71645d78be6 0x16642d188fb0ef2 0x218c4db82c905ea 0x175c2bf81e3112e) (w 0x8445a1846f0c22 0x1442f9828d01f2 0xb405e86330bea 0x1fb2108c15705f2)) (q (w 0x1b043ac860b0b32 0x11be30089c70ca2 0x175e02880f914d5 0x175c16482271be1) (w 0x37ac2f9805108de 0x2be22ebc02d0c66 0xd8435583bf0cda 0x3e422e8a950592))) (q (q (w 0x236c45888c103c6 0x113c6f585d71332 0x17d402885f30422 0x55c17c802d017a) (w 0x3e47e38af48423 0x1afc5878b3a8baf 0x22940f18a870662 0x135c2eb88191162)) (q (w 0x8441658989091e 0x17d402885f3013e 0x8460ab82f9017a 0xe2c17c8f6d0f21) (w 0x175e0ab802d017a 0x1de64838ef90a65 0x1e7c3bc81c514dd 0x11bc16489891cf6))))) (q (q (q (q (w 0x175c3cd844f1aae 0x27640f18deb0f5e 0xe2c10887910f46 0x17d402885f3013e) (w 0xbe401680bd0c66 0x89c428415782ae 0x27c6f588611312 0x2142108c02d02ae)) (q (w 0x3f1a29fc84f0a7e 0x14fc24785d789ae 0x213c0ae80511cd6 0xb404f8a730be6) (w 0x27e2fa81570422 0x3bdc40882110ff9 0x55c42a809f0f2a 0x2e7a04fc02d017a))) (q (q (w 0x27c01685471bd2 0x55e2fa8304817b 0x1d7a108cd070179 0x1e7c0f18d51159a) (w 0x1ebc17d87910f46 0x14fe17d84b115c2 0x2cfc03590230591 0x4ac364866f0ca2)) (q (w 0x20646a881e30eca 0x22a443388b11142 0x17fc29f89d9114a 0x84405e85f500a2) (w 0x34dc2d58deb0be6 0x28b2095c02d013e 0xb5605e809f05aa 0x42042588b6b15e9)))) (q (q (q (w 0x17fc16a855b0722 0x27c6f585f30422 0x41f2095c12b005a 0x2f417d809f029e) (w 0xb565708a7a8423 0x276229fc5f515bd 0x37a404f47798be6 0xd2c4c988fc8fdb)) (q (w 0x23ee4a089888ffb 0x27c483cae10d49 0x18b43f685f500a2 0x1424b8c02d0256) (w 0xd450549739082 0x25cc415820b1e0e 0x119469b88c10bba 0x1ebc17d85f30422))) (q (q (w 0x27c05e85f512e2 0x4ac31687ed11b6 0x1c346b7402d805a 0x2f657087ae813f) (w 0x117401684b11ac1 0x19a41d481648257 0x34cc09b80f91b5e 0xb45af88db0f5e)) (q (w 0x18cc5724211913e 0x227c09588cf0422 0x19b472784988423 0x12e425589151226) (w 0x243c4d786a30d56 0xea622e813701f2 0x2745108d0b0fe9 0x1ebc24cc1c30606))))))) (q (q (q (q (q (q (w 0x151c4e687cf0752 0xacc22e846711de 0x18cc01682110746 0x2d7c1d487ae8fdb) (w 0x23bc01685470fda 0x10523f6c2110746 0xc0c04e849518be 0x1fb446784b1017a)) (q (w 0x117423380510422 0x27ba05ec5f51182 0x236a108c6a3122a 0xb4159882b1156) (w 0xb402888c10422 0x227a05ec0bd0bea 0x25c7b7441595c6 0x38c3868ce70f12))) (q (q (w 0x1acc52b8d7f0f9e 0x1ebc181888b0962 0xb4159889f15c2 0x1f3a3f6cb451056) (w 0x129425d8175038a 0x278c7be84750f12 0x243c69986ab0cd2 0x236c44587af01f2)) (q (w 0x23d43f688cf1dee 0xb45a2882b082a 0xe5a0bacb1b113e 0x17d43c9439781d2) (w 0x105c1d88a80882b 0xc0c04e87dd0fca 0xb416884150f5e 0x2f40ba85f508ce)))) (q (q (q (w 0x19b4097815e8763 0x19c48780f90d56 0x39946e483bd0f5e 0x1441d888cf195e) (w 0x5d41c8802d0bea 0xb41688945017a 0x2f635280bd02ea 0xdd20bac2b31305)) (q (w 0x356a1bac00f2096 0xc8468943b1938e 0x1aae2f988ac882f 0x2a223c9c2a312fd) (w 0x180c52e47dd8b3a 0x3fbc1de47e58952 0x18a23f6c3bb0ab2 0x28a43a781f7127a))) (q (q (w 0x3a62314c6011506 0x181c3bd49458606 0x2af447880e30546 0xcac30886ab0c6e) (w 0x3a642f988a5005a 0x37a44514971928a 0x17fc2f989710c66 0x25142ff4971928a)) (q (w 0x25fe0928dc092e7 0x223404e849502fa 0x228c15982bd0aee 0x17cc45289730c5e) (w 0x2f46f586ab1d32 0x1256016894512e2 0x2c6a4a2c2a31959 0x3bdc45e4495892a))))) (q (q (q (q (w 0x252447a49718f3e 0xc0c5af8b8f0c5e 0x3a740a24973805a 0x1ad437186c10ebe) (w 0x117415982d10326 0x29820a2c32b0c02 0x51429d853912c6 0x3c246be41458c02)) (q (w 0x13c43af88fe8a73 0x18a41ad8d850d6a 0x5142c4871f0da6 0x1eac29c80bd0c02) (w 0x151c2fc89730f4e 0xacc10c82d10326 0x117401685f500a2 0x2f20a2c971092a))) (q (q (w 0x232c4598deb1292 0x51624a802d028a 0xacc1adc1431b81 0xb42fa80510a73) (w 0x18a405e453b9166 0xacc2ff862f0b13 0xd6c01646d3805a 0x1b8e028802d0566)) (q (w 0xa8c07186070ef9 0x2f419588f1157a 0x1e7c1818b5f0c5e 0x51429d86e3005a) (w 0xd6c45a414580a2 0xb402882b3028a 0x192445e41458bea 0x22d431480bd1bd6)))) (q (q (q (w 0x17d402882b30bf2 0x125409584b1005a 0x4ac24a435b828a 0x4ae1ad879f028a) (w 0x49430c8a5312a9 0xcac245849109ae 0xd6e2588494828b 0x412229dc1f71471)) (q (w 0x29fc07680ff04e2 0x1ae44f6834912aa 0xd943b2875f0d92 0x25dc2d5879b1836) (w 0xb440c985470aae 0x1e8c29d832b0432 0xacc24a812b0c02 0x9c601685f500a2))) (q (q (w 0x3741f9830f0359 0x171c321833f0316 0x246c24781551a06 0x122c31185290c4e) (w 0x2f431784ff1bd6 0x1e84359878b04e2 0x4ac24a82d106b6 0xb42fa80510566)) (q (w 0x106c3d141ad894a 0x4ac6f587ab1a06 0x17d402882b30b12 0x1eaa138c1ad005a) (w 0x183c3d1859b1bd6 0x1e846f480bd147a 0xb419481ad04e2 0xa440ee8bea835b)))))) (q (q (q (q (q (w 0x1c6404880350466 0x122c24781590292 0x2f46f58cf50c36 0xc0c2ff802d0566) (w 0x154c74f41598756 0x1b6a138c9f11412 0x3a7460d85d3081a 0x1d94610860b0692)) (q (w 0x245435c891d0d7e 0x7dc53f8a550d62 0x12e425582710aae 0xa2431b86d30c02) (w 0xacc16881930a8e 0xcac30885ff00a2 0x14ec2ab4271805a 0xa2601681590566))) (q (q (w 0x18643b286510581 0xd7c0a4848f09ae 0x154c117803503ba 0xa242d585dd028a) (w 0x3aec0ac832b04e2 0x6b418185ff0756 0xb42fa80510566 0xd6157812b092a)) (q (w 0x17fa095c14d0e31 0x18cc01682d102ae 0x1e8c52487a1006a 0xb20a2c0350f22) (w 0x37ac2fe41578652 0x230a0acc035103a 0xd440e82a111e2 0x6b60ac80bd005a)))) (q (q (q (w 0x8e414989850b49 0x103434a86db0e52 0x23fc30a849707d2 0x1d9454182398c16) (w 0x144159821b0eb2 0xb440c985470bea 0xd440e88c702ae 0x56405e8601005a)) (q (w 0x276c1a34159835a 0x27bc45e41ad838e 0x1b040d6852d09fe 0x3fc435189c7122a) (w 0xb43178deb11ae 0x2a0c610823884e3 0x180410d87590eca 0x8e615982d10326))) (q (q (w 0xa262e284130abd 0xd5c2609077168d 0x14c42a682891946 0x13fc5d388bc8513) (w 0xb640fb81250512 0x245436081ad14d2 0x235c7f886a3138e 0x18bc15982d104e2)) (q (w 0x55c11c80bd1bd6 0x5140ac8547005a 0x206c35c89ee835b 0x39a447f84f90eca) (w 0x273c296844909ae 0x12944ce81c31eba 0x2f440c86290976 0x2e3c3198deb0be6))))) (q (q (q (q (w 0x17e415981ad104e 0xd40a28159005a 0x4ae095848e835b 0x28420d6c1ad1635) (w 0xa2630082718b36 0x29fc2d781fb1b6d 0x24544e388ff1836 0x1b043ac876501b6)) (q (w 0x2aa410d8ca50d7e 0xa24469881f0542 0x17d402882b3157a 0xb40d682d10326) (w 0xa2601a81570c02 0xb0c14b804f1b99 0x391453482d90582 0x1b2435c86510692))) (q (q (w 0xd2615982d10326 0x20640e18ee90f69 0x15dc40b85f31cbe 0xd243ac860f094a) (w 0x207c2cd82710c0a 0x14415985cf1046 0x3892138c02d0bea 0x181453482d901b6)) (q (w 0xd2615982d10326 0x1cd40cd846b0205 0x18ec2a2830d0cc2 0x7ec06d86471c4a) (w 0xb440c98a6905b2 0xb0c16081e10692 0x245415989c71ec2 0xb0c0f083490c1a)))) (q (q (q (w 0x271c48e8f610582 0x1afc36088d3122a 0xacc1388aa90af2 0xa2405e85f500a2) (w 0x55c0168547035a 0x5160a28159006a 0x123a0acc5f700a1 0x8e2095c12b0292)) (q (w 0x34bc02841ad8656 0x10c480342398bea 0x18341a4906084e3 0xb440c987e90c1e) (w 0xacc54c8b3b0056 0x30844e386bf122a 0xa261a586c1123a 0x4fc14484b714f1))) (q (q (w 0x2a6459d802b01b6 0x1443fb82b30652 0x17d40a2802d0652 0x209c11c88d68513) (w 0xb401a83290512 0x37a405e40359bd6 0xd7a01ac145006a 0x32e205ec77f1d92)) (q (w 0xa3c06941459f02 0x1fb2069ca090b96 0x366a030c05500c2 0x2aca11cc019002a) (w 0x112c2914289838a 0xc360978166851f 0x301a1a4c5af11d1 0x78c34743578652)))))))) (q (q (q (q (q (q (q (w 0x2a6459d812901ea 0xb440c9832b1b7e 0x2b8445041298566 0x16446da435b9166) (w 0x3e41d4845d0b26 0x39c7ab43a98566 0x337401a43ab82ce 0x24540168b1b0566)) (q (w 0xb60ab834b0d7e 0x49401ac32b0fed 0x306a1f9c48f02af 0x1036300832b1bba) (w 0x4a2209c12f1b85 0xcac6df82790266 0x4a6159840d1562 0x8e2099cf5702cd))) (q (q (w 0xa2429689cf09f6 0x3a44032823084f3 0x35046648775075e 0xd1c0ee82911742) (w 0x24544e386bf0582 0xacc4f783290d62 0xb4446844f08f6 0x18bc2fa80510be6)) (q (w 0xea42a782da8513 0x243c6d786a3122a 0xa2416dc1370566 0x142144c5f500a2) (w 0x28021d4c5f51232 0x189c3a28879063e 0xe4c6bb87bb017a 0x22343f584ff0916)))) (q (q (q (w 0xacc14483a91142 0x18bc2fa80510be6 0x26c1558e5c8513 0x17340e48ae70016) (w 0x35dc31380bd02aa 0x122c6a483930e8a 0x24748400b89fe 0x33244ab82b906f6)) (q (w 0xebe22786230a52 0x2c4288f2b1092 0x1f6c07c88550f76 0xb4144884d109e) (w 0x17d402885f316be 0x121a144c2f90c5e 0x1ad453886031bf6 0x3b407f86b10d6e))) (q (q (w 0x50c39689ef07b2 0x117426b84fb1b16 0x14d4005879f075e 0x1e9c3ce87a30f76) (w 0x1e943ca82af0f36 0x2d7c01682f90512 0x18bc2fa80510be6 0xf0c44a400b971e)) (q (w 0xebe44d802d0513 0x158445e440d8016 0x1e8a20dc8b7116a 0x1e943d5844b8ac2) (w 0x2c681841b05b6 0x17d4028802d16be 0x1e7224ac40d0c5e 0x340c20d849507a2))))) (q (q (q (q (w 0x17cc2fa80510016 0x18bc206802d16be 0x10347ba8856881b 0xb400585ff05f2) (w 0x3a3c720400b8c5e 0x142206c4ff0916 0xf0c44d441b85fe 0x17cc3778c248787)) (q (w 0x12ec45844958c02 0x236c2cd85f30c1e 0xb47c84495892a 0x26c5208782892f) (w 0x253c41f89788a47 0x106423983a108ba 0xefc1de836115d2 0x229c25d80fd0a46))) (q (q (w 0x17cc28e851f00a2 0x215c17c8d070bea 0x24f44c584971c72 0x1d3c3aa86c90ca2) (w 0xebc10c84950eb2 0xebe016800b09ae 0x17cc45683311a85 0x135c00583af11ea)) (q (w 0x38e449f8c22875f 0x1f2c3e487c70f9e 0x135c005802d075e 0x12562f988a6875f) (w 0x178c19587c91a86 0x135c2fa8051005a 0xb47b94523875e 0x2c29184968a77)))) (q (q (q (w 0x148c1d288f48a47 0xe9626b800b075e 0x70c685851d1b91 0x1eac7e1830316be) (w 0x3e47e343af9136 0x17d42f98051115a 0x135c00588f5075e 0x1b2454343a5874a)) (q (w 0x2b6c46843af8eca 0x135c01683af13fe 0xb47c88601074a 0x26b21d2c00b074a) (w 0x1eba1d7c0511ce2 0xacc48782c31db6 0x148e4b38fe28a3b 0x2e8228ec00b0a3a))) (q (q (w 0x106420f8bb50456 0x9042d48d40883f 0x32ec55589510506 0x26945084241889e) (w 0x147445845458c02 0x3bdc2a288610f5e 0x2594028800b1a0e 0x35042cc83a50c66)) (q (w 0x2c31989510506 0x2a2a28ec3a5005a 0x113c2f3840b0456 0xa0c28e8efc8457) (w 0xb420f822b050e 0xe942278b8f0c66 0x142115c5f30016 0xbe417f884d1066)))))) (q (q (q (q (q (w 0x2c44f84d7171e 0x8ac1d28ef70f36 0x227c15d888c8457 0x18cc7bb42838016) (w 0x3de215dc02d112a 0x10fc16942ff805a 0xbfc2458e41078e 0xb4141888f0576)) (q (w 0x70c26942838456 0xf3c1e385290a62 0x1e6c77b8f768577 0x224c01688950506) (w 0x178c58d42838be6 0xe9622587a485ff 0x2914780441f805a 0x22d45d487c70386))) (q (q (w 0xc0c42a88a51706 0x8ac17f8561013a 0x20fc76c42ff8506 0x48c4aa804110ae) (w 0x3da47078c03024a 0x274181802d16e6 0xa8c5284123857a 0x1ae409181c70f06)) (q (w 0x12ec54187590d92 0x229c58d84990f92 0xb42f9841f05fe 0x6ba091c5cf0506) (w 0x1444f081dd1706 0x1d542fa86511316 0xd8454188bd0eb2 0x1f2c1df84bb1752)))) (q (q (q (w 0x27401681c30a4e 0x3bdc2f988ad16be 0xfc83841af8606 0xb441f8b2704fa) (w 0xc0c04e8e0f16e6 0x1ae45b28b60807f 0x1f2c3b283af148a 0xc0c04e8ba91782)) (q (w 0x22f47b485f3115a 0x8ac14181af007e 0x10247bd403f9dee 0x1eac3198b8f089e) (w 0xabc1158123007e 0x125c47a403f8506 0x2c01f87af1dee 0xfc16d8b1a807f))) (q (q (w 0x1444ef890e8247 0xa8c2f988b10bea 0xefc47a84510f12 0x2c141803f1516) (w 0x9f61d488b0835f 0xfa091c1231181 0x302a13ec00b04fa 0x2ed46bb84c105a6)) (q (w 0x23d2169c633089e 0x158447a42db8a76 0x236c16982da85ff 0x8ac0d7827d06de) (w 0x33720d7c00b0506 0x3e4159815f122e 0x17d42478051024a 0x6bc033822b0246))))) (q (q (q (q (w 0x2c352800b007e 0x2e3c17f88da8247 0x2394091886105f2 0x14a2091c00b005a) (w 0x2e3c22782410572 0x41ca0d7c02d0c66 0x9f630080f91dae 0xcc454389931c25)) (q (w 0x2344169c8d70573 0x2c01681af04fa 0xfc09182830456 0x1584453427d9636) (w 0x22b216dc8a5005a 0x341c42781af0bc6 0x22920d7c02d114e 0xea645682ff8ac2))) (q (q (w 0x17d402881af0c66 0x2c016827d114e 0x2e09182830456 0x2a091c5610f8d) (w 0xc8426a400b8be6 0xacc0168946835f 0x8ac58288108457 0x18cc2b588268457)) (q (w 0x8ae01688210456 0xe8c01686331ea1 0x17e4115895f0bfe 0x110c27c8e688457) (w 0x9f667d85330a5a 0x190434985a10db9 0x180c07580fb1b8a 0x284c6ad860f0bd6)))) (q (q (q (w 0x1d2432882b31b7a 0x334a141c741123a 0x100c5bd43af89c6 0x1cfc48982831426) (w 0x30c413686dc8813 0x8945ff8c0109ce 0x24da136cc9b183e 0x3fd4136441f824a)) (q (w 0x19bc09781670f2e 0x1d0448e896b0e92 0x9b62fd874712f6 0x1b52225c1151439) (w 0x244c5b385fb0262 0x59224bc5fb0e7e 0x31620b2c07501ea 0x126629885330a02))) (q (q (w 0x14b226acf151051 0x10fc62c8e6909f6 0xfea24cc2cd0932 0x2d21fdc1ff0402) (w 0x32bc0a240b589d2 0x149e07483de8a3b 0x20a224bc4e3092d 0x3e7a29dc821005a)) (q (w 0x21d404389c5072a 0x207a2a2c36f08f2 0x17ec414454f8ac2 0x13fc2a68e688aa7) (w 0x206c0a68b81034e 0x126440c88170456 0x255a0d3c5ff02de 0x69c4d0844f0e7a))))))) (q (q (q (q (q (q (w 0x17fc0b781710932 0x24ac58c8b1282e3 0xb2c40d813108ba 0x2064028830501f2) (w 0x2e3c2f9844f0bea 0x13f407741a78f22 0x36fc3298a908457 0xbec40882b30652)) (q (w 0x17fc0288adf0f22 0x2064258862d0bea 0x326c69d43058be6 0x13a447e876312f6) (w 0xc16182882b0662 0x14fe40c84b10a7d 0x20440e082fb0115 0x2a4463483291fd6))) (q (q (w 0x4946e188108117 0x22c26b848f1706 0x288c52b87b501c6 0x12c441385f500a2) (w 0x14fc3c883051032 0x3d5c59c408b8be6 0xc4626f8310860b 0x17bc15a8273099d)) (q (w 0x338c254834b06a2 0x192c48986c70586 0x19a4333866d138e 0x44e0898050899f) (w 0x19a426784b50c95 0x14fe21687dc899f 0x3c8a2afc1251b85 0x209a2c4c3cf0a06)))) (q (q (q (w 0x3d6416145918ac2 0xd2c1a8827319c6 0x180c2548a9e8b53 0x27d412b8e068b5f) (w 0x50418e8a9118d2 0x12c452b845d1a46 0x153e2a788268b8f 0x138c58d85c71a75)) (q (w 0x2a222e3c8131046 0x206a217c5a1085e 0x2a62045c08b0b8e 0x1f9a2e3ca850bda) (w 0x17d42a945cb8232 0x3b8433680510e8e 0x13fc40d81311d0a 0x154e318852909ae))) (q (q (w 0xd4430582571cd9 0x5344c4410f821e 0x1bcc3ac8ac28b9b 0xd2c0d881628ba7) (w 0x19d40ce866f0d92 0x174c33a81a08bbb 0x7b402845e78976 0xc06180805083db)) (q (w 0x482167c2cf00a1 0x46c0284121857a 0x42e08580508237 0x142083c10700a1) (w 0xbf40284117822e 0x7c60f8805085fb 0x142178c2f100a1 0xc5c02842f385e6))))) (q (q (q (q (w 0xc2615e8308862f 0x7d2183c2bd060d 0xc6402841f5857a 0x17d65cb80508633) (w 0x1422fbcccf00a1 0x312c02845fd99b2 0x186e56b80508c2b 0x142314c2bd1805)) (q (w 0xaf4739464391be 0x194e15e8e7a8c93 0x3f12347c2bd1cf1 0x27dc02842bd857a) (w 0x11c42f78b0080a3 0x229a238c0250046 0x23da349c8af005a 0xb22359c8bf1d96))) (q (q (w 0x19443a080ff1dc6 0x26c21e46d38e92 0x12dc14185fa8dab 0x137c204850e8507) (w 0x1d1c2c9897b0506 0x64c25b85fb1426 0x3cd43c8428385a2 0x1eb4016800b0f4a)) (q (w 0x2fc441444098746 0x164e2b088e28a1f 0x1b5646c88f30daa 0x143c36a8a410f0d) (w 0x38f430787590d92 0x23642cd852b094a 0x82c7f2450f91e6 0x128c1e880df10be)))) (q (q (q (w 0x1ecc44381590a52 0x32cc41483731c7a 0x3b4c5fd83bf087a 0x164c81c88bf107a) (w 0x23cc204850f0392 0x10f646c883d1da6 0x143e05f8bfb1015 0x182c2f6894d02b1)) (q (w 0x290436089c7123a 0x23642cd850f0f0e 0x16ac2ed450f8f9a 0xeb42b088e30aaa) (w 0x38f43c384790546 0x10f4210843908a2 0x23642cd84090a1e 0x17c41e943ad91e6))) (q (q (w 0x238c6c687b31fc2 0x35ec2bc88290ac2 0xeb441e8ed30992 0xeb647988d915fa) (w 0xeb2204c7df17e1 0x10e469f43ad8be6 0x143e2bc8f4a887b 0x2c7a3854f1041)) (q (w 0x6522a7c3a3005a 0x32bc080449f893e 0x13fc2988d49087a 0x2e1476f85328203) (w 0x22722edccfb1d66 0x12d429f45f195a2 0x1b561c983b48a7f 0xbaa36dcd7b1285)))))) (q (q (q (q (q (w 0x247437046e385e6 0x18c44b4471f938e 0x1cd681c8bdc8e53 0x215239ec4ff07fd) (w 0x23642da8775970e 0x1dd446c477f8be6 0xaac7cf47758be6 0xcc44f481c90926)) (q (w 0x1dd45c18c6b0e0a 0x30cc29588d90efe 0x1cf446d844f0be6 0x3e7c6628faa8eeb) (w 0x5640718fc68eff 0x13f427c8ad9107a 0x1cf446d877509ae 0x35ec08683c88eeb))) (q (q (w 0x381454b843c8f13 0x1f7e7e388f68fbb 0x38c3ef85d71f4d 0x13fc1c8883d0be6) (w 0x16d4550897509ae 0x1c623f3c01702b2 0x1f9c635873d0c12 0x18247d783c88fdb)) (q (w 0x1f5a304cc6b0fce 0x1f9c1c888991c0a 0x10023ebc36f0886 0x221c30080390e96) (w 0x1fb43eb860911ee 0x110c1b7883d0be6 0x14b201cc7e718d6 0x114412581c90c6a)))) (q (q (q (w 0xcc0c883bf089e 0x3c23c84f90946 0x17cc4f48e0306e6 0xe43f3905b001a) (w 0x6462b188868067 0xcc38287370be6 0x8e2019c7e718d6 0x32bc125cc630b9e)) (q (w 0xce82d80390066 0x215c39e803511c9 0x4945ee8033195e 0x17cc471848f02b2) (w 0x1ac201cccaf09f2 0x30643bf43b18762 0x110c01988570762 0x20f4071836f02b2))) (q (q (w 0x239439e87348763 0xe412543b18762 0xec44714039a0b6 0x1c62125c0390be6) (w 0x1f7406e83b700aa 0x92c0d489890722 0xe4221836f107a 0x92e2b088d88073)) (q (w 0x23ca1d8c54717ba 0xec61d888d70ac6 0xd7a200c5f30072 0x5747018109055e) (w 0x10042b187748c13 0xabc1e447358072 0x1d2e0ae8e030212 0xacc4a68a4d0d45))))) (q (q (q (q (w 0x23dc42f86db0f9a 0x17cc01987350f5a 0x1d2c200873d02b2 0x20f4221836f0daa) (w 0x123c06e81548803 0x1b543a5840109ae 0xcc221836f107a 0x41dc28d84908803)) (q (w 0xcc82d872302aa 0x41dc00c40338802 0xcc20080dd1296 0x12440b683ba8067) (w 0x1004391860906ba 0x57415781091c06 0x5b60c8870482ab 0xe2019c1550065))) (q (q (w 0x11e41b985f302da 0xce20080330e46 0x13e424780df0945 0x100482d80330032) (w 0xe632587408067 0x2a320aac6011c29 0x131c260801916d2 0x23ca0b6c0170066)) (q (w 0x416c11c41918ac2 0x100601984c70982 0x1d6c007835f12b1 0x1004227905b002a) (w 0xcc26084c702da 0x5b62b388a48067 0x17ea200c0df1245 0x71c30d444396da)))) (q (q (q (w 0x146e49887cc8947 0x18264e3896b207d 0xf1c1e784d3139d 0x163e27b858e8c37) (w 0x1b5640d802d1999 0x182c2d2c3e90b49 0x31044d447238c1a 0x1b5636a88b48e6b)) (q (w 0x57436a8565007d 0x22fc01688b7116a 0x17cc3a888a08dab 0x1b5645f86d51166) (w 0x22fc0168561116d 0x29840d78e8a8e7b 0x1d2e07f865118fe 0x22f239ec73d1169))) (q (q (w 0x1b54460873d1a42 0x22d236ac8bf0606 0xb445b873d8ace 0x1b5636a881b117e) (w 0x16923adc1130301 0x8ec6808e3503c6 0x1d0448e87490ca2 0x144c26f83968b4b)) (q (w 0xe5e40d881d0f6a 0x57a3bac4b70c95 0x4bc428477f8362 0x18c82c47d78262) (w 0x1f9e27188be8fbb 0x35523f6c1311dc1 0x11b2419cbdf00d6 0x3fd457f446d9a56))))))))) (q (q (q (q (q (q (q (q (w 0x29c4812866d12f6 0x24744bd8396907f 0x1d243a087470d92 0x204c04588290bf6) (w 0x17ac7044397903a 0x1a62424c2590c16 0x9cc07288491892 0x208c1a8834b1fba)) (q (w 0x1d2433786c91026 0x244c5b38741123a 0x31a072c5fb0e7e 0x240a063c0b9084a) (w 0x10961ec8e6907c6 0x118c30184ad0935 0x31c21289a9144e 0x366443f80710146))) (q (q (w 0xa6c18f8c490d2e 0x279c1a5876f04e6 0x20ac3188499038e 0x1e4464f881d0fa2) (w 0x197c489897b01ca 0x1d2439f87470d92 0x205c40988230bf6 0x13dc25f40718f6a)) (q (w 0xcc7cd40a389de 0x3963188d98818f 0x20aa212c6a909a9 0x206c2fc8425044e) (w 0x3f544154425818e 0x345c21284a50f76 0x31c3e8881a884b 0x39a41f18f9e8937)))) (q (q (q (w 0x126c41584250892 0x1e44800876e897f 0x135c03881c3038a 0x1d2433784bf0a52) (w 0x31c40d88170bf6 0x18c424c842518b2 0x1e42038c49b1056 0x20f407185530a8a)) (q (w 0x113c1ff84fb1cd2 0x316424d882b00e2 0xa92038cd17084a 0x1a744d48429084e) (w 0x16bc6248a6d04e6 0x43c4f3834b07ba 0x204c41184e31a72 0x24743a486510d92))) (q (q (w 0x17ec3a3897b0e82 0x31e0ac8071103a 0x168428a8e570549 0x2e0c0f584d70b36) (w 0x29b440886850d3a 0xd4447c832d1c0e 0x1d1c364897b0696 0x206c40988230e92)) (q (w 0x1c440e84b7018e 0x2b346de80fb0bf6 0x1fcc3c884b70eea 0x180c6788071103a) (w 0x183c614860d0bda 0x1096038881d096e 0x140c7348a1d1f35 0xca44088b830a0a))))) (q (q (q (q (w 0x31c40d81150696 0x284c29e871a8933 0x9cc34d8d0f0c16 0x20842b181ea8937) (w 0x1fe41618c4f01ea 0x135c342849b0bda 0x204c4118d0f0d2e 0x9cc18f882b0bf2)) (q (w 0x2074087834b06a2 0x206c6198f9c8937 0x10a415240c7818e 0x145c1ee8add047a) (w 0x205c06384d70b5e 0x18fc34d849b0d3a 0xd44139810f1892 0x25ec24c87910696))) (q (q (w 0x17ec3a487470d92 0x10943da8cf1138e 0x207440988231056 0x311439a40c780e2) (w 0x279c25a84a904b2 0x1804541860b1d3a 0x1cfc49e87490d92 0x9662fd874712f6)) (q (w 0x1c440e88131046 0x1c64b78159018e 0x20a2063c8711055 0x3df2038c0710be6) (w 0x10c4575442581f2 0x2a5c665839e8933 0x1a42b48c308937 0x3dc5fe8a4b1de6)))) (q (q (q (w 0x19bc1e286dd08c2 0x17ec3a0896b0e92 0xb41e7849a897f 0x15162ee85d28937) (w 0x154e534804f126d 0x1d243a08dbd0e95 0x177652b85fb0566 0xf6e23a83db08c1)) (q (w 0x33c2230c08b1051 0x1014293463f8c12 0x2da421c89568a4f 0x1f4c26584c31cd2) (w 0x113c2c8443980e2 0x32bc41084f90a56 0x1c0c0588e69103e 0x70c21c8d950292))) (q (q (w 0x178c40840b19a6a 0x2c6c3198057104e 0x20a202bc82100e2 0x20ac13e80571f3e) (w 0x1cbc38181d3172a 0x15e21c81c30162 0x241c980871969 0x31a02bc07100ae)) (q (w 0x2c641484d5187e 0x1c44d18d051969 0x35fc2a18acc818f 0x9f648e84b10c1e) (w 0x2c641480b11f3d 0x2c221cc02d1e99 0x15e02b881d0116 0x21c44158c3f1f3d)))))) (q (q (q (q (q (w 0xa4424940b188c2 0x3782230c331178a 0x3e41208fc70996 0x20a40168b1b0c66) (w 0x1e44038881908c2 0x2c440e844f00ae 0x2da448840579056 0x132c2618e6908c3)) (q (w 0x15c27f86310a52 0x1f4c058881d089e 0x3c5421c882880af 0x15c21cc827103e) (w 0x3e6c2b2853a80af 0xd42249c817103e 0x15c24940c5818a 0x18cc3dd824080af))) (q (q (w 0x13ec29444d5805a 0x113c1e584c30482 0x1c426a8e688483 0x14a40d3850a89ab) (w 0x13541e384cb1b06 0x18cc016844f0482 0x1c440c80011052 0x124c21c80571036)) (q (w 0x12c41d788288483 0x206c120881d0116 0x15e038881900ae 0x12ec22e80f31c2d) (w 0x20a45118b1a8483 0x12ec23d83970002 0x15c3da80711032 0x206407e8b1a872f)))) (q (q (q (w 0x135602b87b500e2 0x17bc2f5883b1b45 0x142e5a489e308e6 0x18cc0d381710e89) (w 0x206c249808b103a 0x3ca20b8c439072e 0x142c0b8882b08de 0x135458d86330976)) (q (w 0x10e4249808b103a 0x1ed40388819103e 0x32147cf408b80ae 0x1d24337816900ce) (w 0x20643c88f8b0bf6 0xe5c40d805700e2 0x15e0458829089e 0x3e7c1c8886d018d))) (q (q (w 0x22c41483971036 0x15e249844f00ae 0x124c1cb80b11035 0x15e21c8057103a) (w 0x404a038c4f90f65 0x80c49b868b064e 0xe159800301b6 0x181a045c56b11c5)) (q (w 0xa8c02b87871392 0xf2c22c40b18542 0x151c7d540c7879e 0xc7c01b844302e3) (w 0x3eac5f48f1a834f 0x27543d581a70f5e 0x343c29e848c834f 0x17ec1958b6c8407))))) (q (q (q (q (w 0x10e6258884e872f 0x110e2a384b10d25 0x156a246c5811119 0x22c2249c5571dba) (w 0x442844d595c2 0x272a29dc853109e 0x3f4285459181f2 0x13dc05c81bc8a17)) (q (w 0x181e0e389a08173 0x24743a486c90709 0xe163a3897b0e82 0x15a32fd021076d) (w 0x15ec4614237846e 0x1c0e5ad8cd68d17 0x221a397d0150f7d 0x124239ac149029a))) (q (q (w 0x5340be805980b2 0x1dbe7a1889c8e97 0x123c26b83291521 0x1d2c179885f029a) (w 0x5343a2474b8daa 0x2334258874a8f23 0x1b540ac88af0f22 0x1e4627188a28e97)) (q (w 0x1ace23d80010d65 0x15a3dac9d9115d 0x5243ec4085810a 0x15e402b47bf805a) (w 0x12dc307403f807e 0x8ce11980568fa7 0x1c0e23d81d30e05 0x1f66461857b1121)))) (q (q (q (w 0x204619383211655 0x155c1be81f71c4d 0x1ae42dd81370aaa 0x204e39f89130e92) (w 0xfc240bc1f71619 0x15721f8c625137e 0x27146fc455d8b7e 0x2066015902a8c4b)) (q (w 0x22da2a9cd530aa6 0x1604471481b805a 0x11241a0481d8ad6 0x43bd40b38166) (w 0x1a5a1a0c77d0f0e 0x141411c477d9826 0x114c804481f8a06 0x208e2f983789043))) (q (q (w 0x11ec413cb5b1f5d 0x13fc143482986ba 0x2024319840b0a52 0xdec1e383f51052) (w 0xd7423d8b5b0492 0x20a638c844f0066 0x221a415c63119fd 0x1c24411883b8af6)) (q (w 0x1782411c8290e0a 0x1c640168633050e 0xf1c41d835d0492 0xdbc38483f707da) (w 0x1fba143c6110e0a 0xf1c1ce81db18a6 0x1c14411836f0e12 0x1c641ae8287101a))))))) (q (q (q (q (q (q (w 0x208c1138720850f 0x1aa427d83d6873b 0xd7438c847707fe 0xe7438b43d7850e) (w 0xa1e143837707ae 0x14cc15680cd0779 0xfdc00585e90742 0xe8c22783c707ea)) (q (w 0xb4319837906f6 0xa1c38980011012 0x90c38c88230e42 0x1cea005c35d0492) (w 0xd74157800b082a 0x209c1ae40cd8e26 0x90e066888706f2 0x1cec1b08cf307a9))) (q (q (w 0x33444387130016 0x209c81440cd8486 0xa1e07485ae8487 0x2022156c24306b9) (w 0xd74156837b8be6 0xabc1ae42ad819a 0x359c7d7837a873b 0xf5e2f980cc86f7)) (q (w 0x1cfc3d889050fb5 0x3ebc2be80570bf6 0xe741bd83d7110e 0xd7438280cd055a) (w 0x1c12005c00b0e76 0x246439840cd8af6 0x16e02d828a855b 0x162a145c44f0879)))) (q (q (q (w 0x4741ba435d89fe 0x2f64f280bc823b 0x30ca147c4cb051d 0xb465e43758a0a) (w 0x146179805086f7 0x1c921cec631108d 0xb462743d78b1a 0x10f62c68c60882b)) (q (w 0xd2213cc1c504f1 0x3e458943498b62 0x14ce254892088ef 0x11c22c5c4350f25) (w 0x281c5d640f781ee 0xc0c02b447185a2 0x15a2d8c5ff0607 0x7bc02b42a98552))) (q (q (w 0x7b60f6805683df 0x15a17cc2f900ad 0xa9c02b42ab8556 0x88e1118056854f) (w 0x15a04bc09700ad 0x27402b409b8136 0x2460488056813b 0x15a046c08d00ad)) (q (w 0x22402b40818102 0x7c60f880568113 0x15a17bc2f700ad 0x81402b42f185e2) (w 0x81e1038056840b 0x15a106c20d00ad 0x25402b420b8416 0x8261048056812b))))) (q (q (q (q (w 0x15a17ec2fd00ad 0x8bc02b441b8836 0x8b61168056845f 0x15a11ac23500ad) (w 0x86410a40578462 0x8c610c8b06842b 0x1a1a10cc219060d 0x12a45f743078b1a)) (q (w 0x1c9614583b48d0f 0xeea3c9c20b0ab5 0x49465047b1813a 0xd7c245849109ae) (w 0xeec1da80670842 0x1c946fc87b10e72 0xf241af800b0e12 0xaba1e4c3cd07a6))) (q (q (w 0x17b482043cd82ba 0x1c223edc7f90bf6 0x2c1af87b1019a 0x15f438240cd879a) (w 0x2dac38b40cd819a 0x1fbe13e8740879b 0xf32406c303171d 0x12c418185ff0c5a)) (q (w 0x203439d85f30e26 0xf3638c80cd110e 0x334443802d1f7d 0x15f444340cd879a) (w 0x1c146a58737005a 0x15ec12183c8879b 0x3eda121c70508f6 0x1c5c38c85bb1ace)))) (q (q (q (w 0x209e1e682429047 0xab2414c0cd16f9 0x1cec31985ff05f2 0x33439c82ad9052) (w 0x209c4438719079a 0x1d0c12c43cd9f92 0x209c44342598bf6 0xe42fd4743879a)) (q (w 0xe42f988868073 0x6c23c80f1094a 0x33439c800b0242 0x1d243378e848073) (w 0x38c2f988870bf6 0x2c01c84c908f2 0x1d0c39080cd0e72 0x31cc2d28de68073))) (q (q (w 0x1e6407386450c82 0x20cc035900d0e56 0x1d24328866f0d92 0x1cda035c741123a) (w 0x96438285631046 0x1c041a985f3110e 0x1c6201cc0390e76 0x1ce401c8713055a)) (q (w 0x33cc5194121819a 0x33439c80010e76 0xe438987430e42 0xb47df81208073) (w 0x221a01cc039110e 0x1ce2090c0391636 0x4bc09080cd1de6 0x392a156c0cd0e72)))))) (q (q (q (q (q (w 0x76c124824f03b2 0x3cc00d872506be 0x494337907702d2 0x1c4c2fd8ef30e92) (w 0x33439c800b0066 0x6e15687310242 0x3ce09085870485 0x40b200dc01b0e12)) (q (w 0x90c09041d99856 0x90e62181d883b7 0x1c640798a8b0e11 0x2e00d80670016) (w 0x1d0448e80e90709 0x1d1c4bd8519080a 0x11ec53d81da8037 0x1ce4005873b0072))) (q (q (w 0x9dc41140e9819a 0x1cfc3a3896b127a 0x158c39b85fb0e82 0x1ce4000873b0e0a) (w 0x3a43908121019a 0x1c4c01c815881d3 0x7145d740f381d2 0x2a605481218556)) (q (w 0x60482582ab0395 0xbdc70182351516 0x27411941db86e6 0x113c642424985ee) (w 0xb840f78232849f 0x84e04a8213100a 0x151213bc2f70d95 0xab63d687cd1d4a)))) (q (q (q (w 0x6263e68ea50311 0x7c15f85ef1319 0x36ca15fc023004a 0xa9c12942e189d2) (w 0xe6c44e43538552 0xd7e1e783c71012 0x347a1cdc4b10c1d 0x53c0be8dd50726)) (q (w 0x410a2a2c2f7013a 0x166c1b645a5884e 0x82c11a459d8b3a 0x12be00484ae8d97) (w 0x1c2380c09d0779 0x12ec156407189fa 0x135c1f942ad8f9a 0x3ca1f9cb1b11fe))) (q (q (w 0x1c26707817f0296 0x1c4e1058e3f1929 0xb0c38cc02b03d5 0x1a0c11f82b51a02) (w 0x1a0e08280f2847f 0x1a0a390c09702fd 0x53c0bf817b1b22 0x11e2392cb8d0d07)) (q (w 0x37e439d849d01ba 0x111421d8089012a 0x35ea06ec3b50776 0x1314417449da096) (w 0x1316604849d19da 0x1cae0a5814701e5 0x1104175833d0429 0x27404380f303a6))))) (q (q (q (q (w 0x1cc60a7817d0126 0xe441ba8ced0c49 0x160c2b4809d118a 0x62e0c580e08c4b) (w 0x179239bc20b04ed 0xe64411818b06a6 0xe7a1ccc6110b76 0x53c17d849115d2)) (q (w 0x2d721cfcdad005a 0x230a39cc32916b2 0x26d4743473b8ace 0x1594462474382fa) (w 0x16c631685b08f33 0x342404c44d01a1 0x8d41df805d07f2 0x34622383c70556))) (q (q (w 0x1a321e3c2ab046d 0x401406e43f98722 0x302467684910916 0x111e710870881bb) (w 0x9dc68f84191a19 0xb3a20cc02d1706 0x162346c11703e2 0xa1410a405580aa)) (q (w 0xb47c988c480b3 0x85c11942859122 0xaa411b4217846e 0x20a62b088ca904f) (w 0x4945d988cf1a42 0x228c0d1845d1186 0x11ec00484af1db2 0x274181802d118a)))) (q (q (q (w 0x172465a482f850a 0x27401682090be6 0x2742f98cb48b93 0x8cc2e4821700ca) (w 0x172604e8303005a 0x8d413081f51635 0x32d476083a100ca 0x172404e8303005a)) (q (w 0x11ec142882f0be6 0xb439d88c48b93 0xbb22e4c5c90e77 0x21404880f3028e) (w 0x17243e888cc905f 0x211e1058c709077 0xbb22abc20b0aad 0x82c4ca48498416))) (q (q (w 0x21d4417823490eb 0x20be2e488cd05ee 0x233411a809d0fb1 0x31c446248758b92) (w 0x15c04e88910ade 0x21d417e84a103ba 0x20ec46785c9119a 0x1ae440b882f10a6)) (q (w 0x20bc42985fb0e92 0x279a40bc5c9119a 0x172446688170522 0x17242be88cc902f) (w 0xb5a40bc8171186 0xb5e14c8c731cc6 0x172446688171e2d 0x20be10482ec8b93)))))))) (q (q (q (q (q (q (w 0x20ee174827f045d 0x1abc25c832d04a1 0x13cc27682b51902 0x37dc2c880f914ae) (w 0x2341e342518262 0xe2458b8246878f 0x7bc02b4135826a 0x21d62818b82848f)) (q (w 0x3ac243cc1ed045d 0x10fc15d4899840e 0x13fc23e8d708577 0x123c0b7821688fb) (w 0x311c1b884d310ea 0x2741c989b11516 0x2e5422784ff0e02 0x3c079416f8386))) (q (q (w 0x10fc007c019002a 0x340098038802b 0xb340074019802e 0x2ca2158cb810562) (w 0x130414541f783ee 0x3a1b8c5310a5a 0x1fec1b8850109f6 0x214048803886e3)) (q (w 0x99413582368073 0x10fe4dd834a84cb 0xbc4104815305d9 0x134e2e488b282a7) (w 0x1772280cf990789 0x1c9a2eec27d0962 0x223a393c1eb0d0a 0x24407947fb8ade)))) (q (q (q (w 0x26ac00d851290eb 0x237e3a3897b10ce 0x410a464c8c90e7d 0x137436c48f18846) (w 0x23fe17b8e308db3 0x240e14e80751375 0x3a482c4cb001d 0x162415d81c30a9a)) (q (w 0x1c8a2a6c4ff0c62 0xaec23e47238e4e 0x34009800a8577 0x9f442a400b802e) (w 0x37cc30e82ea8e4f 0x2da411b84451106 0x20e45ee87f50552 0xbdc0a78731175a))) (q (q (w 0x3ecc04e80191bb6 0x17ec2ee87408c3b 0x17ec3a0891d1842 0x33aa30ec9950c3a) (w 0x334434b490f884e 0x30040968a4b1bea 0x338c6e5853701ee 0x19bc4b5853781f2)) (q (w 0x375c3a487410d92 0x244607c85fb1872 0x244248bcae11f55 0x1e842fd87490ca2) (w 0x3ecc1d18fa1122e 0x1772488c61d08f6 0x24342fd87410f4e 0x17ec3a486510566))))) (q (q (q (q (w 0x24347f187a0921b 0x24442fd87490d72 0x5bc298461d8c3a 0x5be22786311aee) (w 0x187427f801917ba 0x1b440f540199f66 0x12e412e854306da 0x1c7c36982c913da)) (q (w 0x1d243288741135e 0x26bc7d5436d81f2 0x13fc3188d77094a 0x3ecc30e801917ba) (w 0x5be27f816e8033 0x150e5c983d70e3d 0xf5c34281eb0fb5 0x19440878c491c0e))) (q (q (w 0x1d243648741123a 0x23542a180f50bf6 0x9cc11f869f054a 0x1d1c4bd89e70696) (w 0x1d0448e8651021e 0x8fe2fd87490d92 0x150e45385631149 0x12c400d40198032)) (q (w 0x1d1c4bd8c9b0c3b 0x1a7e2fd86df0d0b 0xdb6269836d0f41 0x3ecc1d185fb0d3e) (w 0x2914384469f8032 0x70c04e82f70da3 0x1f6e2b188b48e13 0x1a7c486c9910002)))) (q (q (q (w 0x1b2408740198032 0x1d0448e87490ca2 0x16862d0860e8d3f 0x4f2152c69d0549) (w 0x356c25086b90d3e 0x4f62fd87490ca2 0x3a200cc0190a85 0x5340a4821703e2)) (q (w 0x1443fa469d85fa 0x146178809d0e62 0x5fa34fc1ed104d 0x1cc604e82fd0d3a) (w 0x27aa25fcbff097d 0x38740e283bd0986 0x209e00584510136 0x132c2618461001d))) (q (q (w 0x13fc3188d770016 0x7b41e383c888c3 0xe7417885b50392 0x2e00584ff02a6) (w 0x2f721e4c1c30eb5 0x1a740be44cb8b9e 0x27417e80510226 0x647d982af1f56)) (q (w 0x3445b487008eb7 0x1a7441c81cb08a6 0x27417e80510e62 0x6c660874680a3) (w 0x1e843c584b10bf6 0x2f7401b875b00a2 0x14600c8fb3055e 0x307c64d8405097d)))))) (q (q (q (q (q (w 0x25ac48e897b0f2e 0x17ec068c7410e8e 0x3e8442988570872 0x64c23d8fb30746) (w 0x2654469826c855f 0x265446e826c897f 0x64c15784bf0ac6 0x17ec68880d084db)) (q (w 0x18742fd40d18962 0x21dc157c9a71936 0xb447d0899501a2 0x132c23d83a304da) (w 0x3a2028c0511f66 0x34600b800d0026 0x25ac48e8af1101d 0x2e1c6ed40e98962))) (q (q (w 0x18c423081010016 0x641d18bdd02de 0x2e0288fb301a2 0x1d1c4bd801b1935) (w 0x265425885fb1a22 0x2e2a1800b121a 0x6604e82fd0791 0x146172827f0459)) (q (w 0x1961198065042d 0x1faa136c09b046d 0x134c3d040d181a2 0xdd44e28238897f) (w 0x8e61c8809d19da 0x19945e8437593ae 0x32441c8879306ea 0x3fc41243758016)))) (q (q (q (w 0xf541cd8e6701da 0x25ac45a845d1276 0x2f4413e8741123a 0x17ec1b685fb0e82) (w 0xdd61ba8c910746 0x8d4130880505d1 0x82c04e82f70492 0x32441ba89d704c3)) (q (w 0x2b8478b43758016 0x1ccc45e437586ea 0x40058c912072 0x1f621bac3750997) (w 0x1d0448e8c210bba 0x155c5eb45438bf6 0xdd42dd85430c3b 0x270442945438016))) (q (q (w 0xdd461f85428ccb 0xd4c365469d8016 0xba40a3833b0072 0x1cc610582f705da) (w 0x17ea393c72719e1 0x1c9c1308e7d0fde 0x17ea393c4b114ae 0x20dc393436d86da)) (q (w 0x2c2a183a306da 0xdb634e83750b9e 0x415a2a1c449001d 0x3a4a34eceab0002) (w 0x18c42dd869d100e 0xdb6005837506da 0x54c17482131045 0x2f44178820b0882))))) (q (q (q (q (w 0xdb400586111922 0x155c61f8bd68427 0x2e1c00582130b76 0xa9c10382348427) (w 0xb3c0448980854f 0x1bb40f6883b0466 0x82c13082ed05d2 0x64c157437585e2)) (q (w 0x2c0688c9106ea 0xabe78b821306da 0x187600585bb0c39 0x1a764d384b11add) (w 0x34430e837510a2 0xabc109836d0016 0xb440c986848c3b 0x214a30ec61d0bf6))) (q (q (w 0x15ec44883751026 0x22cc25f85fb1186 0x34410982af0c3a 0x132c109c36d0016) (w 0x1d2436483f0855f 0x1eec00785fb0c62 0x2c15785bb07c6 0x25dc44642138426)) (q (w 0x22b4005820b0b02 0x6bc33042af8426 0x1d2435c81030aa6 0x35ca081c02b0bf6) (w 0x9b43bd41af8426 0xc244f38a410522 0x1b240d7888d0472 0x17ec250874903ba)))) (w 0x2c2fc82af109e 0xd7c213115a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,6287809451249984112778050709659667),(3,1769950938648330244),(5,1148544363044741160),(7,14631420108),(8,69521425950597087592112275),(10,1085491219885859020),(12,8301940143016330559528),(13,1697910392208719938),(22,2040039),(25,123709488275657),(26,69822679785494),(27,548888),(28,689131016530862120),(29,139649050722388),(30,515042602433362833698198765704),(31,9187491920752700620824),(38,1288081174635429895),(40,3874408231249658874001166062125096),(41,103374594981762691779411975),(42,14429528199),(43,792724804889280552),(44,1035932928863944745),(45,113262516691087),(46,13825794191),(48,8523377657286786998407),(50,69520577260744911948415016),(53,513164420658867031228133881627059528474649),(56,9150598493086072537208),(64,79723788034088),(65,8523332621290379026567),(66,84121834545192),(68,110510113611816),(69,1117019159479066697),(70,79723788017704),(71,112713431916677),(72,84121834528808),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,228704928890967),(81,2576128491969815615465634470051868),(83,262466260059102798556430442500),(84,72846082373759442292351016),(88,614086267208272224519297876017),(89,72846082657519208192385181),(90,69827109331029),(92,10552109610749409837073),(94,8302030241950000717958),(98,175927296401417),(99,1080984321119551632),(102,84122438516868),(104,1736867),(105,628946084324630586615332479116),(108,193520556703773),(110,5172611203737890469147214183399464),(114,1148550411231813822),(116,229254684647444),(119,9187564039927511089359),(121,9798992004),(123,102770058244427991996243973),(128,9445881507353758081184),(129,164714279564536962582541582903236532281362),(131,84122639949876),(133,86321663205428),(135,14020966817232929071149),(137,86321931657268),(139,84122639835188),(141,86321663090740),(142,981901830580838533),(143,572024228724514841),(144,72846082373759442560811048),(145,85769491111964),(148,4685932417413246525465),(149,1080985970789261444),(153,119996218102232281298157586),(154,31133049957863237821300743),(158,20106723619279144747688424862204002328),(162,1013429776416292997),(169,968374534258720808),(170,945824577209174883543120560172),(171,83021651173429),(172,1744948),(178,10330505473188882989061),(182,116555145445417),(183,42374030995879101583064096006571499560),(184,83571004727320),(186,508962286921490473),(196,703224901470980867269147189333),(197,842259452048605331),(198,986374640124461203),(200,1117024657037123685),(201,1491011),(203,8523817015),(209,887310291930628229),(210,314473646016437487651898409001),(211,860288144343244824),(212,8892371098751414640836),(214,4685977453959276044329),(215,77077876405978466710102056),(217,3800421139085892427805),(221,14610298719827592052777),(223,47522051017484428944849675546773340177),(230,532374972757682964120619630737),(231,588028202835370778104799794103038349844486),(232,9445881507354093740192),(233,1040449724912705683),(234,9445818456959444263057),(235,9482774990001538523286),(236,63473212966840620112853604467378290704),(237,328067596585846537726327271164720022855720),(244,1040449724912951449),(245,10773348923201055662084),(246,95118829191208),(247,95118829854760),(248,90718635196456),(249,8523409190181364228249),(250,94569074032693),(251,1396207697397194774),(257,7139670653092971849400732979937324),(258,100617059360808),(259,127005338427432),(260,100616522227752),(261,127005875298344),(262,127004801294376),(263,391842307055493140),(264,169880385413173),(265,1148534461332889640),(266,1035923583015108649),(267,69520023849405603923410984),(268,1116994424627699753),(269,1950092727203307561),(270,21475172361),(271,89462466222551896017911816),(272,572015430483746845),(273,101716705206312),(274,871594416375427377095636434969),(275,1040471),(276,3691421716),(277,9187564039927376830671),(278,6789194543930004275240),(279,828759099600830504),(280,833265996822650921),(281,828753601908244520),(282,828759099600601128),(283,828759099466383400),(284,77077876478037715384999976),(286,18611342099260499994968271632409772081),(287,299615343341171393061512871961),(288,391859900516638745),(289,520014597561161866563181221468176250109968),(291,6494033127949890265128),(292,7416415367633520762920),(293,136347495833703),(294,15237474523479968129046),(295,8892371098751414640776),(296,34156065505716801865424921),(297,102266259734690),(300,572023680243867714),(303,1207024624592855044),(304,77077544301518804384423976),(306,1067454278367510568),(307,69822679785492),(308,9408924972110761820336),(311,1941645),(312,508960090045882423),(315,968374536339922984),(316,77380661375801479444799633),(317,896269658335404054),(318,1878056576460955701),(319,105016045478050),(320,62871743399174749788635270),(321,36573585103536239895969821),(322,136904231682144),(323,25502163035),(324,126457259892808),(325,123709689569481),(326,9187442435589269807188),(327,1013431975707648145),(338,117269936793993214347771920),(339,8892371076208741384232),(340,132503030833192),(341,132503030603816),(342,1116978479696379989),(344,9445818456958974992544),(348,8523751527),(349,42540468476322859581095816655275622553),(350,5756068781163868618805),(351,27808430036335726153506821),(354,762603104460553606615871422470),(357,1148554809278390455),(358,9445818456958840709280),(359,846777896022474804),(361,131949919002724),(362,436896448559521817),(363,122112945239815046927032358),(365,136903425663060),(366,3984933620767869296665),(368,572010485164466201),(376,101717106917416),(377,101717107744820),(378,3136185205853278904337),(379,101717107744808),(380,136901614297128),(382,101715093651496),(383,116555816689748),(384,136901614051380),(385,136901614051368),(386,983009018693486863787871059973),(387,519972560624350930512052999323173255594028),(388,1116994424628510773),(390,153935319080968),(392,1585320400987480137),(395,103916399468596),(396,851275997957562420),(397,9445881505704490508471),(398,14647097636781151133702),(407,175930383654953),(409,1387137824704405529),(410,465523892287816603229916375061740881362950),(411,4686022490505305563183),(416,9150598488138068394000),(418,1035950524204638342),(420,38387564236884622717763642),(425,1085469776657268776),(426,262473514794756239832910438404),(427,414377898653458452),(428,1540300898059345987),(429,8265105231896140750873),(430,1148541615004549206),(431,74961592138863465278144584),(433,12544222866021097775177),(440,9445881507353623863456),(443,112163609419908),(444,116561655931012),(445,9445881520549575508174),(450,13909281931324432171074),(453,1121528813467394201),(459,572023679975178295),(460,23295369906022628391937077839463862105642412048424),(461,208914457829461),(462,77077913344504263832076450),(463,9187446932590686314646),(464,1035945575865442438),(466,126454038667288),(468,131955623256148),(469,983009018693486863787871092757),(470,631421963886715028350084219000),(471,66526963794007),(472,16644964455),(473,8117526774061730963588),(480,12396716470724299653136),(481,131954817949768),(482,15053020595190753755202),(483,8892159396029125402664),(484,8301863581822665949236),(486,9187446902900583858229),(488,47832447229977),(489,986377388634980484),(490,1531277205459083332),(491,33853944789819433645621292),(493,6896712543703496560643748416135188),(494,193520556818509),(495,114859759193977594887913538),(497,1148550411634614491),(501,824242854582845526),(504,11807069268882627608781),(505,1720511961282633783),(508,69823399142073763777233032),(509,17614360242809067532637432951517421589),(511,9408924968812025708745),(512,61964717119177838510112915),(516,508957338984849428),(517,1153054011731607749),(518,9445881510103208353992),(520,124825649582289029129879566),(521,3691421721),(522,1148544913606688958),(523,3959873558),(524,9187446932590686314536),(525,136901613223976),(527,1396198901773951029),(530,10330559527381406785553),(535,454916894853013521),(539,871611341558262914637089013776),(540,954863183070994486),(542,277331515718263861816842534956),(543,96717976576175726741610500),(544,968375087236694163),(545,1040448070208987229),(547,7859141738347757772936),(549,959379434061930649),(555,53332153114649),(557,14966317178),(560,9408924968811555791005),(562,1121512867729973332),(564,8301940153461960220805),(566,846835615589746799793427546137),(567,11401240891563362033791),(568,1148519072331563158),(571,3394583760614417702934),(574,9408875429215654756552),(576,1826943),(582,954873080286421076),(585,9408879926766961213574),(586,136904633532500),(587,4464589500730365771801),(588,12987016787982040080457),(589,1121520016971981000),(590,959379983817744517),(591,121508518396059),(592,66524144902180),(593,8301863579623105798196),(595,436899197473169428),(599,8486466161338129383557),(607,123159664394264),(610,77077101642727926034350237),(615,695754342413069678347645526036),(616,517285692181539669490210655852863011962896),(617,123159664861280),(618,9371900821841197309977),(621,792320012706857735963286274114),(626,14093884496543895789647),(629,82473305399323),(640,279806488733480985624857493553),(643,69521167628600769326006420),(644,8486484176836352336015),(645,414377899526103069),(647,15435964457),(648,29319919527918515348176916),(653,9150598488138068492316),(654,8523409190180961697925),(656,140202162659535),(657,169878237913113),(659,14020966700132994785346),(663,77077913344508114605703313),(665,59380138205271),(667,3791562296360821910171569459100299705394061321),(668,5838921781),(669,7896161326732369723446),(670,193520556695625),(671,7584096333),(672,8523825246),(673,1085491219885859022),(674,614083246664768265353086042152),(676,9445881516150522241184),(677,3136225745947647672349),(678,5172611205551648142463878839902361),(679,136905305628873),(681,51510039216220198906672293369675448341),(683,130857387352104),(686,8892371093252916764838),(687,10133889077),(706,8486470657789723353222),(708,1148544363515273416),(709,62128917299217),(711,314470623997072403197476585516),(712,382835108740276246),(713,1117019159479066725),(714,117655328317526),(715,12544240884268099321933),(718,11953999126449898430468),(720,208913988026445),(722,1585329197751697487),(724,6491133676272589314955955927425044),(726,572019281996030000),(727,6510329947),(728,1148554810351624232),(730,122060220588179),(732,56826647007791321735487001621160362056),(739,436883252272406548),(740,123155570753623),(741,1013427027905290373),(742,1040449724912705671),(745,237500686311444),(747,122604069756948),(749,633900261816934025358023565432),(750,1032478566681197131321619947560),(751,8892371093253453848753),(753,572019281995685941),(755,46731190501388),(760,84633957858870501090467860),(762,846777894210412596),(763,833220910269235240),(766,968358592548855860),(771,77380144799410671112626321),(772,1878051627853062164),(778,7932928701997742448692),(781,9445746392217574178972),(786,631417127814447618773306187872),(788,954848892909838389),(789,1589824000480419869),(797,1751936540138848260),(798,27808430166937916458303496),(799,544986138151395348),(800,1787965337157812228),(801,824250001542791220),(802,1823994134176776196),(803,1842008532686258180),(804,8264825944947502260245),(805,229254348840980),(806,9187559496188326322229),(807,3579060207452598640665),(808,3547445),(809,702645110458195989),(812,3318029),(813,15089778950056423038980),(814,3481873),(815,72845824317529935047622789),(817,32040113270984077713154073),(818,8264961083722648961077),(821,3449113),(822,3514649),(823,3547417),(824,8523579479),(825,3514653),(826,3547421),(827,3383583),(829,314466089898014505589604278294),(830,1080964526151745657),(831,3547423),(833,64986552030352146531819652),(835,23623114843),(836,3350821),(837,123153423269961),(838,6936804518167793008680),(839,8855121764102300934165),(841,116556286443604),(842,14942340130748496445506),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(846,66526963753045),(847,8892159400976323084328),(848,18610368442077862137924355328336510980),(850,139654687866964),(851,136904230830164),(852,1148550411231920335),(853,136905304703060),(854,421967749342159458715783104809592705564676),(855,26389956968468),(857,9372063005859312754773),(858,15385134050509878386741),(860,3547447),(861,124826092304153396034289690),(862,4685909894469320687636),(868,3547457),(869,8523224525002375233576),(871,262470492369558262365773406226),(872,60755311661700944420348040),(873,207263646523397),(874,117658012811350),(875,13422698563),(876,1878054377035046938),(877,614084758264845706201608011896),(878,14610298737421724516418),(879,66526158282805),(880,1711537190439657492),(881,855784544783220788),(883,3318097),(884,277323052425788736680382013444),(886,1148522920622260386),(887,208915397255197),(888,210015244632126),(890,101167352111254),(892,572017632124321840),(894,8302034745000006516893),(896,936859236700463144),(897,69823399088004176815374468),(898,80273342496868),(899,1013422626637553797),(900,8301940157310250983464),(903,3579082725447514112020),(904,47834460495901),(905,1022608294705032899583736995880),(907,1143994578694602878),(908,10773348923201055662101),(909,15053034108739421585474),(910,3481959),(911,229255422582804),(912,6789122479188201316392),(913,940871306226908311778780028932),(914,64986552030352146531819670),(916,1148550411634614462),(917,100615582834820),(918,47832447229972),(919,109961632751644),(920,631422266339395731462660988968),(921,117655865270358),(922,9150553418602596302968),(923,1040449723704746024),(924,508936998019735590),(925,136904230830121),(926,117654657089577),(929,4543792126190178433085896259600480),(930,140202833797270),(933,631424379081730340732447408180),(934,9150404781668655603760),(936,8523620437),(937,8892371098750474723463),(942,109959283540009),(948,1013398437112283152),(949,28992069724),(950,13422764073),(951,1117019164847833129),(952,378332608825884696),(953,279253416688271382),(954,1878054374484451348),(955,6247244621162274576897000062631940),(956,136901479268376),(958,5679337158002905117586178705793049),(959,10330460422898958106632),(964,544758000149532182776164556934),(966,1585329197751640141),(967,7379368705414207340568),(968,1008922871139590228),(969,127006882062376),(972,1035951066376306761),(980,1878047778421514265),(984,905332389907210280),(985,1117012568181407864),(986,954863734370238488),(987,9408956492909435781240),(989,140203907621071),(990,7268841412844082880644),(991,1121514518138265747),(1000,8523817047),(1001,208914457829405),(1002,229254953082957),(1003,117659958190103),(1005,117655865188438),(1006,109414159147143),(1007,9372062948129046437908),(1008,2211045119104011747347490360803356),(1009,46732801343517),(1010,53332622925904),(1011,1117010363385913439),(1012,7584055341),(1014,423386197285609492),(1016,1711554781082427469),(1017,544988884782784537),(1018,954873635209912456),(1019,34088551882774),(1020,66524010659876),(1021,963880279541080150),(1022,8523595838),(1023,9150409303414520447096),(1024,66526292402229),(1025,15436029993),(1028,72845344589564887233036424),(1029,9150490359409638965264),(1030,1121528813467148328),(1032,262463237929061735117839589380),(1034,8523538487),(1035,1085490665767043159),(1036,25388807397082652425232390),(1037,136903559790678),(1038,136354877808713),(1039,1148549861341847756),(1040,8892235975917911089297),(1043,68010268676076049458667560),(1044,1080987062784270432),(1045,9408924968811891450064),(1046,69825498636373),(1047,828762946817548328),(1048,69824827285557),(1049,123622995624126565484666905),(1050,33853944789817235360546820),(1052,140202431144086),(1053,57128534202860355900948520),(1054,1013427027905683604),(1055,583943319131961328194944951292746591813650),(1056,3726679199887644860457),(1057,544964693916327944),(1058,1080982120351064196),(1059,1148550411634270248),(1060,1040432681274490920),(1061,1148541615004549255),(1069,1387164214124453908),(1074,74960817064825511073480744),(1076,5192928280801130270406843584348294),(1078,1040449725382860933),(1080,1040505),(1082,689131016531525672),(1084,6789194547778428502056),(1085,3568500366627193245553119452602600813567819780),(1086,8892344066157594222725),(1087,14648255077280830267396),(1089,9445818445962918887597),(1091,1116972980930379896),(1093,1144024264971296837),(1100,132506654728232),(1109,1387164214124494889),(1117,14906410421716353761321),(1124,207264452108343),(1130,193520556679185),(1135,1697973618220998740),(1140,34156176199688194714189870),(1142,227056332455986),(1144,1585320401323024457),(1148,2621495),(1149,69823399119555765640380548),(1150,210015244501054),(1151,7932924198398114988072),(1152,1540282755446382614),(1153,2292174750566298720462746345988105),(1154,1013431426824650909),(1155,9372067455027410018329),(1156,3468379737509561810952),(1157,1540284404713701401),(1159,193521630584911),(1161,3383639),(1162,3383607),(1164,46732935602201),(1166,3416445),(1167,62128917160009),(1170,3210116313280386637844),(1171,15237582629114559127614),(1172,66498963579883003948712076),(1174,423386197285642265),(1175,1860056471401062422),(1177,1540282755446104086),(1178,571987391796158472),(1180,423386199433338933),(1181,1531277205459083284),(1182,3383679),(1184,64987437555145122602213508),(1186,62129655480337),(1189,1013428127551529110),(1192,1144045712428294318),(1193,69827109249049),(1195,995412079841714374),(1197,7822243730107432730708),(1198,1950105371587026969),(1200,140204444491960),(1205,3416405),(1206,436900846740611092),(1213,3514721),(1214,77380144799410672321093833),(1215,10133889074),(1216,963853893275656326),(1219,10330721647072387473413),(1220,127008023060630),(1221,3449173),(1223,1153061707440644286),(1224,8486515701484524347494),(1226,126458870571104),(1227,1531271707766267929),(1229,279252317176627220),(1231,1387168612170965012),(1236,262470492037476332793191841836),(1238,136902620020788),(1239,50583239565337),(1240,7933005284632488460420),(1241,101167351906367),(1242,118210990096519),(1244,4685968442364122513478),(1245,32038969473756370248589316),(1246,3449175),(1250,112713432350856),(1251,3416373),(1253,238718269719232532),(1255,1153045214430617760),(1256,3579060210201847570461),(1257,959379434061930643),(1259,131951596871704),(1260,1121512867729408024),(1262,572024230267830320),(1265,3514709),(1267,991280),(1270,1878047778421514260),(1271,170430141227061),(1274,436900847075893284),(1276,999920078253432979),(1277,572019281995743273),(1278,4685909891718528278550),(1281,69825498677335),(1282,1279075622433488908),(1286,1040445326731427912),(1287,28317776302989068642130713966038496449290116964356),(1288,8188166206),(1290,8855392002071988019253),(1291,549489735631142932),(1292,208914793406556),(1293,31133049917337438513209366),(1294,959379434061930644),(1295,7416311777694326096017),(1297,5704687645),(1298,2621617),(1299,262466865186185465618499870747),(1303,21475287088),(1304,1391682107537244198),(1306,17047216301),(1307,3691421734),(1308,69822679760934),(1309,76772545497186835645505589),(1312,21475762193),(1313,828746453202690069),(1314,7416419867934143488133),(1317,1787965337627713540),(1319,1724930340168548422),(1322,38387896201690914952200230),(1323,50583239565332),(1324,1040492),(1325,25703735388),(1327,67076719607888),(1328,169328482099236),(1329,871606505633623524486895124521),(1330,109961632096284),(1331,508962289740382281),(1334,213862125658156),(1336,3514711),(1338,436899747228860438),(1342,3579091739247999860806),(1345,25502408796),(1346,67076719362077),(1347,2621567),(1348,59380138213456),(1349,1085491218744901768),(1351,544994934714441748),(1352,53332622934078),(1353,175926021529617),(1354,3136315825087020564500),(1356,34088417640468),(1357,1585329197751697481),(1358,77380144857956366622785709),(1359,67076719624284),(1360,118210789040275),(1361,1153054011731607725),(1362,2629913),(1363,136903559659604),(1365,1153054011731607756),(1366,9150553435095270719608),(1367,8188166192),(1370,3800421137435417001991),(1371,3468402264857574031380),(1372,1878056576125149225),(1373,208915397484589),(1375,229253879078941),(1376,14647012062339038109700),(1378,12544240884268099321929),(1379,414377898519330836),(1380,59380138213463),(1382,229254348840996),(1385,1261030437330010129),(1388,119860593524836),(1390,123314603042287727034376258),(1392,53332018634777),(1395,12819284141),(1396,109413756493959),(1399,21542830172),(1401,229254349103172),(1403,8523751525),(1405,391843407707971604),(1409,572003885611655193),(1410,140754199961753),(1414,170430141227046),(1416,314470321470415540720478142508),(1417,3394583760612538630164),(1418,571983542633021448),(1421,2039860),(1422,9408924968811555397777),(1425,279249566853939220),(1426,170427993604121),(1427,7933005276386017091719),(1430,34088551882790),(1431,15237402456538739040278),(1432,127004734316679),(1433,328789163828781078),(1434,8523579447),(1435,1157562006184059030),(1437,34088417640484),(1438,3579091736498750930966),(1440,1711434936194211932),(1442,139651399532585),(1443,72543445338190188596600882),(1444,235301662793748),(1448,62870046267194771252543621),(1449,117655328178249),(1454,170427993727014),(1457,25636626526),(1458,60755274673633356132974724),(1460,8043748802220925706402),(1462,1697926885352685630),(1463,69824827506758),(1464,436899747228958790),(1466,21475172369),(1468,26297272838396777641328665),(1473,122060220588185),(1475,991287),(1477,72845344589573134576918664),(1478,828750302635278469),(1479,136905372737720),(1480,101167351193623),(1481,169328750534676),(1482,1148541614467260563),(1485,116561655242836),(1486,1035945576267300947),(1489,16107118633),(1492,69824827531293),(1493,29058646064),(1497,69824827506710),(1498,1085491218744918152),(1499,1531270608053510173),(1500,1117024664419237929),(1501,508962289404592145),(1502,8523538480),(1503,8892371098750474584199),(1504,25636626519),(1505,8120680496),(1506,8523817008),(1507,140754602934335),(1508,93701196901639459355156502),(1511,139654083887225),(1512,131953610137654),(1513,139651399532665),(1514,13422764145),(1515,109963377582134),(1516,116561655308372),(1517,131955623403604),(1518,16108011641),(1520,109963377180735),(1528,21475762217),(1531,1396149973036507155),(1532,136347495833641),(1533,16643924009),(1534,15089819494548301324294),(1535,193520556793941),(1536,153937332346899),(1539,3394583749619435642900),(1540,140202162643145),(1542,62871559003799854209179781),(1543,454897650782060585),(1544,153933305675783),(1545,14647975849154721423385),(1546,1261048030589820950),(1547,9371914363979785339006),(1551,193520556744784),(1552,3113067),(1555,25502244956),(1556,25502122043),(1558,55531511586857),(1559,69826572492887),(1560,2271892346101135253292025345753104),(1561,127008492937417),(1563,29319919473868719998050326),(1565,69824827170833),(1566,130857387614409),(1567,1148550411634532553),(1569,208915397386285),(1570,21475876923),(1571,108312969494662),(1572,2621499),(1574,208928684867629),(1577,1148550411634393254),(1578,116561454145668),(1579,1040476),(1581,1153061708514443471),(1582,9445881505702342918306),(1587,118210789040263),(1588,53332622934064),(1589,118210990366855),(1590,140203907670214),(1593,1819512527466668073),(1594,117655865049129),(1596,69827176415294),(1597,753723),(1598,631424382328659081766752018552),(1600,34086538362900),(1601,34086538346504),(1602,1040449725382860936),(1604,936859236700463249),(1605,50583239688254),(1606,176481749901320),(1607,100060457517097),(1608,16107765881),(1609,123323420617485105863778370),(1611,8892371088852520714312),(1612,1896029188494884872),(1613,193520556818517),(1615,193520556818461),(1619,59377789100054),(1623,1040455223679312073),(1624,1040453574143320214),(1625,1040445876621942919),(1629,954877483903688902),(1630,9445881515601102094542),(1633,64080743203954847623741572),(1637,123709756727431),(1646,170427993702425),(1648,1396172513025081391),(1649,1441321209106374676),(1651,1585320401322975249),(1652,21475205137),(1655,1585320401322893335),(1660,693278461670276506360238907417),(1662,1085484621943611528),(1664,169328750534692),(1665,9408961005855583166665),(1674,1540298698834763798),(1677,6789122479188067098757),(1678,6789122481387425898629),(1679,118210789040281),(1680,140204444623032),(1681,436899747228958742),(1682,1540298698364862486),(1684,1445703312832929799),(1685,188022595969049),(1686,828750302635262087),(1688,436900847076171798),(1689,15385039467770274029593),(1692,193520556761168),(1694,1040449725382860996),(1696,9445818463006959935664),(1698,53332421566486),(1699,69827109437502),(1700,9445818456959444656288),(1706,15089733919008555704326),(1708,69824693067805),(1709,169328482099220),(1716,7416311777694326096007),(1717,1261055727976554521),(1719,193520556802135),(1723,9445818456959444811977),(1724,436896997912944662),(1725,990909029500035205),(1726,1148550411634614494),(1727,229254684647492),(1729,77380144799410671112659097),(1730,14610298739071461736514),(1731,69824693125149),(1732,66524144902166),(1735,3539065),(1737,77077913344508114605678737),(1739,188022327369750),(1742,131956832010361),(1749,3210102802479491235860),(1756,140203236450511),(1758,1878051625705553965),(1759,34088551858198),(1760,3691397142),(1769,153937466564616),(1770,9150292209824074612856),(1771,66522131382292),(1772,1711543788449021997),(1773,126456051998774),(1775,1144037465621504206),(1776,1153045214430625887),(1777,262463237744553761983627837444),(1778,1261048029516054545),(1780,1040481),(1783,1819630178432139305),(1786,178283314408939000453610389508),(1787,423386199433322521),(1789,262474421489161483201370275844),(1791,954848886466486293),(1793,990909029500002437),(1795,217710416355372),(1797,15973802023),(1798,152458630924802334858062705820768063848457),(1799,828750302635253896),(1800,11437445230550093045801),(1805,1387164214124421140),(1806,8302034753246343700625),(1809,1387146621938204677),(1812,56826403581734853130793640006887981060),(1813,7933059319581075726472),(1817,15089828501747556081668),(1818,25502253115),(1821,8458012418422933938065183636357126),(1822,9150598491986426708088),(1825,2211017883516157902312198535028742),(1827,38387195184885916366184496),(1828,1387137825644027909),(1830,15385134030717125566490),(1832,1819524075560099884),(1833,208914457788467),(1834,7859218300090709098629),(1836,53171270007002193434237173107114999825),(1837,12987016787982040137801),(1840,15089733919010300411908),(1841,1819512527802261548),(1847,9445881516150924902604),(1857,8523522077),(1858,153937466564628),(1865,9408924972110761762992),(1867,1387164214124494893),(1868,136899398893592),(1873,1144046255203999785),(1874,9150287705672744869909),(1877,1148550411634614487),(1881,9150598491985956544632),(1882,9150598490336890331256),(1883,77078171598925696362324088),(1886,53332153114646),(1887,53332153114679),(1891,1144024264971444265),(1894,238050106089480),(1896,77380661411839072690700390),(1897,9408956494009484279928),(1898,1153061708514517087),(1904,3468379728163712974868),(1909,262471398990104467996261335084),(1910,382851051994652701),(1913,66522131382280),(1919,42539859922287483174377843441900109844),(1921,175929444253713),(1922,21475762221),(1924,1004350551364132917),(1927,136355548954697),(1929,123153423269929),(1931,131956428709984),(1932,193520556679241),(1936,1071983718800367782),(1938,238710573137821704),(1943,169880385167380),(1944,999920078253678749),(1945,139653412798505),(1948,572008833883742228),(1949,1117019159478968361),(1950,136354877866025),(1951,136347495505961),(1952,7748194942240954539450896461873196),(1954,1080990361252044841),(1956,131956831289385),(1966,9445746396615687774361),(1967,1117024657037123625),(1968,1387137825644060713),(1969,4685896367175616561172),(1971,571987392802979860),(1973,9187564039927510933664),(1974,83567782993944),(1976,83569796522008),(1983,15385039467768931581957),(1985,126450682896425),(1987,4462657530877443005536684248989828),(1988,680096876221620306),(1991,11843233081519421972505),(1992,139653412798577),(1994,131948912369737),(1995,8486204919017993052181),(2000,7181353014),(2001,1261054628464893974),(2003,139653412798585),(2005,126454038732824),(2006,85770027982876),(2008,126457259958373),(2009,15436677241),(2016,1396198906136027189),(2019,69825297031188),(2023,228704257253396),(2027,136901412159542),(2028,1013420430231478408),(2030,423386198627786759),(2031,1117002666804650025),(2032,8191345273908451582099),(2033,170427993727001),(2040,1387164214258737193),(2042,153933305790469),(2043,9150485859658302169097),(2044,3726481016211514793992),(2046,1261055729318830105),(2047,109961364316184),(2053,936859236566245521),(2054,1261037035473543173),(2055,21475205161),(2059,1144040762612105337),(2061,1035937875659530264),(2062,114362699776135),(2067,1071983719270170824),(2071,136347495751753),(2072,1117024662405972009),(2074,1148541614467506329),(2076,1148544913673740489),(2077,1261090910469521416),(2082,67078330261589),(2083,2150165698411241641351949769031684),(2086,116555145445449),(2087,127008694264015),(2088,1013427027972497541),(2091,117661166936150),(2098,14611532732516656332844),(2101,123314344747336098625716290),(2103,968374535534575763),(2105,3407999),(2107,123709756727446),(2112,139652204601428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34045c9859b0e31 0xa5c344869b1c6a 0x1b244f38c93021e 0x1d0448e87490ca2) (w 0x9b62fd874712f6 0x79c001c0030205 0x6bc13688a08207 0x22b445188671152)) (q (w 0x9b600588470426 0x1ae40ae83290aa5 0x6643288d5b0942 0x213c2fd874911be) (w 0xabe10988a304da 0x1a5c1178ac103ed 0x43c19383210522 0x1e74184834b13ce))) (q (q (w 0x356c0ee802b055e 0x1ae4328891d0942 0x17ec3a487410d92 0x22a42fc826d109e) (w 0xbb20fbc21310ce 0x82c2ad849300c6 0x22b4130848c845f 0x1232130c00b0426)) (q (w 0x17bc3fc426da072 0x12c02b848303ba 0xd440338df50522 0x16046e98ff501ce) (w 0x19bc43381311d0a 0x1b24520873f1226 0x82c45685fb0e92 0x1e740d788a10016)))) (q (q (q (w 0x2a0d7c21304c2 0x9860fb821304da 0x22b413088011141 0x6be10981af109e) (w 0x1ae44f78557109d 0x6bc75588a10b76 0x363c109800b03ee 0x7de1098bda835f)) (q (w 0x7dc61f821317b1 0xd4c43c42618016 0x82c174833b0dda 0x23242fd426d85e2) (w 0x9b442782611142 0x34400581af03ee 0x24ca157c2131146 0x1ae448982d91daa))) (q (q (w 0x1d2439f81430652 0x228415786310bf6 0x7dc136884f04c2 0x84c068800b035e) (w 0xe6a0d7cba301a3 0x1db20fbcdbd106a 0x3440d78803187e 0x12c41d78c748427)) (q (w 0x34478980d10426 0x9860a786e28427 0x263a136c3e507ad 0x2642157c1af0c62) (w 0x3442b882af0e52 0x2f0c18f8213035e 0x35fc614826c855f 0x9b648e84b10736))))) (q (q (q (q (w 0x2a3a193c4c31209 0x35047cb84a50b32 0x225458e84611aee 0x15c42c38eab0f06) (w 0x6bc318829109fe 0xabc068829f0426 0x15c413489908677 0xa7c19d834108aa)) (q (w 0xa440d780d10bf2 0x1aa0d7c213055e 0xc8c101406b8526 0x279c087806a8407) (w 0x3442be88a480d7 0x154c25040d1835e 0x1e603c8e0c835f 0x14020d7c1af1ab5))) (q (q (w 0x32f2109ca2f1892 0x23e442942699812 0x124471589b0855f 0xbdc0a7809d1caa) (w 0x9cc78c82028677 0x279c087834b17c2 0x1d2432886c90326 0x1d1c4bd8741123a)) (q (w 0x12dc00d436d8bf6 0x6e3a3897b193e 0x5c006801301e5 0x4e5c3884c801b) (w 0x5e5ee8c331921 0x2da2157c6c9055d 0x127426289b113a6 0x356a1bac00d1812)))) (q (q (q (w 0x1ae4250801b0006 0x376a001c7490ca2 0x3440ac848f0abe 0x1fcc7d687c8875f) (w 0x122c7d583d786ea 0x36245eb448b81a2 0x1236619848f024a 0x12844f382570005)) (q (w 0x64c3ca87a70bf6 0x132e2bd823e8927 0x3440ac848d075d 0x8ec21e8e34875f) (w 0x3ec411f901a8477 0x5c2e789950916 0xebc1688fa11706 0xebc00b884708f6))) (q (q (w 0x11f21d7c0d102b2 0x3aac318803318b6 0x34400b83af08fb 0x5c3ae8587002f) (w 0xebc6198802875f 0x4640664017802e 0x4660e08b8a819b 0x30841d1836d055d)) (q (w 0x17ec3a48741123a 0x3242157c01709fe 0x1cc42c243af8746 0x3ffa245cfff001a) (w 0xabc1d1820904ee 0xebc15783a30916 0x122c2e784ca8917 0x11ec15782d11f42)))))) (q (q (q (q (q (w 0x5c27f868b075e 0xabe2c380d102b2 0x8e41c887930925 0x119c5ee85471922) (w 0x27467e43af81a2 0xe6424485548917 0x45423c83ed07ee 0x140c00784cd023a)) (q (w 0xe6600685bb0a0a 0x3ecc3988b8717ad 0x1414281800f0916 0xfb600680d1002e) (w 0x11141da83911f55 0xebc1f6879b06de 0x1414281800f01a2 0x34f21d7c2af002e))) (q (q (w 0xdbc5d18803088a 0x3c06883ed8eda 0x123600b85050a06 0xebe0688159075e) (w 0x124e44b8fb1047d 0x124a265c20b18a5 0x32442e78013108e 0xaf2009c3af055e)) (q (w 0x2541f783b30f12 0x26241dd83b500c2 0x186006836f0722 0x2f7422283d70769) (w 0x344009836f00c2 0x5c2828503001e 0x3441f683af02ba 0x5c2828503001e)))) (q (q (q (w 0x1f12009c0d102b2 0x33f41ba80671086 0x224424580dd0f42 0x3c27f82af0026) (w 0x34400b85050a06 0x2654312806081bb 0x140c00780dd1196 0xabc00988910a0a)) (q (w 0x1234068801709fe 0x1c5a009c0d102b2 0x1eba00bc1050222 0x4c80b88610e6e) (w 0xabe570887101bb 0x177215ec7371b39 0x17ec3a0801311de 0x22c2157cde9055e))) (q (q (w 0xabe157801310e2 0xebe17c82f70f59 0x8921ddc2b51531 0x1b0c363866b12f6) (w 0x19ac07b8168844b 0x1b0c52589c712d6 0x14041a58b230d82 0x3de07c83bb0dba)) (q (w 0xb1471d81e5058d 0x1b040968a4b138e 0x14044d483510d5e 0x79607c84270dba) (w 0x338a017c02f06a9 0x16a2162c6c90ca2 0x19a433689c70d8e 0xb2442d802e858f))))) (q (q (q (q (w 0x23da017c9c713da 0x92c47143559bd2 0x16145748c6687af 0x1eb43b8885f075e) (w 0x1cd4798811c87db 0x1cc444c848f067e 0x1eb41cc84151b72 0x151442f411d801a)) (q (w 0x1eb408e83ed0ee2 0x47645787cd0a1a 0x238c19fd02f1139 0xeae1d58c808733) (w 0xeac09383051495 0x19ac4bd853d0dba 0xc161a586c30d8e 0x131436d8a1d0f65))) (q (q (w 0xeae0068c7d1812 0xc14194855710bd 0x16ec44e888511d6 0x23dc08e83ab0732) (w 0x22bc25484b5094a 0x37a425b87cd0962 0xe66787889c823b 0x2ab4071822910bd)) (q (w 0x13143d98491143a 0x37a447b8c0906ea 0xe641bacd7b001a 0x12dc45787cd023a) (w 0x283a08ec4a50962 0x356c190829d0056 0xd2c1a88ce114c2 0xacc36486b90ca2)))) (q (q (q (w 0x122404a89c4853b 0xbe42ff81d7108a 0xea434941d7903e 0xfbe08e85f30962) (w 0x213c244c2f90bfd 0x124e3168488891b 0x22c424984130871 0x1e7221cc4b10be6)) (q (w 0x17cc45884390b62 0x37a4258811d07de 0x30dc80689ba823b 0x1c5421184e70cde) (w 0xc8c19682031352 0x3cfc44e4203860a 0x22bc3e6837507df 0xc6e18d85fe86eb))) (q (q (w 0x1a4c2f984b102d9 0x12c425b83750be6 0x1f1a08ec4a5023a 0x23621bac7a3022a) (w 0x70450f44398ace 0x14f617d87248927 0x154e2f9856d1159 0x14f22aac56711ad)) (q (w 0x15b43e5453d829e 0xcb419181e48ab7 0x126a07bc42701ee 0x1a4a0f2c63312fa) (w 0x150a24dc5f302da 0x18cc7ae855f83ca 0x17cc45185998456 0x22c409780348bbb))))))) (q (q (q (q (q (q (w 0xbe4224884f1056 0x18cc0f285ff001e 0x17cc451879d0456 0xdea24dc5dd0936) (w 0x18bc27f85290a42 0x148615c88b106f7 0x17cc34988ad1146 0x18bc0e8449b8936)) (q (w 0x474252849a83a3 0x10945528b748937 0x17761b38722884b 0x271c4f68e230c8d) (w 0x1b0409681270e36 0x3f1c5438c8109ee 0x19244378a590662 0x122442941278f42))) (q (q (w 0x49c467862d1232 0x49e3d088cb0e76 0x126c09385611185 0x49e016811d118a) (w 0xc0c20c809d0e85 0x55c3a1461d829e 0x16c44678285013a 0xa1630e88530606)) (q (w 0x49c39d88c31052 0x49e08e802d118a 0x3cca2a0c6010a81 0x112441585290902) (w 0x8ac31981e5001e 0x1e1230ec02d094a 0x15fc17a889b1c3a 0xbd60f185790f56)))) (q (q (q (w 0x1eac312c33113f5 0x167c49e83068c93 0xbd416943078d7e 0xb4e32480f90bae) (w 0xb4c324cf4511a1 0x10943d142d3805a 0x153c17a87811126 0x3a8c31784ff04f2)) (q (w 0x129430e82d30c92 0x9e6093849b005a 0x217415983290349 0x26a42b3823a834b) (w 0x86c27b82990eb2 0x6941948e47066e 0x180431288e710ba 0x7ec23581ce834b))) (q (q (w 0xacc39c821b1ece 0x215c2bc82a10662 0xb430081a511c2 0x57401b84b90956) (w 0x12942cc81c30a7a 0x21840fe8738834b 0x6940e888e511ea 0x9e40e1853d0b32)) (q (w 0x49c24d802d094a 0x1ebc48c8860834b 0x20ac29484d70a82 0x17fc00782f90892) (w 0x73e115863303ca 0x24f44e3899f02a9 0x2a1c1dd86bf0d82 0x2204347833114b2))))) (q (q (q (q (w 0x166c18341d18572 0xcc452c8a870776 0x21dc3d288e101f2 0x73c016860103a2) (w 0xdec7c888f483f7 0x73e01681cf03f6 0x194435a846b1ab5 0x3ca0fdc7650ebe)) (q (w 0x2745228b271c1e 0x53408883cc8477 0x1efc01c817f0302 0x73c0e183030476) (w 0x12ac25c8127034a 0x2d8a093c4a50936 0x14a449e88b109ae 0x386c22486a31056))) (q (q (w 0x18cc0f288a5001e 0x148445641a58456 0x22c20d2c1a5039f 0x1124427882b0442) (w 0x7942ff800f05f2 0x73c454822b0c66 0x1f043ce8dff034a 0x6962f986931146)) (q (w 0x386a0e7c4bb0f89 0x18cc53287c708de 0x8ec15c87ca8477 0x8ee25d802d0f92) (w 0xdec29480ef0abd 0x1f3a077c62f09fe 0x3bc32984bb0476 0xfca11dc4a5039e)))) (q (q (q (w 0xbe429a87b903f6 0x1f2431985ff0f8e 0x12ec3e78601005a 0x1f3c0e884a501de) (w 0x8ec25d84b90f92 0x12940d281cf01de 0x696093802d023a 0x11240e8c45b0a51)) (q (w 0x8ac31981e5001e 0xb424a86010aa6 0x1a9c07786a50d4e 0x8ee40686aa83f7) (w 0x119442785e31161 0x7ec11d85f30d26 0x7420fdc6a701de 0x79400784490c02))) (q (q (w 0x73c252822b0c66 0x74425d855a83a3 0x74425d87c883a3 0x12ec3e741d1805a) (w 0x12940e780ef03a2 0x1f1c2b5803e81df 0x203425d87c90f96 0x5740fd81cf01de)) (q (w 0x12940168127034a 0xfa405140ef823a 0x23ac1988a5918f2 0x3bc08e8601110a) (w 0x2fe447940a38332 0x13fc23e8f0e824f 0xcc44e80a311ee 0x3bc08e88cd115e)))))) (q (q (q (q (q (w 0x34cc61e889c8147 0x974588843d11c6 0x271c37882c90b56 0x13dc35f86c1127a) (w 0xcc452c8a870776 0x3e444285cf0fbe 0x12e425586110f5a 0x1bc20d2c0ef0146)) (q (w 0xeec35f8349127a 0x23cc1988a59150e 0x3e444284ab034a 0x69607787ad0146) (w 0x3aac0e7d02f11c5 0x40ea0e8c461113a 0x38743c3874500ee 0x2fc4361866b0be2))) (q (q (w 0x79647984ff01f2 0xd440b1890302d1 0x7ee36086690696 0x18ec536812d1901) (w 0xd9c15b81eb0d02 0x1ea416182c90b3e 0x15dc0fd89c70e3e 0x3e444288eb113a)) (q (w 0x40e41eb41eb8f5a 0x74447981e503d6 0x1eb405181a511ee 0x3bc08e88cd094a) (w 0x69626b8c788147 0x2e0c247815710bd 0xac431888f70902 0x150447b41578386)))) (q (q (q (w 0x6b20e8c4d709fe 0x1afc42f89151c22 0x1e1c1988a931706 0x14ac318845511ee) (w 0x70c2e781d10a5a 0x13c27b8e4283cb 0x28e401a8a1118f2 0x2e0c42f82b304ce)) (q (w 0x18c447b86010662 0x55c45781d10a5a 0x233405181c3110a 0x13e07784a5023a) (w 0x3d8c07184931fbd 0x1cd447b833109ae 0x233427f80710e0e 0x23cc15080a3023a))) (q (q (w 0x22720abc0ef009e 0x32242ac81eb903a 0x33c140822300be 0x55c04b817f01ae) (w 0x70c75a80ad01a6 0x23cc27f84f909fa 0x1c43838735009e 0x3bc051811d119a)) (q (w 0x18042e88aae80e3 0x23dc19884d70df2 0xa8c08e88cd09fe 0x13c47980710f0e) (w 0xebc341407181de 0x347409540cf82ba 0x34e0e18b830432 0x53c0f98cb108b1))))) (q (q (q (q (w 0x217c7e08b8c82af 0x4ac38381570432 0x1afc48a856d11c6 0xcc406987871526) (w 0x1c4295804f11e6 0x3bc46680a30386 0x346a069c4a5023a 0x2e0c0958dd50432)) (q (w 0x70c2958eb51996 0xc4063892882af 0x38c0c0812b0126 0x2e0c10c885f1ab6) (w 0x1e1c5ba86c1138e 0x34c47b8b9502ae 0x70c038852b009e 0x47407788cd0146))) (q (q (w 0x2e340674031894a 0x31e0ae83af029e 0x14b402786110c69 0x23340e184a500e2) (w 0x13e07780a3023a 0x5e4038c1250fed 0x2e5401c822901c6 0x217c027832911ee)) (q (w 0x28c0e18031018e 0xc608e80ef119a 0x3c426b84ff0fbd 0x3262027c7cd0f5a) (w 0x2a1c24786c3024a 0x233402787ad01e2 0x3bc01887cd023a 0x2a6473083c48147)))) (q (q (q (w 0x1b43ef833109ee 0x227447b80a300ea 0x12f4457803308fa 0x221447584bb095a) (w 0x13c3e687ad01e2 0x3bc08e88cd0062 0x22bc0198398809f 0x233402780a38976)) (q (w 0x3bc01887cd023a 0x33e0e38720809f 0x175c1338b8310bd 0x1864207904681a7) (w 0x19dc49e81bd009a 0x3ac07d819b0d7e 0x135c1988f390696 0x12f4027815d11d6))) (q (q (w 0x13607780310f9a 0x1345c1822110bd 0xc43e6804f11d6 0xf8c2c4404d81de) (w 0x1aa42278449001e 0x23dc051804f9056 0x233401887cd009a 0xc6252811d01de)) (q (w 0x22b2026cb0310b9 0x12c445340a38962 0x4760c68b6881df 0x2362095c0910e69) (w 0x19443ac87d30b36 0x91a0abc0f11ab6 0x13340074181812a 0x341d58c09098a)))))))) (q (q (q (q (q (q (q (w 0xf3c1c6865e8337 0x6f624e809506e6 0x55e47981570f59 0x2a6c38a86b91fc5) (w 0xc446688f3113a 0xa7403088e283e7 0x30242628759001e 0x2cd42cd88f70c1e)) (q (w 0x2214475803111b2 0x18600688f30f5a 0x18445780f906ad 0xc40ab87cd03e6) (w 0x10fa030c8cd0f5a 0x1c3c162816900ea 0x2a6c38a86c90cde 0x233444e88f30862))) (q (q (w 0x1d601888eb110a 0x381a0abc06d1821 0x55c320834b1e0a 0x19bc03a80f501ce) (w 0x23cc54d87150d92 0x23ac44288cd113a 0x9a447b40758062 0x144c1fc84d709b6)) (q (w 0x10d4364897b1016 0x2a243ac8757085a 0x18e446c859b0c1e 0x23cc44288eb0062) (w 0x1af20abc00d119a 0x3da0f9c0f90662 0x3de3c6851917fe 0x25ac7d1853702d1)))) (q (q (q (w 0x1c34364866f0ca2 0x22bc07c80f70e2a 0x217c03a83a302ae 0x23ac01888f300c2) (w 0x18646687ad110a 0x22ba03ac7750cd1 0xc417040f795c2 0x144c293851882af)) (q (w 0x19bc48e86c70e2a 0xd2a0fdc6690cda 0x58c360870d19de 0xc444281fb0c96) (w 0x1b740db81328447 0x3c644788687060a 0x59a099c1fb0a26 0x313419680791376))) (q (q (w 0x1b2448e834b06a2 0x39c09987150e1a 0xc40fd822301ea 0x173c466888511d6) (w 0x1e63d68061113a 0x19c2478cfd0f6d 0x1d40b18169024a 0x1d60788de911ee)) (q (w 0xafc32882c50eed 0x5a43798273008e 0xf6c1a583511f46 0x14643608669080a) (w 0x22bc31586090a26 0x2214475803100ea 0x274c08e404781e2 0x2ab40798491021a))))) (q (q (q (q (w 0x6f40ab885f18d6 0x11c3e6819b11ee 0x18403c80f7001a 0x49c023c8cd0f5a) (w 0x97c039877e80c3 0x2dd41a88c730cb2 0x68461487d30b8e 0x19443398759033a)) (q (w 0xccc5a486c10cd2 0x3c446c81e30eea 0x1eb447580310f9a 0x5a2039c047119a) (w 0x227403d807583f6 0xd5203cc8850062 0x1eb403c810d8336 0x1cc0308047119a))) (q (q (w 0x19146248dee80f3 0x305438a812d0d92 0xc444e81fb0266 0x39c086888511d6) (w 0x1eb4039807901ea 0x3dc0308047119a 0x3a023c8cd0f5a 0x94a030c94b20ee)) (q (w 0x3418c4073801a 0x3de00686ec80f3 0x1ef2086c00d16c9 0x341e9411d801a) (w 0x4ce0068f86825b 0x31720abc00d04fd 0x340e641b7801a 0x7360068940837b)))) (q (q (q (w 0xe720fdc00d11f5 0x344d84223801a 0x5be006816e8457 0x14211dc00d0e61) (w 0x341fc4051801a 0x94e0068352848f 0xcea12fc00d1075 0x311c545400d801a)) (q (w 0x99e0798095046e 0x315a134c9af115d 0x13fc23e42798062 0x11c13c827f91ee) (w 0xe643d6803104d2 0xa7662b88f684d3 0xc2c01483e7014d 0x19cc1a5819d0342))) (q (q (w 0x2d2415182970d82 0x1fa43f1850b157e 0x356a014c8eb11e6 0x22bc07c885f0a46) (w 0x9a402387ad0066 0x1841718180814f 0xaa444180f304ce 0xe4c05382230b6a)) (q (w 0x13fc318804f12ae 0xa4227827911ee 0x22bc07c80310f9a 0x1eb402382690066) (w 0x29e1c8851c809f 0x176c31a84ff104d 0x1b045208787038a 0x3e401888f30c96)))))) (q (q (q (q (q (w 0x11c1348033115e 0xa720c0c04f0f5a 0x13c0c082b188c2 0x13e02382690062) (w 0x22bc07c80290f99 0x1eb402382690066 0x30fc79e40298062 0xa413c88f70303)) (q (w 0x1022014c04f04d2 0xcc45780f90062 0x13c3d6804704d2 0x9a401482b111e6) (w 0x23ca014c031008e 0xf5c479404783d6 0x22bc07e8228809f 0x9a6282835e83d7))) (q (q (w 0x9e6014823906a9 0x217a0bac17511b1 0x13c13c817503d2 0x23cc01488cd0732) (w 0x9e64bf874482eb 0xac642f80311669 0xacc158827911ed 0xbdc424427990be)) (q (w 0x11c39b8278857f 0x23cc7ef81750052 0x9e401981ea84f3 0xa20f5c7cd02ea) (w 0x23da069c0fd01a6 0xcc45780d3206a 0x9e40f5885f0052 0x378a069c7cd02ea)))) (q (q (q (w 0x1b0407d86051b7a 0x2a1409f813903fe 0x370451b88f90452 0x221447580310652) (w 0x9fa0bac7cd0566 0x34c3e688eb0442 0x13fc31882ba83d7 0x23ac0f5822111ee)) (q (w 0x5d446680d30f9a 0x20220f5c02911c6 0x11c40e582a9015e 0x2be0a782f711fe) (w 0x14548078423144d 0x25ec360832d033a 0x2d243ba85c70ce6 0x187c3108aa284f3))) (q (q (w 0x72c3ee844d01ee 0x2bc13c80e30a0e 0x37a447b87b707b2 0x124402a805f09ae) (w 0x23ac01885851706 0x227406987cd110a 0xa40f5885f029e 0x1d1414e4055919a)) (q (w 0x217c014814f0062 0x28da02fc05503d6 0x88447b85bb1c16 0x15406987cd11d6) (w 0x72c39b885e8397 0x233202ac0550052 0xfbc02a41cb86aa 0x1f34475822080ab))))) (q (q (q (q (w 0x23dc014873710be 0x34c02a805f1d56 0x2bc3d9405587de 0x9dc134883900ba) (w 0x2740ba885f029e 0xa402a83a301a6 0x176466835511c6 0x236426b81e313e9)) (q (w 0x217c01480311706 0x2334471805d02ea 0xe4463681ca80bb 0x17602a80d300ba) (w 0x27454583610a15 0x1f3401480d30062 0x15402e8033115e 0x17c70d88d880bf))) (q (q (w 0x23dc54187590ca2 0x22bc3e680fd0062 0x17e02a805d0066 0x238c02f843902dd) (w 0x17401980d30052 0x21b4443405f80aa 0x113c02f81d30ea6 0xa4069805500ba)) (q (w 0x5ec082803880ab 0x5741f6405d82fe 0x17e02a81990052 0x7fc6de827d04d9) (w 0xca41a58b2d0d82 0x139c20840af8566 0x10f405b85b70702 0x25ac1b18ac504da)))) (q (q (q (w 0x1c3438585eb0c06 0x10cc6738a5f1512 0x11c40e082550f0e 0x217c0a782f7018e) (w 0x2214018805f015e 0x227447180550052 0x238c2b983550b9e 0x17e4668047113a)) (q (w 0xa42a285e310bd 0xa842d640b780aa 0x23cc46688f7016e 0xf1400f8646816f) (w 0x6d426e80cb0192 0x169428a82010272 0x19744bd8b5d05b2 0x1afc36286c7122a))) (q (q (w 0xacc1518f03086a 0x6f4248401f8652 0x1ecc1ec801f0f0e 0x221401882691072) (w 0x151442f83a311d6 0xca4038802900aa 0xa402a854510be 0x2dc4668f5f11e6)) (q (w 0x1c0200fc05f11c6 0x1902038c43b071a 0x419205bc13f0272 0x1b0405b891d1b7a) (w 0xd2c54c802b03fe 0xca459d8b2d0fee 0xc42a2885f0566 0x15401488eb110a))))))) (q (q (q (q (q (q (w 0x3260fe8a36816f 0xd443c382910231 0x236455c86c116ea 0x77c214843c8197) (w 0x25ec28a86d90c1e 0x60c48e8ab9159a 0x41bc36086c709ae 0x221c6ea8b750b6a)) (q (w 0x26404980870f0e 0x221401883d90196 0x21e2e7802900aa 0x53c13488390f65) (w 0x22bc064885f010e 0x7c05b81cb0336 0xa4466805f0746 0xac200fc8e300aa))) (q (q (w 0x15401481c3018e 0x23dc23e854c80bf 0x7c02381d100be 0x11e3b7802900aa) (w 0x23da043c24b11e5 0x13c230805f80be 0x13e02a801f008e 0x86452240b79772)) (q (w 0x3acc4a5814f0e6a 0x11c02780b703ca 0x154014801f0386 0x11e274867a803f) (w 0x4fc40c827d11b1 0xd2c59d86c10fee 0x6640ae83291532 0x217c46682b300aa)))) (q (q (q (w 0xfbc00f80290e6e 0x7c755805e809f 0x3aca02fc04f0732 0xe6402f81e5209e) (w 0x7c02a8029009e 0x2334657828a809f 0x8e41de88f71bd2 0x13c1c88029013a)) (q (w 0x21b202ac127003e 0x49439a80470842 0x7a442f83390922 0x7c1c8803111ee) (w 0x11e4668029009e 0x32bc3a98145110d 0xe4402a8c3f008e 0xa400f804f03a6))) (q (q (w 0xa64d788a2803f 0x2342023c5f3003d 0xb42b5804f8aee 0x17e263800e80ab) (w 0x213a05bca431b7d 0x3e5447040c788ca 0x15600f802d00aa 0xb402a83c31129)) (q (w 0x86c3b54055803e 0x4a446840cb8656 0x1eba069c7a511ca 0xb406985e309aa) (w 0x231415c88ce81a7 0x7c01685f301a6 0x214c0f9884e81a7 0x17fc17c879510c2))))) (q (q (q (q (w 0x7c06985f30c6e 0x26c7ec40d38062 0x49e17f88a68233 0x4643c185610f01) (w 0xb0c2f7847306c2 0x1b240168a4101f2 0x1d544c587590ca2 0xfc3d141299506)) (q (w 0x4a416d41398746 0x34c01981391f22 0x15400f802d0062 0x11c02688ac81a7) (w 0x34c3d588f505a2 0xbe431b85fe808f 0x7c069804710ba 0x1a3c3259072808f))) (q (q (w 0x23d40238033115a 0x11e02a803101a6 0xb457083a9114d 0x17cc68180290be6) (w 0x11c018802d074a 0x232a026c01f00aa 0x11c681804d0c9a 0x143a023c01f00aa)) (q (w 0xb47a4804d805a 0x1d3a023c01f008e 0x18045418331124e 0xb401f88d111b6) (w 0x123c20f885c81a7 0x24f430b84d71706 0xcc43ac874f0d72 0x34c47a86011506)))) (q (q (q (w 0x17fc0ae83a30c6e 0x75c5c140d38606 0xacc05b82288253 0x4e642a80b78652) (w 0x1b242b088f910ad 0x4e42cd860f0eb2 0x2dc42e4139813a 0xc0c06981290272)) (q (w 0x15e405bc02d013a 0xb4468802d11c2 0x11c05b856d01a7 0x1554018801f00aa) (w 0x15402380b701a6 0x2582023c031003e 0x15642a88c305f6 0x229a05bcde910c1))) (q (q (w 0x4a601680d395c2 0x413209cc665109d 0x2232094c12915c2 0x17cc094813f95c2) (w 0x230c3cc88908253 0x18cc1f9848c828b 0x24f44d7816f9146 0x21820baca830e9e)) (q (w 0x11d417c86f312ba 0x18cc07c888b0bfe 0x17cc0ba88cf1162 0x15943d241758252) (w 0x5d43d1879b005a 0x5fe76388e482eb 0x11c0ba8c571689 0x7a0bac031003e)))))) (q (q (q (q (q (w 0xb420641298252 0xb40a2819b8c5a 0x7c02381750252 0x5162e780ae8253) (w 0x204046812d001d 0x170413285a70022 0x10840db86230bd2 0xbe464d851909ae)) (q (w 0x1d9c15581450f2a 0xd94579870d19ce 0xb43d2862d0f46 0x15cc2f9879d0f36) (w 0x463cd802d0f4a 0x4a4008819b0f41 0x11c00f803102ea 0x17cc57090808023))) (q (q (w 0x22c452d816e8103 0x20604085f3135e 0xc40408c571e65 0x20600f8047005a) (w 0xc40408c570f5d 0xbe416a816c8103 0x143406984130272 0x17fc2f9802d08f6)) (q (w 0x7c02380810c5a 0xaac01e81188253 0x8c402d8ae70136 0xb2c3a286270392) (w 0x118422784ff0202 0xf6604862d0bfe 0x2464429856705f1 0x4a446288c31146)))) (q (q (q (w 0x18b42ff85f3005a 0x11c0088081007a 0x734177405b803e 0x1d9c2e1808f042a) (w 0x2dd41f88445063e 0x140c360800f0696 0xebc635831b1572 0x1e743d180af0f2a)) (q (w 0xf402d87a10f4a 0x18b42f985ff1812 0xb401880110102 0x4602385cf003e) (w 0x239445880af10c1 0xb42f984191bd2 0x6b442b403d8b9e 0xf46f4817e80b7))) (q (q (w 0x884429403d805a 0x231c14284190f8a 0xf601e880d119e 0x5fa040cc8f1099) (w 0xf6016803d18ae 0x23441598329181d 0x3e0c44a408f90ae 0xf404dc5b1005a)) (q (w 0x159c05788a48203 0xf42d885f30b9e 0x2042d841018202 0xe7a040c101007a) (w 0xc7c2a54101829e 0x1e0431387c7053e 0x15458e84ff0a9a 0x18b42f988a51186))))) (q (q (q (q (w 0x26c2b3802d0b62 0xf42d881010102 0x1566f488e4807b 0xb402a80af2101) (w 0x28ea02ac5f30b9e 0x2e0c0be84d7002e 0x37a4430814f18d6 0xc0c2f98055018e)) (q (w 0xbb200bc03d013a 0x17fc4da8b3700b2 0x166016814f05f6 0xb406580c911c9) (w 0x16402a80b68103 0x3d0200bc03d002e 0xda45c181e709ae 0x11d44298ac708be))) (q (q (w 0x262c11080fd176e 0x1d3c3aa87c5127a 0x228c3008a83050a 0x233c46288c71186) (w 0xdc016880d0be6 0x20400bc01702ba 0x2062b3885480ab 0x5c02c805510ae)) (q (w 0x20200bc03d005a 0x16c417d808f0192 0x11c00880171a42 0x46018801f005a) (w 0x4445f822711ed 0xf146aa8ee0802f 0x4c400fcfdd1af2 0x23ac44284a909c6)))) (q (q (q (w 0x23cc48f8011117e 0xc453388d88063 0xc63d688f3113a 0x2cf438a804b1d99) (w 0x244c2dc403d8a2e 0xd4455786bf0bd6 0xf146aa803d0bb2 0x3b32023cee10a66)) (q (w 0x243c01e87151bea 0x3d40738047084e 0xe8c47588851dc2 0x162c46c859b0af2) (w 0x4c44798011117e 0x22fc3d684b50fce 0x166c56480310022 0x4445f88f311b2))) (q (q (w 0xf626781628063 0xc2023c0110fcd 0x1c7c7e74031810e 0xeb446c80e30b36) (w 0x5c47988bf0732 0xc446680110f5a 0x199c2f7824c8063 0x22fc0988e851396)) (q (w 0x94445740558022 0x23ac44288f30062 0xc63d68011117e 0x1c2c6a283dd003d) (w 0x4c4271890b1226 0x23ac44288e30706 0x2334008889d117e 0x12d400f40598f5a))))))))) (q (q (q (q (q (q (q (q (w 0x221442f81371a62 0x16bc44e88bf11d6 0x314a040c7ad0022 0x7c10584b504f6) (w 0x89c2d7808111ee 0x221402c813109c6 0x227401888bf11d6 0x7e3d688cd0022)) (q (w 0x16607884b700e9 0x16bc21582990405 0x4c4271864f1666 0x23ac44288cd003e) (w 0x1eb4008889d117e 0x23dc6be88e2803f 0x1f34078822700aa 0x4444e8031117e))) (q (q (w 0x1d626b801f0f5a 0x16ec1f18a9d18a5 0xaa481788e30416 0x24544f7885f036e) (w 0x18c444e8dd30cce 0x22fc3d6822711ee 0x20600f80310022 0x3fdc22a81c50a61)) (q (w 0x89c47b86310102 0xc400888bf00ea 0x1d626b801f0f5a 0x180454187e10c15) (w 0x1ec7fc88d88103 0x21e3d6889d00ea 0x18c444e80551da1 0x23dc26b801f0062)))) (q (q (q (w 0x4445f87ad044e 0xa7c5e3834680ab 0x22bc2648d930f0e 0x21c3e6805501f2) (w 0x23dc33686310d8e 0x135c03a82271ffa 0x4444e8031117e 0x177202ac01f0f5a)) (q (w 0x27b469982c904ba 0x1d64e3891d0e3e 0x21e0088227117d 0xdf41c18c6d11c5) (w 0x21c47b81311212 0x4444e8031117e 0x1f32047c0550f5a 0x15400888bf125a))) (q (q (w 0x3b4c29840558f5a 0x18c402a81c51716 0x1154155808711ee 0x23c0338ff700f6) (w 0xc43d6889d003e 0x4427a88be803f 0x3141f08c3080ab 0x25ec3608a0501b2)) (q (w 0x1645a4864b0ce6 0x3c426c84df096e 0xffc3dd8e3c80b3 0x25ac4cb88af00f7) (w 0x4445f81690cd2 0x1eb4078801f0062 0x15c16f8626810f 0xaa46a0826b04ca))))) (q (q (q (q (w 0x386a02bc631036e 0x19c02b88d91e5e 0x22fc57d885f010e 0x1eb4078801f0022) (w 0x23dc02c88cd0062 0x23ac44287cd00aa 0xc42e78011117e 0x135c00f83a30f5a)) (q (w 0x19a40178e5080b3 0xbe07c81691906 0x38cc01180251529 0x3e401782c702c6) (w 0x12e41e2869508ba 0x12d42174023935e 0x960348d55078a 0x3acc3d989f910c9))) (q (q (w 0xaa43dd8883012a 0xbe31881b700ae 0x217c01781e311b1 0x1eb445f8afb1e4a) (w 0xc400f805909ae 0x233402a88f70022 0x13241ff4069808e 0x714252852e810f)) (q (w 0x1dc098878708ee 0x2bec034885f005e 0x22bc22e87ad01f2 0x23dc02388cd010e) (w 0x7c26b805900aa 0xbe00888bf0062 0x4445f87cd125a 0x1fb445f40558f5a)))) (q (q (q (w 0x16601787ad0022 0x242459e84290049 0x12d469840258b5e 0xdf426588e31bf6) (w 0x1542034c5af11d6 0x1c7442388e30a6a 0x12d461884070092 0x2cf40128df50df6)) (q (w 0x1a4484848514ea 0xe8c2e788eb110a 0x16bc00b80e701ea 0x7c02c88d9005e) (w 0xf4442f81310062 0x9600888bf0f5a 0x271c48989331155 0x872024c6690cce))) (q (q (w 0x1de38a80698d92 0x242a034c0690dfd 0x1dc28b80690806 0x1246e98833078a) (w 0x940f189f5096a 0x23ac44285af0262 0x23640178011117e 0x3b4c04340258f5a)) (q (w 0x5c01288cd107a 0x16407180f9115e 0x1eb4018801f00aa 0x32cc707815a803f) (w 0xbe2b2889c804b 0x24744898d150c19 0xc672d870d0e16 0x1c4a024ca4f0c25)))))) (q (q (q (q (q (w 0x424066405585ee 0x2274117881c80b3 0x9c442f406991e6 0x23cc00888bf113a) (w 0x1dc17b806880ef 0x40c40088355003e 0x4429c88be80ef 0x8ec0e7408790be)) (q (w 0x22741aa8077011f 0x21fa03bc01f010e 0xb047b08e0703c2 0x1b2432889130696) (w 0x21fa04dc7150e16 0x1b7448989c71c92 0x3c6418886bf0d82 0x138c2d7809b14c6))) (q (q (w 0x244c1d3847e8137 0x138c5318d390d7e 0xa641bf89a8815f 0x244c1a8847f0526) (w 0x2bc38a870b0d92 0x17bc15a8a9f096a 0x138c2d7809b0bda 0x2274475888500ee)) (q (w 0x9b203bc011117e 0x1c34139829903c6 0x326c5488c6913ea 0x7da04dc4e30962) (w 0x3fc48e8af304fa 0x162057c4b114ae 0x118c35d40b7905e 0x10b456e8a270c06)))) (q (q (q (w 0x169428a832d0d36 0x1b244bd834b1892 0x1fa43ac874f0eae 0x2bba062c4b70fa6) (w 0xa8c7018351094a 0x7040be87870ffe 0x221406287cd022a 0x11c00888bf11d6)) (q (w 0x166c04e82f7088e 0x2364479801f010e 0x23cc46c857900ee 0xe6c366859c818b) (w 0x50448e8af30c76 0x34c438680ed01fe 0x3262588c9b12da 0x23cc02380c5115e))) (q (q (w 0xe8c00888bf110a 0x2dc0be404780ee 0xbdc25787ff016f 0x21c008809d0476) (w 0x7c03b804706aa 0x6c42018486818b 0x17ac3ac819d07be 0x2d2450b86510ce6)) (q (w 0x2b3437b86c11c36 0xdcc80540cd83c6 0x19d40cf40d988a6 0x2ec1ef86e90eb2) (w 0x1ffc27540bb8372 0x50406c80f30176 0x3ac07d8641008a 0x1b941e080cd01c6))))) (q (q (q (q (w 0x138c7038a6d0a2a 0x1c345ba834b0f0e 0x30b456686c10cf2 0x23ac44287cd096e) (w 0x173c1d18011117e 0x236406281e3003e 0x116043804700ee 0xe543d9818d01e5)) (q (w 0x238c3ff8c6d071e 0x2ae425285671c06 0x21c02380c511b2 0x114225811506aa) (w 0x5e205dc077003e 0x2642298c0d0ffe 0xd443c382910382 0x45405d86c116ea))) (q (q (w 0x1dc00f80c5008a 0xe6a022c047010e 0x37ec48e8af307ca 0x29f4386813b01fe) (w 0x326c691896d0b5e 0x23ac11d88e309c6 0x11c0438355003e 0x11445784b108ba)) (q (w 0x22bc04d8011117e 0x22fc02385cf008a 0x171479040458022 0x1de25d850a808f) (w 0xa8c5de806911ed 0x22fc22381c70f0e 0x22bc00888f305ee 0x1144668087003e)))) (q (q (q (w 0x11e41e583768137 0x11c4122849f032a 0x2c40708bbd11ee 0xe40488109028e) (w 0xb4400888bf0136 0x21c45788f305ee 0x26e00f8045119a 0x17422381470071)) (q (w 0x2334457809b0386 0x7c04382f7008a 0x22c1be879280bb 0x117404388f716de) (w 0x1740348011117e 0x21c17b8011113a 0x2da02ec8f3003e 0x2eea034c2f7013a))) (q (q (w 0x3b4c2528525178e 0x1a43ff85cb1c06 0x71c3c38c2f11ee 0x4445f844711b2) (w 0x17404e88f305ee 0x7c0438045119a 0xb9c105859280d3 0x1e1c46c8bbb063e)) (q (w 0xbdc25d88f3019e 0x233402e87090f9a 0x22bc00f8087008a 0x82c174408b80d2) (w 0x2eec18f856111c6 0xa0420e8b508137 0x1e1c22883b7038e 0x11cc05083610136))))))) (q (q (q (q (q (q (w 0x1d5433a898b0342 0x23642cd860f0eb2 0x12ec04587ff0296 0x1a4457845d01fa) (w 0x17404e87090f9a 0x233400888bf11e6 0x7c04382f7008a 0x21c17b80b680bb)) (q (w 0x19fc0df4069803e 0x2ef43b284bd0536 0xcc45e084f50ce2 0x8b417286268117) (w 0x3b4c0db82a903de 0x172c04588f70c62 0x1f3403481250ffe 0x111c0e381c30f0e))) (q (q (w 0x4445f88eb110a 0x2334043805d05ee 0x26a2034c01f008a 0xa6c33f80b91c9a) (w 0x1d7c25684bd052a 0x19c43008bbd0eca 0x14a2045c3311782 0x65424f84fb0766)) (q (w 0x23dc3188471048a 0x60c0e187cd0116 0x51c3c380e102f6 0xe404880970212) (w 0x22fc475888500d2 0xbdc02288cd0022 0x1a602e801f010e 0x1a4457845d16dd)))) (q (q (q (w 0x22e15f88e30706 0x70c0bb882f1ba9 0xafc47181b30f9a 0x21c17b8045119a) (w 0x227403488af003e 0x23da04dc011117e 0x26c0928bb3011e 0x117402e801f010e)) (q (w 0x22fc44e8069115e 0x51c045408f8022 0x7c043808f0072 0x22e44e8011117e) (w 0x1eec75980b30f65 0x1f346ea818d06f2 0x22c47b84710366 0x2440a382bf11c6))) (q (q (w 0x22bc0478039010a 0x4445f889d00d2 0x21c17b8045119a 0x7d2034c05d003e) (w 0x82412482e7146a 0x23dc5d488af00b2 0x1c243e68011117e 0x21c17b81a302fa)) (q (w 0x233400f809d1516 0x21602e8069008a 0x11c441782a910d1 0x4415f80850c62) (w 0x113c380808705ee 0x233400f806900ba 0x3941d04085808a 0x2ea410582e511ee))))) (q (q (q (q (w 0xdcc02188af0466 0x1f3404287ff0296 0x2743848a8b0e02 0xbdc02e8069089e) (w 0x7c00888bf010e 0x3cfc02ec045119a 0x3b4c0ea4069913a 0x2160e38631059a)) (q (w 0x21e008874d117d 0x22e4798bf900b9 0x23e18f87291e75 0x26e45780fd1336) (w 0xa7c46c81e300f6 0x22c00b87cd00ba 0x1ee02288cd00d2 0x38c0b989b31335))) (q (q (w 0x28441e809a8143 0x3b4c43e87ff03c6 0x17414f808700f6 0x233403480170116) (w 0x236400f87cd008a 0xa7c047834680f7 0x78c16489c70d82 0xdc445780fd11b2)) (q (w 0x22c318805d00f6 0x1144668069002e 0x18c6b4405d8f9a 0xfd414088210c52) (w 0x75430d8ed307fa 0x2640e380850c0e 0x1a4227805d0f0e 0x5c0458631003e)))) (q (q (q (w 0x352202ec045119a 0x18e0e18d831d6e 0x5c045863100ba 0x7c02288cd00d2) (w 0x7e0988a1a802f 0x1b543cf8ae1154d 0x196a022c0170022 0x10b456e802704b6)) (q (w 0x129c2f38ac7086a 0x9e25b80fd13a2 0x5c01685f3024d 0x9c776885880bb) (w 0x1760c9805d08ba 0x217415985f3168d 0x11400b801100ba 0x1dd43348d6a80bb))) (q (q (w 0x1d5c610406981e2 0x3f449d802713c6 0x25b2013c0370ef2 0x17cc45680fd09c6) (w 0x11400b8069004e 0x48c3e4402780ba 0x1163e58017005a 0x288c3534027804e)) (q (w 0x9e00b80270f8a 0x2d4a02ec6d50f3d 0x1a6008888f0022 0x15ac03dc02d0929) (w 0xa2403480170e22 0x2382034c017005a 0x226c00b802d003e 0x7e0348011117a)))))) (q (q (q (q (q (w 0x15ac00b802d009d 0xfe01f889280d3 0x7c013801700d2 0x17cc51188ac803f) (w 0x5a00fc017003e 0x153c00f40698be6 0x234200fc027002e 0x7c0224027805a)) (q (w 0x25404480f2803f 0x19bc489846c808b 0x21629f87150e16 0xb40088595116d) (w 0x4dc01a4087802e 0x22e146884e806b 0x15ac047c0d31189 0x4fc448409b805a))) (q (q (w 0x28404d80168143 0x1b3c23f409b80d2 0x1c2c06d8d7f1226 0xc43f285110e1a) (w 0x225421884e30932 0x237407788a7173a 0x12fc0348017005a 0xc6008809b00ba)) (q (w 0x2234050c4e30191 0x12fc01b80690ad6 0xc4008809b00ba 0x22a4098803c8063) (w 0x26e0348ae110ce 0x1a4008879106b5 0x17641a840b195c2 0x145c719883f0d8e)))) (q (q (q (w 0x3d405880851926 0x22a4433809b01ce 0x441ad802d011e 0x21600b8ae100d2) (w 0x21bc46382511145 0x1a4008835b010a 0x27643b8884e810b 0x1a400f8199002e)) (q (w 0x4425f805d0142 0xc41d18085006e 0x25ac56288d6803f 0x1174051889b013e) (w 0x232c00888bd115a 0x5f2018c01f00d2 0x27452b80e31f12 0x28c00b83030062))) (q (q (w 0x4445e88ad08ba 0x7c03488cb142a 0xb5c03e821e8063 0x1a4432b8b750d5a) (w 0x191400386c10d62 0xacc55a81fd015e 0x3fc0768ae108ba 0xc442088d6800f)) (q (w 0x7c45e88cb115a 0x2e6a00fc0690022 0x2374128403180d2 0x225a03ec02d10ee) (w 0x1f436b82510ad6 0xc604380170062 0x13e016804f1129 0xc4027856b007d))))) (q (q (q (q (w 0x5c2a78017003e 0x31c3ce4031803e 0x23847ca889a807f 0x153c00b8031005a) (w 0x356a00fc01f002e 0xc615981fd1462 0x13e00b8011154d 0x2e3c17c891910a1)) (q (w 0x4400b801f06b6 0x22dc39e804f08ce 0x13e00b802d0022 0x12242098fd7002d) (w 0xf44429407d802e 0x36aa042c04f15c2 0x117400883830fae 0xb41e8885701f2))) (q (q (w 0x21e00b804f00fa 0x213422781311dfd 0x3e422e801f010e 0x13c03e83d1010a) (w 0xd2c5c88162810f 0x37ea04dc6c10cd2 0x13b415b84b91efe 0x272c5898dab0cd2)) (q (w 0x230c0988e851bee 0x119c016808f118e 0x1f457080f908ba 0xbe45c78017009e) (w 0x1f600b8087003e 0x18cc04280351fad 0x5c027801f00fa 0x18cc31680850d4a)))) (q (q (q (w 0xd600f801700fa 0x22c07c80750135 0x173c00883a300d2 0xd417c82d1003e) (w 0x23a03ac601002e 0x8f2042c02d0be6 0x1b243b1835109ca 0x2cf424286ff14e2)) (q (w 0xf407a80e71bf6 0x280c25a85af0c02 0x2e4427087fd064a 0x1ff403488a910ce) (w 0xbe42e78ae109c2 0xd403a8085009e 0x5c00f807d0c66 0x16cc1c389b8806b))) (q (q (w 0x1174255802309e2 0x231c2f988a30052 0x1d4042803510de 0x7c00b807d0c66) (w 0x241c4674023809e 0x1f431680230c66 0x3e0a011c017003e 0x15cc0118017005a)) (q (w 0xe1c02440298046 0x3da01ac4f10b66 0x3942e0803d9546 0x1d626c85ae8093) (w 0x8c03d806902d9 0x38ec334407b802e 0x234203ece850b22 0x216016820f03c6)))))))) (q (q (q (q (q (w 0x3e4439813100f9 0x3e404281350ace 0x13c014807b08ba 0x27f2011c0170046) (w 0x1a4458803f0286 0x44011805d002e 0xa42d88e988053 0xa6011801f002e)) (q (w 0xa4034816d114d 0x3fc2014c017005a 0xb4468804f8422 0x44011805d002e) (w 0x12946f08a5480f7 0xacc19580cb0c02 0x203402788a480fb 0x12fc034879d007e))) (q (q (w 0x17400f80170052 0x27a014c0110046 0xb446883651afe 0x17401480170962) (w 0x2dc201fc0110046 0x1174258803f0706 0x44011805d0052 0x20347b887a4807f)) (q (w 0x8c01f84bf005a 0x13e00f80170022 0x18cc7ae89cf0a85 0x2160118f6c80d3) (w 0x21e027857300f5 0x215a042c085009d 0x7c319802d160a 0x12fc00b8085010e)))) (q (q (q (w 0xfe0088023007e 0x18cc29684fb00d1 0x70c2a483270386 0x13c2b9803e80d3) (w 0x13e01187a2807f 0x216258827d013d 0x8c02e8029009e 0x4401184bf0022)) (q (w 0x36142cb86dc810f 0x13cc358831d12d6 0x24e44f7872d09da 0xbe43ca82b3156a) (w 0x117401b8087171e 0x7c3d3802d0f4a 0x8c02e8029002e 0x13c2b3804f0022))) (q (q (w 0x5c011802d0f4a 0x17441688da809f 0x21e01480110046 0x7c00b83031a42) (w 0xbec42a408b809e 0x1d3c613408f9a42 0x23c159800711da 0x22c52b8087004e)) (q (w 0x117401b85cf002e 0x7c40b84b1007e 0x44011805d009e 0x7c40b80850052) (w 0x8c02e8029009e 0xbec02d40078022 0x173c01688e50bfe 0x13c003880d0c66))))) (q (w 0x411a013c01f002e 0x2ad407680ff0972 0x203415980310196 0x1c00f8017009e) (w 0xa4300845d006a 0xc6008802300ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,4203855184202952186511264452856524680313765912),(3,15033368629),(5,1148544363044741160),(6,7933059328928937877544),(7,14631420108),(8,14429388853),(9,17114521721),(10,1085491219885859020),(11,16643981365),(12,8301940143016330559528),(13,207264451936285),(15,16107110453),(17,8053497881),(18,314456468103073291812401522933189508735112),(19,139646030626869),(20,8053751861),(22,2040039),(23,1117002666804568165),(24,4686013484958539505717),(25,123709488275657),(27,548888),(28,689131016530862120),(29,139649050722388),(30,77380661380312225092722871),(31,8053661749),(34,110510717607976),(35,1148544912465666214),(36,77380661380305078267273399),(38,16711032873),(39,10201530421),(40,472950223541218124266982146088),(41,103374594981762691779411975),(42,1022608294668004303447496777768),(43,631422266118210464406104506408),(44,117108257235078),(46,117655797940248),(47,1013431426824708302),(48,1013428127350202518),(49,5192928282917156332641659332534392),(50,69520577260744911948415016),(52,77380661416342672519700633),(53,4237654786705502285264592212466883181135863833),(56,8892299031260832145448),(57,12483674284),(58,6510305367),(59,46733808017437),(60,103915527053364),(61,540488034068897833),(62,633893309865885545695405219878),(64,7707630118197689647709756416606236),(65,8523332621290379026567),(68,110510113611816),(70,79723788017704),(71,9408961006400506200118),(72,84121834528808),(74,110510113595432),(75,84122371432488),(78,110511187370024),(83,1040455223410761861),(84,72846082373759442292351016),(90,69827109331029),(91,64382089120540983183867944),(94,8302030241950000717958),(103,8301863579623441440808),(104,17114497145),(110,64987142069435879087472664),(116,229254684647444),(121,9798992004),(123,140200551833772),(129,28317943562667428423051983250788047264940837502997),(131,84122639949876),(133,86321663205428),(134,7416415360485822627972),(135,14020966817232929071149),(137,86321931657268),(139,84122639835188),(141,86321663090740),(142,887309742174822532),(143,572024228724514841),(144,72846082373759442560811048),(149,74961333605192469249458216),(153,544757999374687861938664308868),(158,20106723619279144747688424862204002328),(169,968374534258720808),(170,945824577209174883543120560172),(171,12819341489),(172,1744948),(178,10330505473188882989061),(184,83571004727320),(192,77078171670978891011260457),(196,703224901470980867269147189333),(197,842259452048605331),(200,1117024657037123685),(201,1491011),(203,8523817015),(210,122604070322238),(211,860288144343244824),(212,8892371098751414640836),(215,6288309584769323001273318522454040),(221,14610298719827592052777),(233,1040449724912705683),(236,63473212966840620112853604467378290704),(237,328067596585846537726327271164720022855720),(244,1040449724912951449),(246,95118829191208),(248,90718635196456),(253,8523364150336397172868),(258,100617059360808),(259,127005338427432),(260,100616522227752),(261,127005875298344),(262,127004801294376),(265,792315781208162599688567537719),(267,69520023849405603923410984),(273,9408924968811555643564),(274,97020208170713515693719577),(275,1040471),(276,3691421716),(277,968384434159108228),(281,828753601908244520),(282,828759099600601128),(283,828759099466383400),(284,77077876478037715384999976),(285,77077913371508267396014120),(286,18611342099260499994968271632409772081),(287,299615343341171393061512871961),(288,391859900516638745),(289,520014597561161866563181221468176250109968),(291,8523364153085176242312),(292,7416415367633520762920),(295,8892371098751414640776),(297,132503634845736),(300,572023680243867714),(303,6973698022810102038568),(304,968378385771470900),(307,596755108429326492121953255464),(311,1941645),(321,36573585103536239895969821),(323,25502163035),(325,123709689569481),(327,1013431975707648145),(338,117269936793993214347771920),(339,8892371076208741384232),(341,132503030603816),(342,1116978479696379989),(343,64987585124560023427915816),(350,72543482177649986646253608),(351,1040432129505411112),(359,846777896022474804),(366,3984933620767869296665),(376,101717106917416),(377,101717107744820),(379,101717107744808),(382,101715093651496),(384,136901614051380),(388,1116994424628510773),(390,153935319080968),(395,103916399468596),(407,175930383654953),(410,465523892287816603229916375061740881362950),(415,136352864600167),(416,9150598488138068394000),(418,1035950524204638342),(428,1540300898059345987),(430,1148541615004549206),(438,7379517351143569891381),(440,9445881507353623863456),(442,959348640957300760),(450,13909281931324432171074),(453,1121528813467394201),(459,572023679975178295),(460,136355549610104),(464,1035945575865442438),(472,16644964455),(482,15053020595190753755202),(483,8892159396029125402664),(484,8301863581822665949236),(490,1531277205459083332),(494,193520556818509),(497,1148550411634614491),(501,824242854582845526),(504,11807069268882627608781),(509,17614360242809067532637432951517421589),(511,9408924968812025708745),(512,61964717119177838510112915),(517,1153054011731607749),(522,1148544913606688958),(523,3959873558),(525,136901613223976),(539,871611341558262914637089013776),(543,96717976576175726741610500),(544,968375087236694163),(545,1040448070208987229),(547,7859141738347757772936),(555,53332153114649),(560,9408924968811555791005),(564,8301940153461960220805),(568,1148519072331563158),(581,8892290022962065776680),(587,4464589500730365771801),(592,66524144902180),(593,8301863579623105798196),(599,8486466161338129383557),(616,517285692181539669490210655852863011962896),(617,123159664861280),(640,279806488733480985624857493553),(644,8486484176836352336015),(653,9150598488138068492316),(668,5838921781),(669,7896161326732369723446),(683,130857387352104),(686,8892371093252916764838),(711,314470623997072403197476585516),(720,208913988026445),(724,6491133676272589314955955927425044),(730,122060220588179),(740,123155570753623),(742,1040449724912705671),(745,237500686311444),(751,8892371093253453848753),(755,46731190501388),(762,846777894210412596),(763,833220910269235240),(766,968358592548855860),(778,7932928701997742448692),(798,27808430166937916458303496),(799,544986138151395348),(801,824250001542791220),(802,1823994134176776196),(808,3547445),(817,32040113270984077713154073),(821,3449113),(822,3514649),(823,3547417),(824,8523579479),(826,3547421),(830,1080964526151745657),(835,23623114843),(838,6936804518167793008680),(841,116556286443604),(842,14942340130748496445506),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(846,66526963753045),(847,8892159400976323084328),(848,18610368442077862137924355328336510980),(857,9372063005859312754773),(860,3547447),(868,3547457),(869,8523224525002375233576),(872,60755311661700944420348040),(873,207263646523397),(879,66526158282805),(880,1711537190439657492),(883,3318097),(887,208915397255197),(890,101167352111254),(894,8302034745000006516893),(896,936859236700463144),(897,69823399088004176815374468),(898,80273342496868),(900,8301940157310250983464),(916,1148550411634614462),(917,100615582834820),(919,109961632751644),(921,117655865270358),(922,9150553418602596302968),(923,1040449723704746024),(930,140202833797270),(933,631424379081730340732447408180),(936,8523620437),(937,8892371098750474723463),(948,1013398437112283152),(950,13422764073),(953,279253416688271382),(958,5679337158002905117586178705793049),(966,1585329197751640141),(967,7379368705414207340568),(984,905332389907210280),(986,954863734370238488),(989,140203907621071),(1000,8523817047),(1002,229254953082957),(1005,117655865188438),(1016,1711554781082427469),(1018,954873635209912456),(1021,963880279541080150),(1023,9150409303414520447096),(1024,66526292402229),(1025,15436029993),(1029,9150490359409638965264),(1030,1121528813467148328),(1032,262463237929061735117839589380),(1034,8523538487),(1037,136903559790678),(1047,828762946817548328),(1048,69824827285557),(1054,1013427027905683604),(1058,1080982120351064196),(1059,1148550411634270248),(1060,1040432681274490920),(1061,1148541615004549255),(1074,74960817064825511073480744),(1080,1040505),(1082,689131016531525672),(1085,3568500366627193245553119452602600813567819780),(1086,8892344066157594222725),(1100,132506654728232),(1117,14906410421716353761321),(1130,193520556679185),(1140,34156176199688194714189870),(1148,2621495),(1150,210015244501054),(1151,7932924198398114988072),(1152,1540282755446382614),(1161,3383639),(1162,3383607),(1166,3416445),(1170,3210116313280386637844),(1175,1860056471401062422),(1178,571987391796158472),(1182,3383679),(1186,62129655480337),(1192,1144045712428294318),(1193,69827109249049),(1197,7822243730107432730708),(1205,3416405),(1213,3514721),(1216,963853893275656326),(1219,10330721647072387473413),(1220,127008023060630),(1224,8486515701484524347494),(1227,1531271707766267929),(1231,1387168612170965012),(1238,136902620020788),(1246,3449175),(1250,112713432350856),(1257,959379434061930643),(1259,131951596871704),(1262,572024230267830320),(1265,3514709),(1267,991280),(1286,1040445326731427912),(1292,208914793406556),(1297,5704687645),(1298,2621617),(1303,21475287088),(1312,21475762193),(1324,1040492),(1334,213862125658156),(1336,3514711),(1347,2621567),(1349,1085491218744901768),(1360,118210789040275),(1365,1153054011731607756),(1366,9150553435095270719608),(1371,3468402264857574031380),(1373,208915397484589),(1385,1261030437330010129),(1388,119860593524836),(1392,53332018634777),(1401,229254349103172),(1403,8523751525),(1414,170430141227046),(1417,3394583760612538630164),(1418,571983542633021448),(1421,2039860),(1426,170427993604121),(1431,15237402456538739040278),(1432,127004734316679),(1434,8523579447),(1440,1711434936194211932),(1462,1697926885352685630),(1466,21475172369),(1468,26297272838396777641328665),(1475,991287),(1477,72845344589573134576918664),(1479,136905372737720),(1489,16107118633),(1492,69824827531293),(1493,29058646064),(1498,1085491218744918152),(1501,508962289404592145),(1503,8892371098750474584199),(1504,25636626519),(1505,8120680496),(1506,8523817008),(1508,93701196901639459355156502),(1511,139654083887225),(1512,131953610137654),(1513,139651399532665),(1514,13422764145),(1515,109963377582134),(1516,116561655308372),(1518,16108011641),(1531,1396149973036507155),(1533,16643924009),(1534,15089819494548301324294),(1535,193520556793941),(1536,153937332346899),(1539,3394583749619435642900),(1545,14647975849154721423385),(1547,9371914363979785339006),(1551,193520556744784),(1552,3113067),(1556,25502122043),(1560,2271892346101135253292025345753104),(1561,127008492937417),(1565,69824827170833),(1567,1148550411634532553),(1569,208915397386285),(1570,21475876923),(1572,2621499),(1578,116561454145668),(1579,1040476),(1593,1819512527466668073),(1596,69827176415294),(1597,753723),(1600,34086538362900),(1602,1040449725382860936),(1605,50583239688254),(1606,176481749901320),(1608,16107765881),(1611,8892371088852520714312),(1613,193520556818517),(1619,59377789100054),(1623,1040455223679312073),(1629,954877483903688902),(1633,64080743203954847623741572),(1646,170427993702425),(1648,1396172513025081391),(1651,1585320401322975249),(1652,21475205137),(1655,1585320401322893335),(1660,693278461670276506360238907417),(1679,118210789040281),(1681,436899747228958742),(1682,1540298698364862486),(1684,1445703312832929799),(1685,188022595969049),(1686,828750302635262087),(1692,193520556761168),(1699,69827109437502),(1708,69824693067805),(1709,169328482099220),(1719,193520556802135),(1729,77380144799410671112659097),(1731,69824693125149),(1739,188022327369750),(1760,3691397142),(1769,153937466564616),(1771,66522131382292),(1772,1711543788449021997),(1773,126456051998774),(1775,1144037465621504206),(1778,1261048029516054545),(1786,178283314408939000453610389508),(1789,262474421489161483201370275844),(1793,990909029500002437),(1806,8302034753246343700625),(1812,56826403581734853130793640006887981060),(1833,208914457788467),(1836,53171270007002193434237173107114999825),(1841,1819512527802261548),(1847,9445881516150924902604),(1857,8523522077),(1858,153937466564628),(1865,9408924972110761762992),(1867,1387164214124494893),(1874,9150287705672744869909),(1877,1148550411634614487),(1886,53332153114646),(1887,53332153114679),(1897,9408956494009484279928),(1909,262471398990104467996261335084),(1910,382851051994652701),(1913,66522131382280),(1924,1004350551364132917),(1927,136355548954697),(1931,131956428709984),(1949,1117019159478968361),(1951,136347495505961),(1973,9187564039927510933664),(1991,11843233081519421972505),(2003,139653412798585),(2005,126454038732824),(2009,15436677241),(2032,8191345273908451582099),(2042,153933305790469),(2043,9150485859658302169097),(2047,109961364316184),(2053,936859236566245521),(2062,114362699776135),(2067,1071983719270170824),(2074,1148541614467506329),(2076,1148544913673740489),(2082,67078330261589),(2088,1013427027972497541),(2091,117661166936150),(2101,123314344747336098625716290),(2107,123709756727446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x227c018838b1099 0x5c027803f112e 0xd60138007003e 0x1ee46c184a50ce1) (w 0x17401480311446 0xbec01380110046 0x1c31980350bfe 0xc600b804f003e)) (q (w 0x1f3c0e18f091ed5 0xa422e88611dda 0xbec008802300ba 0x1c31980350bfe) (w 0xfe00b804f003e 0xc442c81fd00f9 0x17fc22782fb007e 0x20343198027006a))) (q (q (w 0x7c00b804f000e 0xbec03d8856804f 0x2034319802d0bfe 0x7c0278017000e) (w 0xc63198068805b 0xd677685670f8d 0xc401a8567011d 0x1c4068027005a)) (q (w 0x5c014845d009e 0x44011805d003e 0xed480e83a0800f 0x5e2c080068023) (w 0x235a00fc20505d1 0x5e00380170af6 0x2182011c871000d 0x22da013c8510026)))) (q (q (q (w 0x233a014c8e50026 0x9a016c8b30026 0x23045c385bb0aae 0x4c5e94031800e) (w 0x1c01483a30062 0x8c00380170b0e 0x39c19686a08063 0x31241a58351021e)) (q (w 0x3a140b28de500da 0x5c2e781311ba6 0x1d24328866f0d92 0xc42fd8741123a) (w 0xc60038587000e 0x23ba00ac4490029 0x222201ac8b90026 0x1b8201fc86b0026))) (q (q (w 0x15bc018404f933e 0xcc45b64031800e 0x4c3d785fb00b7 0xc401b80070f3e) (w 0x1b600387d100d3 0x1e54003880100d1 0x1e9403687af108e 0x1c2b78031002e)) (q (w 0x321200bc0070b0e 0x22d2018ccaf0516 0x23d2034c8db0026 0x219a036c8bd0026) (w 0x2a8436f8045048e 0x21dc431886b0722 0x305a03dc0070326 0x1f64c48247012a))))) (q (q (q (q (w 0x1df2042c583000d 0x15f40344087865e 0x21ac01988668117 0x233c01988b0811f) (w 0x1ea04dc013113e 0x244c610825906b2 0x17ec3a0873f123a 0x227a04fc007002e)) (q (w 0x1f0a050c88f0026 0x59a051c7cf0026 0x19c1a589871022 0x95c11b86c90cde) (w 0x279c0ee87490522 0xb4425085fb0612 0x22c2057c0070bf2 0x1a203ec01300fa))) (q (q (w 0x230442388bd0aea 0x2b84057802700fa 0x1ec01480350142 0x1f604f8007002e) (w 0x125a04fc0d11161 0x17ec3a0891d1842 0x1f6003801700fa 0x1a057c56300d1)) (q (w 0x158c11f40b18ad2 0x1d0448e8c210162 0x1f6003807d0bf6 0x13a058c4b520d5) (w 0x1d0448e87490ca2 0x13cc474860a809f 0x1402584851a4a 0xa5c536865500fe)))) (q (q (q (w 0x844f3810f0696 0x312474281311a56 0x244c328866f1ba6 0x1d0448e8c210e7e) (w 0x17ec3a486c91482 0x365c43d4005800e 0x1b246248131021e 0x244c3a486510cde)) (q (w 0x1d0448e8c210e7e 0x39c07a80070bf6 0x19bc7428017000a 0x1600385fb0e92) (w 0xcc42e885d513b9 0x1cca010c60114b2 0x1c00b80210136 0x8607c800500fa))) (q (q (w 0x247427784f70101 0xcc4360858d18f2 0x3c407c8a8714b2 0xd741ff404b8c02) (w 0x1b426488c1107a 0x284051809b013e 0x1c03d80210096 0x38c002807d002e)) (q (w 0x218a010c0f101f2 0x1f4025406d811e 0x5c00280f900da 0x140038021015e) (w 0x21bc025802c8043 0x1403e80070042 0x1eec260805e8043 0x15d4003404b87fe)))))) (q (q (q (q (q (w 0xd7202fc8bd00d2 0x12c423801106de 0x17c019844f0f76 0x23040038229004e) (w 0x1b2421f40118066 0x375c3a4804f0da6 0x34445880070bf6 0xfc050802d0022)) (q (w 0x140108023006a 0x16003801700fa 0x1a008c57d000d 0x8601180050116) (w 0x1944364887300d5 0x17ec3a0891d0e92 0x840028011000e 0x17ec3a0891d1842))) (q (q (w 0x160028085000e 0x1c00988710f5d 0x86002879f000a 0x3ca01ac4b30c7d) (w 0x1145458bbf06e6 0x861138020807f 0xdc415589d30391 0x3a4c01f87bb001e)) (q (w 0xa022c3e30c62 0x143d380371d2e 0x1c2fd87490ca2 0x1e8442387950566) (w 0x34423387a3008a 0x1c2a380210f5e 0xe00b80050f36 0x1e94003800502e1)))) (q (q (q (w 0x1c4eb80050006 0x443d14003800a 0x76a001c0050006 0x22f41f5816b192e) (w 0x2740f4844705da 0x1610582f70746 0xc003873720ad 0x5e00180050023)) (q (w 0x231445b80331f65 0x2a2a00bc007002e 0x134c45e83eb0086 0x2740f4824905da) (w 0xc17b820b0022 0x1f241b080768043 0x2384384809d1516 0x8446288a71f66))) (q (q (w 0x5e0018007002e 0x2f545ee81e91169 0x1c2ba85cf0006 0xe5c4604017802e) (w 0x283400783e30043 0x1c2698851176a 0x27400b815d006e 0x10e00183a30916)) (q (w 0x1c43818ddf1c05 0x4c2e68c33049e 0x10c001809d000e 0xdc01088508087) (w 0x1c068800302ba 0xb41cb88528043 0x57401b8021049e 0x1c0218003013a))))) (q (q (q (q (w 0xc44654021802e 0xc04e8021117a 0x57401b83968043 0x2f4c5eb80438006) (w 0x415c00b80070026 0x1a010c0070042 0x10e01488570086 0x8600b80070042)) (q (w 0xc2022c0bd1fc1 0x2f5478b88b5013a 0x1c2ba85cf0006 0x5c02140218042) (w 0x93a00bc021000e 0xdc02d4021813a 0x1a018c00302ba 0xfa021c0170fa2))) (q (q (w 0x8ec15f8bd3028e 0x2aaa01fc003000e 0x18c42dd844f0916 0x1c01f886117ae) (w 0xe4119403f8006 0x8ec15f803b028e 0xe600182f70416 0xee003803f013d)) (q (w 0x11c12490510219 0x1c648867d013a 0x217401fc20b0006 0x1c04f803b11ea) (w 0x172400080430a72 0xee00380170006 0x11e2e78bd1000d 0x27c003803f179d)))) (q (q (q (w 0xfe2e780070002 0xec01f8539008d 0xc00b85c90086 0xfe1068b308077) (w 0xef4024884b0741 0x113c24586310096 0x2394021cbdd013a 0xec2e48991044e)) (q (w 0xc003801708f6 0x13e41888568093 0x2394025884b0689 0x113c24583bd009e) (w 0x11ec003803b1322 0xc04e80170b92 0xec003804917ba 0xee003803b1f66))) (q (q (w 0x214445a85750009 0x1c0a002c003000e 0xe442e687b106e6 0x160018005013a) (w 0x140118011004d 0x30841b64005800e 0xec2fd8741123a 0x1a008c0070a8e)) (q (w 0x119c00880391922 0x138402a8bd68023 0x17ec39f80030022 0x1c00285470076) (w 0xe653682a48023 0x43c1a58e5904e6 0x31241ee89e7050e 0xdc02384e31a72))))))) (q (q (q (q (q (q (w 0x1d2432886c902ba 0x2474610874712f6 0x151c01d85fb0e82 0x160018007000a) (w 0xbdc1058a250469 0x17ec3a486c9000a 0x44001809d000e 0x574141813c800b)) (q (w 0x356c08180070006 0xc0ae84a10506 0x17ec3a486510d72 0x12008c0070076) (w 0x1a002c007170e 0x14c7144047832e 0x244c35c800302ba 0xb0c160802b0e7e))) (q (q (w 0x17ec3a486510566 0x2e1c003402b800e 0xc601885fa8093 0x344458869d1181) (w 0x1c00285470076 0x1c2a38030809f 0x2d40034031809e 0x7a40118026809f)) (q (w 0x124018847b055e 0x1c2a3803b000a 0x2c42d040058006 0x137c26c869b0d2a) (w 0x6bc01583211cc6 0xdc670813d1d2e 0x1ae4159800302ba 0x1d0448e87490ca2)))) (q (q (q (w 0x4400382830bf6 0x17ec3a0891d1842 0x282015c467000e 0x14e4018c0290ade) (w 0x4201dc007000a 0x2b62008c00511ba 0x12c24587bb09f6 0x134c7d3856317ba)) (q (w 0xc01d80050056 0x4623380070022 0x1400880af0051 0x147d94011800e) (w 0x146ed4029800e 0x4ca015c0070022 0x12d470185a901c6 0x57401b8385094a))) (q (q (w 0x1d2432886c90006 0x109c21480388077 0x9cc01d84df0a2e 0x25ec1a5810f1842) (w 0x1d1c3648651123a 0x1d44f387490e82 0xbdc003809d0bf6 0x10c7d340398006)) (q (w 0x14015803909a6 0xae0018029000e 0x274257810d016d 0xac018403985ee) (w 0x1401c8007000a 0xc008802b10a2 0x1f6c0034011844e 0x460028011116e))))) (q (q (q (q (w 0x14008800b1f4d 0x2302015c227000e 0x1c002800b008e 0x1fea018c02b0022) (w 0x22cc51187c30e12 0x230430088a1208a 0x214400180110016 0x1401588b70062)) (q (w 0x11c6ed400b800e 0x147d38007000a 0x46003800b0026 0x414088822b1a3d) (w 0x53c17b809d02fa 0xbac10283428057 0xa2018c4410316 0x4400580030056))) (q (q (w 0x178428f85b48053 0x1041fb8bdd0e0a 0x27141df820512a2 0xa2c47f82ed02fa) (w 0x1404e8061105e 0x53c83b82f70026 0x5c2b180110006 0x1c005847b0a1a)) (q (w 0x233c0718034800b 0x34002817d1162 0x8c06e80a3013a 0x4c23d815d0052) (w 0x53c17b82d1000e 0x1600580030022 0x15f423d887100d1 0x3ca005c005000e)))) (q (q (q (w 0x1c0a006c09303a6 0x363a9800d014e 0x1c2be800b1169 0x12442a4011800a) (w 0x4e00280070afa 0x7041b9811d02f1 0x1e0404c84532016 0x6c5ba87c706ea)) (q (w 0x1b245d1876d0026 0x15f401b85fb0e92 0xc0ae8005000e 0x5e3188e6e8027) (w 0x20f400b822711b5 0x200c3a9844f00b2 0x4c2698ba30eda 0x15f400580030022))) (q (q (w 0x134a008c005000e 0x22d446d8001009e 0x15f400880d1114a 0x1c00180050016) (w 0x2c6a002c1590007 0x24410b40078006 0x8ac1de400b81e6 0x2ff410087728023)) (q (w 0x105c60383c5047a 0x1014097832917fe 0x23e2009c513183e 0xc1674017844a) (w 0x8e00181068037 0xc5a014c003022d 0xc03c402b8006 0xde00185f4806b)))))) (q (q (q (q (q (w 0x17f201cc0030bed 0xc30a403b8006 0x10e00186428083 0x26b2023c0030f1d) (w 0xc08540498006 0x13e00182f28097 0x44a029c0030601 0xc08d40558006)) (q (w 0x16e00184a280b3 0xbf202fc0030835 0xc0f840618006 0x1ae001874a80d3) (w 0x7b2036c00305e1 0xc34640718006 0x66001801880eb 0x1a7a03bc0030791))) (q (q (w 0xc0a940798006 0xe001826080f7 0x42031c63100c5 0x4602c804b10ca) (w 0x24ba02cc05901e5 0x199c03eceeb09ee 0xc3420b81f90532 0x1fe0978935162a)) (q (w 0x2e3a022c04501e5 0x3bac589408180be 0x2a2042c1ff07f6 0x3124043408b811a) (w 0x19bc36483311bb2 0x17ec3a0891d0e92 0x12444e40878c02 0x2360978b148093)))) (q (q (q (w 0x22ba047c81b117d 0xb44664093813e 0x1914037815e805b 0x17b455d869907f6) (w 0x247433582d917ee 0x1b0c0ff8201122a 0xd3c3b986bf0d82 0x1bba037c4170546)) (q (w 0x26e36085ed123a 0x27e45f80d11181 0xfec04283871249 0x5ea042c13708ba) (w 0x1540e180770256 0x172401640a180c2 0x26c6e040a38f42 0xd3a04dc14311f2))) (q (q (w 0x33e46098c490376 0x307c3f884368153 0x19bc4b5891d0e2a 0x1a5c3738c130cd2) (w 0xa6414984b118e6 0x12c463d8663053e 0x1a1c46a8e58815f 0x2a43378715183e)) (q (w 0x33bc56940a999d2 0x1b0c363866b12f6 0x2a619184b10152 0x144c343840509a1) (w 0x25ac48e897b183e 0x2a41a886c10d8e 0x22ba054c4b10cc6 0x22ba058c00510e2))))) (q (q (q (q (w 0x8ac3fa40b3800a 0x2740be80230052 0x8dc2ef8c84816b 0x52439a80690016) (w 0x18404e80b5029a 0x8c01480f28017 0x1b40a7809d02fa 0x1c4039402980f6)) (q (w 0x8c01d801b0626 0x3eca01dc07501e6 0x233205bc7370052 0x2c605888710ea2) (w 0x157205cc06901e5 0x12c02c40bb840e 0x16600380b08097 0x2292058c06912b5))) (q (q (w 0x52405c40bd800a 0x27405a839300ca 0x184019844f0e02 0x104696887480cb) (w 0x343b6404180ee 0x2d600388d880ef 0x15c401440b9970e 0x1cda062c5471f66)) (q (w 0x236406288d100ee 0x235c02c87a3000e 0x1de45a80b910aa 0xa4426b85b504cd) (w 0x24f41988bc511fa 0x1ec02c85fb0e7e 0x31645a88550072 0x16401988a5010e)))) (q (q (q (w 0x3ecc45a88d310e6 0x151c03b80b911ae 0x2f0c6ec81d8818f 0x224c092831f1bca) (w 0x82c06282ed05d2 0x180446b88d30072 0x247433780c711a2 0x311439f893d0e82)) (q (w 0x1dc2fd87490d92 0x229404380b910aa 0x1dc4698873000a 0x405e4039816a) (w 0x17fa03bc03900b2 0x16431987a300a6 0x17cc08f88a480a7 0x1dc46c80530c02))) (q (q (w 0x19201cc8d70072 0x70c02040218042 0x15ec6ac80470e5e 0xe4168802117b2) (w 0x2f5a020c05900c2 0x16402080b70042 0x361c28d4021800a 0x16419590570032)) (q (w 0xfaa020c8a10bf2 0x82c12482ed00d2 0x14ec2b190571322 0x16428680210082) (w 0x8603080050072 0x35643e580191921 0xaf2020c059115a 0x22f4020885d0052)))))))) (q (q (q (q (q (q (q (w 0xe42be80050042 0xcc40d28c328043 0x1e7c3008fff1f56 0x3447140218042) (w 0x362bf85670092 0x2843e68d590165 0x1ed2020c00700b2 0x217c3e680051d06)) (q (w 0x10400380590142 0x164003800c8083 0x23ca006c0410072 0x360068041800e) (w 0x17400680070f59 0xac00d400d8042 0x99c079825300d2 0x54401840218096))) (q (q (w 0x7ea010c04b0042 0x23f2015c44f014e 0x9d46248dd90b1e 0x18041988bc51a8e) (w 0x1d0448e87490d92 0x158c2fd873f127a 0x184401040478072 0x8602c807b00da)) (q (w 0x2f0c03382910d95 0xc7c17681251de6 0x14e036820b05d2 0x32ec24880350801) (w 0x93c0d480bb10ca 0x4401980a70722 0x63c0d54011889e 0x16f401a8073001e)))) (q (q (q (w 0x9bc05585e50b7e 0xaac22a81211716 0x24f4121400f838a 0x2c543348667123a) (w 0x4bc3008039061a 0x2ab401880f28067 0xc603d804b00da 0xd41a58c8d0de9)) (q (w 0x1a4045801b1fee 0x84198804b0062 0x164308806d00f6 0x315c25d80b28043) (w 0x247462181548063 0xd2c35f86c1127a 0x2214300801111c6 0x217c09784170672))) (q (q (w 0x16400288af0972 0xa6c14a807c8023 0x3fdc6f2808d0cce 0x4bc44288eb0f0e) (w 0x38c007405d913a 0x2fc0198c8100ce 0x22742b288e300ba 0x22bc47580390022)) (q (w 0x105c19c8059000a 0x3e252885f025e 0x238c127806700fd 0x3c2bf8567113a) (w 0x22bc44288eb0072 0x11c42f8059000a 0x2cd442f400f801a 0x238a007c047001e))))) (q (q (q (q (w 0x15fc2b3889d0056 0xe4006800f0042 0x1f32006c04700b2 0x1c023800d0062) (w 0x23c2b38080801b 0xe402c800d117e 0x360238041008e 0x184007c0050f39)) (q (w 0x4600680590002 0x82c17680b10491 0x145ec89910a76 0x423d850d102a) (w 0x4007402180b2 0x16400885630042 0x2122000c00d0072 0x159448088e3024a))) (q (q (w 0x644de86b30092 0x2ea45e087cd0ec2 0xe402c861109ea 0x22bc00687ad00c2) (w 0x32000c001000a 0x32007c00112a6 0x47c4574011902a 0x3c010c601000a)) (q (w 0x15f4000c00d0002 0x4442f400f8072 0x2643684011801e 0x15fc3d6804f113a) (w 0x2ea43c387cd0ed2 0x22bc01c80591876 0x4400687ad000a 0x32000c00f0002)))) (q (q (q (w 0x1c000800f0042 0x457b88d88003 0x3603480508003 0x3e02f80610f59) (w 0x2008c6fd1985 0x342000c00710e2 0x446d8021800a 0xa44517402b91b2)) (q (w 0xce2b1802a8063 0xac002800b0321 0xbc01988bf0f5a 0x9a005c0330056) (w 0x4a013c001170e 0x1ac435b87d512f6 0x168c65340138962 0x4c59283fb0073))) (q (q (w 0x4bc1948c07082e 0xe8c47581930962 0x9c42f80050126 0x1584000802b0016) (w 0x130c28440138056 0xa3c70e80d50022 0x202c23481c508a2 0x28bc03782910f0e)) (q (w 0x24c47581930652 0x4bc27f8547000a 0x1184479800b10be 0x22fc47b8013005a) (w 0x394a008c001004e 0x247470e8cdd094a 0x1afc3608787122a 0x166c194801100de)))))) (q (q (q (q (q (w 0x118427f812f11e6 0x23ac0c98013005a 0x1404988bf11ee 0xac005802710be) (w 0x1404982ad0002 0x4013800b02ba 0x2e0158027005e 0xcc42f8ebf0145)) (q (w 0x400580050126 0x6404d87cc8023 0x2c00280930022 0x401987ad10be) (w 0x37ea008c033067e 0x29c47fa8c011a56 0x1ac435b87d50cda 0xe40428b0d16f2))) (q (q (w 0x4e1948137082e 0x1404988eb0326 0x44015885f0016 0x3e9a005c0010066) (w 0x42a3800501a2 0x1b419e801e8023 0x12c41b28c8a803f 0xa418f80a3113a)) (q (w 0x23643d68003206a 0x2c47b80050126 0x11c2001c0010022 0x1b40388069155a) (w 0x6a013c00111ee 0x30c2014c04b006a 0xf8406181870a02 0x2ffc60f819d09ce)))) (q (q (q (w 0x1c3433a834d1936 0x3a42e985e70d82 0x1d14016402b8976 0xae00083a30056) (w 0x2ab4175831f005e 0x3a9446c888511d6 0xa43e6800302ba 0x27c036807b004e)) (q (w 0x23dc0028093003e 0xce000800b0022 0x3a9444288eb0055 0x1f34001815d0126) (w 0x27c03d80270052 0xbac18f801f000a 0x2c00888f700da 0x4446c802f0002))) (q (q (w 0x5840608c1e8057 0x3a42f386690e1a 0x1e43c38223005a 0x24c7528095078e) (w 0xa43e6800302ba 0x27c036807b004e 0x2c47b801f000a 0xac09280330022)) (q (w 0x236401780010762 0x27411b40038022 0x8c00d8263005e 0x11c4104807101e6) (w 0x236403687ff0086 0x8da011c00111ee 0x1d404882eb02ae 0x3b4a013c06900da))))) (q (q (q (q (w 0x24447b805710fa 0x166c4a2402b8002 0x16c015834111e6 0x9c0928d230146) (w 0x12ec22e847b11b2 0x8c03a80350f9a 0xc00f87ad00da 0x4447b80050126)) (q (w 0x236401780010016 0x82401440238022 0x1b423882ed00e2 0x1c41194027803e) (w 0x82404482e901ee 0x23642b2889d00da 0x4008800b11ee 0x3dc18a80728057))) (q (q (w 0x3cc01480df00e2 0x7c01a80270056 0x44005806d11ee 0x286447940278002) (w 0x135c033875700ae 0x265c55b863d13c6 0x9c3e68ea50976 0x4c44668565113a)) (q (w 0x57422e88d908ae 0x23dc00280930046 0x4001800b0022 0xe240528df4804f) (w 0x61431e84831bf6 0x221447581310312 0x674375891308ba 0x265c37986750342)))) (q (q (q (w 0x57475287cd0976 0x1a4014801d0746 0x1b400f80270012 0x4447b80050126) (w 0x401180030016 0xe00888d9005e 0x840008b8710c1 0x22640c580728013)) (q (w 0x6c39a80f300e2 0x22fc47b806b00ea 0x43d68055001e 0x25c67387868017) (w 0xd457982a70e1a 0x1a4c22183650016 0x227400788d9000a 0x3aac05187ad187e))) (q (q (w 0xc47188f7117e 0xc3c01d400b8002 0x8d40398415041a 0x25c15582a700f2) (w 0x339c289878709ae 0x1a4c1b28af30e1a 0x2c3e684b7000a 0x3aac61f80a3113a)) (q (w 0x23dc00188e311b2 0x43d6800f117e 0x238c11c83988017 0x1eb447b88bf0006) (w 0x2e00080090016 0x64c61f80171139 0x2c349885f11d6 0x238c755802d000a))))))) (q (q (q (q (q (w 0x2447b88bf0006 0x1f5438640118002 0x2f245a040178f1a 0x1afc3608915123a) (w 0x135c26e84e70426 0x12c42cd812f05ba 0x23ac0c98639002e 0x1a4c47b885f11b2)) (q (w 0x44479850d0006 0x400580050012 0xb481c83988017 0xc47188f70016) (w 0x40048011117e 0x1475f86928017 0x2c004885f0006 0x409c04e8a8a8023))) (q (q (w 0xf8c00a87bb0816 0x23dc47185bb0c62 0x11ec0018011119a 0x400487ad0016) (w 0x114401280ce802f 0x12ec5dd8787038e 0x27400c83290f9a 0x2334471885f11b2)) (q (w 0xc00286930022 0x1eb4007800b08f6 0x3e004801711e6 0x3c44e80171e1d) (w 0x135c7c7400f8012 0xca4555862307e2 0x16ec31883e3002a 0x4446688f711c6)))) (q (q (q (w 0x2c001885f001e 0xcd200ac0010012 0x244c59787d51a56 0x117435f86c11a52) (w 0xe3c0224017826e 0x315476983b90106 0x71423480d7015a 0xa8c3c3880b08a2)) (q (w 0x227400b8a2f0522 0x233447188f711d6 0x1a4c12087cd0022 0x2c46c8003000a) (w 0xca4007801511e6 0x3c3c000800910be 0x2392004c009002a 0x1d2005c0010042))) (q (q (w 0x69c3958091001a 0x2c10582ed05d2 0x97c01b400d80da 0x82c03680690466) (w 0x34029800a801f 0x1d2005c0090006 0x1b4395809100a2 0x211c0078844801b)) (q (w 0x238c10582ed11ee 0x2602007c00100da 0x34007801b007e 0xba447b80f700e2) (w 0x1b4471820b05da 0x4001800b0012 0xba407b807104be 0x2c47b88e30416))))) (q (q (q (q (w 0x4001800900da 0x15f447b4003800e 0x1400380928013 0x1345fd400b8002) (w 0x2446d400d8006 0x238a004c0010006 0x342b388f3187e 0x34444e88d9117e)) (q (w 0x3e00280030012 0x34442f88cd1d7e 0x46002800b0012 0x3cfa00ac57f0005) (w 0x14001800901a2 0x3af400540118022 0x191418f88ba8033 0x4940a0813b05d6))) (q (q (w 0xf54614836b0032 0x1c34364896b123a 0x23ac0278d6f0e2a 0x12c406888d9110a) (w 0x66002800b0006 0x2bc38a80a91755 0xc00584b11ade 0x23ac2e780190f5a)) (q (w 0x23340078011110a 0x3e002800901a2 0x3c006c00d11e5 0x54002800901a2) (w 0x1400480d111b2 0xc0688180801f 0x14068800d000a 0x1400480d1113a)))) (q (q (q (w 0x14068800c8023 0x18c04d851a801b 0x2c068885f013e 0x3a4a00ac001000a) (w 0x4c47180170062 0x227444288d911d6 0xca4002800b01a2 0x27c44e80150f5a)) (q (w 0x400280d110be 0x16ec01e4001801a 0x3cec318844f0e52 0x23640088001113a) (w 0xc007800901a2 0x15fc004800d000a 0x1400480d111b2 0x70006))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h30 h32 h44 h52 h58 h59 h62 h64 h79 h108 h114 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,Z1957,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z173,Z4095,Z173,Z173⟩,(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨Z480,Z1436,Z2416,Z3733⟩,⟨(R Z617 u108 108),Z1771,(R u52 Z2664 52),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,Z2011,Z3257⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,(R u32 Z1200 32),(R u101 Z2317 101),Z3547⟩,⟨Z506,(R u32 Z1554 32),Z2475,Z3795⟩,⟨(R (R Z697 u16 16) u30 30),Z1817,(R u62 Z2770 62),Z3931⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z2046,Z3321⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2356,Z3615⟩,⟨(R u15 Z530 15),(R (R Z1602 u79 79) u96 96),(R u52 Z2557 52),Z3859⟩,⟨Z814,(R u37 Z1875 37),Z2840,Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3412⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4150,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1373,Z2388,Z3670⟩,⟨(R (R Z587 u16 16) u44 44),Z1712,(R u52 Z2648 52),Z3883⟩,⟨Z897,(R u37 Z1909 37),(R Z2906 u116 116),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1969 37),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z177,Z4101,Z177,Z177⟩,(R u85 Z1168 85),Z2214,Z3496⟩,⟨Z489,(R Z1443 u96 96),(R Z2432 u79 79),Z3756⟩,⟨(R u15 Z622 15),Z1785,(R u52 Z2669 52),Z3917⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4031,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1029,Z2020,(R Z3261 u125 125)⟩,⟨⟨Z284,Z4118,Z284,Z284⟩,Z1221,(R u62 Z2332 62),Z3568⟩,⟨Z515,(R u32 (R u15 Z1559 15) 32),(R Z2482 u108 108),Z3816⟩,⟨Z719,(R u52 Z1828 52),(R (R Z2804 u114 114) u126 126),Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),Z2051,Z3328⟩,⟨⟨(R Z377 u16 16),Z4136,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2368,Z3619⟩,⟨Z542,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u52 Z2598 52),Z3864⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1890 101),Z2855,Z3954⟩⟩,⟨⟨⟨Z146,Z4082,Z146,Z146⟩,(R u85 Z1108 85),Z2122,Z3433⟩,⟨⟨Z463,Z4155,Z463,Z463⟩,(R (R Z1389 u89 89) u123 123),(R u15 Z2392 15),Z3696⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1729,(R u52 Z2652 52),Z3896⟩,⟨Z903,(R u37 Z1913 37),(R Z2911 u116 116),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1983,Z3211⟩,⟨⟨Z181,Z4105,Z181,Z181⟩,Z1182,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3509⟩,⟨Z496,(R u85 Z1481 85),(R (R Z2457 u16 16) u44 44),Z3762⟩,⟨(R (R Z665 u69 69) u79 79),Z1799,(R u37 (R u21 Z2719 21) 37),Z3922⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4037,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1038 u116 116),Z2028,Z3298⟩,⟨⟨Z291,Z4123,Z291,Z291⟩,(R Z1232 u96 96),(R u62 Z2341 62),Z3574⟩,⟨(R u15 Z519 15),(R u32 (R u15 Z1563 15) 32),(R Z2486 u108 108),Z3830⟩,⟨(R u15 Z736 15),Z1851,Z2815,Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),Z2055,Z3339⟩,⟨⟨Z402,(R Z4141 u114 114),Z402,Z402⟩,Z1341,(R Z2378 u126 126),Z3639⟩,⟨Z554,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z2620 u59 59),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u52 Z2860 52),Z3981⟩⟩,⟨⟨⟨Z154,Z4086,Z154,Z154⟩,(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),Z3454⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,Z1422,Z2399,Z3713⟩,⟨Z599,Z1751,(R u52 Z2656 52),Z3901⟩,⟨Z923,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z185,Z4109,Z185,Z185⟩,(R u32 Z1193 32),(R u37 Z2287 37),Z3524⟩,⟨Z500,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3774⟩,⟨Z671,Z1811,Z2753,Z3927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),Z2042,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u15 Z309 15),Z4127,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u57 Z1248 57),(R u62 Z2346 62),Z3579⟩,⟨(R u15 Z524 15),(R u15 Z1572 15),(R u52 Z2542 52),Z3840⟩,⟨(R (R u15 Z746 15) u16 16),(R Z1867 u116 116),Z2829,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z2060,Z3378⟩,⟨⟨Z406,(R Z4145 u114 114),Z406,Z406⟩,(R (R Z1364 u28 28) u59 59),Z2383,Z3661⟩,⟨(R Z563 u79 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2643 u113 113) u116 116),Z3879⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u52 Z2878 52),Z3985⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u21 Z1142 21),(R (R Z2165 u105 105) u108 108),Z3462⟩,⟨Z475,Z1429,Z2409,Z3719⟩,⟨(R Z613 u108 108),(R Z1762 u114 114),(R u52 Z2660 52),Z3906⟩,⟨Z941,(R u101 Z1938 101),Z3052,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z174,Z4096,Z174,Z174⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3489⟩,⟨Z481,Z1440,Z2420,Z3735⟩,⟨Z618,Z1773,(R u52 Z2665 52),Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,Z2016,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z258,Z4115,Z258,Z258⟩,(R u32 Z1202 32),(R (R Z2325 u105 105) u125 125),Z3563⟩,⟨Z510,(R u32 (R u15 Z1556 15) 32),Z2476,Z3799⟩,⟨Z698,Z1818,(R u62 Z2771 62),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),Z2048,Z3322⟩,⟨⟨Z369,(R Z4133 u114 114),Z369,Z369⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2359,Z3616⟩,⟨(R u15 Z531 15),(R (R Z1603 u79 79) u96 96),Z2560,Z3860⟩,⟨Z816,(R u37 Z1879 37),Z2841,Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3415⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1375,(R u15 Z2389 15),Z3680⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1723,(R u52 Z2649 52),Z3885⟩,⟨Z898,(R u37 Z1910 37),(R Z2907 u116 116),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u37 Z1970 37),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z178,Z4102,Z178,Z178⟩,(R u85 Z1169 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3500⟩,⟨Z491,(R u21 Z1461 21),(R Z2434 u79 79),Z3758⟩,⟨Z650,Z1788,(R u52 Z2672 52),Z3918⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,Z2022,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z287,Z4119,Z287,Z287⟩,Z1227,(R u62 Z2335 62),Z3569⟩,⟨Z516,(R u32 Z1560 32),(R Z2483 u108 108),Z3817⟩,⟨Z720,(R Z1840 u44 44),Z2806,Z3936⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),Z2052,Z3331⟩,⟨⟨(R Z378 u16 16),Z4137,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1325,Z2370,Z3620⟩,⟨Z546,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u52 Z2600 52),Z3866⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1891 101),Z2856,Z3957⟩⟩,⟨⟨⟨Z149,Z4083,Z149,Z149⟩,(R u85 Z1109 85),Z2124,Z3434⟩,⟨⟨Z465,Z4156,Z465,Z465⟩,(R (R Z1390 u89 89) u123 123),Z2394,Z3707⟩,⟨Z592,Z1732,(R u52 Z2653 52),Z3898⟩,⟨Z906,(R u37 Z1915 37),(R u57 Z2924 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z182,(R Z4106 u114 114),Z182,Z182⟩,(R u32 Z1187 32),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z497,(R u85 Z1487 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3763⟩,⟨(R (R Z666 u69 69) u79 79),Z1800,(R u37 (R u21 Z2720 21) 37),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u116 116),Z2029,Z3307⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,(R u57 Z1239 57),Z2342,Z3575⟩,⟨Z520,(R u15 Z1565 15),(R Z2487 u108 108),Z3832⟩,⟨(R u15 Z737 15),Z1857,Z2823,Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2056,Z3341⟩,⟨⟨Z403,(R Z4142 u114 114),Z403,Z403⟩,Z1352,(R Z2380 u126 126),Z3645⟩,⟨Z558,Z1659,Z2639,Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z2863,Z3982⟩⟩,⟨⟨⟨Z155,(R Z4087 u114 114),Z155,Z155⟩,(R u21 Z1131 21),(R Z2142 u58 58),Z3456⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,Z1423,(R u15 Z2400 15),Z3715⟩,⟨Z603,Z1753,(R u52 Z2657 52),Z3902⟩,⟨Z930,(R u101 Z1935 101),(R u122 (R u121 Z2975 121) 122),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u101 Z1996 101),Z3245⟩,⟨⟨Z186,Z4110,Z186,Z186⟩,(R u32 Z1196 32),Z2299,Z3525⟩,⟨Z502,(R (R Z1548 u96 96) u126 126),Z2464,Z3780⟩,⟨Z678,Z1812,(R u62 Z2764 62),Z3928⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),Z2043,Z3317⟩,⟨⟨(R u15 Z318 15),Z4128,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u57 Z1251 57),(R u62 Z2348 62),Z3591⟩,⟨(R u15 Z525 15),Z1592,(R u52 Z2545 52),Z3841⟩,⟨(R (R u15 Z747 15) u16 16),(R (R Z1868 u108 108) u116 116),Z2837,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1082 21),Z2061,Z3380⟩,⟨⟨(R u1 Z408 1),(R Z4147 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1365 u28 28) u59 59),Z2385,Z3663⟩,⟨(R Z564 u79 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3880⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R Z2883 u64 64),Z3986⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,(R u21 Z1144 21),Z2170,Z3463⟩,⟨Z476,Z1430,Z2411,Z3721⟩,⟨(R Z614 u108 108),(R Z1763 u114 114),(R u52 Z2661 52),Z3907⟩,⟨Z944,(R u101 Z1939 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,Z967,(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z175,Z4097,Z175,Z175⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3491⟩,⟨Z486,(R Z1441 u96 96),Z2425,Z3739⟩,⟨(R u15 Z619 15),Z1774,(R u52 Z2666 52),Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,Z2018,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z262,(R Z4116 u114 114),Z262,Z262⟩,Z1205,Z2329,Z3564⟩,⟨Z512,(R u32 Z1557 32),Z2477,Z3810⟩,⟨Z701,Z1822,Z2776,Z3933⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u85 Z1062 85),Z2049,Z3325⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,(R (R Z1312 u28 28) u58 58),Z2362,Z3617⟩,⟨Z532,(R (R Z1604 u79 79) u96 96),(R Z2566 u58 58),Z3861⟩,⟨Z818,(R u37 (R Z1888 u5 5) 37),Z2849,Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z3418⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,Z1384,Z2390,Z3689⟩,⟨(R (R Z589 u28 28) u44 44),Z1726,(R u52 Z2650 52),Z3886⟩,⟨Z900,(R u37 Z1911 37),(R Z2908 u116 116),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u37 Z1972 37),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z179,Z4103,Z179,Z179⟩,(R u85 Z1170 85),(R (R Z2218 u105 105) u108 108),Z3501⟩,⟨Z492,(R Z1470 u30 30),Z2435,Z3759⟩,⟨Z651,Z1796,(R u37 (R u21 Z2710 21) 37),Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,Z2025,Z3295⟩,⟨⟨Z288,Z4120,Z288,Z288⟩,(R Z1229 u96 96),(R u62 Z2339 62),Z3570⟩,⟨(R u15 Z517 15),(R u32 (R u15 Z1561 15) 32),(R Z2484 u108 108),Z3820⟩,⟨Z722,Z1845,Z2811,Z3937⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4053,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),Z2053,Z3333⟩,⟨⟨Z396,Z4138,Z396,Z396⟩,Z1328,Z2373,Z3632⟩,⟨Z547,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u52 Z2601 52),Z3868⟩,⟨(R (R Z828 u79 79) u96 96),(R u101 Z1894 101),Z2858,Z3958⟩⟩,⟨⟨⟨Z150,Z4084,Z150,Z150⟩,(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3437⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,(R (R Z1391 u89 89) u123 123),(R u15 Z2395 15),Z3708⟩,⟨Z593,Z1735,(R u52 Z2654 52),Z3899⟩,⟨Z920,(R u101 Z1932 101),(R u57 Z2925 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z183,Z4107,Z183,Z183⟩,(R u32 Z1190 32),Z2276,Z3519⟩,⟨Z498,(R (R Z1496 u89 89) u125 125),(R (R Z2459 u16 16) u64 64),Z3764⟩,⟨(R (R Z668 u69 69) u79 79),Z1801,(R u101 (R u85 Z2736 85) 101),Z3924⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u116 116),Z2031,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R Z298 u69 69),(R Z4125 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),(R u62 Z2343 62),Z3577⟩,⟨Z521,(R u15 Z1570 15),(R u57 Z2490 57),Z3833⟩,⟨(R u15 Z742 15),(R (R Z1865 u108 108) u116 116),Z2824,Z3943⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4057 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z2057,Z3351⟩,⟨⟨Z404,(R Z4143 u114 114),Z404,Z404⟩,(R Z1362 u28 28),(R Z2381 u126 126),Z3651⟩,⟨(R Z559 u79 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R u52 Z2872 52),Z3983⟩⟩,⟨⟨⟨Z156,(R Z4088 u114 114),Z156,Z156⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3458⟩,⟨⟨Z473,Z4164,Z473,Z473⟩,Z1424,(R u15 Z2401 15),Z3716⟩,⟨Z605,Z1756,(R u52 Z2658 52),Z3904⟩,⟨(R Z934 u114 114),(R u101 Z1936 101),(R u122 (R u121 Z2976 121) 122),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R u52 Z1008 52),(R u101 Z1997 101),Z3246⟩,⟨⟨Z187,Z4111,Z187,Z187⟩,(R u32 Z1197 32),(R u101 Z2304 101),Z3545⟩,⟨Z503,(R (R Z1550 u96 96) u126 126),Z2469,Z3789⟩,⟨(R (R Z694 u16 16) u30 30),Z1813,(R u62 Z2767 62),Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),Z2044,Z3318⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4129,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1288,(R u62 Z2349 62),Z3613⟩,⟨Z528,Z1597,(R u52 Z2553 52),Z3854⟩,⟨(R (R u15 Z748 15) u16 16),(R (R Z1869 u108 108) u116 116),Z2838,Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3395⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u28 28) u59 59),(R u15 Z2386 15),Z3665⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),(R (R Z2645 u116 116) u123 123),Z3881⟩,⟨Z883,(R u37 Z1907 37),Z2894,Z3989⟩⟩,⟨⟨⟨Z163,Z4092,Z163,Z163⟩,(R u85 Z1156 85),Z2188,Z3465⟩,⟨Z478,Z1434,Z2413,Z3722⟩,⟨(R Z615 u108 108),Z1765,(R u52 Z2662 52),Z3908⟩,⟨Z945,(R u101 Z1940 101),(R u122 Z3091 122),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨Z176,Z4098,Z176,Z176⟩,(R u85 Z1167 85),(R Z2196 u59 59),Z3495⟩,⟨Z488,(R Z1442 u96 96),(R Z2430 u79 79),Z3742⟩,⟨(R u15 Z621 15),Z1782,(R u52 Z2667 52),Z3915⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,Z2019,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,Z2330,Z3566⟩,⟨(R u15 Z513 15),(R u32 Z1558 32),Z2481,Z3813⟩,⟨Z718,(R u52 Z1824 52),Z2795,Z3934⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),Z2050,Z3327⟩,⟨⟨(R Z375 u16 16),Z4135,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1313 u30 30) u58 58),Z2366,Z3618⟩,⟨Z541,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2594,Z3863⟩,⟨Z821,(R u101 Z1889 101),Z2850,(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u85 Z1107 85),Z2117,Z3432⟩,⟨⟨Z462,Z4154,Z462,Z462⟩,(R Z1388 u89 89),(R u15 Z2391 15),Z3694⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1727,(R u52 Z2651 52),Z3895⟩,⟨Z901,(R u37 Z1912 37),(R Z2910 u116 116),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u37 Z1974 37),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z180,Z4104,Z180,Z180⟩,(R u85 Z1171 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3505⟩,⟨Z495,(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨Z654,Z1797,(R u37 (R u21 Z2716 21) 37),Z3921⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u116 116),Z2026,Z3296⟩,⟨⟨Z289,Z4121,Z289,Z289⟩,(R Z1230 u96 96),Z2340,Z3572⟩,⟨(R u15 Z518 15),(R u32 Z1562 32),Z2485,Z3825⟩,⟨Z723,Z1848,Z2814,Z3939⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),Z2054,Z3337⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,(R Z1335 u89 89),(R Z2376 u126 126),Z3635⟩,⟨Z548,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2604 52),Z3873⟩,⟨Z830,(R u101 Z1895 101),Z2859,Z3960⟩⟩,⟨⟨⟨Z152,Z4085,Z152,Z152⟩,(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3439⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,(R (R Z1393 u89 89) u123 123),(R u15 Z2398 15),Z3710⟩,⟨Z597,Z1749,(R u52 Z2655 52),Z3900⟩,⟨Z921,(R u101 Z1933 101),(R u57 Z2928 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z184,Z4108,Z184,Z184⟩,(R u32 Z1191 32),(R u37 Z2278 37),Z3521⟩,⟨Z499,Z1532,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3767⟩,⟨(R (R Z670 u69 69) u79 79),Z1808,(R u101 (R u85 Z2742 85) 101),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u116 116),Z2034,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u57 Z1245 57),(R u62 Z2345 62),Z3578⟩,⟨Z522,Z1571,Z2511,Z3835⟩,⟨(R u15 Z743 15),(R Z1866 u108 108),Z2825,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),Z2058,Z3352⟩,⟨⟨Z405,(R Z4144 u114 114),Z405,Z405⟩,(R (R Z1363 u28 28) u59 59),Z2382,Z3656⟩,⟨(R Z560 u79 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3878⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z2875,Z3984⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R u21 Z1140 21),(R u122 Z2160 122),Z3460⟩,⟨⟨Z474,Z4166,Z474,Z474⟩,Z1428,(R u15 Z2402 15),Z3718⟩,⟨Z612,(R Z1761 u114 114),(R u52 Z2659 52),Z3905⟩,⟨Z936,(R u101 Z1937 101),(R u122 (R u121 Z2982 121) 122),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4026 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1010 u28 28),(R u101 Z1998 101),Z3247⟩,⟨⟨Z188,Z4113,Z188,Z188⟩,(R u32 Z1199 32),(R u101 Z2311 101),Z3546⟩,⟨Z505,Z1553,Z2471,Z3794⟩,⟨(R (R Z695 u16 16) u30 30),Z1814,(R u62 Z2768 62),Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2045,Z3319⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R Z1309 u28 28) u30 30),Z2351,Z3614⟩,⟨(R u15 Z529 15),(R (R Z1600 u79 79) u96 96),(R u52 Z2554 52),Z3858⟩,⟨(R (R u15 Z749 15) u16 16),(R (R Z1870 u108 108) u116 116),Z2839,Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1086 21),(R u57 Z2070 57),Z3399⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1372,Z2387,Z3668⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3882⟩,⟨Z894,(R u37 Z1908 37),Z2895,Z3990⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3467⟩,⟨Z479,Z1435,Z2414,Z3724⟩,⟨(R Z616 u108 108),Z1770,(R u52 Z2663 52),Z3909⟩,⟨Z954,(R u101 Z1941 101),(R (R (R Z3103 u108 108) u116 116) u123 123),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
