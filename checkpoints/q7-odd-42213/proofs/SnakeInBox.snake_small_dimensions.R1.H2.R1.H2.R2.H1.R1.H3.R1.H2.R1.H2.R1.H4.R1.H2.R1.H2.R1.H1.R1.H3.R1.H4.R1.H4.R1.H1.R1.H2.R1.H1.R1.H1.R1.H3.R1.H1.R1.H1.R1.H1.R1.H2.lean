import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228341787) (lf 68727060930605) (lf 155653)) (node (lf 26940249612297) (lf 125908377182341) (lf 141304224555201) (lf 26940249612297)) (node (lf 29140078370853) (lf 53331750395977) (lf 123154966773776) (lf 29140078370853)) (node (lf 16040468655) (lf 139103322218715) (lf 16040468655) (lf 16040468655))) (node (node (lf 1105927) (lf 139100906021045) (lf 16175194319) (lf 1105927)) (node (lf 117110136316053) (lf 43985364615176) (lf 3244321) (lf 117110136316053)) (node (lf 3154452519) (lf 132506252353741) (lf 1638472) (lf 3154452519)) (node (lf 62126769446929) (lf 1827023) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 40133852209159) (lf 1581121) (lf 9445818463007429755056) (lf 40133852209159)) (node (lf 17593863946248) (lf 6241787981) (lf 3350935) (lf 17593863946248)) (node (lf 128104447385737) (lf 120960574849172) (lf 131953475846196) (lf 128104447385737)) (node (lf 3959857203) (lf 9445746397715736690848) (lf 3959857203) (lf 3959857203))) (node (node (lf 92919001325701) (lf 9445602263833815416992) (lf 68727664771132) (lf 92919001325701)) (node (lf 1318945) (lf 7449747535) (lf 3309933) (lf 1318945)) (node (lf 15906250925) (lf 14967087323) (lf 138552693194836) (lf 15906250925)) (node (lf 4228276247) (lf 7382777926) (lf 4228276247) (lf 4228276247)))) (node (node (node (lf 1204359) (lf 1548349) (lf 139104396091621) (lf 1204359)) (node (lf 7674638247921714299016) (lf 5302198343) (lf 3195139) (lf 7674638247921714299016)) (node (lf 55528088969221) (lf 53331750363153) (lf 1245208) (lf 55528088969221)) (node (lf 1450033) (lf 139103322218701) (lf 1450033) (lf 1450033))) (node (node (lf 2617434119) (lf 139100905971885) (lf 1974385) (lf 2617434119)) (node (lf 1677910035) (lf 8560262138234951729288) (lf 3309861) (lf 1677910035)) (node (lf 2751782919) (lf 8855446076609906966728) (lf 1966192) (lf 2751782919)) (node (lf 132503030849705) (lf 53332555735073) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 40134925950981) (lf 35738289143840) (lf 811091) (lf 40134925950981)) (node (lf 119307817394313) (lf 7315628109) (lf 3162443) (lf 119307817394313)) (node (lf 8560118009301034107016) (lf 6308904982) (lf 123158187999296) (lf 8560118009301034107016)) (node (lf 1482805) (lf 55531981545509) (lf 1482805) (lf 1482805))) (node (node (lf 110511187435657) (lf 55531042054213) (lf 140754468700348) (lf 110511187435657)) (node (lf 1297071879269580816) (lf 14027448519) (lf 3342703) (lf 1297071879269580816)) (node (lf 1433647) (lf 1810525) (lf 131956697071716) (lf 1433647)) (node (lf 3355754518) (lf 132506789388489) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 4630585349) (lf 35738221977645) (lf 139104127590573) (lf 4630585349)) (node (lf 10134659219) (lf 581639) (lf 3326211) (lf 10134659219)) (node (lf 10773348923201055662084) (lf 132505178595529) (lf 109961363914776) (lf 10773348923201055662084)) (node (lf 62125695688721) (lf 6510338139) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 11208302727) (lf 4362592315) (lf 62129655382064) (lf 11208302727)) (node (lf 204823) (lf 745551) (lf 3309867) (lf 204823)) (node (lf 1384489) (lf 745555) (lf 109962437656616) (lf 1384489)) (node (lf 132503030833321) (lf 53332622835744) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 40134926082057) (lf 106115557105825) (lf 8389615707) (lf 40134926082057)) (node (lf 7969822186296669536392) (lf 14027432077) (lf 3293515) (lf 7969822186296669536392)) (node (lf 1417261) (lf 123709622493337) (lf 116561655005256) (lf 1417261)) (node (lf 4026966052) (lf 55531914428452) (lf 4026966052) (lf 4026966052))) (node (node (lf 112161729912964) (lf 11953868503918762827780) (lf 17249050865) (lf 112161729912964)) (node (lf 15100813465) (lf 16040714439) (lf 3342715) (lf 15100813465)) (node (lf 4228243495) (lf 53332555767885) (lf 4228243495) (lf 4228243495)) (node (lf 101716973658265) (lf 131957033566376) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 13221568645) (lf 11658630518499585720364) (lf 1957999) (lf 13221568645)) (node (lf 117108257235091) (lf 40136939708425) (lf 3227913) (lf 117108257235091)) (node (lf 125905424130181) (lf 132505178595473) (lf 138548666662936) (lf 125905424130181)) (node (lf 62126769446957) (lf 15101321435) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 13355901063) (lf 12953575599) (lf 9445818464107210014928) (lf 13355901063)) (node (lf 10268893319) (lf 1794255) (lf 3309885) (lf 10268893319)) (node (lf 26391030841352) (lf 5704925252) (lf 105565196386356) (lf 26391030841352)) (node (lf 132504104607913) (lf 141302345441489) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 92919001325703) (lf 9445602264933595545776) (lf 68727731888189) (lf 92919001325703)) (node (lf 14698373275) (lf 14832738445) (lf 3277149) (lf 14698373275)) (node (lf 4094009381) (lf 6376104027) (lf 138551887888456) (lf 4094009381)) (node (lf 103366442524820) (lf 1062977070777794724) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 113811198713999) (lf 125908377215173) (lf 17248952513) (lf 113811198713999)) (node (lf 123705863905425) (lf 53331750412361) (lf 98965710602256) (lf 123705863905425)) (node (lf 7449600047) (lf 12839366271999406669900) (lf 7449600047) (lf 7449600047)) (node (lf 1531963) (lf 68727060930661) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 68726792429645) (lf 141838207991812)) (node (lf 114910844690577) (lf 1026932878649892996) (lf 141303419248833) (lf 114910844690577)) (node (lf 55528357437477) (lf 62128917192781) (lf 125353990062096) (lf 55528357437477)) (node (lf 16040583343) (lf 139103053766869) (lf 16040583343) (lf 16040583343))) (node (node (lf 1543577607) (lf 106115557138605) (lf 16175194287) (lf 1543577607)) (node (lf 117110136283269) (lf 8560262142083443769540) (lf 3178789) (lf 117110136283269)) (node (lf 3154452519) (lf 123709085556881) (lf 1736788) (lf 3154452519)) (node (lf 91880723694654925561987088) (lf 1843297) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 40134925950983) (lf 35738356162593) (lf 1007715) (lf 40134925950983)) (node (lf 2147688456) (lf 7315529805) (lf 3178821) (lf 2147688456)) (node (lf 6789194545579406164104) (lf 990910679573102740) (lf 138550545711156) (lf 6789194545579406164104)) (node (lf 3557187603) (lf 9445746396616225063072) (lf 3557187603) (lf 3557187603))) (node (node (lf 110511187370117) (lf 1613893) (lf 68726725247036) (lf 110511187370117)) (node (lf 53328528744465) (lf 6375989319) (lf 3211631) (lf 53328528744465)) (node (lf 15906218149) (lf 14832853147) (lf 125359358771296) (lf 15906218149)) (node (lf 4228177943) (lf 7382777894) (lf 4228177943) (lf 4228177943)))) (node (node (node (lf 9798992004) (lf 35738222026805) (lf 139104396091597) (lf 9798992004)) (node (lf 7674638256168252850316) (lf 598087) (lf 3227907) (lf 7674638256168252850316)) (node (lf 55528894341157) (lf 62127843385361) (lf 92369177608216) (lf 55528894341157)) (node (lf 35737416622121) (lf 139103053717709) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 4764917767) (lf 864795044787683500) (lf 62129789829200) (lf 4764917767)) (node (lf 1677910035) (lf 8560262142083443769480) (lf 3162411) (lf 1677910035)) (node (lf 385063) (lf 8855378520966094717072) (lf 2064508) (lf 385063)) (node (lf 106114751783057) (lf 53332622934096) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 22541666230281) (lf 35738289045536) (lf 811059) (lf 22541666230281)) (node (lf 6789122479188201341064) (lf 14027432133) (lf 3195211) (lf 6789122479188201341064)) (node (lf 163831125229612) (lf 5503500310) (lf 125357211287616) (lf 163831125229612)) (node (lf 32988906012708) (lf 59930162274341) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 110512261177481) (lf 46734143692805) (lf 139104060407996) (lf 110512261177481)) (node (lf 1297089473536073744) (lf 14966989007) (lf 3252619) (lf 1297089473536073744)) (node (lf 3288719399) (lf 53332555817045) (lf 138554572243056) (lf 3288719399)) (node (lf 4161060886) (lf 132506789388457) (lf 4161060886) (lf 4161060886)))) (node (node (node (lf 4630814725) (lf 68723839311925) (lf 1080994217999302828) (lf 4630814725)) (node (lf 10403094675) (lf 113812943986823) (lf 3350935) (lf 10403094675)) (node (lf 99517413531813) (lf 114912858284177) (lf 123155503644696) (lf 99517413531813)) (node (lf 35737416605737) (lf 6510338127) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13355786375) (lf 4362592303) (lf 132507192107217) (lf 13355786375)) (node (lf 188435) (lf 181425459019852) (lf 3326251) (lf 188435)) (node (lf 26940786663433) (lf 679955) (lf 123156577386536) (lf 26940786663433)) (node (lf 106114751766673) (lf 53332488618016) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 79790579942186610048679940) (lf 141300197728433) (lf 8389615675) (lf 79790579942186610048679940)) (node (lf 7969822190145161576584) (lf 14832738501) (lf 3342667) (lf 7969822190145161576584)) (node (lf 3288703013) (lf 119311307448473) (lf 123158724870216) (lf 3288703013)) (node (lf 101716973625493) (lf 59380406452260) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 9731956871) (lf 11953940561512800755716) (lf 17249050849) (lf 9731956871)) (node (lf 12953329809) (lf 13893165199) (lf 83572547584016) (lf 12953329809)) (node (lf 3154436111) (lf 68725987057749) (lf 3154436111) (lf 3154436111)) (node (lf 106115288604825) (lf 128108407095464) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 10000375941) (lf 11658900734477227950124) (lf 7584211023) (lf 10000375941)) (node (lf 117110136283283) (lf 43985364631620) (lf 3293449) (lf 117110136283283)) (node (lf 125906229436549) (lf 123709085556937) (lf 1376296) (lf 125906229436549)) (node (lf 35737416572945) (lf 15101321423) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13356032135) (lf 1581247) (lf 9445818464107210014896) (lf 13356032135)) (node (lf 1253401) (lf 14631420108) (lf 3277119) (lf 1253401)) (node (lf 26391030824968) (lf 120960776315076) (lf 109963242962996) (lf 26391030824968)) (node (lf 132503030800529) (lf 9445746397716005191888) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 110511187370119) (lf 9445602264933595545760) (lf 68726792364093) (lf 110511187370119)) (node (lf 119859250946194) (lf 15906480269) (lf 3342685) (lf 119859250946194)) (node (lf 7315234853) (lf 8255152219) (lf 123159530176596) (lf 7315234853)) (node (lf 101167217803412) (lf 7449894983) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 11745222791) (lf 117111478853765) (lf 17248821441) (lf 11745222791)) (node (lf 123708011454617) (lf 62127843434569) (lf 105562780467216) (lf 123708011454617)) (node (lf 4058562945784431820814) (lf 12839492374438441861196) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 4228358203) (lf 62129722662989) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 68726792429613) (lf 1106053)) (node (lf 6493974569610265067656) (lf 1630279) (lf 3162371) (lf 6493974569610265067656)) (node (lf 29139809902597) (lf 53331750395921) (lf 131951059927056) (lf 29139809902597)) (node (lf 16040452239) (lf 123709890928845) (lf 16040452239) (lf 16040452239))) (node (node (lf 2617319431) (lf 139101174472885) (lf 16040714415) (lf 2617319431)) (node (lf 810731505810817156) (lf 7969930299079227113608) (lf 3195173) (lf 810731505810817156)) (node (lf 2751782919) (lf 132506252353737) (lf 1835104) (lf 2751782919)) (node (lf 106114751783081) (lf 53332690051105) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 22541666164741) (lf 35738221944865) (lf 1007699) (lf 22541666164741)) (node (lf 119307280507017) (lf 6241755205) (lf 3227973) (lf 119307280507017)) (node (lf 8560118005452542083208) (lf 6375923735) (lf 109964048269376) (lf 8560118005452542083208)) (node (lf 483379) (lf 827491) (lf 483379) (lf 483379))) (node (node (lf 110512261111941) (lf 55530505183301) (lf 140754468831452) (lf 110512261111941)) (node (lf 53330676293657) (lf 7449731143) (lf 3244399) (lf 53330676293657)) (node (lf 15906349229) (lf 14967070875) (lf 131956428636256) (lf 15906349229)) (node (lf 4161159206) (lf 6577242150) (lf 4161159206) (lf 4161159206)))) (node (node (node (lf 1089541) (lf 68723839311931) (lf 139104396091565) (lf 1089541)) (node (lf 7674638256168252850312) (lf 4899528711) (lf 3252619) (lf 7674638256168252850312)) (node (lf 55528894275589) (lf 62128917192721) (lf 98966247473176) (lf 55528894275589)) (node (lf 62125695688745) (lf 1135030266232520908) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 4765048839) (lf 1135012671898730668) (lf 62129789829168) (lf 4765048839)) (node (lf 1677910023) (lf 8560262142083443753096) (lf 3244331) (lf 1677910023)) (node (lf 319495) (lf 8855446076609906966672) (lf 98967321215016) (lf 319495)) (node (lf 132504104607919) (lf 53332622934048) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 40133852274697) (lf 35738154827808) (lf 679987) (lf 40133852274697)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 3244363) (lf 7969714099905612644488)) (node (lf 1433773) (lf 6308806678) (lf 131954281152576) (lf 1433773)) (node (lf 4026966066) (lf 59380406698052) (lf 4026966066) (lf 4026966066))) (node (node (lf 110512261243017) (lf 55530236715013) (lf 1153060608667254972) (lf 110512261243017)) (node (lf 10805780625) (lf 16040730831) (lf 3187075) (lf 10805780625)) (node (lf 4228259887) (lf 68725987057755) (lf 4228259887) (lf 4228259887)) (node (lf 106115288703145) (lf 128108474212521) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 9463472261) (lf 68723839311917) (lf 1135039063399170220) (lf 9463472261)) (node (lf 84672462880915) (lf 13826056326) (lf 3178761) (lf 84672462880915)) (node (lf 99517145063557) (lf 132506252353743) (lf 125354526933016) (lf 99517145063557)) (node (lf 62125695672361) (lf 1576312652513886286) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 11208351879) (lf 1432179870104240174) (lf 141303419347153) (lf 11208351879)) (node (lf 188423) (lf 1695949) (lf 3326257) (lf 188423)) (node (lf 26391030841380) (lf 1744981) (lf 131952670539816) (lf 26391030841380)) (node (lf 132504104607917) (lf 141302345490649) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 79791760533807327459983364) (lf 141300197728417) (lf 1702428837122097210) (lf 79791760533807327459983364)) (node (lf 7969822190145161560200) (lf 15906480325) (lf 3178845) (lf 7969822190145161560200)) (node (lf 4094042157) (lf 123709622395033) (lf 125357748158536) (lf 4094042157)) (node (lf 103915996881045) (lf 129757943210180) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 11745239183) (lf 11953940565911115702276) (lf 17249050817) (lf 11745239183)) (node (lf 15100813457) (lf 16040714383) (lf 1179664) (lf 15100813457)) (node (lf 7449468967) (lf 68725987057741) (lf 7449468967) (lf 7449468967)) (node (lf 105565532881064) (lf 131957033337000) (lf 105565532881064) (lf 105565532881064)))) (node (node (node (lf 13221666949) (lf 106115557187765) (lf 7584210991) (lf 13221666949)) (node (lf 99516071190661) (lf 40136872591368) (lf 3326235) (lf 99516071190661)) (node (lf 810742502202318980) (lf 132505178579145) (lf 1474612) (lf 810742502202318980)) (node (lf 62126769446953) (lf 1843423) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7305658333200028598407) (lf 1564859) (lf 9445818464107209818288) (lf 7305658333200028598407)) (node (lf 2147688470) (lf 1679437) (lf 3309887) (lf 2147688470)) (node (lf 92919941079177) (lf 120960776315028) (lf 123157382692916) (lf 92919941079177)) (node (lf 8855301943827497320616) (lf 9445746397716005191840) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 84122371432581) (lf 9445602264933595480224) (lf 68727664902236) (lf 84122371432581)) (node (lf 999887088542466190) (lf 5436465223) (lf 3211615) (lf 999887088542466190)) (node (lf 7315365933) (lf 6376087635) (lf 125358553464916) (lf 7315365933)) (node (lf 103366241058964) (lf 6644359207) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 13892706439) (lf 125907571875973) (lf 141304224686305) (lf 13892706439)) (node (lf 123708011454609) (lf 62128917192783) (lf 109960827043856) (lf 123708011454609)) (node (lf 11879702695) (lf 12839492372788973043788) (lf 11879702695) (lf 11879702695)) (node (lf 4094124083) (lf 62129722662957) (lf 4094124083) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 12819325083) (lf 13429788191944442740780) (lf 1204357)) (node (lf 7674566190327676371080) (lf 5302198343) (lf 3187075) (lf 7674566190327676371080)) (node (lf 55528894308389) (lf 62128917192777) (lf 138548129792016) (lf 55528894308389)) (node (lf 8781505959783715618958) (lf 139103322218709) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 4764803079) (lf 139101174472877) (lf 131957436039342) (lf 4764803079)) (node (lf 1237015) (lf 8560226109437932765320) (lf 3227941) (lf 1237015)) (node (lf 335911) (lf 132505178546321) (lf 1867876) (lf 335911)) (node (lf 97318524493969) (lf 53332689952801) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 40133852209157) (lf 35738289143856) (lf 1007667) (lf 40133852209157)) (node (lf 101715631349909) (lf 7315497029) (lf 3342661) (lf 101715631349909)) (node (lf 8560118009301034123400) (lf 6308905030) (lf 116561118134336) (lf 8560118009301034123400)) (node (lf 417811) (lf 1876069) (lf 417811) (lf 417811))) (node (node (lf 92919001391241) (lf 42336097181701) (lf 140754468831420) (lf 92919001391241)) (node (lf 53330676293649) (lf 7449862223) (lf 3285391) (lf 53330676293649)) (node (lf 15906218125) (lf 122060556427418) (lf 138553498501216) (lf 15906218125)) (node (lf 4161159190) (lf 7382548518) (lf 4161159190) (lf 4161159190)))) (node (node (node (lf 2483101701) (lf 68723570860085) (lf 139104127590605) (lf 2483101701)) (node (lf 369322658980085779) (lf 647239) (lf 3293443) (lf 369322658980085779)) (node (lf 10773132750418941878276) (lf 123709085573321) (lf 105563317338136) (lf 10773132750418941878276)) (node (lf 62126769446959) (lf 1826911) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 10134560903) (lf 1564735) (lf 62129789599792) (lf 10134560903)) (node (lf 1677910023) (lf 647245) (lf 3260715) (lf 1677910023)) (node (lf 96218610196615) (lf 696403) (lf 105564391079976) (lf 96218610196615)) (node (lf 106114751766697) (lf 436900847076114464) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 40134926016521) (lf 141300197744829) (lf 67076786634802) (lf 40134926016521)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 3260747) (lf 7969822190145161576596)) (node (lf 12483674284) (lf 123709622493385) (lf 138551351017536) (lf 12483674284)) (node (lf 3557179428) (lf 59380406698020) (lf 3557179428) (lf 3557179428))) (node (node (lf 7379454313395251101828) (lf 55531042021381) (lf 140753462083774) (lf 7379454313395251101828)) (node (lf 12953329817) (lf 14966972615) (lf 3219847) (lf 12953329817)) (node (lf 7449485359) (lf 68725718605909) (lf 7449485359) (lf 7449485359)) (node (lf 106115288703129) (lf 132506789159081) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 1135037413527748780) (lf 11074084997)) (node (lf 99516071190675) (lf 1646665) (lf 3211529) (lf 99516071190675)) (node (lf 125906229469349) (lf 123709085573265) (lf 131951596797976) (lf 125906229469349)) (node (lf 35737416605713) (lf 15101321435) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13355835527) (lf 12953575611) (lf 132507057660081) (lf 13355835527)) (node (lf 10268893331) (lf 1794253) (lf 3178813) (lf 10268893331)) (node (lf 22542538801160) (lf 6174711890) (lf 138549740404776) (lf 22542538801160)) (node (lf 106114751733905) (lf 141302345474209) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 84122371432583) (lf 7121298999747529801888) (lf 2072701) (lf 84122371432583)) (node (lf 155037179789339) (lf 15906611405) (lf 3244381) (lf 155037179789339)) (node (lf 7315267629) (lf 123159866671304) (lf 131954818023496) (lf 7315267629)) (node (lf 103366442524836) (lf 127558718357668) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 13892722831) (lf 117111747322053) (lf 17248952545) (lf 13892722831)) (node (lf 15101075617) (lf 1712209) (lf 92368640737296) (lf 15101075617)) (node (lf 4228243471) (lf 68725718556749) (lf 4228243471) (lf 4228243471)) (node (lf 101716906541208) (lf 1941613) (lf 101716906541208) (lf 101716906541208)))) (node (node (node (lf 7231862348606289805445) (lf 139101174472891) (lf 1648379043718479918) (lf 7231862348606289805445)) (node (lf 117108257235077) (lf 43985364631560) (lf 3178785) (lf 117108257235077)) (node (lf 1026915284316102788) (lf 114912724066449) (lf 1572928) (lf 1026915284316102788)) (node (lf 62125695639569) (lf 1827035) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1122313) (lf 1564847) (lf 9445818464106941382832) (lf 1122313)) (node (lf 1677901832) (lf 5436448837) (lf 3326271) (lf 1677901832)) (node (lf 97318121808009) (lf 118761551593620) (lf 125356405981236) (lf 97318121808009)) (node (lf 434227) (lf 9445746397716005126304) (lf 434227) (lf 434227))) (node (node (lf 110510650499205) (lf 9445602264933327044768) (lf 68727664902204) (lf 110510650499205)) (node (lf 999903581619536014) (lf 6376005711) (lf 3318163) (lf 999903581619536014)) (node (lf 11879686285) (lf 8255168603) (lf 131955623329876) (lf 11879686285)) (node (lf 846777897163456660) (lf 7449665575) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1187857) (lf 125908377247941) (lf 141304224686273) (lf 1187857)) (node (lf 1351717) (lf 53331750412305) (lf 116557896908816) (lf 1351717)) (node (lf 12819243183) (lf 123709890978005) (lf 12819243183) (lf 12819243183)) (node (lf 8254890043) (lf 68727060930637) (lf 8254890043) (lf 8254890043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a2b6c28b068d 0xd222b7c28f0726 0x8e40a74571865e 0x11ec1e14237846e) (w 0x15d60df81cc8ae7 0x7a22bbc1ef03b1 0xd322bcc3e50896 0x2c405e457b8516)) (q (w 0x102400e82828afb 0x76232833b067a 0xd222bfc3990575 0x6fc0f34581889a) (w 0x161619783368b07 0x2dc2c3c0b90015 0x28c13d833e8b13 0x163607880d28b17))) (q (q (w 0x163e0f881ef0a5d 0xf822c8c0ef01a5 0x11d42344593878a 0x165e050833c8b2b) (w 0x132a2ccc40908c9 0x8942ca459b89de 0xe7423d83bc8b3b 0x11a22d0c0f70b3f)) (q (w 0x156a2d1c4730452 0x15422d2c55306a6 0x16962d2835506a2 0xcea2d3c1bf039d) (w 0x11cc23445a984ee 0x147405085228b57 0x16be0d7814e8b5b 0x169a2d8c1f30a35)))) (q (q (q (w 0x5cc0f245b3801e 0xc941e1417382ee 0x14841aa852482ef 0xda41fb846a8b6b) (w 0x1544050853a8b6f 0xebe1c783ae8aa3 0x163c29c81f30a59 0x1504050855e8b1f)) (q (w 0x12c426f84d08b73 0x97a2ddc14b0566 0x12ca2dec0ef0476 0xce2259c14b0926) (w 0x8ec06f45bf865e 0x11b61fb846c8b83 0x52a2e1c0ef0195 0xe1c2d544b18962))) (q (q (w 0x3c41ce83c08b8b 0x3dc1ce85c08b8f 0x172603480cc8b83 0xf5a2e5c0e10499) (w 0x166c27145cd84f2 0x13ac245459b8566 0x174600184ad0b9f 0xf541eb81630829)) (q (w 0x884114814e8ba7 0xc2e784cc8bab 0x13ac26645cf8566 0x176622183ce8baf) (w 0x12422edc1bf03c9 0x41c09a44918926 0x177619783468927 0x105c21f81610871))))) (q (q (q (q (w 0x100422f44178872 0x177e0c4824c8873 0xeca2f0c19d0271 0x122c00145e385ee) (w 0xb1c22e448b891a 0x17960c4824a891b 0x52a2f3c307053d 0x111c0e645d18ba2)) (q (w 0x12b6256814a8bd3 0xf322f5c44b03c9 0x133415945ed8886 0x17be10e814e899b) (w 0x13f2249c19d0925 0x147a2f8c307061a 0x121400145f381ca 0x6fc0f44485890e))) (q (q (w 0xa0614083d6890f 0x2322fac19d0a51 0x1b406a45f780ce 0x17ee0cd824c8bf3) (w 0x17da2f7c2230bdd 0x112c1e745f78376 0xb3c21d45fd839e 0x11241f0443b887e)) (q (w 0x17ba300c34b0bff 0x180e12f825b0356 0x96c13081b3046d 0x181e03a808c8c0b) (w 0x77a304c3c507c5 0x11241f2460b81fe 0x183e0d6825e8c1b 0xe261c4831b0785)))) (q (q (q (w 0x96c13081b5046d 0x184e18a83c08c23 0xa8230ac3f908bd 0x5f412f46178616) (w 0x186611185ef046e 0x8dc0d58075030d 0x181411185ef0c32 0xf1414583e4830f)) (q (w 0xa2c30683468c33 0x186e20484668c1b 0xcfa30ec28b0695 0x94c303461f8142) (w 0x124624880028c43 0x10c2311c1ad0bdd 0xa2c1f346258616 0x182e104860a8c4f))) (q (q (w 0x212314c3c507c9 0x97a018c031006a 0x13ca01ac0f7046e 0x87c0a7430b8616) (w 0x6419f44f3844e 0xacc2eb84c48033 0x6d413045d784e6 0x3cc302462b8446)) (q (w 0x61e07981868c0b 0xa247c48f0005 0x12ac0a540038912 0x52e257814a8913) (w 0xaca255c4c90565 0x133c15944af8996 0x132e26882b28993 0x1152159c4d30565)))))) (q (q (q (q (q (w 0x13b4244445589e2 0x12ae27684aa8913 0xa252c4ef0949 0x13bc257400389de) (w 0x12662758498895f 0x1312253c4eb094d 0x139c0a544c589d6 0x132627384c88297)) (q (w 0x123a24dc4df0935 0x137c265448f89be 0x12fe26084be8997 0x12d224ec4c10939) (w 0xadc00e44b58982 0xade08385fc803b 0xcf2260c39b0575 0x84c29544cf870e))) (q (q (w 0x70c0e085d089a3 0xfa413c82ac8383 0x59423441c3864a 0x76a26fc41309a7) (w 0x27c00544e7822e 0xa2c29d44eb8132 0xccc146848a89db 0x76a277c349069a)) (q (w 0x137c2324115822a 0x119419d82d509bf 0x98c1a042d5870e 0x17f6261827089e3) (w 0x18b61e7844308b9 0x104a317c3070541 0x11a40eb82d702c6 0x17a4230463188ce)))) (q (q (q (w 0x48c09485d08bd3 0xfdc20c842c8247 0x122425b821a8c67 0x6cc0d5814e8c6b) (w 0x6ce054848a8357 0x18de17e83030565 0x10c231cc1270c11 0x17422dbc3b30b6e)) (q (w 0x674126463b838a 0x132c27084068c7b 0x13860e381e6880f 0xdf231fc44d03cd) (w 0xf92320c4ab09aa 0x8ec2374643824e 0x191e14982a48c8b 0x7a22d4c38b0b51))) (q (q (w 0x8ec12e4125824a 0x192e173842a8c93 0x6ca326c2250a3d 0xfe41e640ad815a) (w 0x122425b82188367 0x118c22e81ff0433 0x8d40a584ba8c9f 0x118225dc1fb0297)) (q (w 0x123c254465188a6 0x194e23a84668953 0x79232ac0450185 0x554231465782da) (w 0xafc2f6845c8cb3 0x5ac304465b8806 0xf141e7460982de 0x77e2f781de879f))))) (q (q (q (q (w 0x197617182e707c1 0x9c232fc2250a55 0xf141e64661857e 0xb1416483d28cc7) (w 0x11c423a854c8ccb 0x15ac23c854e8ccf 0xb241e6456b8cce 0x19a623885288ccf)) (q (w 0x19ae202815508bd 0x19aa2f6c5ed08bd 0x1962202c4050bb2 0x11409d465982ae) (w 0x1034233466b8212 0x19be23884688cdb 0x12c21e8c10907a1 0xa0a0c5c18b0326))) (q (q (w 0x26c19e833f05a6 0xae41c64007800e 0x53c2ea866c8507 0x19b6131829c85a7) (w 0x10c2338c10307a5 0x60c2f7467387f2 0x60e30281870c06 0xc141d9418781e6)) (q (w 0x6d40d6814e860b 0x6d60c384fc835b 0x11720c3c18709fd 0x85412644ff88a2) (w 0x181604d833e8c07 0x119220bc421082d 0x92a33ac40b0716 0x100c1e646098c12)))) (q (q (q (w 0x6a40a7467784ca 0x19741d841a98362 0x8cc09581e48363 0x2b409681e88cbb) (w 0x19e625884ad091e 0x6c417082dd07c1 0xb76271841e8363 0x117a0cbc1970499)) (q (w 0xdfc15d467b8426 0x54038467d870a 0x1c200ac08b011a 0x2340af801b05b2) (w 0x16c005401b810e 0x18c04e80d485b3 0x1a0618383b08cff 0x10c2341c05d01a9))) (q (q (w 0x2e40694685861a 0x1a2602b80ed0d0f 0xa2620d828907c1 0x96a345c0b70015) (w 0xa6a346c62b046e 0xbc06a468f8516 0x130c139402f819e 0x6242164273890a)) (q (w 0x2ac05784908d23 0x1a4e131833a815f 0x1a561a782790675 0x93230bc04d0c2d) (w 0xcda32cc2150cb2 0xd2a1aec35906ba 0x39405e46978162 0x1a6e211846e8d33))))))) (q (q (q (q (q (q (w 0x1a76237818501bd 0x77234fc3510b2d 0xc5415d46a18236 0x1a961cd846e8d47) (w 0x33a353c4770b8d 0x352354c1f301de 0x9e419f46ab81de 0x1abe1ce846e8d5b)) (q (w 0x1084358c3a108dd 0x104411384668d67 0x172607685c88d6b 0xd0a35bc19b0495) (w 0x84c2ba46b9870a 0x1af602680c08d77 0x51a060c0b10181 0xef235fc05903e6))) (q (q (w 0xf0a360c48101f6 0x59c20a46c381e2 0x1b161cb8366882b 0xbb617582ed08dd) (w 0xf02165c2cb0675 0x85421c46c781f6 0x1b260ce842e8873 0x1ab2365c311087d)) (q (w 0xfdc21846cd8132 0x11c423246cf88d6 0x11cc23246d18812 0x2840ed46d3870e) (w 0x45c04b81da8dab 0x17e02f82a48daf 0x11dc15a8315082d 0x105e2c081e8862b)))) (q (q (q (w 0x16ba0ebc11703ad 0xcbc1a54581834a 0x5840b3808a8b5f 0x25604d80948db3) (w 0xaea06dc20701b5 0x53a103c30f0636 0x11a423281650406 0x7060e081cc861f)) (q (w 0x35206dc0db01b9 0x44236dc06d06a6 0x123c25380b5024a 0x118a253c4b1095a) (w 0xbd421346dd82b6 0x1b740e54185830a 0xb41a542f5842e 0x452213c0b503d2))) (q (q (w 0xd4c2c546dd8146 0xfdc104846a8b17 0xecc218824d06d2 0x1b7e0d0830d01ce) (w 0x1b8620c838f08dd 0x1b8e0f6821d03ad 0x18ac2f782370c1d 0x166c20f460f8d1a)) (q (w 0x1a3621086ca8b37 0x11b20bbc35502ed 0xd542fc446d8412 0x32c03683568bf3) (w 0x69c30346cb819e 0x181e17583c2834f 0xf0a372c2c106f9 0x352373c325069e))))) (q (q (q (q (w 0x1052374c1f300c2 0x11d435a42db85b6 0x1ad61a986cc882b 0xb2a0e1c34f0385) (w 0x7c436b42cb859a 0x761c1801c8d9b 0x183a16ac47305a9 0x54c202460f88f2)) (q (w 0xa0e15a8282880b 0x169a15ac2c10cb5 0xdc4159465b820e 0x4340e746d786d6) (w 0x1bb609381e88dd7 0xa2c19980ab0695 0x7ec0fe81e48157 0x5b42f583e283fb))) (q (q (w 0x16400545eb82de 0xf8614583e08ddf 0x13c414d46f1878a 0x1bce05880be89e3) (w 0x1bd6192834f0775 0xe5237bc28f0b9d 0xf3237cc4af09ba 0x1bee224826507f6)) (q (w 0x1bf605981c703d1 0xa7a37fc1f10d95 0x177614385dd05be 0x105a341c09d0d05) (w 0x3ec06a44178162 0xe7c15d470186a2 0x1b72382c3a10e07 0x1c262c4870783de)))) (q (q (q (w 0x1b3400580590b85 0x1c2438381ef0142 0x1c360f786d48e17 0x1c240f780a10b85) (w 0x14a41fc83ce8b87 0x97c23c85270cbe 0x16042e180c9046e 0x874385870d01fe)) (q (w 0x32a064c1ef0446 0x3242bb42238172 0x176430a40c98142 0x1c1c35f800a8aef) (w 0x94409f80d48b87 0x170c03680068bb3 0x3242ec8117028e 0x1aaa2e1c0a103de))) (q (q (w 0x3240f780a1027a 0x2840ec413d8e1a 0x1aaa30ac1ef0bb3 0x4f430a85c30282) (w 0x7bc05080c90e1a 0xc3418485568193 0x50630383bc827b 0x5ae0b58175085d)) (q (w 0x1e04d84e7000d 0xaea02fc27b00bd 0xeb218bc323062e 0x1362191c3b10582) (w 0x141a273c6e50992 0x1252283c5590612 0x12a40884495890a 0xbe4143829a8953)))))) (q (q (q (q (q (w 0x7a422583e28b87 0x144232fc1270c0f 0xde2185c5170616 0x9721bcc4ab09aa) (w 0x19fa355c16502c2 0xe44266467f83de 0xd4c1a146bf8726 0x79a372c27b013e)) (q (w 0x1bca383c1bf0162 0x49c30c470980a2 0x1c3609381e48e17 0x1c32387c1270271) (w 0x38c1d9470d837e 0x1c4e20085ba8e23 0x1c0238ac04b0271 0xfe43424717813e))) (q (q (w 0x1c6610785748d0b 0x11360f4844d0d2d 0x2cc1a4471b8162 0x2c431f86968e3b) (w 0x125624a80548e3f 0x1c8614880b50af1 0x7aa391c22f0d5d 0xfec2dd4725824e)) (q (w 0xa44314472787fa 0xb141d941298252 0xeca394c3010542 0x199e18082650cce) (w 0x1172395c0b10ae1 0x18da396c45106b2 0x1cbe1d683b106da 0x12b2398c1550b75)))) (q (q (q (w 0x13641bd44998932 0x1132264c2c50992 0x11360588027004a 0xa6a06bc20101ad) (w 0x15d2100c2df05c6 0xe442dd44d98412 0xc161ba83048e67 0x122a39ac3910565)) (q (w 0x4b43904737816a 0x5c40bc83e28e73 0x19b601f866c8e77 0x1ada39ec15d0861) (w 0xdc06e46b781ce 0xb9c16f842e8e7f 0x1d0e009813a8e83 0x173a1bdc2b106f5))) (q (q (w 0x9bc22681270dfa 0xce4379835d058a 0xcbc34b82e3066e 0x1b5a226c0b10ae2) (w 0xe941c980bd015e 0x146a3a2c32f066e 0x114c22f444d889a 0x14402285d68e8f)) (q (w 0x2c41a580bf05c6 0xcdc19c835d058a 0x146c395844d065e 0x4414c827280a3) (w 0xe9400880c28533 0xcbc19c83370e8a 0x1d1602286f2889b 0x42e108810b03a1))))) (q (q (q (q (w 0x4d4081821b048d 0x113c0f081c50316 0x123c25c83c5024e 0xd1c015851f0166) (w 0x15c4197835b06de 0x2cc248418b84de 0xac162828f0566 0x62c1378571068e)) (q (w 0x62e19783370672 0x149407d85b50b3d 0xda4028818b0a12 0xcbc19c8269066e) (w 0xb14059827280a3 0x4da0c5c28b0056 0x62c0088013024e 0x62e19783470ae2))) (q (q (w 0x4da0f0c20d0e8d 0xa2c09382730026 0xa1c2e742998532 0x62c19c44b984d6) (w 0x146028832f066e 0x2cc248856f0dad 0xcbc1a3802b04de 0xcbc2b6418b8ae2)) (q (w 0x1d0e00887428b3f 0x15bc2eb80010531 0xac162818b0b3e 0xdac2b8832f068e) (w 0xcbc19b833900a2 0x14619082ba8003 0xb14145828f0bad 0xa66157837a8317)))) (q (q (q (w 0x9ca1b5c3df0855 0xdee19b8339058a 0x7fe1ad81ff08a9 0xd6e28c84f30b29) (w 0xdea22ac1050b4d 0x1154197865b0516 0x167e163846288ab 0x405a80b308a9)) (q (w 0x61978571068e 0x14fc2a186d10a81 0x77e0f781de88ab 0x1522264c4c90671) (w 0x15222a1c47d08fe 0x147a2ebc47508e6 0x2cc047474788ea 0x1d26059834a811f))) (q (q (w 0xf9a1afc35f089d 0x1be417182e7024e 0x138605984e08e97 0x12440098011026d) (w 0xd743a5474d8dfa 0xcbc19b8339058a 0x1d2e0ce843086bb 0xd76098835d0001)) (q (w 0xce41b8874d0565 0xe440938721066e 0x4197835d0726 0x1a2c06740018262) (w 0x3bc07b851286bb 0x1d3e11984b08e43 0xfe4316860b08c5 0x96c0d285ee8c17)))))))) (q (q (q (q (q (q (q (w 0x97e11d847b04be 0x109a316c0010a35 0xb7c3254427837e 0xb7e1fc872d0df2) (w 0x120c0dc862b0069 0x1d4607b85248c97 0x96c13081af046d 0x1d4c10f85808ea7)) (q (w 0x11d43a9c0ef0b7a 0x8fc34d475583e6 0x7643acc5d50eaf 0x1f406d80de8eb7) (w 0x844258407d8172 0x103c15d40db8416 0x1d76238875a8963 0x17e23afc28d0695))) (q (q (w 0x37a2fcc52101e2 0x53c11e846f030a 0x1a7611f869c8ec3 0x14a3b1c23f08dd) (w 0x43a085dd0342 0x1d0620c846e8343 0x1d7a34ec69d0ec1 0x3c4292475f816a)) (q (w 0x1d9607684f48ec3 0x14a23b3c59d0a3d 0x7c43b286df0eba 0x14223b4c7670a36) (w 0x454005444d889a 0x1da437f80b70172 0xdcc295851b03e2 0xda419a838f0746)))) (q (q (q (w 0x45622680010b0a 0x1d6623887590cdd 0x44c0b380310285 0x17540a7818908d6) (w 0x8bc11f823d0496 0x1d9427a807301be 0x1643ac85290dbe 0x25c04e800b0172)) (q (w 0x1d9c28d81f1022a 0xe3c000844d0a56 0x16141d2837306d2 0x44e19786968063) (w 0x1be417186970a11 0x16141bb8359065e 0xb1419c41158a56 0x44c17184c88287))) (q (q (w 0x16141ac832f0a12 0x456018811508ae 0xcbc0a1c1430df1 0x59e018858506b2) (w 0x146c292825f0a3d 0x97e3b080010b1e 0x17e4065803f0bb9 0x52421b83d88197)) (q (w 0x14a423b83eb077e 0x149c24b81170342 0x16d413582690006 0x2c13180590b1a) (w 0x32c04b809d0b7e 0x2cc28d852503e2 0x97c2d780a7016a 0x2ec1b4838f0002))))) (q (q (q (q (w 0x16140b382e30ec2 0x922018c1150062 0xd5406840cb841a 0xddc37c411580da) (w 0xb8c2c2835906e6 0xc428e41138226 0x16141b985248063 0x138406b808e82cf)) (q (w 0x73c19c80130916 0x12741978427037e 0xdc435f86d7011f 0xc42c283590726) (w 0x50e1ac814281af 0xa6426d808f09ad 0x23e19783590286 0xc42c2816701ae))) (q (q (w 0x59e251811081af 0x50a0d0c0fb0a3d 0xb7c13941438402 0x169c19c854d0026) (w 0x34c1de81f308ee 0xe3c14b806d06aa 0x85c0b342018746 0x9ac2ba85a7090a)) (q (w 0x804290814304d2 0xb8c1a580a70166 0xd641b480010df2 0xddc19784270746) (w 0xc408985090342 0x1aec31680d70b0a 0xe8c2c2808f0062 0x1422018c03101ae)))) (q (q (q (w 0x113a047c0310e56 0x35e24883c903fe 0x15d419c801306f6 0x1d5429541138b4e) (w 0x23c316858506e6 0x6a4211843c8287 0x119c16682210baa 0x44a0b3c40b08ca)) (q (w 0x50c28f4113837e 0x73437580d68287 0xf206bc339039e 0x1d6201ec12f00f6) (w 0x11c40b3807b8e0a 0x9bc0eb8526825f 0x17542b786d70922 0x27419c800b007a))) (q (q (w 0x13d437f8067012e 0x4bc29486df0eca 0x14ac28d851d03e2 0xe8c00083350166) (w 0xd1c0158285014e 0xdcc1b48571065e 0xc404781430b0a 0xa2c0598112825f)) (q (w 0xac2c28373025e 0xc41978571068e 0x140c366800a8227 0x4be02c806700c2) (w 0x45419c84b90a41 0xddc01580a7065e 0x163208ac0b306de 0x2c25c80590b6a)))))) (q (q (q (q (q (w 0x45404b809d0672 0xac053832f0c5a 0x456059836f06ee 0x149408a81f10a35) (w 0x15c419783470002 0x1a7208ac51d0b0a 0xe7407881d90452 0xe743ad81f108e6)) (q (w 0x1d6434e414388e6 0x11cc2d1839d01e2 0x7c40a141678a6e 0x175402c803c8287) (w 0x25c04e80a70016 0x59c29585ab0286 0x15c40538347050a 0x454000832f0a4a))) (q (q (w 0xda40188113011e 0x62a01ec51d0b0a 0x11641b7844f0792 0xcdc19c83470026) (w 0xcbc0df85a7039a 0x12a2047c03d0062 0xce4009815901ae 0x2cc2d381cd066e)) (q (w 0x23c0df84270ae2 0xf40188001065e 0xc607c84f48003 0x92a01ec41d085d) (w 0x88a047c233031e 0x54c126409780b2 0x3e60ad843081af 0x7a089c2c10535)))) (q (q (q (w 0x57410c401f85b6 0x50e1cf846e822b 0x5240be85d503ad 0x1843774145828a) (w 0x119416786c282cf 0x45c0a2417d89be 0x107409583e2828b 0x63e1ff87128317)) (q (w 0x10b20d0c0390e7d 0x5120ebc43105c2 0x51636683eb02ce 0xaea0b3c23d0351) (w 0x9f41ec41a98526 0x9f400f83ed0232 0x5c425d401f8232 0xc841e1411983d2))) (q (q (w 0xfc14282a683ff 0x86614886f68403 0x442111c12d0ba1 0x4460e681cf0422) (w 0x1d3a12fc4a5092d 0x105411b42698462 0x74423682b684d7 0x9f408d83d684df)) (q (w 0x9f60f9875284e7 0x137a14cc2ff0761 0x80c11542a7859e 0xa9e1538464859f) (w 0x7a16dc1010395 0x7c40a2401f80ca 0x1f6004807c80cb 0x17aa0a2c1ed0c95))))) (q (q (q (q (w 0xae403e42df8256 0x51607b814480fb 0x8fc15cc23d05a5 0xb86117870c85a7) (w 0x11ba0bec38102f9 0x59e210868d02ce 0x1422171c39d0eb1 0xc1c29442ff81ca)) (q (w 0x5fe0bf846e8643 0xef2197c5d503b1 0x110219bc3810732 0xce612681890bc6) (w 0x9ba1b7c5d508d1 0x4340e0426f820e 0xaea085c10b03a2 0xf0c0a081c18596))) (q (q (w 0xe1c07082cb866e 0xe0c1c582ba866f 0xdde269846486e3 0x123a1bdc0010a45) (w 0x1dc06f4381820a 0x56c0a984308793 0x42e06d810a82a7 0x13bc19886fb0999)) (q (w 0x914367415b8692 0x35c0e842458412 0xb41a640d78422 0xb2a016c0b503d2) (w 0xb2e1c383a30e42 0xaea18bc3170655 0x130c13a432b84fe 0xafe15f829c87c7)))) (q (q (q (w 0x6fc0838101094d 0x102e102822a8203 0x1c72213c3310691 0xa42f0442f8666) (w 0xa61468043069a 0xf0c1fb82f70e95 0x2d4092428d88ca 0x25e0f98096824b)) (q (w 0xf0c0a0801d00a1 0x11f41a8838702ee 0x41c0e8401d81e2 0x13c2d280d480a3) (w 0x47c0ee4107807e 0xe0c19d411f8b16 0x7763a0860082ef 0x165221ec1bf0dd9))) (q (q (w 0x108427982bb0706 0x1c1423744418846 0x110633a823b0882 0xddc23480d90455) (w 0x1acc15d838306ce 0x119a06cc6750e0a 0x8f40a7840d09b2 0x1104382875701b2)) (q (w 0x1832115c6750392 0x2c421e423d824e 0x11bc33083ae881b 0x18643a68419098e) (w 0x4241e687390c72 0x14d41e28127079e 0x18c435581ed01c2 0x89400083c70826))))))) (q (q (q (q (q (q (w 0xebe1fb859d06d2 0x2c434e80ef0a11 0x14d40938607014e 0x15a420a814f0dc6) (w 0x11bc20c8425075e 0xe0c1c582bb0742 0x1504112859d0ca6 0x140a1d7c23b0882)) (q (w 0x8fc1874415861a 0x10f61c3826e861f 0x1b42226c40b0d89 0xe843ab444f870e) (w 0x11b607080bc88b3 0xb8a24ec3870dce 0xcc42b644a5870e 0x12a611c86a4894f))) (q (q (w 0x53a25cc6f10a21 0xe5c36282050eae 0x19d42d583770576 0x113415d4205870e) (w 0xe1c33a85ab06ee 0xd9e2058366889b 0xe6c25dc30f08dd 0xb3c23744c78842)) (q (w 0x16ac21083770736 0xb8e1c382e3070e 0x18ea264c3530b51 0x7a437e87390316) (w 0x49c1e283cf0212 0x77e05081de8213 0x15ca269c4190d61 0x145226bc35101f6)))) (q (q (q (w 0x146a277c50b056e 0x1b4c1fb84ef081a 0x40c0588108881b 0x15042848109879e) (w 0xfdc206852d0a7e 0xa9c26b859d0da6 0xe1c34f440d870e 0xd442bf86c08a07)) (q (w 0x14de369840f070e 0x15c61c384d90b55 0x13b42b9c1270e35 0x1a542b885090a5a) (w 0x16161c3859d0a6e 0x16ac362869f0815 0x5f40e0440b870e 0xe1c1a880fb0786))) (q (q (w 0xd4407d814082fb 0x13cc21284a88283 0xb3a0e0c3870b56 0xd441dd82ed0d3e) (w 0x14dc15342cf8736 0x173a254c38709ae 0x187405582890662 0xd3c23683888513)) (q (w 0xf3400982890a76 0x14fc1e283cf0e72 0xfdc05885290aea 0xaf42ce85ab0412) (w 0x1424369838709be 0x180405385c08513 0xa2c2378419030a 0x115c1ad85110472))))) (q (q (q (q (w 0x8dc27681dc86b7 0x16741bb80b10aea 0x12c41cb869506b6 0x16ac10484a90512) (w 0x171a0eec3870da6 0x8bc3a0435b86a2 0xe26058871f0c02 0xb3e20582cf0575)) (q (w 0x5f2048c0910149 0xeea0bec3870282 0xa9a1cbc34f0636 0xe3c1a643bb870e) (w 0x1b821c4c0b10712 0xe7c3ac440b845e 0xb4c35982bb0706 0xe7e32d851a85a7))) (q (q (w 0xcf2169c67505a5 0x116415c433d86a6 0xb4c29642b98d66 0xaec20c814285a7) (w 0x19d418786b30c72 0xae41b8414385a6 0xe7c0a182d38a3a 0x1c0c3ac41438a4e)) (q (w 0xb8435942b98572 0xb862cc851b06e2 0x50c17082d30b31 0x147413785268287) (w 0x52170c64d0a36 0x11ba03cc1ab00f2 0x89c2798237084a 0x14429c42378576)))) (q (q (q (w 0x8241c782370a96 0x87c03c84f2846f 0xc3427c8079844e 0x105210fc2f70a82) (w 0x87c028856900f2 0x38417b851f0576 0x82411b83ad0756 0x1094382876280f3)) (q (w 0x146c3268078843f 0xb841b483830716 0x38432440798286 0x8de11d86aa844f) (w 0xb8611d80ef04b9 0x7de17081f704b1 0x119c20981610476 0x8da0b0c5950716))) (q (q (w 0x77c284857d01c2 0x119c2098163029a 0x5862ca81610716 0x3b401f80c10a1d) (w 0x13ec03b808b0112 0x2261d982f7061a 0x13d2045c1610a3d 0x1e404540c181c6)) (q (w 0x17d428d40798286 0x50c03c8209049a 0x15a413785408117 0xc1c264852082c3) (w 0xfdc0b284130e96 0x13bc286416182c2 0x58623283f702c2 0x28419e870b0a41)))))) (q (q (q (q (q (w 0x146c0b085270a12 0x50c03c808b01ca 0x11bc20c86388117 0xe840ce8247045e) (w 0xdc428d85270a52 0x8240a180790116 0xeb41b484688117 0x16ec0bc842c82c3)) (q (w 0x18cc2374165880e 0x8bc0b0838f08ce 0x14a40b0c19d0496 0xbdc36c41df8a36) (w 0xdc43a5841300ee 0x11a41fb82d709ea 0x384073852908ce 0x1e4045851b03be))) (q (q (w 0x50c29440798286 0x77e326851c8117 0x1a4412e423789b2 0x13dc23780f30832) (w 0xecc1d6830d071e 0x624269842c81e7 0xdc4079822705af 0x119c2ca83f706d2)) (q (w 0x3ce29a852f04d6 0x1064216818903ed 0x7240fbc23b08de 0x14a428f83ad071e) (w 0x6fc05386ec844f 0x38415d83a10d3a 0x9ac16b825c85c3 0x11a423383f706e2)))) (q (q (q (w 0xb84113426b81c2 0x10441fb814301e6 0xda403c8467081e 0x89e11b84690706) (w 0x89c0a183af0a99 0x49c058860685af 0x11bc20c86150a12 0xeb41c7823b03ee)) (q (w 0x11a41b4846707ee 0x1e411b80f305ae 0x28c35040f38286 0x87c0de808900e2) (w 0x104407985390576 0xe0c1b48467081e 0x8dc16b822708d2 0xb5a044c14300f2))) (q (q (w 0x22403c823704d6 0x1a74350858881e7 0x17cc28480a10e0a 0x22407080f30a72) (w 0x119c208840f044e 0x22611b80790286 0x3ce13c83530675 0x6fc01683810395)) (q (w 0xa920e5c269085e 0x18f428d41a98352 0x7de04582090112 0x91c0e581bf05b5) (w 0x1b220e5c51d033a 0x72c1c783a70e82 0x8240ce8247045e 0x12b418380f88397))))) (q (q (q (q (w 0x1bf4007848b092a 0x49c3878739026a 0x8840a781690462 0x39407381cb0452) (w 0x146c0ce8209048e 0x3e6044808b03ee 0x5fe0de818102fd 0x5fc3a582f70029)) (q (w 0x119c1d083f70822 0xe2c1b884f500ee 0x38407384690482 0x1e40a1851b02c2) (w 0x5604580f90112 0x149203cc0a10681 0x6641344015802a 0x1902044c24d0492))) (q (q (w 0xf4410c408b8cca 0x49c1f2874d0dfa 0x18ba07cc3c50252 0x52094c04904da) (w 0x2ba0b0c3a30e8e 0x2bc05e417f808a 0x106c1478592815f 0x6f623880148303)) (q (w 0xcf429041cb8746 0x14410fc5ad03ef 0xcc429482450ada 0xec400084570c82) (w 0x14a2110c3ab06d2 0xeac11082c90e96 0x18d408183ce8443 0xfdc2168179056e)))) (q (q (q (w 0x92c10481fb08d6 0x115c1b483a90c7a 0xfdc15b4227833a 0x87c028820908d6) (w 0x162c0fa40518002 0x21c06a815f00e2 0xd4c03b801b011a 0x13d4290837100d2)) (q (w 0xc343b280510716 0x88417b8529060e 0x146c0b081cb0482 0x21e181852880e3) (w 0x4a41a383330921 0x1b2402882e50052 0xda41be84db0a52 0xabc00084570756))) (q (q (w 0xbf429440298562 0x146c0e580710052 0x3e4159402982c2 0x146c01483910726) (w 0x1c61fd874a80a3 0x146c23880510a52 0x1461d1801502c2 0x3e6249817101b5)) (q (w 0x54428e811f0a41 0x7ec07c85ad0436 0xc1c31e824b0412 0x132c25b8529033a) (w 0xe4c00084570956 0x58428d84710722 0x1441d383a3002a 0x11c402880870052))))))))) (q (q (q (q (q (q (q (q (w 0xaca014c3a3002a 0xccc1a54051815e 0x14632a8050810f 0xec2057c1cb0a51) (w 0x2bc17f83ad044e 0x47e0b0851b0052 0x142038c30300e1 0x19c2028c51701ca)) (q (w 0x3e4330821b07fa 0x12ac26584c5096e 0x7ec1c883930d7e 0xecc284866b060e) (w 0x19040ce863d0496 0x72c1c9802900a2 0x47c1c8851b02c2 0xa417f84570002))) (q (q (w 0x1c4294402982c2 0x58428d81cb0052 0x12413a40298a4e 0xa2c18385e70536) (w 0xec2028c4ab0986 0x1a4c14e40718642 0x126402a40f98516 0x4e409a800f02b2)) (q (w 0x10b40bc80b107be 0xd241a383f70056 0x8240fd833108d6 0x67431e824b09ce) (w 0x1a0418682fd0a36 0xec41918369015e 0x5840008457075a 0x56409381348057)))) (q (q (q (w 0x16dc18181fb02ca 0x67431e824b0412 0xe4c1c8851b0cd2 0xe8c00a84570056) (w 0xae0b08029078e 0x4419980430909 0x170c26a8347053e 0x10e320837d050e)) (q (w 0x10a02ac05d0015 0xeac3a582c9094e 0x10e0008457060e 0x148202ec4c90575) (w 0x146c057804301e6 0x1ab208fc02902c2 0xc4c03483530036 0xdc427a852100ee))) (q (q (w 0x146c0578043023e 0xac07380e10052 0xac072850902c2 0xb1c347404382c2) (w 0x146c294874b00a2 0x41c88393078e 0xac02183a708e2 0xe8c00a81610052)) (q (w 0x49c37e849480a3 0x2c00687390e1e 0x1ad4079837100fa 0x146c2948521033a) (w 0xe8c00a847100a2 0x39c07280e10052 0xac021838f02c2 0x58401580e50a12))))) (q (q (q (q (w 0xcc42cd83e0801b 0x18342b6812b0892 0xa623f827c802b 0x9f4006402b801a) (w 0x1364234404388ea 0x1a61d6836900a3 0x52057c0ed034d 0xc8c214801585f2)) (q (w 0x1ec29d411f8762 0x165c1e6853e80f7 0x98c14283470892 0x1b41f782ad0556) (w 0x11941fb807b06a6 0x3408f80690cea 0xeb41b483b105ee 0x47e0f8832e80d3))) (q (q (w 0x17da034c47100d1 0xdc427a807780ee 0xda41d582f70612 0x1a4070800d00a2) (w 0xc0400a412988e2 0xb4c2d6828b09e2 0x11c409484290002 0x14841888076802b)) (q (w 0x34028837109ea 0x1b6a028c0e701c2 0x1ec094c51d03e2 0x433a82d30b5a) (w 0x11c411580e1001a 0x47a00ac069002a 0x1c2034c5410b72 0x10c28f4071802a)))) (q (q (q (w 0x23413485e480f7 0x13d40868073091e 0x2642d3800b0a4e 0x148403686e503ee) (w 0x844294830d0eca 0x340df802d0aea 0xda41d882f7002a 0x1ec038842f075a)) (q (w 0x19c0d3811e805b 0x1d9419e84fd0a76 0xb42d68529061a 0x54006800100e2) (w 0xeb41b483b105ee 0x19e143815a805b 0xeac1b482450ae9 0xda414584f080e3))) (q (q (w 0x43629483070756 0x1c42d64151802a 0x14a4183807b02a2 0x5601680150002) (w 0x33419f827b0b11 0x34290835300da 0x123c32e810a82a3 0x149c0df80210dd6)) (q (w 0x27c04c85ad0016 0x4217851f02a2 0x5401680e10086 0xeb41b486d1002b) (w 0x147a010c6810a52 0x11c421f402b8056 0x13d418c84210376 0x39c1f586d106e2)))))) (q (q (q (q (q (w 0x8400a800d0056 0x14a418380708057 0x86010807b0056 0xac01085ad0219) (w 0xfb415640218002 0xae13c835300da 0xec4016c2f70a42 0x161c2c84043801a)) (q (w 0xd4c35a806d0dca 0xeaa038c1f30a42 0xaea016c369005a 0xac18f81770626) (w 0x148427a827906a6 0x1c428f80e70133 0x540068043005a 0xa42a040158042))) (q (q (w 0x10a403285390192 0xa605987368043 0xb622b856b04f9 0x8bc35983670575) (w 0x19bc1bb82090492 0x72412084710cea 0x5403d838f0087 0xdc43b2807680cb)) (q (w 0xecc17b830909ea 0x196006806506d2 0xe4c32083c50ccd 0x115c29383b30722) (w 0x19419080150002 0x1de050811e80e3 0x106437882b90a7d 0x824124822f08de)))) (q (q (q (w 0x43623886750cde 0x1864257817505b9 0x1dc29f411f8de2 0xecc1808757023e) (w 0x10a4238810d06d2 0xe441c9838f001a 0x1c6038807b002a 0x14c0f3849b04d1)) (q (w 0x10c43af83450332 0x1bec007844b0536 0x1ca433382650592 0x422b808b0c82) (w 0xc1c1d983910726 0x2ec09885290dbe 0x3400a807b00e2 0x15ac11540718a4e))) (q (q (w 0xce203bc42908ae 0x11c430d83690412 0x1532045c4090da2 0x11d4322402d805a) (w 0xa6c0088274821b 0x1afc262828b053e 0xb143474151860e 0xe441c9815b8c82)) (q (w 0x422b83210766 0x82032c01500ca 0x1b52010c3eb0116 0x4c42c78539022e) (w 0x5860f881da82bf 0xecc000845702b5 0x56e00a83930722 0x1a4282812f015d))))) (q (q (q (q (w 0xbdc18383090a82 0xf1c032802102b6 0x86006800100e2 0x21a032c3eb0115) (w 0x99435f848b0052 0xa2c39c829b04da 0x149c00a8021074e 0xc199874880d3)) (q (w 0x204038c053092e 0xb40a882c70862 0xa6c14f801100ee 0x4c4000828b0e72) (w 0x841d380bb001a 0xb603483c7002a 0x44029825f0221 0xa2c39c829b053e))) (q (q (w 0x4c401680e7037e 0x841d380bb001a 0xb603483c7002a 0xa6c14f801100e1) (w 0x39c029c28b0e72 0x1a4016875502be 0xe9c05d800d0262 0x198a010c0150042)) (q (w 0x149c32082c50592 0xe441c9800108ae 0x262016c3b3002a 0xb403285290dbe) (w 0xb603d8021001a 0x14841b883ef02cd 0xe3c00684710086 0x10e03d8021002a)))) (q (q (q (w 0x23c26580db0111 0xb402185290606 0x1ec00a83910726 0x842388050805b) (w 0x10c2021c07b005a 0x90c11982310e4e 0x42c375848e80a3 0x79c270816b016a)) (q (w 0x6fc29380510bb6 0x39c02180990a52 0xe4c006802d074e 0x1ec01080150722) (w 0x15440f8875c805b 0x164c22a40438a76 0x10cc1558597050a 0x924117846f0832))) (q (q (w 0x115c33784650412 0x1461a984710852 0xfbc23881670575 0x1b41f780510706) (w 0x423886750086 0x2e436e800a8087 0x16e40f880d1016e 0x7c428e40518a82)) (q (w 0x16b43b2812880cb 0xd4c03680510dbe 0x3400080430a42 0x1ec0108015071e) (w 0x4a42904015805a 0xb400a80e10b5a 0x56010800d0002 0x1424010c28b0711))))))) (q (q (q (q (q (q (w 0xb600a851f08ea 0x143c383822f01b1 0x115c2b585290882 0x15f428440438392) (w 0xfdc1b54051802a 0x1902034c47508ca 0xf7c147842b0592 0x1c600084570756)) (q (w 0x12fc11a81fb0ae9 0xd2419880710c6e 0x7a40b88043069a 0x142438381bf0162) (w 0xc4c1b84071802a 0x6dc035808d00d2 0x148427a81850712 0x147c2148475021a))) (q (q (w 0x7a4038838f074e 0x38428480e30162 0x6fc016804300a2 0x13d2016c015001a) (w 0x8ec23a825d036e 0x38407181df0a3e 0x3401685090afa 0x54284400d802a)) (q (w 0xb60588698802b 0xf4a006c00d002a 0x172008c00f0022 0xac0bb82a905d2) (w 0x5613c835300da 0x14cc2b1865b0a79 0x14fc385853a8087 0x10f428a40518a5a)))) (q (q (q (w 0x155202ec47d0a16 0x1a623e8531087a 0x1a400e802100b9 0x34021847d00a2) (w 0x142c385851480a3 0x12940de40698a22 0x150c0a1405180a2 0x3c43734071801a)) (q (w 0x127203bc38708fa 0x143203dc47d0162 0x10c03b807b00ba 0x108c21f4043801a) (w 0x8242ef832508fa 0x1b9c1b780e108d2 0x10c0de838708fa 0x10a028c05100e2))) (q (q (w 0x6f402883f3094a 0x1492021c1bd089e 0x12042064051801a 0xe1c0a0858480bb) (w 0xe2202ec05d0902 0xa2c02e850b0902 0x14402185310a5e 0x152c137853880bb)) (q (w 0x1440218387081a 0x7042c2407180ba 0xddc20782ce80ef 0x1ee1c386d30b56) (w 0x20603d87090a1d 0x14403880770a8a 0x17600685d700ba 0x14402e83870b39))))) (q (q (q (q (w 0x1c607a83be80bb 0x151438580810a95 0x175c028805d0a5e 0xd6c285405d801a) (w 0xe1c29882a70042 0xc203bc0510086 0xeec1e180f9009e 0x1432018c38706a2)) (q (w 0xe1c018851504de 0x14ec13785548063 0xc61c380310103 0x1dc01887090101) (w 0xc602883870086 0xa2c28183890a15 0x1c2429040778a62 0xc403b850300d2))) (q (q (w 0x1ec285403180a2 0x8242e540698482 0x1de0ce85ab051a 0x206120807b0a2d) (w 0x10b412384190e45 0x1b4c2d583f70412 0x1a4040819d070e 0x10c01885210042)) (q (w 0x144239805d00a2 0x176240817c8063 0x1a62a5817d0a29 0xb2c28785030a71) (w 0xd3c1c3806904de 0x16e2034c00d0bae 0x42b4851704de 0xe1c1a784cf00ee)))) (q (q (q (w 0xc428d805100d2 0x11cc02840698086 0xfdc084406980d2 0x1a428d85290da6) (w 0x152a034c04300a2 0x10c0288069081a 0xa8a034c00d0bae 0x2c040c2ad0066)) (q (w 0x26c051831b04ee 0x15a4137854109be 0x1dc1a784cf070e 0x1a4239834f070e) (w 0x146c021803107e2 0x1ec287404380a2 0x10c1c3869480d3 0x11ba018c03100a2))) (q (q (w 0x131c33a823b0afe 0x14443788419070e 0x1454287800d0a86 0x3dc3734043803a) (w 0x150c00e850f0086 0x10e0288387001a 0x10c028805d0a3d 0x1de240828880bb)) (q (w 0x144021805d0a1e 0xe1c26c85948087 0x1740a2851c80bb 0x1ee28f80510062) (w 0x10c05d807700a1 0x1872021c51f00f6 0x7416a40778c7e 0x113200ec05106a2)))))) (q (q (q (q (q (w 0x9040e4847d05c6 0x1ec252850c80f7 0xe5c20c84b880f7 0x11cc1ce84df0976) (w 0x7403d8515070e 0x81200ec04300a2 0x14423e824105c6 0xd7c37c40438086)) (q (w 0x1214199842f038e 0xaf400982710986 0x137c1e786630516 0x1b4c23983f70712) (w 0xe1c1e2800d0002 0x14429481810e72 0x762938043003a 0x10e03481c103b9))) (q (q (w 0xe1c2d58473059d 0x1a63698411081e 0xf9a03dc57100a1 0x582043c60103c6) (w 0x144c29e81170142 0x34018801d00f6 0x342eb80428063 0x10e00e8031089e)) (q (w 0xc4021824100d1 0x1c41854043803a 0x11bc20c842b05ee 0x145c14b823f073a) (w 0x1b4c23983f706de 0x1a54288850d070e 0xc41c3844f0086 0xa7200ec01d00f6)))) (q (q (q (w 0x13740018267008e 0xcc417383950df2 0x1ce434b8601069a 0xe055828b0162) (w 0x11cc19b400d801a 0x34290834f0afa 0xd32006c01d00a2 0x39c2fd401d80ce)) (q (w 0x10e00781348063 0xd2028c3f70cf5 0xd631586110c46 0x19e09682910e35) (w 0x152031c0630d15 0xbc03184fd016e 0xb6a02ac0d5019e 0xdb41594063842e))) (q (q (w 0x114c228818e80d3 0x111c02883d880e3 0x84c0e881cd01fe 0x4006855a80a3) (w 0xf3c0ab813480f7 0xb1408940898206 0xd0c1b484628117 0x13fa047c2630796)) (q (w 0xdfc1de409986da 0xcc439683468137 0x2be1c883aa8147 0x11141a540b5860e) (w 0x53411c822c81a3 0x27c19f40d98406 0xf1439d860881b7 0x3e61ba83b281eb))))) (q (q (q (q (w 0x67409a41038602 0x42e1c281fe8213 0x79a086c7350759 0x9ec06d41118232) (w 0x44e13f86b881b7 0x48a002c0050149 0x67c38a4119838a 0x4a60ca84308247)) (q (w 0x10602380410915 0x372096c2cd0719 0xf140d9412f80e6 0x6604f80188283) (w 0x1204fc15907a5 0x38c35e40058012 0x50e02084cc8013 0x5160f980ef0d95))) (q (q (w 0x2a0a6c5b30185 0x46e005811b0502 0x15e208ac1fb0229 0x25a012c027004a) (w 0x120c01a402781de 0x25e32b8134806b 0x14aa04ec09d0dd1 0x55e2918151801a)) (q (w 0x56e0b8817907cd 0x15e204dc3990135 0xdfc34a415f824e 0x8e011802482c3) (w 0x30a012c37f0d3d 0x180a0b2c0bd02fe 0x18dc07c41678326 0x1cbc1c983910566)))) (q (q (q (w 0x5ae19286a681f3 0x12bc02082bf053d 0x10620f84e309ca 0x17f20bbc4770de9) (w 0x28c2e7417d8956 0x99415a82a08147 0x61617c83b082ff 0xdd41d582c308b9)) (q (w 0x4a620081288327 0x66617e83930755 0x1f20d3c6210bdd 0x214168832905d6) (w 0x15e0398057011a 0x184a039c121012d 0x7bc307407d8736 0x17bc28e40858a3a))) (q (q (w 0x25e112851c811b 0x1a8a0ddc2c50919 0x2a433c41bd86fe 0x4660e381188153) (w 0x1a2c0e0c05b0d0d 0x12f438c8234838f 0xcc414781930996 0x1c1c1a4834d088a)) (q (w 0x6fc05881e90256 0x72e10786508327 0x160c0f481710445 0xa4c1514171837e) (w 0x514013868a839b 0x7461b98522828b 0x3e20eec2150965 0xfe42bb40f982ca)))))))) (q (q (q (q (q (q (q (w 0x77e1c8842682cb 0x7aa065c2310195 0x59208cc1e70232 0x23e1fc85ed011e) (w 0x3b4344868306b9 0x149c34284f483cf 0x4f428241f18a52 0x2b60568582827b)) (q (w 0x4220f9c4ab07c5 0x68414a4109824e 0x7d61d083c88343 0x50a023c047017d) (w 0xe4c0c241438156 0x7be0f7851c830b 0x14720edc1db0a39 0x87428e41d983b2))) (q (q (w 0x286050851c83ef 0x1472052c1c90149 0x7b428e41d383a6 0x45e08b851c83db) (w 0x147208ec1c90239 0x187c28e41d583aa 0x61e0c3851c83f7 0x14720dac1b50a39)) (q (w 0x25428e41ff8daa 0x326064851c812b 0x1472003c0070a39 0x182c28e42038cfe) (w 0x846139851c840b 0x24201ac0350a39 0x176428e40918392 0x1e603c851c8427)))) (q (q (q (w 0x147210dc6050a39 0x724002411b8236 0x96012851c800b 0x147204ec09d0a39) (w 0x60c28e41a7834e 0x7260f3851c8307 0x46a09dc19f0275 0x86c15182ad0066)) (q (w 0x77610681dc8067 0x190a0f3c0fb0405 0x79609381e50896 0x5d60ba81790bb5) (w 0xf201ac0f70069 0x2bc0c7403d831a 0x3414140af88b6 0x10c20bcc2cd065a))) (q (q (w 0xc340cf803d015e 0x146c29484f50332 0x149429585e9041e 0x5e4152829306e2) (w 0x81c0d4403d86d2 0x3cc13c8161070a 0x36c35a800b00b6 0xc4c32340af86a6)) (q (w 0xa9401b801a82f3 0xd8c05c812e8037 0x3b400d812d06c2 0xd4c01e817906e2) (w 0x20c0a3401b80b6 0x31c06e403d81a6 0xcb41b08363007a 0x4b401c803b006e))))) (q (q (q (q (w 0xac1548283059a 0x7ec00d83ed002a 0x2c057805b0d5a 0x3cc1a980db0d6a) (w 0xb64156401584f2 0xecc07081a08037 0xaa41b083630a4a 0xbdc1b4805b0576)) (q (w 0xc4419280f3059a 0x1ad406d83e90036 0x2c13c8353002a 0x5635a835301b6) (w 0x1494284871109e9 0xa8c17b8325064e 0xda41f4801504f2 0xae14182948037))) (q (q (w 0x37201bc01b001a 0xbcc178843f076e 0x24c15d813f05de 0x58c0528091023a) (w 0xf5c1ea86ad002e 0xc941f4801504f2 0xdc0e1838502c2 0x1435640178036)) (q (w 0x9e419d8015002e 0xaec18881cc800b 0x1410d800a802f 0xc74040401b84f2) (w 0x84413c801b002e 0x17ca00bc3e9000a 0x14941d980e104c2 0x75421b84350a12)))) (q (q (q (w 0xbdc2e683d503a6 0x1ab419d83690102 0x84400b81610016 0x5413c80050436) (w 0x54284400587d2 0x13d200bc3270182 0x142428d80c30096 0x5e00a8327002e)) (q (w 0x11e4237843307a9 0x6c1c781928037 0x1424028851f0476 0x45c13c83e9002a) (w 0x9e41f483d7002e 0x9e420483d4802f 0x149400b852b07d2 0x149200bc005069e))) (q (q (w 0xf92002c005069e 0x9e409381370402 0x5e28d801707d2 0x2c434b83dd03d1) (w 0x1cc200dc4490896 0x4d41ba836d03fa 0x15bc039845d08be 0x6c2858519024e)) (q (w 0x110c22483d507ee 0xfa413c80170896 0x160068015000a 0x9e400280ff07ad) (w 0x169c08b400587d2 0x141f485cd01fe 0xec418286be800b 0x17fc1a340178916)))))) (q (q (q (q (q (w 0x6e1c9841b051e 0x65a01bc209011d 0x57404f403983ba 0xf602e837a8077) (w 0xdec01e80970b89 0x1460e8852a807b 0x146a02dc35502d5 0x45c28d405d8292)) (q (w 0x20e04285288103 0x4ea042c5f10279 0x23e27a8529009e 0x15742af80510409) (w 0x762028c0010ab6 0x71c067409183de 0xd540f780fb03ce 0x27e0f781c88127))) (q (q (w 0xd4403f8001030d 0x1ba03fc1ef013e 0x1c041a88019005e 0xbe1bd80fb03de) (w 0xba037c09300fe 0x3140d3402f8126 0x1d41dc83b501be 0x93c07d81ef0392)) (q (w 0x1bc0178091011a 0x1c00c86ee805f 0xdec0f7870106a2 0x16f2003c02f0126) (w 0x7dc0d6801983de 0x41c09d402f8122 0x540f8406f8a02 0x14a4037808f0a42)))) (q (q (q (w 0x1c04b852b03de 0x3fc28d81890122 0x6ac017825103b6 0x640f781f70b02) (w 0x429180910002 0x1aa404e868a8033 0x9c048801904aa 0xd5c00f8050804f)) (q (w 0x14ac0f78027028a 0x1c0648091012e 0x1c200fc01908f2 0x9e23084630332) (w 0x37c03c83650655 0x46c05b809503ea 0x23c293807500ae 0x146c0ed80ff02ca))) (q (q (w 0xcf41fa833d0a42 0x8240b4802706d2 0x14ac0f7808308f2 0x93c1298007012e) (w 0x23400f801904aa 0x1c292809106f6 0x6607781c0800f 0x16b200fc0590a35)) (q (w 0x198a003c0070002 0x146a013c4030376 0x1c284402f87de 0x15e000815680a3) (w 0x146a02cc1050201 0x69428d406f835e 0x1d60db851a80e3 0x146a03cc1b90a35))))) (q (q (q (q (w 0x7b428d407f87da 0x1ae035851a8107 0x146a036c06d0a35 0x19428d406180c2) (w 0x23e09883f480cb 0x73a048c13107e1 0x962049c0bf001e 0x18438b40958106)) (q (w 0x27e03d8566813b 0x33c069801f09d5 0x2be16086f8814b 0x162060c0130b4d) (w 0x1662d38575041e 0x22e1ff808b08b9 0x60a01ec03d0a8d 0xd4436340c381fa))) (q (q (w 0x42c0de83bc818b 0x3161a880fb018a 0x314085809b0981 0x81a062c0fb06a2) (w 0xd3c1e083bd06fe 0x18400540c7873a 0x55439e400b803e 0x18606b80a8803f)) (q (w 0x2a606085b30c5d 0x1a3c14f81bb0285 0x6e14583070036 0x172064c4d10ae9) (w 0x1c0a02ec07500d6 0x364211869b0876 0x25c23c868d011a 0x35405b800a80d7)))) (q (q (q (w 0xb1c35f400b819e 0xc1c11e868f0e96 0x1bf400784950916 0x49c39c81090e1e) (w 0xc3400b408d833a 0x23437e800f01ce 0x49c39c81090e1e 0x39407c400f833a)) (q (w 0xe941ff845c802f 0x11405e8219088e 0x15cc20b86fd03d2 0x2c40ef81270e1e) (w 0x7a40e2814a811b 0x2bc1a4409783d6 0x11443a581d708c6 0x85421c8401088a))) (q (q (w 0x10c09c40af833a 0x123a021c1e30052 0x49c37e81390046 0x1d1405880af04d2) (w 0x2bc3a28119033a 0x6fc03140238162 0x132c1c9829880c7 0x9a4256804303be)) (q (w 0x1adc182820d0466 0x39c0b3819b0062 0x10e11d86ae8063 0x6fc32e80610d31) (w 0x394105814d01ca 0x32428f40618aea 0x83c10b84ac815f 0x2f6009817c816f))))))) (q (q (q (q (q (q (w 0x462064c3a50af9 0x13ac06a40cf8052 0x1b94015805e81a7 0x31a015c32706a6) (w 0xe4c08f405f88f6 0x52c05640d58722 0x6fc0e582f5095a 0x1061c98040815b)) (q (w 0x158205ac36d0169 0xbec14f403d807a 0x40bf8379050e 0x3661ac801c81af) (w 0x5c2021c47b0085 0x169c2ba804702b2 0x15c38c80ab0162 0x5642d340478a12))) (q (q (w 0x167c14d40db8aea 0xf206ec30106ea 0xf603d8001001a 0x24c0c980c90159) (w 0x2c4243812b037e 0x1a61ba806880f7 0x43203dc07b00ad 0x18403d409380d2)) (q (w 0x1ee07b80c680c3 0x148428f875100bd 0x184023837b0a4a 0x19f2023c0570d76) (w 0xbc0028177062a 0x13d407e805e80c3 0x11c28440ad8a3e 0x31624180c4808f)))) (q (q (q (w 0x11a064c0ef008d 0x27604e8589014a 0xd4c077801901a5 0x5d40ad817a8033) (w 0x6fc095817305be 0x2be00680ae814b 0x26c085807d0575 0x1f623b835101e2)) (q (w 0x1d406080850535 0x96c12b802908f2 0x6fc10480b70222 0x32402385b10482) (w 0x29406d85750476 0x1742014c5210516 0x15ac0a780a903f2 0x96c059807100de))) (q (q (w 0x6fc104811104ae 0x15d402385b10482 0x11c07780a50e72 0x7a037c28b0476) (w 0x96c03a856b0a0e 0x15d4120820904ae 0x1564077823b00de 0x2bc2d8800d0052)) (q (w 0xd4404e401f808e 0x16c400f852501f6 0x6200fc047015e 0x7c03680af0b62) (w 0x149a00cc37b008e 0xbb418b401f802a 0x8ec2e3809b070a 0x11ec02f85a1018a))))) (q (q (q (q (w 0x17e00a85208053 0x6432d8527008e 0x444059805880db 0x15d400c8063037e) (w 0x40c0c2809280b3 0x127c09c804f01d2 0x414248848502da 0x48403986fd0bb6)) (q (w 0x49402380bb00b2 0x9040368019037e 0xd4407d80288033 0x2bc00c8525008e) (w 0x15200cc37b02a2 0x1429040298eca 0xd600c8034808f 0x5841a782070065))) (q (q (w 0xce00c827900fe 0x7fa027c01900a1 0x14600c80650102 0x13a425781dd01b9) (w 0x794119841f09c6 0xa2c31383930722 0x1560a88127047a 0x45422e40598852)) (q (w 0x138c257837501ba 0x190c0ad8443083e 0x189c1c9839103ca 0x64093823d0516) (w 0x1660a8842900b2 0x132c0248269019d 0x1262e1862f099a 0x664143836909e1)))) (q (q (q (w 0xffc024874303e6 0xc1c05a81290e96 0xcd41e38529033a 0x14402f80590142) (w 0x147a024c01902a2 0x12402cc019000e 0x174c33680cc8093 0x23c078815f014e)) (q (w 0x44c00a84570516 0x1f40a880a106a2 0x144024852500be 0x14a200ac5090032) (w 0x56c0204049808e 0x2ac03b857b010e 0x12405881df0516 0xc2a94041802a))) (q (q (w 0x540208565000a 0x126016851e8083 0x13d4028c0e30af9 0x20c290807f00ba) (w 0x12602480190102 0x12414580d10035 0x54058815103be 0x155a00dc5250082)) (q (w 0xe8c00180470066 0x1be2020c01b002a 0x34404583310836 0x15ec03b861d010e) (w 0xcc05885210516 0x54400d83a30082 0x49c37e401b802a 0x8c29440338916)))))) (q (q (q (q (q (w 0x15f40728151008e 0x10600d80150e12 0x1c9432f840b082d 0x142a28479024e) (w 0x10438480b10a52 0x25a002c0150036 0x197c20e808d032a 0x10400d80b1024e)) (q (w 0x11e0028151002a 0x11407580330941 0x1ce4091857d017e 0x10402380b1024e) (w 0x1600d8005002a 0x5600c847b0185 0x16b200dc019021d 0x640da40338032))) (q (q (w 0x11600c864e8083 0x92023c0190425 0x6405040258032 0x1e00c80068093) (w 0x20a02ec01900c9 0x6404a405f8032 0x6600c806a80c7 0xdea01ac05f0069)) (q (w 0x1962938005800a 0x1512035c00d0a9d 0x124005406d806a 0x14aa005c0f106a2) (w 0x164284403d807a 0x2e02e800a80b3 0x6e24484a30035 0x182023c05d008d)))) (q (q (q (w 0xe42dd4061873a 0x1cca01cc36d00d2 0xc1401c83ad0cb2 0xf1406580f50362) (w 0x6c18181528073 0xe2037c01302fa 0x354253403981ce 0x14c17c8307023e)) (q (w 0x14e1e286770072 0xcc1a980390051 0x14c284852100ba 0x2c28440298002) (w 0xdec02b80290a4a 0xad41bc402980ca 0x10e40a9846308a2 0xfe40f0801b042a))) (q (q (w 0xce03085288037 0x6040c580130035 0xf141fc81b3079e 0xcc29040138002) (w 0xb400185250026 0x15c1bd802908ae 0x2f41e7400380ca 0x4e1fc81410302)) (q (w 0x18a00dc0030a3d 0x6601780190476 0x1e423c80070a22 0x1e423c80188053) (w 0x6402880408033 0x6c02f84790052 0x114c03740298a52 0x4c33183cf004e))))) (w 0x2641e2818b0302 0x34295806507f2 0x9c02906f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,85),(1,532520),(2,229),(3,1581209),(4,436889297707253777),(5,123709353566248),(6,2072789),(7,4612194978515957129240),(8,59380405968901),(9,53331951681576),(10,123708011643025),(11,4612194978515957129241),(12,132504641609768),(13,1572904),(14,4169419075902668718084),(15,117111478493284),(16,17180467225),(17,4612194977966201315353),(18,123709756711065),(21,5111763974926861616829490227363973),(22,6510092313),(24,563003284097671185),(26,132506252222504),(27,65289853423427077526134885),(29,55529901105197),(30,8322285632),(33,15973753025),(34,4612172457768974139436),(35,117110606077992),(36,14295441557),(39,1581080),(42,7858817431889747910697),(43,124),(44,524312),(45,132506252288153),(47,12953526312),(48,9298244504369164263464),(50,100),(51,204807),(52,1837537373954220110),(53,117110874275904),(54,8892344063400157380648),(61,1153045213960806593),(62,132506252386457),(68,55528357437478),(72,131957033566249),(75,288255667872251926),(79,15033401440),(81,309517653696509051266983313412),(85,4899151891),(86,1013427027636125712),(99,1153045213960806560),(107,309519165702423881585854586888),(108,34155881065300961538523140),(136,288263914612162582),(168,1745020),(190,27203930345656096844718084),(192,7584129103),(217,563012082607079492),(235,62129655373872),(239,6510305302),(259,123709689569481),(389,8855337958878606925848),(445,212),(452,17180442649),(514,68726255132717),(602,3350833),(702,262169),(708,10268893316),(740,7969898747490334834833),(758,563009333827764284),(779,508946894630887441),(786,508966136420106257),(788,6778568742),(791,508960089106317320),(815,7382310934),(817,7248584772),(825,563012082606932016),(827,563005485335814217),(889,204808),(900,4899282969),(901,6778593321),(903,3221561352),(925,6577184815),(930,2751668229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x16429484790041 0x18ba013c0030036 0x1a2008c26d0022 0xb9c0d18045096a) (w 0x10ac0b78405003a 0xfe400486730022 0x13c29580b10a4e 0xc1c001801b001a)) (q (w 0x14009837b004e 0x152403085448013 0x1b42a940118006 0x2429480110032) (w 0x461bd8003001a 0x2c00180210a1d 0xc2a4854d08ee 0x14a401a85248017))) (q (q (w 0x241bd80110016 0x4600485248017 0x4423d807b0a41 0x28a008c37b0036) (w 0x19c145867704da 0xf140c080ab0cc6 0x112c088401387f2 0xfe42f681b30076)) (q (w 0xd4401b80468033 0x36406b401b8092 0x7630b804d04da 0x1ac00d80130a1d) (w 0xdec00185490a96 0x1400580110012 0x10ac20c80428027 0x10a428980150616)))) (q (q (q (w 0x1941fc8007052e 0x644022400780be 0x13d4312801d080a 0x2c41fc8525002a) (w 0x194003805f0006 0xc0088013007a 0x6000800b0012 0x49c0f5873b012d)) (q (w 0x2e401540038002 0xc427a85c90b12 0x41a9804908ae 0x149429085290a3e) (w 0xdec0a8850906f6 0x16c2944007809e 0x1f42ab4009800e 0xdec28480070012))) (q (q (w 0x149c0448002800f 0x49c1c4865f07b6 0x11e400280010162 0x1494003802d0a3e) (w 0x3842be40038a52 0xc0038477018e 0xe1bd85210a52 0x400180550a49)) (q (w 0x1c24000400780b2 0xdec00180070013 0xdec03e8508800f 0x240014007800e) (w 0x14aa001c529000e 0x4292800d001e 0x5c29540078006 0x27a004c001001a))))) (q (q (q (w 0x2600080090046 0x7a003c00706f5 0xfc15582850c52 0x2440ce81270e1e) (w 0x94103834f0852 0x148428480050002 0x161bd80070006 0x1e00280090005)) (q (w 0x400183a30045 0xdec0038151000a 0x1943858000800b 0x1e02c8005800a) (w 0x75c3a2830302f9 0x400183f90ce6 0x25c09986f28013 0x640048195031a))) (q (q (w 0xc05881df000a 0x1bca001c0070002 0x1492004c0010096 0x1c2402b80650006) (w 0x2b2001c001000e 0xdec00285210012 0x1c38480070006 0x1bd83350002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h79 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u127 := (R (R (R Z3960 u14 14) u63 63) u78 78)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u27 := (R (R (R Z3945 u14 14) u78 78) u91 91)
  have u43 := (R (R (R Z3951 u14 14) u78 78) u107 107)
  have u51 := (R (R (R Z3954 u14 14) u78 78) u115 115)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1461 21),Z2768,(R u1 Z5 1)⟩,⟨Z370,Z1758,Z3306,Z370⟩,⟨Z894,Z2022,Z3909,Z894⟩,⟨(R u85 Z1159 85),Z2358,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z88,Z1533,(R u127 Z2840 127),Z88⟩,⟨Z501,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3471,Z501⟩,⟨(R u27 Z941 27),Z2051,(R (R Z3949 u14 14) u78 78),(R u27 Z941 27)⟩,⟨Z1202,(R u127 (R u79 Z2428 79) 127),Z1202,Z1202⟩⟩,⟨⟨Z150,Z1606,Z2911,Z150⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z3613,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1031,(R (R Z2168 u105 105) u122 122),Z4046,Z1031⟩,⟨(R u57 Z1242 57),Z2486,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z181,Z1658,(R (R (R Z3181 u58 58) u64 64) u190 190),Z181⟩,⟨Z777,(R u37 Z1961 37),Z3816,Z777⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z4122,(R u85 Z1106 85)⟩,⟨(R u27 Z1353 27),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z2790,(R u65 Z25 65)⟩,⟨Z402,(R u51 Z1771 51),Z3319,Z402⟩,⟨Z899,Z2029,(R (R Z3918 u14 14) u78 78),Z899⟩,⟨Z1182,Z2369,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z102 1),Z1544,Z2859,(R u1 Z102 1)⟩,⟨(R u27 Z515 27),Z1868,Z3495,(R u27 Z515 27)⟩,⟨(R u51 Z946 51),Z2058,(R (R Z3957 u14 14) u78 78),(R u51 Z946 51)⟩,⟨Z1215,Z2450,Z1215,Z1215⟩⟩,⟨⟨Z157,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2926 57),Z157⟩,⟨Z609,(R u37 Z1913 37),Z3661,Z609⟩,⟨Z1041,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z4070,Z1041⟩,⟨Z1288,Z2551,Z1288,Z1288⟩⟩,⟨⟨Z185,Z1726,(R (R Z3207 u122 122) u125 125),Z185⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1985 101),Z3825,(R (R Z798 u14 14) u15 15)⟩,⟨Z1129,Z2329,Z4144,Z1129⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2685,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1511,Z2797,(R u1 Z39 1)⟩,⟨(R u65 Z434 65),(R u51 (R u43 Z1785 43) 51),Z3327,(R u65 Z434 65)⟩,⟨(R Z906 u17 17),Z2043,Z3928,(R Z906 u17 17)⟩,⟨Z1192,(R u43 Z2383 43),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1554 27),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z117 65)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u37 Z1879 37),Z3524,(R u43 (R u27 Z522 27) 43)⟩,⟨Z989,(R u57 (R u43 Z2076 43) 57),Z4022,Z989⟩,⟨Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1221,Z1221⟩⟩,⟨⟨Z161,Z1646,(R u57 Z3111 57),Z161⟩,⟨Z615,(R u101 Z1935 101),Z3668,Z615⟩,⟨Z1076,Z2262,Z4103,Z1076⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1734 u33 33),(R u127 Z3292 127),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z810 79),(R u101 Z1996 101),Z3872,(R u79 Z810 79)⟩,⟨(R u21 Z1140 21),Z2340,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1434,(R (R Z2695 u115 115) u124 124),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1521 u14 14),Z2806,(R u65 Z65 65)⟩,⟨Z489,Z1822,Z3353,Z489⟩,⟨Z925,Z2047,Z3938,Z925⟩,⟨Z1197,(R u79 Z2412 79),Z1197,Z1197⟩⟩,⟨⟨(R u65 Z129 65),(R u127 Z1588 127),Z2906,(R u65 Z129 65)⟩,⟨(R u79 Z543 79),(R u101 Z1895 101),Z3603,(R u79 Z543 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z4035,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1226,Z2478,Z1226,Z1226⟩⟩,⟨⟨Z175,Z1654,Z3168,Z175⟩,⟨(R u79 Z660 79),(R u101 Z1940 101),Z3746,(R u79 Z660 79)⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z4112,(R u21 Z1081 21)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2593 u122 122),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z336,Z1752,(R u127 Z3299 127),Z336⟩,⟨Z821,Z2016,Z3901,Z821⟩,⟨(R u21 Z1144 21),(R Z2351 u14 14),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1447,Z2764,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),Z2770,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z399,(R Z1761 u97 97),Z3310,Z399⟩,⟨Z896,Z2025,Z3910,Z896⟩,⟨(R u85 Z1170 85),Z2361,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1537,(R u127 Z2841 127),(R u1 Z90 1)⟩,⟨Z505,Z1865,Z3488,Z505⟩,⟨(R u51 Z943 51),Z2052,(R (R Z3950 u14 14) u78 78),(R u51 Z943 51)⟩,⟨Z1203,Z2435,Z1203,Z1203⟩⟩,⟨⟨Z151,Z1614,(R u57 Z2923 57),Z151⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3632,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1036,(R Z2169 u122 122),Z4048,Z1036⟩,⟨(R u57 Z1245 57),Z2487,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z182,Z1712,(R (R (R Z3184 u58 58) u64 64) u190 190),Z182⟩,⟨Z795,(R u37 Z1969 37),Z3820,Z795⟩,⟨(R u85 Z1109 85),(R u101 Z2311 101),Z4133,(R u85 Z1109 85)⟩,⟨(R u27 Z1358 27),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1501,Z2793,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z403,(R u51 (R u43 Z1773 43) 51),Z3321,Z403⟩,⟨Z901,Z2030,Z3922,Z901⟩,⟨Z1187,Z2372,Z1187,Z1187⟩⟩,⟨⟨(R u1 Z103 1),(R Z1547 u78 78),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z103 1)⟩,⟨(R u43 Z516 43),Z1869,Z3517,(R u43 Z516 43)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2060,(R (R Z3959 u14 14) u78 78),(R u51 (R u27 Z954 27) 51)⟩,⟨Z1216,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1216,Z1216⟩⟩,⟨⟨Z158,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2927 57),Z158⟩,⟨Z612,(R u101 Z1932 101),Z3663,Z612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z4071,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2560,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z186,Z1727,(R (R Z3209 u122 122) u125 125),Z186⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1986 101),Z3854,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1130 21),Z2330,Z4163,(R u21 Z1130 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2686,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1513,(R Z2802 u117 117),(R u1 Z45 1)⟩,⟨(R u65 Z437 65),Z1798,Z3328,(R u65 Z437 65)⟩,⟨Z920,Z2044,Z3931,Z920⟩,⟨Z1193,(R u43 Z2387 43),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1558 27),Z2888,(R u65 Z118 65)⟩,⟨(R u43 (R u27 Z528 27) 43),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3525,(R u43 (R u27 Z528 27) 43)⟩,⟨Z995,(R u57 (R u43 Z2080 43) 57),Z4025,Z995⟩,⟨Z1222,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1222,Z1222⟩⟩,⟨⟨Z162,Z1647,(R u57 Z3112 57),Z162⟩,⟨Z616,(R u101 Z1936 101),Z3670,Z616⟩,⟨(R u21 Z1077 21),Z2264,Z4105,(R u21 Z1077 21)⟩,⟨Z1328,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1328,Z1328⟩⟩,⟨⟨(R u79 Z331 79),(R Z1735 u33 33),(R u127 Z3293 127),(R u79 Z331 79)⟩,⟨(R u79 Z811 79),(R u101 Z1997 101),Z3895,(R u79 Z811 79)⟩,⟨(R u21 Z1141 21),Z2341,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1437,(R (R Z2697 u115 115) u124 124),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1525 u14 14),(R u51 Z2812 51),(R u65 Z66 65)⟩,⟨Z495,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3357,Z495⟩,⟨Z929,Z2048,(R (R Z3943 u14 14) u78 78),Z929⟩,⟨Z1199,(R u127 Z2416 127),Z1199,Z1199⟩⟩,⟨⟨(R u65 Z130 65),(R u127 (R u79 Z1589 79) 127),Z2907,(R u65 Z130 65)⟩,⟨Z565,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3610,Z565⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2164 u105 105) u122 122),Z4038,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1227,Z2482,Z1227,Z1227⟩⟩,⟨⟨Z176,Z1655,Z3178,Z176⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1941 101),Z3749,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1083 21),(R u37 Z2284 37),Z4115,(R u21 Z1083 21)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u51 Z2606 51),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z1753,(R u127 Z3300 127),(R u79 Z343 79)⟩,⟨Z822,Z2017,Z3903,Z822⟩,⟨(R Z1154 u151 151),(R Z2353 u14 14),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u21 Z1449 21),Z2765,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z2771,(R u65 Z19 65)⟩,⟨Z400,Z1765,Z3317,Z400⟩,⟨Z897,Z2026,Z3914,Z897⟩,⟨(R u85 Z1171 85),Z2366,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1539,(R u127 Z2852 127),(R u1 Z91 1)⟩,⟨(R Z506 u78 78),Z1866,Z3489,(R Z506 u78 78)⟩,⟨(R u27 Z944 27),Z2054,(R (R Z3952 u14 14) u78 78),(R u27 Z944 27)⟩,⟨Z1213,Z2439,Z1213,Z1213⟩⟩,⟨⟨Z155,Z1620,(R u57 Z2924 57),Z155⟩,⟨Z600,(R u37 Z1910 37),Z3635,Z600⟩,⟨Z1039,(R u43 Z2188 43),Z4067,Z1039⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 (R u51 Z2490 51) 57),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z183,Z1724,(R (R Z3205 u122 122) u125 125),Z183⟩,⟨Z796,(R u37 Z1970 37),Z3821,Z796⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z4137,(R u85 Z1111 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,Z1504,Z2794,Z35⟩,⟨Z404,(R u43 Z1774 43),Z3322,Z404⟩,⟨Z903,Z2031,Z3923,Z903⟩,⟨Z1189,(R Z2379 u78 78),Z1189,Z1189⟩⟩,⟨⟨(R u1 Z104 1),(R Z1550 u78 78),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z104 1)⟩,⟨(R u27 Z520 27),Z1870,Z3521,(R u27 Z520 27)⟩,⟨(R u51 (R u27 Z956 27) 51),Z2061,Z4017,(R u51 (R u27 Z956 27) 51)⟩,⟨Z1217,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1217,Z1217⟩⟩,⟨⟨Z159,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z159⟩,⟨Z613,(R u101 Z1933 101),Z3665,Z613⟩,⟨(R u85 Z1060 85),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z4075,(R u85 Z1060 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z187,Z1728,(R Z3210 u122 122),Z187⟩,⟨(R u79 Z808 79),(R u101 Z1987 101),Z3866,(R u79 Z808 79)⟩,⟨(R u21 Z1131 21),Z2332,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1431,Z2689,Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1515,(R Z2803 u117 117),(R u65 Z62 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3351,(R (R Z455 u89 89) u105 105)⟩,⟨Z923,Z2045,Z3932,Z923⟩,⟨Z1195,(R (R Z2406 u15 15) u63 63),Z1195,Z1195⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1577 u15 15) u63 63),Z2899,(R u65 Z126 65)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u101 Z1889 101),Z3551,(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2117,Z4030,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1223,Z2467,Z1223,Z1223⟩⟩,⟨⟨Z163,Z1648,(R (R Z3129 u53 53) u63 63),Z163⟩,⟨Z617,(R u101 Z1937 101),Z3742,Z617⟩,⟨(R u21 Z1078 21),Z2267,Z4106,(R u21 Z1078 21)⟩,⟨Z1331,(R (R Z2588 u113 113) u122 122),Z1331,Z1331⟩⟩,⟨⟨(R u79 Z334 79),(R Z1737 u33 33),(R u127 Z3294 127),(R u79 Z334 79)⟩,⟨(R u79 Z812 79),(R u101 Z2000 101),(R (R Z3896 u14 14) u78 78),(R u79 Z812 79)⟩,⟨(R u21 Z1142 21),Z2343,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R Z2698 u115 115) u124 124),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1527,(R u51 Z2813 51),(R u65 Z70 65)⟩,⟨Z499,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3449,Z499⟩,⟨(R Z930 u81 81),Z2049,(R (R Z3944 u14 14) u78 78),(R Z930 u81 81)⟩,⟨Z1200,(R u127 (R u79 Z2418 79) 127),Z1200,Z1200⟩⟩,⟨⟨Z139,(R u127 (R u79 Z1595 79) 127),Z2909,Z139⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1905,Z3611,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1018,(R (R Z2166 u105 105) u122 122),Z4041,Z1018⟩,⟨Z1230,Z2484,Z1230,Z1230⟩⟩,⟨⟨Z178,Z1656,(R (R (R Z3179 u58 58) u64 64) u190 190),Z178⟩,⟨(R u79 Z772 79),(R u37 Z1959 37),Z3752,(R u79 Z772 79)⟩,⟨(R u21 Z1085 21),(R u37 Z2287 37),Z4116,(R u21 Z1085 21)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u51 Z2610 51),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),Z1754,Z3304,(R u79 Z344 79)⟩,⟨Z823,Z2019,Z3906,Z823⟩,⟨(R u85 Z1156 85),(R Z2354 u14 14),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u21 Z1452 21),Z2766,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1487 85),(R Z2778 u53 53),(R u65 Z21 65)⟩,⟨Z401,(R u43 Z1770 43),Z3318,Z401⟩,⟨Z898,Z2028,Z3916,Z898⟩,⟨Z1180,Z2367,Z1180,Z1180⟩⟩,⟨⟨(R u1 Z92 1),Z1541,(R (R Z2855 u115 115) u117 117),(R u1 Z92 1)⟩,⟨Z512,Z1867,Z3491,Z512⟩,⟨(R u51 (R u27 Z945 27) 51),Z2056,(R (R Z3953 u14 14) u78 78),(R u51 (R u27 Z945 27) 51)⟩,⟨Z1214,Z2444,Z1214,Z1214⟩⟩,⟨⟨Z156,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2925 57),Z156⟩,⟨Z603,(R u37 Z1911 37),Z3641,Z603⟩,⟨Z1040,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4068,Z1040⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2541,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z184,Z1725,(R (R Z3206 u122 122) u125 125),Z184⟩,⟨Z797,(R u37 Z1972 37),Z3823,Z797⟩,⟨(R u85 Z1112 85),(R (R Z2325 u105 105) u125 125),Z4139,(R u85 Z1112 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1507,Z2796,(R u1 Z38 1)⟩,⟨(R (R Z429 u10 10) u137 137),(R u51 (R u43 Z1782 43) 51),Z3325,(R (R Z429 u10 10) u137 137)⟩,⟨(R Z904 u17 17),Z2042,Z3925,(R Z904 u17 17)⟩,⟨Z1191,Z2382,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z116 65),Z1553,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z116 65)⟩,⟨(R u43 Z521 43),(R u37 Z1873 37),Z3522,(R u43 Z521 43)⟩,⟨Z968,(R u57 (R u43 Z2067 43) 57),Z4019,Z968⟩,⟨Z1219,(R (R Z2459 u64 64) u176 176),Z1219,Z1219⟩⟩,⟨⟨Z160,Z1636,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z160⟩,⟨Z614,(R u101 Z1934 101),Z3666,Z614⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2260,Z4077,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z190,Z1732,(R u127 (R Z3261 u125 125) 127),Z190⟩,⟨(R u79 Z809 79),(R u101 Z1995 101),Z3868,(R u79 Z809 79)⟩,⟨(R u21 Z1133 21),Z2335,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1432,Z2692,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,(R Z2804 u117 117),(R u65 Z64 65)⟩,⟨Z488,Z1818,Z3352,Z488⟩,⟨Z924,Z2046,Z3936,Z924⟩,⟨Z1196,(R u127 Z2411 127),Z1196,Z1196⟩⟩,⟨⟨(R u65 Z127 65),(R u127 Z1583 127),Z2901,(R u65 Z127 65)⟩,⟨(R u79 Z539 79),(R u101 Z1891 101),Z3598,(R u79 Z539 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z4032,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1225,Z2477,Z1225,Z1225⟩⟩,⟨⟨Z172,Z1653,Z3158,Z172⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1939 101),Z3745,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1080 21),(R (R Z2270 u107 107) u124 124),Z4110,(R u21 Z1080 21)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z1749,(R u127 Z3298 127),(R u79 Z335 79)⟩,⟨(R u79 Z813 79),Z2011,Z3900,(R u79 Z813 79)⟩,⟨(R u21 Z1143 21),Z2346,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2753,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z1530,(R (R Z2830 u53 53) u63 63),Z87⟩,⟨Z500,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3469,Z500⟩,⟨(R Z932 u81 81),Z2050,(R (R Z3946 u14 14) u78 78),(R Z932 u81 81)⟩,⟨Z1201,(R u127 (R u79 Z2424 79) 127),Z1201,Z1201⟩⟩,⟨⟨Z141,(R u127 (R u79 Z1599 79) 127),Z2910,Z141⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3612,(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1027,(R (R Z2167 u105 105) u122 122),Z4042,Z1027⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2485,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z180,Z1657,(R (R (R Z3180 u58 58) u64 64) u190 190),Z180⟩,⟨(R u79 Z775 79),(R u37 Z1960 37),Z3756,(R u79 Z775 79)⟩,⟨(R u85 Z1105 85),(R u37 Z2290 37),Z4120,(R u85 Z1105 85)⟩,⟨(R Z1340 u122 122),(R u51 Z2613 51),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z353,Z1755,Z3305,Z353⟩,⟨Z883,Z2020,Z3907,Z883⟩,⟨(R u85 Z1157 85),Z2356,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u21 Z1456 21),Z2767,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
