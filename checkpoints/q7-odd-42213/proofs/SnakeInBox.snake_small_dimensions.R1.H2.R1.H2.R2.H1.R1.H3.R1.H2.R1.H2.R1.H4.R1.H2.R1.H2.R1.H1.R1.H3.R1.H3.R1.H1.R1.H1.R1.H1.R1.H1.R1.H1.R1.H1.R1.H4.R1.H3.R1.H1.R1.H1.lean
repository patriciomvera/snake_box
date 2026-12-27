import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2449617 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 123709890863261) (lf 3244363)) (node (lf 26939175854089) (lf 1098977826827436180) (lf 1117020815994978472) (lf 100066832859176)) (node (lf 102815008792731) (lf 12819226783) (lf 16577781943) (lf 139652339056726)) (node (lf 125906229502117) (lf 14832738445) (lf 3326221) (lf 125906229502117))) (node (node (lf 4630683653) (lf 11879702695) (lf 6913040483) (lf 3228003)) (node (lf 10403094675) (lf 1107986125593821334) (lf 139104127590605) (lf 138550545711156)) (node (lf 86321998758028) (lf 581699) (lf 68727731888189) (lf 139653412798566)) (node (lf 127005338443943) (lf 16040714383) (lf 3211553) (lf 127005338443943))) (node (node (lf 10134610055) (lf 11879702673) (lf 1892455) (lf 138548129792016)) (node (lf 14295474325) (lf 4501284810151336230938) (lf 60480388137008) (lf 14362894422)) (node (lf 2287540397372235497486) (lf 12027736546106338197510) (lf 69827176546398) (lf 2287540397372235497486)) (node (lf 3837174995301750308872) (lf 6308945990) (lf 3195179) (lf 3837174995301750308872))) (node (node (lf 7379454313395251101828) (lf 12550856883) (lf 66527500755045) (lf 92369580261406)) (node (lf 12282159239) (lf 69823216705567) (lf 2023603) (lf 1925320)) (node (lf 29140078370853) (lf 1794255) (lf 1157564759124410592) (lf 29140078370853)) (node (lf 1532077) (lf 8255168603) (lf 3309887) (lf 1532077)))) (node (node (node (lf 1106053) (lf 1433647) (lf 52232909938719) (lf 3178833)) (node (lf 1771031555610981269512) (lf 30239992635415) (lf 1007723) (lf 125355600674856)) (node (lf 981871590655615122) (lf 140200551866551) (lf 8389615707) (lf 1925344)) (node (lf 1026915284316102788) (lf 6376005711) (lf 3227925) (lf 1026915284316102788))) (node (node (lf 11074117765) (lf 12819226791) (lf 59930162520133) (lf 3309933)) (node (lf 46731190509587) (lf 66524279136297) (lf 1957999) (lf 116560447045686)) (node (lf 1302559) (lf 1728707) (lf 68727664771132) (lf 17046683755)) (node (lf 127005875364007) (lf 123709085573265) (lf 3195173) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 495453140528414790) (lf 100066027552796)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 1007715) (lf 15436636262)) (node (lf 999903581552459926) (lf 15638012041) (lf 572024230268092478) (lf 999903581552459926)) (node (lf 792726454291169416) (lf 1843415) (lf 3277107) (lf 792726454291169416))) (node (node (lf 918828891648401540) (lf 33538661834773) (lf 66527500754985) (lf 13423067166)) (node (lf 1237141) (lf 69823216607263) (lf 9224480056518695862450) (lf 117661971955796)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 3227907) (lf 55528088969221)) (node (lf 1417261) (lf 1810525) (lf 3227973) (lf 1417261)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 12913288357382577569822) (lf 3277149)) (node (lf 936845489248256140) (lf 252231819058266134) (lf 2056427) (lf 139649252048936)) (node (lf 51129237069845) (lf 17248542897) (lf 8255135803) (lf 126459138850916)) (node (lf 30239321546759) (lf 7449862223) (lf 3211543) (lf 30239321546759))) (node (node (lf 1543577607) (lf 16040452239) (lf 486445941139456068) (lf 3342703)) (node (lf 46732801122309) (lf 4094124083) (lf 8523735087) (lf 12214689846)) (node (lf 52229017165847) (lf 55531042021381) (lf 1153060609606975708) (lf 139654889193596)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3326245) (lf 1384489))) (node (node (lf 11342520455) (lf 3557187603) (lf 9076870068535266394310) (lf 117658213859356)) (node (lf 47830836371463) (lf 68723570810909) (lf 2023669) (lf 17046683715)) (node (lf 158331889238044) (lf 745551) (lf 9445881518900173848766) (lf 158331889238044)) (node (lf 1044931881915941000) (lf 2040021) (lf 3195197) (lf 1044931881915941000))) (node (node (lf 9961593105863934074886) (lf 270246767524986916) (lf 8121032745) (lf 10604077086)) (node (lf 32437673631771) (lf 11732696719070832476190) (lf 16980549813) (lf 14227955796)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 3318163) (lf 88255274414894044026257412)) (node (lf 4094009381) (lf 68725718556749) (lf 3162439) (lf 4094009381)))) (node (node (node (lf 1409359877) (lf 4228243471) (lf 17248821469) (lf 3318163)) (node (lf 1812127763) (lf 135802505322663) (lf 8389501005) (lf 15033860148)) (node (lf 33537050976269) (lf 17181425840) (lf 17114816699) (lf 138553766936676)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 3277083) (lf 88859811084653856798556166))) (node (node (lf 4764917767) (lf 26941055115281) (lf 9003074085041039229124) (lf 3219847)) (node (lf 99516339626131) (lf 4228341787) (lf 140203773452463) (lf 1638467)) (node (lf 52228882915343) (lf 8412670172895966150788) (lf 2089087) (lf 52228882915343)) (node (lf 26940786663433) (lf 6174711828) (lf 3260711) (lf 26940786663433))) (node (node (lf 11342520453) (lf 92484965266054652776169490) (lf 9076870068535266164902) (lf 10469859356)) (node (lf 10671546515) (lf 11658900734476825231388) (lf 2007219) (lf 1835208)) (node (lf 319523) (lf 1695949) (lf 17249067257) (lf 319523)) (node (lf 876591) (lf 1117015867253227720) (lf 3162431) (lf 876591))) (node (node (lf 113810124955783) (lf 99517749035156) (lf 136904835899593) (lf 139648580960286)) (node (lf 10404368998033204142098) (lf 17114325179) (lf 16712130791) (lf 15034138710)) (node (lf 99517145063557) (lf 6241755149) (lf 3227913) (lf 99517145063557)) (node (lf 7315365933) (lf 12839352759550854397980) (lf 3293511) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 139103322218653) (lf 3260747)) (node (lf 44531361898505) (lf 134152566636692) (lf 893035) (lf 13087604776)) (node (lf 120407194837147) (lf 17114325167) (lf 2039929) (lf 15302656100)) (node (lf 125905692565637) (lf 15906480269) (lf 3211535) (lf 125905692565637))) (node (node (lf 4630814725) (lf 12819243183) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 10403111059) (lf 1107989974220062870) (lf 139104127590573) (lf 139650057355316)) (node (lf 120956816408724) (lf 811075) (lf 68726792364093) (lf 16644923512)) (node (lf 100616656707719) (lf 1712209) (lf 3244321) (lf 100616656707719))) (node (node (lf 11208351879) (lf 11879686313) (lf 61029808365639) (lf 86871887822876)) (node (lf 12147925125) (lf 12819325083) (lf 495455339618631728) (lf 1835075)) (node (lf 3468267126628559306766) (lf 127007083520135) (lf 69827176546366) (lf 3468267126628559306766)) (node (lf 97318121824393) (lf 6308945942) (lf 3244331) (lf 97318121824393))) (node (node (lf 9887797121271134789636) (lf 12282388627) (lf 57731273498665) (lf 98966650126366)) (node (lf 14429905047) (lf 34638307647519) (lf 2056371) (lf 16644636792)) (node (lf 55528357437477) (lf 1925327) (lf 3162371) (lf 55528357437477)) (node (lf 1532079) (lf 8255135771) (lf 3326271) (lf 1532079)))) (node (node (node (lf 1204357) (lf 3288719399) (lf 69825364418639) (lf 3211601)) (node (lf 2951695233922430500872) (lf 34638307581975) (lf 1941739) (lf 126455112319016)) (node (lf 981886983952629915) (lf 105015642808479) (lf 8389615675) (lf 16644833400)) (node (lf 1368103) (lf 6375989319) (lf 3277077) (lf 1368103))) (node (node (lf 11074183301) (lf 11745419407) (lf 59930162520101) (lf 3342701)) (node (lf 46732801122323) (lf 66524279119913) (lf 8523735143) (lf 117659958689846)) (node (lf 52229017165851) (lf 1859779) (lf 563017030879117372) (lf 17047576702)) (node (lf 127005875298439) (lf 123709085556937) (lf 3227941) (lf 127005875298439))) (node (node (lf 1122313) (lf 1466419) (lf 495453140528414758) (lf 13087506460)) (node (lf 1237015) (lf 68723570860061) (lf 1007667) (lf 1925315)) (node (lf 999903581552459918) (lf 8560226109437932765320) (lf 9445881521099734106302) (lf 999903581552459918)) (node (lf 1044931881915957412) (lf 1761481) (lf 3309875) (lf 1044931881915957412))) (node (node (lf 918828892453707908) (lf 29140480991253) (lf 8121032805) (lf 116558836432926)) (node (lf 1237129) (lf 11732412989545260630046) (lf 16712114405) (lf 15034122324)) (node (lf 55528894341157) (lf 1679437) (lf 3252619) (lf 55528894341157)) (node (lf 3288703013) (lf 68725718605909) (lf 3260741) (lf 3288703013)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 140202833862815) (lf 3342685)) (node (lf 936845489248239752) (lf 279253966913847318) (lf 1941613) (lf 100067638165556)) (node (lf 51131384569883) (lf 1556656) (lf 114248139091603012690067514) (lf 15301697636)) (node (lf 56628540153895) (lf 6375989263) (lf 3277079) (lf 56628540153895))) (node (node (lf 4764803079) (lf 1450033) (lf 486445941139456036) (lf 3252619)) (node (lf 10182836931262867980292) (lf 4094124059) (lf 69826438291535) (lf 136351656640566)) (node (lf 52231030448159) (lf 11953940561512599404548) (lf 1153060609606910172) (lf 52231030448159)) (node (lf 26940786663461) (lf 1744981) (lf 3162407) (lf 26940786663461))) (node (node (lf 13490004103) (lf 3959873587) (lf 9076870068535266394278) (lf 15033663516)) (node (lf 47832447049751) (lf 68723570745373) (lf 2056437) (lf 17047249022)) (node (lf 158331889238032) (lf 876623) (lf 9408965512754617893054) (lf 158331889238032)) (node (lf 385069) (lf 1843401) (lf 3244349) (lf 385069))) (node (node (lf 9961593105864873598982) (lf 270246767524986900) (lf 128108608659657) (lf 15771877406)) (node (lf 50029859676187) (lf 11732696719070564040734) (lf 16443547829) (lf 15772319828)) (node (lf 99517413531813) (lf 7315497029) (lf 3326211) (lf 99517413531813)) (node (lf 3020201997) (lf 51132995575837) (lf 3211591) (lf 3020201997)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 17248821457) (lf 3342687)) (node (lf 3422740499) (lf 855784546461073558) (lf 7315497005) (lf 126455917625396)) (node (lf 51129237020685) (lf 2097328) (lf 9372081034554964132026) (lf 139653278580836)) (node (lf 88859811120685952352403462) (lf 13893165199) (lf 3293467) (lf 88859811120685952352403462))) (node (node (lf 4765048839) (lf 3288703017) (lf 9003074085041039229092) (lf 3342715)) (node (lf 117110136283283) (lf 8254906427) (lf 1076488969238724782) (lf 1638595)) (node (lf 52231030431771) (lf 1630279) (lf 69827243663455) (lf 52231030431771)) (node (lf 3837174995301750325284) (lf 5704810516) (lf 3309863) (lf 3837174995301750325284))) (node (node (lf 11342585993) (lf 12282405043) (lf 9076870067985174806694) (lf 136349911810076)) (node (lf 12282159251) (lf 1564735) (lf 2056439) (lf 15302459492)) (node (lf 417827) (lf 1679555) (lf 17249067233) (lf 417827)) (node (lf 876603) (lf 6376104027) (lf 3211583) (lf 876603))) (node (node (lf 927828394321764486) (lf 134152566751396) (lf 128108474212521) (lf 1638435)) (node (lf 10404369013426366930962) (lf 12819292335) (lf 16712130743) (lf 15772336214)) (node (lf 125906229469349) (lf 15906480325) (lf 3326217) (lf 125906229469349)) (node (lf 3984766962290204639244) (lf 12839492372788972978204) (lf 3342663) (lf 3984766962290204639244))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 1826911) (lf 3293515)) (node (lf 26940249612297) (lf 1499191) (lf 909419) (lf 13423149096)) (node (lf 102814874558611) (lf 17114325151) (lf 2056315) (lf 15436873830)) (node (lf 125906229436549) (lf 1695823) (lf 3244303) (lf 125906229436549))) (node (node (lf 10000343173) (lf 11879702671) (lf 15504023779) (lf 3342691)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 1067481769849749676) (lf 13087719478)) (node (lf 120956816408716) (lf 1614019) (lf 68727664902236) (lf 16912449643)) (node (lf 127005875314855) (lf 1513254010252525584) (lf 3326241) (lf 127005875314855))) (node (node (lf 11208417415) (lf 11879686289) (lf 56631493189671) (lf 92369446043676)) (node (lf 14295670933) (lf 1126004372998078618) (lf 60480119504944) (lf 1835203)) (node (lf 105014032031887) (lf 7896134315035445444742) (lf 69827176415294) (lf 105014032031887)) (node (lf 97318121808009) (lf 5839044630) (lf 3309867) (lf 97318121808009))) (node (node (lf 86321394720901) (lf 1482805) (lf 8121032807) (lf 100066161770526)) (node (lf 100615985488007) (lf 69823216672815) (lf 1859763) (lf 16913072252)) (node (lf 29139809902597) (lf 1794243) (lf 3187075) (lf 29139809902597)) (node (lf 1925295) (lf 549490837760466970) (lf 3350935) (lf 1925295)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 52232641437727) (lf 3342673)) (node (lf 2951695242168969052172) (lf 279253966913945638) (lf 1958123) (lf 11275165736)) (node (lf 1286173) (lf 140200551833775) (lf 8523833435) (lf 16913268860)) (node (lf 30239724216359) (lf 7449731143) (lf 3293461) (lf 30239724216359))) (node (node (lf 13221666949) (lf 16040452263) (lf 55531981545509) (lf 3285391)) (node (lf 46731190509573) (lf 1531963) (lf 7449927727) (lf 15033876534)) (node (lf 18144022421519) (lf 1613893) (lf 68726725247036) (lf 138555109113976)) (node (lf 819750800968704134) (lf 123709085524113) (lf 3260709) (lf 819750800968704134))) (node (node (lf 1188959098322862084) (lf 3691421747) (lf 468430992672604198) (lf 13423050780)) (node (lf 47830836371475) (lf 33538661785629) (lf 811059) (lf 16644595832)) (node (lf 999903581552427150) (lf 647245) (lf 9445881521099733975230) (lf 999903581552427150)) (node (lf 1044928033423917192) (lf 1843413) (lf 3326259) (lf 1044928033423917192))) (node (node (lf 25840603766799) (lf 33538930286613) (lf 7047258153) (lf 15033679902)) (node (lf 10067542152) (lf 11732696719070832541742) (lf 16712114357) (lf 125358553464916)) (node (lf 55528894275589) (lf 5436448837) (lf 3260675) (lf 55528894275589)) (node (lf 4094042157) (lf 51133398294557) (lf 3293509) (lf 4094042157)))) (node (node (node (lf 106662426886276) (lf 3154436111) (lf 9371954918371161194702) (lf 3211615)) (node (lf 1543675923) (lf 279253416822489110) (lf 8389501029) (lf 13087703092)) (node (lf 33537319477269) (lf 2097342) (lf 17114833147) (lf 15772450916)) (node (lf 56627600613383) (lf 16040730831) (lf 3293463) (lf 56627600613383))) (node (node (lf 4764852231) (lf 26941189333009) (lf 468429893160960036) (lf 3162491)) (node (lf 10537312403) (lf 8254890043) (lf 69826438291503) (lf 138550679928886)) (node (lf 17044242358287) (lf 125907571875973) (lf 1139548161054703836) (lf 17044242358287)) (node (lf 31338833174565) (lf 51132995510293) (lf 3211559) (lf 31338833174565))) (node (node (lf 110512261111943) (lf 3691405331) (lf 8781695141208057757862) (lf 125354795368476)) (node (lf 47832446984199) (lf 11658617006051033448476) (lf 2007267) (lf 14228717652)) (node (lf 158331889221648) (lf 876635) (lf 141304359002337) (lf 158331889221648)) (node (lf 483373) (lf 2040033) (lf 3309885) (lf 483373))) (node (node (lf 87420906365063) (lf 252230719546621972) (lf 128108608659625) (lf 136350046027806)) (node (lf 32437673615379) (lf 12819325111) (lf 16443416757) (lf 136353669906516)) (node (lf 95119098552453) (lf 5167947789) (lf 3350935) (lf 95119098552453)) (node (lf 7315234853) (lf 68725718556701) (lf 3227975) (lf 7315234853)))) (node (node (node (lf 4630618117) (lf 7449468943) (lf 1153045214564942032) (lf 3162467)) (node (lf 225194276496244755) (lf 1107989974220161190) (lf 68726792429613) (lf 12080472116)) (node (lf 2213753419977885646860) (lf 1597507) (lf 2072701) (lf 15772467302)) (node (lf 100617059377319) (lf 16040845519) (lf 3326235) (lf 100617059377319))) (node (node (lf 11208302727) (lf 3288670225) (lf 9003056068993060733092) (lf 100065222246416)) (node (lf 10537312389) (lf 3959840795) (lf 1144045712696787118) (lf 14227767363)) (node (lf 52228882882575) (lf 56630687948871) (lf 69827243532351) (lf 52228882882575)) (node (lf 3837174991453258285064) (lf 1761367) (lf 3326247) (lf 3837174991453258285064))) (node (node (lf 13490069641) (lf 12550840499) (lf 1908841) (lf 138548935098396)) (node (lf 10671546503) (lf 34638576148511) (lf 2023651) (lf 15436677222)) (node (lf 811043) (lf 1794253) (lf 17249050849) (lf 811043)) (node (lf 10994736881380318609442) (lf 8255152219) (lf 3244351) (lf 10994736881380318609442))) (node (node (lf 927837190414786694) (lf 134152566751380) (lf 1117020816129425608) (lf 1835043)) (node (lf 10404369013426501148690) (lf 12819292319) (lf 17114783975) (lf 136353804124246)) (node (lf 125905424130181) (lf 13758931085) (lf 3178765) (lf 125905424130181)) (node (lf 11879686309) (lf 139103053766813) (lf 3162443) (lf 11879686309))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906218125) (lf 69825364451415) (lf 3342667)) (node (lf 44532435656713) (lf 34638307680279) (lf 876643) (lf 15033761832)) (node (lf 102815008776339) (lf 105015911309471) (lf 8523849851) (lf 1835115)) (node (lf 810742502202318980) (lf 5436465223) (lf 3178773) (lf 810742502202318980))) (node (node (lf 11074084997) (lf 16040468655) (lf 1876069) (lf 3195245)) (node (lf 1220629) (lf 66524279136309) (lf 1135037413930401964) (lf 13423263798)) (node (lf 120956816359564) (lf 1630403) (lf 68727664902204) (lf 16913358972)) (node (lf 127004935774343) (lf 123709085573321) (lf 3178789) (lf 127004935774343))) (node (node (lf 13355901063) (lf 11879653521) (lf 61029808136231) (lf 98966515908636)) (node (lf 99516339626117) (lf 33539064504349) (lf 59380607877168) (lf 15302418532)) (node (lf 855771350710796430) (lf 13490512009) (lf 69826371108926) (lf 855771350710796430)) (node (lf 128104447385737) (lf 1761493) (lf 3326251) (lf 128104447385737))) (node (node (lf 95118293049477) (lf 33538661834789) (lf 7047274537) (lf 13087522846)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 1728691) (lf 17047289982)) (node (lf 55528894308389) (lf 1925339) (lf 3195139) (lf 55528894308389)) (node (lf 128655344124076) (lf 14967087323) (lf 3178821) (lf 128655344124076)))) (node (node (node (lf 1204359) (lf 3288719375) (lf 69825364418591) (lf 3178845)) (node (lf 936828446616682632) (lf 279253966913945622) (lf 1925347) (lf 138549740404776)) (node (lf 33537051025429) (lf 140200551833759) (lf 8523833403) (lf 17047486590)) (node (lf 56628003282983) (lf 5302181903) (lf 3326229) (lf 56628003282983))) (node (node (lf 1105927) (lf 16040583343) (lf 59930162274341) (lf 3309935)) (node (lf 46732801187861) (lf 4228358203) (lf 8523735119) (lf 125356540198966)) (node (lf 34636831121431) (lf 55531042086981) (lf 1153060609606975724) (lf 139654620758136)) (node (lf 1035923583082487942) (lf 941365585509941392) (lf 3309861) (lf 1035923583082487942))) (node (node (lf 1188972292462395396) (lf 3959857203) (lf 495453140528185382) (lf 116558702215196)) (node (lf 47832446984211) (lf 68723570810925) (lf 8188084274) (lf 16913031292)) (node (lf 18144022470673) (lf 745549) (lf 9445881521099197104318) (lf 18144022470673)) (node (lf 1044931881915957384) (lf 1745097) (lf 3178813) (lf 1044931881915957384))) (node (node (lf 25840603750407) (lf 33538661720085) (lf 66527500738601) (lf 125354929586206)) (node (lf 17044376608787) (lf 11732696719070832541726) (lf 16980549861) (lf 126458065109076)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 3293443) (lf 88255274378863047984037892)) (node (lf 7315267629) (lf 68725718605853) (lf 3342661) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 17248821471) (lf 3277151)) (node (lf 3422724115) (lf 105015642742935) (lf 7315693613) (lf 13423247412)) (node (lf 51129505521685) (lf 17181425840) (lf 16980598971) (lf 136354743648356)) (node (lf 56628540203047) (lf 14966972615) (lf 3244315) (lf 56628540203047))) (node (node (lf 2617434119) (lf 3288719401) (lf 486445941139210276) (lf 3187075)) (node (lf 12147925139) (lf 4228341811) (lf 110621361574202983892762670) (lf 139650191573046)) (node (lf 34636696870935) (lf 7822338331541218279556) (lf 1153060609204256988) (lf 34636696870935)) (node (lf 22542605918217) (lf 6174711876) (lf 3227943) (lf 22542605918217))) (node (node (lf 9731907717) (lf 3959840787) (lf 9076843046387410583718) (lf 126454307012636)) (node (lf 10256632915856606773254) (lf 11658900734477227884572) (lf 2007251) (lf 14362935382)) (node (lf 303139) (lf 12175328519692063703106) (lf 17249067261) (lf 303139)) (node (lf 483375) (lf 2040009) (lf 3326269) (lf 483375))) (node (node (lf 96217938911367) (lf 270246767524872212) (lf 128108608430249) (lf 138549069316126)) (node (lf 10404224882845128286226) (lf 12819325087) (lf 9298276040562678857908) (lf 139652204838996)) (node (lf 125905692598437) (lf 7315628109) (lf 3178761) (lf 125905692598437)) (node (lf 4094009357) (lf 68725718491165) (lf 3260743) (lf 4094009357)))) (node (node (node (lf 2483200005) (lf 4058562945784431820814) (lf 1859683) (lf 3195235)) (node (lf 10134659219) (lf 1107989974220161174) (lf 110016824868412175078228012) (lf 136351522422836)) (node (lf 3394471143134332141580) (lf 565315) (lf 68727732019293) (lf 138553901154406)) (node (lf 96218610196615) (lf 14966972559) (lf 3178785) (lf 96218610196615))) (node (node (lf 13355786375) (lf 11879702697) (lf 9003074083391570215076) (lf 15033565200)) (node (lf 12147990677) (lf 8254873627) (lf 60480388137040) (lf 14228676692)) (node (lf 52231030431759) (lf 56630687883271) (lf 69826438225983) (lf 52231030431759)) (node (lf 3837174995301750325256) (lf 52232641372183) (lf 3162411) (lf 3837174995301750325256))) (node (node (lf 13490266249) (lf 12148170899) (lf 7047274597) (lf 139648446742556)) (node (lf 12282224791) (lf 69823216705591) (lf 2023635) (lf 1638507)) (node (lf 1351717) (lf 1695939) (lf 17249018081) (lf 1351717)) (node (lf 1433773) (lf 6241869851) (lf 3277119) (lf 1433773))) (node (node (lf 927837191354310790) (lf 1098977826827436180) (lf 1117020816129196200) (lf 98967321215016)) (node (lf 87421711769747) (lf 17114325175) (lf 17114783927) (lf 138552827412566)) (node (lf 99517413499013) (lf 15906611405) (lf 3244301) (lf 99517413499013)) (node (lf 11879686285) (lf 139103322218701) (lf 3195211) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a289c4890a25 0xa0a14dc29b09c2 0xa7a13cc27909b2 0x5e413c42a384b6) (w 0x151239ac0c70e67 0x1ce617387378a0e 0xbe617c830303cd 0x14ca1a5c4770695)) (q (w 0xa32299c53709a6 0x5bc0ee82e5031a 0x15942b585a70b86 0x14de00385630ad2) (w 0x150a39dc23100f9 0x934147473d8956 0x523a0c0d30e7f 0x14a23a1c0b70186))) (q (q (w 0x103c1e147458a0e 0x9f23a4c0d30e8f 0x18b42dc474b89a2 0x13b4278872c8b73) (w 0xbdc18081e68e9b 0xf5c1ea86d885ef 0x1c2c1e986e28603 0x14c23a8c3010e9f)) (q (w 0x13c43a9c5150aae 0x1d5e1e786ea8eab 0xf3436a47598db2 0x1be23adc75907a6) (w 0x1b5a3aec6d90796 0x1d763ae83c907a6 0x1d7e27f830f053d 0x3f23b0c2a704e9)))) (q (q (q (w 0x1c3a07ec3e3057e 0x19b21f1c6e707a6 0x14ba3b1c66907a6 0x145c16247658a2a) (w 0x1da62c880d68ecf 0x1a7a3b5c24303cd 0x194a3b6c69707ae 0x1d823b7c64d07a6)) (q (w 0x31434b4761849a 0x15c42ca47718daa 0x171430c86048ae3 0x9f22cac1dd06ae) (w 0x9e205dc0bb04be 0x13c4298477382e6 0x1dde18283188eeb 0x171e0ee85750b8d))) (q (q (w 0xa6a3bcc4ff053d 0x1df617e877b8346 0xc523bfc3050299 0x133421a478185fe) (w 0x1e1628b81e68f07 0x79a3c3c25b04f9 0x1b3400a478983fa 0x1e2e0ce829a8d9b)) (q (w 0x14ca184c30903cd 0x14342a2478d8926 0x17162e281dc8f1f 0x73a3c8c4ab0a8d) (w 0x7423c9c477034e 0x1dfa3cac24302e6 0x13c413e477f8826 0x36c00a479784b6))))) (q (q (q (q (w 0x1b4c35b879981c2 0x8a411083128da7 0x170c31985688f37 0x814253479d800e) (w 0x13a2253c439087a 0x934138451b8a36 0x1e8631986008f3f 0x10d23d1c24d0519)) (q (w 0x15d42b947a582ce 0x15d613084e88ae7 0x79a3d3c1670375 0x141c29247a984c2) (w 0x146628c81e68f57 0x15a62b58569000d 0xa7a2b5c3730a49 0x9ea0d4c1a90f52))) (q (q (w 0x6840f347ad84b6 0x1ebe12383128343 0x7723cec79d03b9 0x133414645c38b86) (w 0x1ece26484308f63 0x10ea300c60106ad 0x132c2a247b58946 0x15942b180068f6f)) (q (w 0x159617f854a8ac7 0xeda28cc4910a31 0x93414847b9865a 0x1ef607f81228f77) (w 0x1efe13984cb0a51 0xee23e0c0cb01d9 0x125429247c3814e 0x1f1e02580ec8f8b)))) (q (q (q (w 0x8ac03e47c98196 0x1f3625885408f97 0x14a23e7c4930981 0x133421947d187ea) (w 0xfd41dc47d384ea 0x1fa3ebc0af0fab 0x128c17c47d98456 0x1f6e28a852f062a)) (q (w 0x14bc27181fd04f5 0x60417b47dd8402 0x1f8625585408fbf 0x1f8e17a82fb03cd) (w 0x9e23f2c4b903cd 0x15323f3c31b03fa 0x108422547e98826 0x1f4628387d08fd7))) (q (q (w 0x78412e818904f5 0x1fbe0af82788fdb 0x13023f8c3990979 0x12d42ca47f38956) (w 0x64c22744b38966 0x1fd625587ea896b 0x10ca39cc40f0e71 0x10843fa8495036a)) (q (w 0x1fd62838540836b 0xa7c11080e1035d 0x125429347f7853a 0x12a419d845a8ff3) (w 0x1ff624a84368ff7 0x1bfc398840f0ced 0x200605f82788fff 0xbda401c04708b5)))))) (q (q (q (q (q (w 0x201618a831b048a 0x29c29884e304f9 0x201e1db83bb07d2 0xa72404c2f503cd) (w 0x9e2405c4ff05fe 0x10e2012c025004e 0x11fc035837d0706 0x137420d83d3011e)) (q (w 0x6bc3fb8043007a 0x192a035c24904b6 0x1d0c36786bf0faa 0x3140c4806b0356) (w 0x7f405380bf0186 0x6c412d87ad04fa 0xdf639c867480d7 0x1cb439786b30dfa))) (q (q (w 0x1ad43ea864888ff 0x53423f82a90d52 0xf2420b80a7017e 0x10c01e80ed079a) (w 0x156c03581ad008a 0x1e6c18983150aba 0xd9428d406b8362 0x18223fc3290656)) (q (w 0xf40d6451b8122 0x203613e80ed04b6 0x8a414b80450359 0x203e1e986a6852f) (w 0x1244245852f0e4d 0x1eb418d81fd03ce 0x13a41e483b09023 0x12441b3848f0d96)))) (q (q (q (w 0x3140fe81e706cf 0x20343d6831b016e 0x2dc1b343b184b6 0x12ac3774367818a) (w 0x1b9c28385430faa 0x12462078736891f 0x123c32f86510c86 0x1c7c3ff87908ddf)) (q (w 0xf4c37788138e62 0x11fc3a181ab0792 0x29c05f80c506ce 0xa641d8855d101a) (w 0x96c17e82ff05ea 0xa5c3a882a9101e 0x6c403582db0452 0xa5e074827c80d7))) (q (q (w 0x157440942998542 0xbf416d83c91022 0x190a1b3c2fb05ea 0x29c05f83b18faa) (w 0x1cdc207866b04fa 0xb6c12d83cd06ce 0x123c32f447f85fa 0xd9c13e80a7017e)) (q (w 0xf4c1e682db08fe 0xa5c14d436784b6 0x1ac12d880b06ce 0xa5c2808298852f) (w 0x1e22035c06b04b6 0xaa440742978446 0xfe01f84568533 0x9f4141825d052d))))) (q (q (q (q (w 0xa643a842838636 0x1ae3ae806b0533 0xd9e07186c10f31 0xec639b840f0761) (w 0x9ea23fc4910cd5 0x115a247c4d509ca 0x15cc00346ef89fa 0x1e261f583b68ae7)) (q (w 0x159626984d10ac9 0x38c33987470df5 0x199a406c0cb01be 0x1e641b386d30e8e) (w 0xd9e14280cb01be 0xec61f183b10dad 0xec4374847f0ded 0xa5c13c80a7017e))) (q (q (w 0xb6c17f82fd05ea 0x19ca23fc3150636 0xb6c17e8737081e 0x1594395880d0546) (w 0x134423f848d0df6 0x4241b087d888ff 0x79c12482c5011e 0x1f8c189829d0f36)) (q (w 0x9e40bf8029024e 0x3ac06d836704b6 0xd9e0d880df01c2 0x1f641d0839b08a1) (w 0x1840d782030122 0x9401e81e704f2 0x8a417e82f50622 0xd9c15082a301da)))) (q (q (q (w 0xec21b3c25b0362 0x3a415182db05fa 0xd9e1b380a7017e 0xa8422881ab0689) (w 0x1cac0da880d0e3a 0x12341b186cb0e2a 0x11c4240875b06ce 0x11fc2ad84190836)) (q (w 0x134426984d509e6 0xf341e483d300d6 0x96c1ea81b10ea2 0x6ac15041b58532) (w 0x9e407487431026 0xbfc17e82f5052e 0x1c9c18a831b05b6 0x1ac26884f10d9e))) (q (q (w 0xa640da825b0792 0xf0c37f436387aa 0x32c06f80e30ffe 0xcec228871e81c7) (w 0x151c1e084a90956 0xa8c16d82fd0ffe 0x135427980e30902 0xf4c03586ff09a2)) (q (w 0x15742ad87310792 0xf5414c81b506c6 0xc34184406b8362 0x13cc0c2827e836b) (w 0xa8c11482a08533 0x1404151422984b6 0x2c00480e68613 0x62c16d829a8017))))))) (q (q (q (q (q (q (w 0x5321b1c547061b 0xd9e185829b0456 0x11321cdc1b50545 0x141429a43b18842) (w 0x13fc1cd43c98926 0xbfc27f82a28737 0x120611e864088ff 0xc622b2c2330625)) (q (w 0x12ac227464185ee 0x19ce1e986968ccf 0xf0a035c2ab00d6 0x12a422d46cb8196) (w 0x1ae03587508daf 0x150a37fc2fd0535 0x1e842f4471d8a0e 0x1264393c33306ae))) (q (q (w 0x37c3af472b892a 0x34c35a474384b6 0x122c297475f8cee 0xc5413e828309c6) (w 0x153c26d85508507 0xa410181888a9f 0x1cee1d0873a8aa3 0x12ea3ccc0430f95)) (q (w 0xc9c1a244bb891a 0xce61928338868b 0x12f219bc325066d 0x122c25244bd891a) (w 0x129627687ac8917 0x9f23d0c48d0fe1 0x120c24f47cb817e 0x1d2e270874a893f)))) (q (q (q (w 0x6620cdc1590335 0x56c12c415982b2 0x66618f833282b7 0x12da12cc3210681) (w 0x121c2114333890a 0x5be0ab816e8683 0x1df20b8c15702e1 0x1543c9442381ca)) (q (w 0x1df627787b4896f 0x1caa0d4c5010351 0x1214259472b8906 0x1e4e27787da8967) (w 0x14da3dac4f1100d 0x15bc003415782ae 0x159e2b380068a6f 0x772003c56d000d))) (q (q (w 0x17040ee456d8b7e 0x15be2e4815a83bb 0x56a2dfc5cb02b5 0x17f41ab415b8b9a) (w 0x17262ff83568b83 0xd5a2e5c60306ad 0x181c1ab45cd8c0a 0x17f6310834086af)) (q (w 0xd022ffc6250681 0x188c1a046038c3e 0xd0630e83408c0b 0x144a303c63b0a25) (w 0x18dc2ec45138c6a 0x16ce31b85b28bb3 0x15b22f8c6370be1 0x18dc2e0456d8c6e))))) (q (q (q (q (w 0xd0631b83408b83 0x16a2289c6370a25 0x18e42e845a98c72 0x187631c86268ba3) (w 0x7722b3c6390acd 0x18e42e441dd8c72 0x180e31c86028b93 0x16222bcc6330af1)) (q (w 0x18cc2d545898c66 0x16de31985b68b57 0x17d22f4c6330bd1 0x18cc2fe45f58c66) (w 0x16b631685ac8bfb 0x17da2f5c62d0bd5 0x18b400345f78c5a 0x172e31685ca800f))) (q (q (w 0x166a2c6c6190b19 0x18642f6459b8c32 0x17e630c85f88bdb 0x173229bc6190a6d) (w 0x17942f145cd8c32 0x16c62f285b08bc7 0x16f22cec5e50b39 0x17942bd45bd8bca)) (q (w 0x163e2f2858e8af7 0x16022ebc5e50bad 0x17942d245818bca 0x56e2f2815a8b4b) (w 0x521afc35f0029 0xc9400a43298652 0xc7618e8014864b 0x52193c3270029)))) (q (q (q (w 0xd6c00a432b8656 0xd961b2801486b7 0x522f2c6830029 0x1aec00a46198d8e) (w 0x188635f80148c3f 0x52311c6cf0029 0x1a9400a46258d82 0x18b636480148c4f)) (q (w 0x52319c6c50029 0x192c00a46358d2a 0x4e0098368802b 0xda2006c00d06d1) (w 0x5742ff40118022 0x17fe0ae860486d3 0x180a1a0c15d0681 0x5742fe460382ba))) (q (q (w 0x17f627887dc82bb 0x1caa0d4c1a90535 0x155c3c94605863e 0x18e60b387d28c6f) (w 0x9c231dc167086d 0x1b32325c1670f06 0x1c8c00680110026 0x38406d86cc8d07)) (q (w 0x69428084568d2b 0x12ac1b187ea8d4b 0xb9c153874086c7 0xa9c126827285cf) (w 0x1afe0da87788d77 0x1b0620684090b99 0x1b6a362c46b0e35 0x11ac37646c788d6)))))) (q (q (q (q (q (w 0x90412288088d93 0x9ea367c31b062a 0x1fb412e86db8056 0x17f411181e70e47) (w 0x88e141831b062a 0x1cae13c8551024d 0x1de621984c90a49 0x14cc29882010f09)) (q (w 0x63c0ca879c8f07 0x1e4e28a854c8f0b 0x622111c4f10445 0x9ec13e802b040a) (w 0x1f4e299853109c6 0x1c8e12e872304f9 0x906122824103cd 0x3e2122c2db0625))) (q (q (w 0x138c29a40998132 0x1f6e0c987ea8fb3 0x1f7624184850981 0x1fb62e68629093d) (w 0xa7a3f8c255051d 0x66c0dd480785fa 0x1e361f4878c9013 0xbbe17781d705e5)) (q (w 0xbce35b83050cc9 0xbcc17e82ff0cf1 0x203621484ce85e7 0x1502408c1fd0311) (w 0x64414843c98792 0x20562ab87929027 0x151240bc2fd0625 0x12ac25f42e185c2)))) (q (q (q (w 0x122429387249033 0x173c16a481b8906 0x149424482b50ada 0x1224292481d8a5a) (w 0xb2c2858528903f 0x83410885429043 0x83410885469047 0x209e0108436904b)) (q (w 0x20a612982df0519 0x10ca415c30f0f25 0x82c149482d890e 0x120c40f482f841a) (w 0x20c60f6852c903f 0x1132419c32f076d 0x82c3f548358072 0x108421948378422))) (q (q (w 0x20d601b88349073 0xbc241dc2db0519 0x3ec0a1483d8576 0x5a60b48826907f) (w 0x10da413c4f10f59 0x150a420c37106ee 0x12142a0484385d6 0x1d5439448458912)) (q (w 0x120c41648478e4a 0x1ece3d98526905b 0x20fa424c421099d 0x7c0de483f841e) (w 0x4c00886189097 0x7bc418484d801a 0x213e28785429063 0x14a2428c36d076d))))) (q (q (q (q (w 0x4431248538a12 0x189637d8013001a 0x189a37dc10f07c9 0xe642a948558022) (w 0x114411681ac90af 0x1b6c13e41ad88ae 0xe561ca84bc8db7 0x35a42cc0c504f9)) (q (w 0xbe242dc0070b26 0xa0a3f3c55b0fce 0x21762ae828389e2 0x1e023d9c4950f65) (w 0xf4c342485f8ab6 0xfe01e803e90c3 0x1e02431c46b0d11 0x2f409348658aae))) (q (q (w 0xf0a033c06710cf 0x179c0cc486981a6 0x13cc13e486b8ac6 0x8ac28081ae90db) (w 0x12c4287859490df 0xf042a38545071a 0x21ce430868690e3 0x6ba43ac50f0a89)) (q (w 0xc1418a4045808a 0x21e63aa868e90ef 0xc6a43dc15f0ef1 0x117c219487d8f06) (w 0xf6c1dc487f8842 0xc5416182969103 0x8c40a648838636 0x9e2181c3030a9e)))) (q (q (q (w 0xf4c361488582f6 0x13bc29846b98d72 0x220e4418278910f 0x222625184ef0ec9) (w 0x9f202dc05b01d9 0x3740a644ed89da 0x223602881ce9117 0x9ca447c2f70625)) (q (w 0x144076489185a2 0x225612684ce9127 0x224612682a71121 0x14c244bc4250879) (w 0x91c18d48998aba 0x22760fe877c9137 0x107244fc0bf0245 0x29c07643a38746))) (q (q (w 0xa6a451c3bb1143 0x69415048a585fe 0x96c279827e914f 0x41e08382c484ff) (w 0x4400680130c41 0x89c25e46f38de6 0x5ec12e827a9153 0x1dae11f876a9157)) (q (w 0x22b61bb83db06ad 0x16522bac5010ae9 0x1a92457c2df05ca 0x2c42b948b1884a) (w 0xeac00848b38156 0x15cc45643a7874e 0x14a41398527003e 0x37c03d43ab84e2)))))))) (q (q (q (q (q (q (q (w 0x1ee3cc829b0082 0xf623ccc2cf0a51 0x216a02ec0ed00ba 0x9dc12682510046) (w 0x22c242dc3b504e6 0x204c0b748b188ea 0x170c29b85ab01aa 0x7d429648138b8a)) (q (w 0x8c41d084ba916b 0xb3c45a82708463 0x22d62ad83148977 0x354148803b0789) (w 0x22e61c38258916f 0x216214cc0c30531 0x10141e1485989ea 0x122c29745538aa6))) (q (q (w 0xf4c33d43ff87fe 0x19ee0c0877c8a5f 0xcda297c52f0cf9 0x13f42a6433786f6) (w 0x19f627988aa86f7 0xe6622983990689 0x1a92449c0e11125 0x17c1ec43998732)) (q (w 0x22ee06588ab81da 0x5722ffc3230bfd 0xc8c1b4415d8646 0xd06191834086d3) (w 0x2222191c3230c05 0x11841d846038aae 0x222623087ea8763 0x22b244cc4f11131)))) (q (q (q (w 0x118441c48ad8906 0x20ce1f888329073 0x1f4a3f6c4830fd9 0x157436747d389e2) (w 0x115426e84588d9f 0x116623187da88ab 0x1c423edc3f110a1 0x1d82234c46908de)) (q (w 0x5cc413485182ce 0x1e9621087a4917b 0xabc04a88350f39 0x6ec13a8271041a) (w 0x64c12687a30522 0x7b4138479d8a5e 0x64c126879d0376 0x1e7400c82748f3b))) (q (q (w 0x116424286b9049a 0x10840c98463037a 0x1e761b484ce88c7 0x21aa0b6c16d04e9) (w 0x13fc41548358a5e 0xabc158828c9057 0x8343d8844a90d7 0x116434342118422)) (q (w 0xdea3d8c6ad0e0a 0x21321bdc5150aae 0x13fc27447158e2a 0x1d0c33b44e98a2a) (w 0x1d0e35086b50e62 0x32600780090191 0x21362e486150821 0xd5a368c6d10e52))))) (q (q (q (q (w 0x14bc2b988350f12 0x33c12a82908f13 0xfc42b583b6917f 0x230610b83328ad7) (w 0x14bc2b185870165 0x23160f581709187 0x187a399c0c50e65 0x9f412f83cf111a)) (q (w 0x223611f80c509ea 0xc4c073822f1005 0x71c23e888f01da 0x79411f879b111a) (w 0xf441e383cf0e66 0x13942708787110a 0x5cc27a827d04be 0x79a073c0c504f2))) (q (q (w 0x9741e780e70dc2 0x31413c817304fa 0x36431940e789ea 0x12343f241c781ba) (w 0x230a0f2c4fd08b6 0x1fa2117c0cf01aa 0x69440543c7860a 0x13140f787ec87a3)) (q (w 0x125c2ca445b897e 0x14bc21a843306e6 0x14342038540886b 0x12362fd825888fb) (w 0x14bc203840b0b29 0x15562aa882a8e67 0x1e12259c52f0965 0x14bc2b147858a5e)))) (q (q (q (w 0x1e29780068ac7 0x15ca2b3c52f0acd 0x14bc2b445738a5e 0x14de29785368ad3) (w 0x171a2e2c52f0b89 0x14bc2e145c78a5e 0x15b6297856c8b87 0x20720eec52f03b9)) (q (w 0x14bc2ca47e58a5e 0x1fa629788708b2b 0x216a3f6c52f115d 0x14bc1d548038a5e) (w 0x207629788b28757 0x73a297c52f1025 0x1712409c0510346 0x1c40a1485b8a6e))) (q (q (w 0x69423a845280e3 0x158c2bb4871884a 0x5bc29b85ae911b 0x17142cb883e82df) (w 0x151a41fc5370ad2 0x15cc1ab48af8816 0x81e10381269167 0xfe62e0860f07f1)) (q (w 0x165438e82170f45 0xb241f883eb0fda 0xe2425f48c7859e 0x1da2257c4af0a82) (w 0x25446147698ace 0x1afc0ce87a89193 0x2bc3df46bf8536 0x140445347a987ea)))))) (q (q (q (q (q (w 0x1b841e987088f7f 0x18042fa82588dc3 0x229e15481ba8e13 0x232e12681930519) (w 0x1cf239fc2a70e7d 0x64c0df473d8a0e 0x11414f48cd8552 0x94c2674045853a)) (q (w 0x1232468c50f119f 0x14f426748d38ae6 0x235e05e80ec91ab 0xa6a46cc06b10e5) (w 0xefc14948db81be 0x7e421948dd8762 0x223402648df83e2 0xcfc06a83c4911b))) (q (q (w 0x1344270827a91c3 0xf40e181ae91c7 0x239628385268387 0xec2473c4470379) (w 0xd5a1d8c195067e 0xf6c29248e98816 0x3e416048eb8a12 0x23be1b784c691db)) (q (w 0x1e12478c36f097d 0x100c29948f382c2 0x132422548f58aba 0x22ea225c4ab0fc2) (w 0x235a45dc3c3017e 0x155c18b48d780b2 0x1eee15387ba91ef 0x6fa47cc38d0989)))) (q (q (q (w 0x23ee12c80330076 0x131247ec38711f1 0x232247fc3910712 0x1ae41e183c10072) (w 0x155620985549203 0x23e2481c7090789 0x15cc2fd88fb1172 0x23e61e183c10072)) (q (w 0x23e2482c38b0789 0x241e35c83c3019e 0x131a484c835076d 0xeda24cc7db0932) (w 0x17bc1ab819907b6 0xaf615e83e48fb7 0x12240ed856f099d 0xf041c687f49217))) (q (q (w 0x18441fd490d8816 0xd441fd490f8b96 0x244e243890a9223 0x1042429c3eb10a5) (w 0x127429349158c2e 0x22fc24288b2922f 0x16fa48cc19308b2 0x192215ec4cb057a)) (q (w 0x1ada48dc65f08fe 0xbcc3a987210612 0xadc2df430989e2 0x140417e82a2923b) (w 0xa8c2808720923f 0xe9c39d492188fe 0x10742a78103075a 0x104c2ad877f0292))))) (q (q (q (q (w 0x247c33b43a78dc2 0x66a1d6c71f0d6a 0x1c7e0de81c10416 0x22d638688b50e61) (w 0xc2248fc38b0b81 0x102c20683c50196 0xe9c48d43098716 0x1a9c35b86ad0faa)) (q (w 0x32c49083ad0cca 0x102c20683c505e6 0x24861dc83e90716 0x1f4a491c03b0379) (w 0xc141bd47d38aba 0x1fb446f891686f7 0x7542df4917880e 0x142c293492582e2))) (q (q (w 0x6fc0e9819a924f 0x24a638f88c502e2 0x205c18d855d0cd9 0x1ad437f86769257) (w 0x24be2de871e925b 0x1214223838d06ae 0x24ce2ad86ac9263 0x24a249ac2b1099d)) (q (w 0x159c29b85b50b5e 0x233446281bc926f 0x14dc46985af0326 0x1ad43aa86b69273) (w 0x1c0c42f871a9277 0x23140df493d8d5e 0x20c43f2493f837a 0xbc23f2c4c7046e)))) (q (q (q (w 0x6c41a49418436 0x1a642aa86a29287 0x251634986630d42 0x16524a3c4470e3d) (w 0xc843fa8845071a 0x252e29b85be9293 0x102c283856b06ad 0x112438f494d880e)) (q (w 0x16540ee83910b6a 0x253e0de81c10416 0xd5c22d85bd128d 0x2522190c1bd0642) (w 0x116e3fa87370436 0x1a9c33485550dcd 0x6ac05b8632928f 0x25461e986e49293))) (q (q (w 0x12ac3d849538fa6 0x25221b1c44106c6 0x1e1c28082a10db6 0xb7c3f447b184b6) (w 0x209411d85c506a2 0x33c483853711a6 0xd8c38287b10d5a 0x1c3427887550e1e)) (q (w 0xe406586b912a6 0xcc421383c30782 0x241e339869886c7 0xc141d3436386c6) (w 0x252605f872a874f 0x252432949558ede 0x1f544aa890692af 0xee41b883e906c6))))))) (q (q (q (q (q (q (w 0x234a1b1c3bb084e 0x26c003890b1232 0xd4c1aa8487099e 0x1ae419883630912) (w 0xe41dc83bb06e2 0x251a1b1c3c30782 0x24bc1b4490b87a6 0x17fa497c1bd088a)) (q (w 0xf7412c84cf0bf2 0x5c40dd494786a2 0x20d401181bc92b3 0x24fa4adc9430326) (w 0x17bc26785b1088a 0x1c9c0cc809b07ba 0x257601c8371106a 0xc841d2c23d0749))) (q (q (w 0x170430483218382 0x8c0de844708fa 0xf0c01c837112ba 0x11f24aec3c1067a) (w 0x26c1ee84cf0886 0x257400d89430e4e 0xf0401c8371067a 0x16c4494495d8786)) (q (w 0x6642f385ef0b66 0x8ec24f84be8b67 0x17e412c88b9071a 0x1c7c2da85bb0c3a) (w 0xdc42d980230382 0x1ec438245b38072 0xeb444c84f10d5a 0xd042678505120e)))) (q (q (q (w 0x66404d80cd0bce 0x25742d9801b1286 0xe41b883e90196 0x22ba2d9c3c30782) (w 0xa244a38709071a 0x20d401181bd0516 0xe4067895b1286 0xf0c1e085b306e2)) (q (w 0x1cc426d88988b67 0x96c23f82a10e1e 0x2294349461d9276 0x66230ec61d0d46) (w 0x24a62d788af8bda 0x6fc0de8023118a 0x1d54485870e92bb 0x250c0668743128a))) (q (q (w 0x1ae430e818b12ba 0xe41b883e90196 0x25762ae831a9217 0x19dc3bbc55b0eed) (w 0x1c3a4afc95d0e62 0x257c38689618eaa 0x8c0e08233120e 0x21a40678943106a)) (q (w 0xfa435c85b31216 0xf0c1e0803906e2 0x8c47382588b67 0xe3430087270bea) (w 0xf0c1e080390fea 0x1e1c49986b691cf 0x2fc44f84f31106 0x242e370891b127a))))) (q (q (q (q (w 0x246e351885f0d25 0xc6a485c90b0d32 0x1bba499c3e30ab6 0x1c3c3828473084a) (w 0xcec4aa89330db2 0xe9c34b46ef8782 0x1a6435186470cc6 0x8cc0c583a78dde)) (q (w 0x20d401181c1037a 0x242c43480cf12b6 0xfa406586b911ce 0xf0c1e0803906e2) (w 0x242a377c5b307d6 0x1c9c067838d0fea 0xfac377801b1286 0x32c35c85b30faa))) (q (q (w 0xee41dd837107d2 0xd8c1e183c10072 0xc5428b82968b67 0x22642ae895d04f6) (w 0x19643ea87250ddf 0x133c279824b0f96 0x121c383869d0e26 0xfa41b185b30912)) (q (w 0x16521b1c6e10772 0xa7a2d9c33d031e 0xe3425f489985fe 0x136c02248e7870e) (w 0x1fa429a87b105b6 0x77c0f4820501c2 0x1c3c05b81890c66 0x1d5441387970db6)))) (q (q (q (w 0xfcc1fa870d09e2 0xfa44a4865307da 0x11612d87070d72 0x1e42102c4270772) (w 0x1c14225c44b061a 0x2dc31980e10f62 0x1c343aa87970e1e 0x194c14c83e907ea)) (q (w 0x1e4612d84f30f96 0x1ab410287030772 0xd8c03582a90d32 0xd8e4a48654840b) (w 0xa7a00ac0e10029 0x22ca3d8c6e10fc6 0x1f8e05683ed07e6 0x7023f4c0191095))) (q (q (w 0x133a425c019003e 0x1ab2243c489090e 0x1b5c382493392ba 0x157427084e50a8e) (w 0xa2c0c987b504fa 0xcec27887971266 0x1e1a36bc18b0782 0x1ad44a487b589e6)) (q (w 0x24c43fa49338cba 0x1ae449983f107d6 0x6f401c83e9014e 0x8144808019003e) (w 0x24c61e183c104ca 0x9e44a487df0625 0xa2c39b865d0ebe 0x8cc36b8931050a)))))) (q (q (q (q (q (w 0x6400f884b037a 0xed41f480a71202 0x1b8413283c3040a 0x1f8c24988e68daf) (w 0x92c27184870a6a 0x29c35c84f104fa 0x1c32249c3c107d2 0xfd424987df92a2)) (q (w 0x2541e080390dae 0x124e13282050786 0xaa435687910089 0x170a022c49300d6) (w 0x208416984938436 0x1b5e3e887f50e6e 0x1e463cb885d0d59 0x18ca3e8c2350b85))) (q (q (w 0x3b40bf83d900a6 0x9e44ae866d111e 0x1b84278827d04be 0x24ce3e381c09263) (w 0x9e40af89310466 0xecc281879110d2 0x99410280a7077a 0x1b924a4c3c30196)) (q (w 0x6cc38f84470fea 0x10bc3d586e492ab 0x12c4aa81bd127e 0xedc06580ed07a6) (w 0x25561e183c10072 0x1cdc41088310925 0x255438684938fea 0x12c3f781c092ab)))) (q (q (q (w 0x1c324b1c0cb01da 0x25544b146d78dae 0x16d400382651226 0x15a429b85af0ace) (w 0x1ae41e183c10072 0x15a424986e492ab 0x124e1e183c10072 0x258e24187ab0e49)) (q (w 0x1b940df828b0e6d 0x3b41e9804b0926 0x1b5c4b183c30196 0x15a44a4895512c6) (w 0xf0401080391192 0x1ae41e18095076e 0x1141328205014e 0x1e1c26882a2808b))) (q (q (w 0x1cdc1e182db0196 0xaa435687910e1a 0x814053804500d6 0x7b413b404584ca) (w 0x143c170449382c2 0x124c41285c285c3 0xe3428683568daf 0x250a412c5470a8a)) (q (w 0x9dc0e084cd11be 0xba42e1816104ea 0x1b5e17086d7104a 0xcf4255847d0e4d) (w 0x25560b388349293 0xf0401c80cf0ec2 0xee41dd83710786 0x9c417487b692c7))))) (q (q (q (q (w 0x25962e982d70b86 0x258a4b3c045120d 0x1b5a4b1c76102ca 0x15a41dc83bb06e2) (w 0xf0c1e080390ae6 0xf0401c86b90ed2 0xbf418a46d78786 0x25ae357866f12d3)) (q (w 0x15140ae82af0b85 0x14c428284cf0f9a 0x5844a4896b09de 0x33413a827302ce) (w 0xf0c35c86d704a2 0xdc41f4855d0782 0x1f3642283b90776 0x7742da87e10335))) (q (q (w 0x132c12781ed0416 0x9d413b81c1037a 0x21143e681650036 0xeec1e183c10072) (w 0xd5a3e6c6b912c6 0x6f419e844708fa 0xcbc076804b0e3e 0xedc3c6863a8fc3)) (q (w 0x1e362ae81670fc2 0xdb41b9881911a5 0x2ac0588199069a 0x151a3f0c81d0bde) (w 0xb842e182e90962 0x2c4422856902c2 0xf0c1e080390156 0x21143c687e085d3)))) (q (q (q (w 0x2ac05885670b6a 0xf0401c80a7103a 0xfea3c6c3c30196 0x111c3f9847d06ee) (w 0x74c11d81bb0336 0x1e341db82e112ca 0x1474422876905d2 0x20743098569015e)) (q (w 0xe405885670b6a 0x1f3405583c30782 0x23444642e98d72 0x7dc3c6c1c108fb) (w 0x15220fbc6b903da 0x7dc16b82df0a1e 0x22e4469838d071e 0x152635c85690ba6))) (q (q (w 0x14740b3846304e2 0x7dc13847e1849a 0xb7c2e1807302c2 0xdb446988cb05ca) (w 0x20742f78199069a 0x2ac05885690b0a 0x1fce12684870d72 0x55a40cc2df10e9)) (q (w 0x122a43ac24d02c2 0xdac282853109de 0x1e3c1b483fb099e 0x7b40dd828b0326) (w 0x9c416b853303d2 0xedc1f4881910ea 0x54424387e10fe6 0x174c1748869049a))))))))) (q (q (q (q (q (q (q (q (w 0x15a42fd86130b46 0x2bc05880ab103a 0xe435c855d0f9a 0x259c28e83c30782) (w 0x9d412886d685d3 0x14161dd81670662 0x10940d484a3087d 0x19b417e89490e0a)) (q (w 0x57c0b286d7019a 0xf041e180cb0d72 0xee41dd8371065a 0x141438184ef0d5a) (w 0x1eda3c7c6e10e0e 0x9444a181bd061a 0x1ab4282878f04ea 0xf0401c80cb0d72))) (q (q (w 0xeec1b887070786 0xc3635c89630772 0x7040df88f311f1 0x12c31f823d05c2) (w 0x140c3b480ed00ba 0x32c35c83bd0766 0x1c1c1e183c10072 0xc3405580b1014e)) (q (w 0x1e3e0b388748a0b 0x7b40dd81930a91 0x1e3c138854985ae 0x21a4126881902a2) (w 0x17ec2d185d30a0a 0x2c4055881d0ad2 0xba4383830d015e 0xe435c851d12ce)))) (q (q (q (w 0x116a174c3c30782 0x2544186c3eb0592 0xdc41e0825104e6 0x1c9222dc3b90776) (w 0xb5a282c4850fea 0x111c2d987f507da 0x15b42db85cf0e3e 0x93c10584930b86)) (q (w 0x9d413b81bd0382 0xf0401c81650036 0xee41dd83710786 0x116c186870c8f9b) (w 0x94413a827302c2 0xeec1b887cd0dae 0x14141e086b90772 0x18041f583e4861b))) (q (q (w 0x1fd42b58137071a 0x1da43ef85070e6e 0xc3405880ab0ad2 0xf0c1e080390d72) (w 0xb942e141378a0a 0x1522186c737059e 0x1e3c138830d02a2 0x17ec2d185d31032)) (q (w 0x2bc058881d0ad2 0x21a412680cf12c6 0xba44b38505026e 0x1ae41e183c10072) (w 0x1ac1558698826f 0x1732022c045026e 0x1edc2a0891d071a 0x1c7a09bc8450996))))) (q (q (q (q (w 0x6f42e185b30b6e 0x143c157854485d3 0x6fc10b84c288b7 0x155433744c3846e) (w 0x141635787030e36 0x121c27f824b1131 0x25522a2c6b10e52 0x15261b886b902ca)) (q (w 0xfb40dd85b311f1 0x148c2e182d7046e 0x174c41a863911be 0xee41dd83710ad2) (w 0x9dc1e183c10072 0xaac13a824f099a 0xfb41f582d68aab 0x82c2b682e90b9e))) (q (q (w 0x6c0de81c10926 0x9d413b824f0aaa 0xeec1b886b90a92 0xf0c1e080390772) (w 0x17ac0cc44938556 0x15261b883fb0c22 0xd022aac5cd0bfd 0x66439385e7067a)) (q (w 0xdc42a48521099e 0x19e42ae86408bd7 0x10fc3a984a30e1e 0x1f7c370850509de) (w 0x18a424f84c10466 0x251c0cc84430bda 0xf741f584cf083e 0xcb41f486b90bd6)))) (q (q (q (w 0x17fc267441f86e2 0x17b419e85130a0b 0xb1c0cc87270bce 0x58420f87d707da) (w 0x9d4139815f02ce 0x124c0018251019a 0xee41dd83710d72 0xaac1e183c10072)) (q (w 0x8141e180cb0a8a 0x8dc2e1441f808a 0xddc24f44938476 0xfc41f586008a27) (w 0x184611c87d08a8b 0x1c1c358885f0e51 0x19060aa80708c53 0x1844105888d0379))) (q (q (w 0x19be35c85690b86 0x75c15a88490335 0x1f8c1c781428daf 0x14aa088c1170222) (w 0x18723c7c50b0596 0xd3448847b78316 0x84c10a81428f9b 0x83c10681428fa3)) (q (w 0x1c23f0c7d10376 0x50a038c7e105da 0x1844107820d02aa 0x1f861d284be841f) (w 0x133c22188458982 0x234c1fd849f07ba 0x127e35c80390f9a 0x1b410f812f0119)))))) (q (q (q (q (q (w 0x1b635c81bf111a 0x3ec2678443041e 0x165c30387850b86 0x1ae401c85690b46) (w 0x83e23e81be825f 0x4b60aa812d0115 0xafc15d823d0c81 0x12fa0ebc1d7099e)) (q (w 0x131c0eb82bf8886 0xddc1b7812f825e 0x9ac24f834f06f2 0x1614315860d02c2) (w 0x1f3446985690b46 0x25435c80390c26 0x1e1433781ba83af 0x21c262447d8d72))) (q (q (w 0x50c04184c4810f 0x6ec4468447010e 0x1c2041c6b90382 0x20c038c61102aa) (w 0x93c23e81d305da 0x15a42d185850bba 0x20e35c88d30c52 0x20430882af0285)) (q (w 0x111444681bb010a 0x20c13884cf125e 0x15a41fd83dd07be 0x1ae43e688d30c52) (w 0x11f403881fa8107 0x1774127826901f6 0x15a42d185970b0a 0x6ea038c6290d72)))) (q (q (q (w 0x181c0f684cf088a 0x2040a1408785ae 0x22340dd83df810a 0xacc267892f088a) (w 0x21c24fc2b5055e 0xde41bb807104e2 0x234c0eb8083069e 0x174c30987690f9a)) (q (w 0x1ae401c80950ad2 0x4b43e840838c52 0x15a42d1806d036e 0x55441f406d8d72) (w 0x170c0368611041a 0x18c267850b01f6 0x165c2bf816104d6 0x1ae404a85690b46))) (q (q (w 0x16d43e4871e80db 0xf0c1e080390ace 0xcf42ff806d0d72 0xfac2a28387071a) (w 0xaac053808307e2 0x14dc2b48769103a 0xe435c80950162 0x2bc1e183c10c52)) (q (w 0x9bc296812e80db 0x168c2c2816104d6 0x1ae401c88d30ad2 0xb3c0434083812a) (w 0x1ae42b485d308fa 0x20c0388271093e 0xdb41b9837511a6 0xedc41a834d069e))))) (q (q (q (q (w 0x1da440e82ab00da 0x1ae404a80390162 0x2bc1e183c10c52 0x234c29187cc80db) (w 0xed431d87a50c96 0x207430980b1015e 0x59c3e3871e80e3 0x159c2da80a70196)) (q (w 0xaac022806d0162 0xf0c04a83c10072 0x24ca041c6b9083e 0x59c41c847d03de) (w 0x2c431480a70196 0xe4155804500da 0x107c1e180950782 0xf7c44640838106))) (q (q (w 0xabc15987a7037a 0x20c12782710dae 0x159c2da806d02ce 0x1ae415580b10ed2) (w 0xe420f8095008a 0x83a036c3c30782 0x10ac25f40838d72 0x1c7c11e888c810f)) (q (w 0x133c2ff8087025b 0x20c10682ed0576 0xcf448e861d0316 0x4441c3838d071e) (w 0xfd408d81170fc6 0x14dc3b480cb07d2 0x159c2da85690bba 0xe448080071226)))) (q (q (q (w 0x1ae41e180950782 0x23409a811e8223 0x11140df888d029e 0x14b44698607099e) (w 0xd341a7836d0b7e 0x7540f881f503e6 0x15cc3b48171106a 0xe435c85370b5e)) (q (w 0x8740a78142825f 0x6fc3f5888d0436 0xd4407988d30f0a 0x3ce35c85690b86) (w 0x133a09ac387098d 0xaf407981d78a22 0xcbc217813506ae 0x1da40978163085a))) (q (q (w 0x1c48985370ae6 0x32c49986b90072 0xaf40eb85c281e7 0x15cc4698357106e) (w 0x1c48985370ad2 0xcbc21788e7025f 0x16bc0f588c5085a 0x133a09ac6b90a6e)) (q (w 0x20c44468607125e 0x15cc2df866f0c22 0x1c48985370ad2 0x111c25f41d78d72) (w 0x14dc2d7888d127e 0x20449741ef8d72 0xac415a8143099e 0x7bc0a7811f055e))))))) (q (q (q (q (q (q (w 0xdd446981d701e2 0xd341a7836d06e6 0x124a040c6b9106a 0x4b2078c6b90ad2) (w 0x4b635c85670b6a 0x4b419e8421025d 0x20419780f103aa 0x4441db80f3026a)) (q (w 0x24043b480071226 0xe404a80a70d72 0x5a2040c3c30782 0xfa430e890b092a) (w 0x7c0de83b70316 0x20405680190042 0xf0c065841f008a 0x11fc34c408180da))) (q (q (w 0x204035870f0d5a 0x1141e180cb00da 0x2060c685c280db 0xee41dd83711069) (w 0xd343e6890881e3 0xf7415a860681e7 0x21ac24981ba8223 0x2c40b28760825b)) (q (w 0x4bc42880f0825f 0x15cc30980f2826b 0x50e10d84c081e7 0xaec26784430981) (w 0x234c24381430a5e 0x23c43f041438d72 0x14bc15d84cf0886 0x121c28981430422)))) (q (q (q (w 0x64c2b9862b0c1a 0x1ca0a1c6b911a6 0xafc267414f8432 0x20c108852f0576) (w 0x20d41b6837306ea 0x5840a88143076e 0x64c2d1824d090e 0x3cc46988cb029e)) (q (w 0x1ae42b48585015e 0x7b4435866e8287 0x50c0dd8271029f 0x1ae407988d30326) (w 0x50e057824d090e 0x12fa0ebc6b90f19 0xb5c15a84cf0852 0xe341c781ef83ee))) (q (q (w 0xedc46988b902a2 0x59c038846304e2 0x15cc2fd824d0286 0x1ae42b485d30b46) (w 0x2040414143815e 0xe3c26780630a16 0x234c45c85ff069a 0x15cc2fd8537090e)) (q (w 0x20635c85690afe 0xedc0f9c3730a59 0x83e2b485450f12 0x1e8c108c20d0b85) (w 0x20426781b30a16 0x9bc107833d0bfe 0x15a4126848702c2 0x6ce05786b90a6e))))) (q (q (q (q (w 0xb3c337847d0101 0x5440d982710592 0x15a42d1824d090e 0x75a040c0af0d72) (w 0xb240a8838f0cde 0x12ec46988b900c6 0x1c4231883304e2 0x2bc0a1808102ce)) (q (w 0x17ec2bf85a3026a 0x121c09785730ad2 0x34c06786b9049a 0x24e2038c2a901aa) (w 0x29c1e080cb0f8e 0xaa41e180d5019e 0x13f41e340818d72 0x4d634c86630d36))) (q (q (w 0xa1c144821f0b85 0x1d54386414384a6 0x1f020d9c70f0d32 0xf040388205014e) (w 0x866025806d0786 0x87614682bb099d 0x87e34c89310e19 0x142421786fb0a55)) (q (w 0x234c0c98919114e 0x170a159c3c10552 0x58c217818d0f1e 0xd4c3e381c1037e) (w 0x15a405380cb0566 0x1ae41e180d5019e 0x24041fa83b71066 0x54c08f42b38552)))) (q (q (q (w 0x20d41a680808577 0xf0c06a86b9019e 0xaf6423869c8103 0x5c426781d50c0d) (w 0x20c0eb85ff0512 0x1f8c1c3838f067a 0x46c1f68117057a 0xf0404083b707d2)) (q (w 0x14dc2d785731202 0xf0c06a86b9019e 0xae408f40818552 0x1844129886b051a) (w 0x24e40c9888d010a 0x20d41a6837511a6 0x1ae42b482a9076a 0x8cc4af821e810b))) (q (q (w 0xecc2818081022f 0x29c06980cb077a 0xf0c1e08071040a 0x2562040c06d008a) (w 0x23ec107819305a6 0x207c41a8085069a 0x240404083f5076e 0x17ec1e08071040a)) (q (w 0x33c29b85af0ae6 0xaa41e180d50d72 0x864466408180da 0x1ae406780d511a6) (w 0x23f403683c30782 0xecc28181170782 0x29c06980cb077a 0xf040228071040a)))))) (q (q (q (q (q (w 0x149208bc06d0786 0x756146811b8996 0x207c41084930565 0x15a4040811707ea) (w 0x35406786b91202 0xf0c1e08071040a 0x32c1d3408180da 0x212c11980ad01a6)) (q (w 0x640de81930316 0x841db83e9003e 0xf0403882050102 0x1b415480450786) (w 0x1b616c82c0808b 0x1c635187770cc5 0x1cc435187970d6d 0x1c1c20186588103))) (q (q (w 0x1ab4415866c822f 0x83e0198922840b 0xd5c40e80d1078a 0x6f210cc40d0812) (w 0x83c1e280370062 0x87e03d814c841f 0x1c9c1b68373098d 0xace20480b111fe)) (q (w 0xae6487837711dd 0xae2102c2050e1d 0x205215cc8ff07b6 0xafe35784ff05fe) (w 0xb6613b81650e4d 0xafe28a8887057d 0xafc38d84ef10f9 0x1e0435a42ed8dc2)))) (q (q (q (w 0x165410482ed0e62 0x243c16c82c7059a 0xfa420286b9081a 0x1b3c10f420986e2) (w 0x19e436880df070a 0x81417982bf0d6e 0x2262102c6e1080a 0x13fc06f83c709c6)) (q (w 0x1cc435a870d0cee 0xdc41f48209040a 0x1c9443286b0840b 0x157438742098e52) (w 0x156c386421f8aae 0x2204102821f0e62 0x81610483b90776 0x13fc104c2ff0f25))) (q (q (w 0xafc20186ac858f 0xafe1f182c70c92 0x1cc435a885f0e19 0xb3410f82be859b) (w 0x1142028205015e 0x176442142058556 0x12240ed81d9090a 0xafe1fd890f0c1e)) (q (w 0xb664b4840f0ec5 0x121438383a3097d 0x203c35642ed8906 0x1f6216cc2d9067b) (w 0x14040d4829f0946 0x534021822b035e 0x13bc17e80df0536 0x157435687030cda))))) (q (q (q (q (w 0x10141dc83e905b2 0x1b841028045081e 0x102c203872685b3 0x157417643538162) (w 0x45e383811705db 0x19b431f80df00b9 0xcf402ec31b0aba 0xdcc2638233047a)) (q (w 0xef41d9835306da 0x21521a9c0a7081e 0xea408180ff00ca 0x157420e8123024e) (w 0x1ab433286490c7a 0xdac119823d00ba 0xedc1f482bf0572 0x29c057811706a6))) (q (q (w 0xef41d9850305b2 0x101c20784050d72 0x1b8410280450816 0x10fc100831280bb) (w 0x6fa032c3bb065a 0x3b402580570902 0x188c0c18065014e 0x6a414f84d904c6)) (q (w 0x8ac0d784250a02 0xa6c0a6818b0086 0x1ad43ff80e305fa 0x81429c805d0e32) (w 0xaac0228405077a 0x9442b940578dc2 0x18e413a8331115a 0x1760b383b90776)))) (q (q (q (w 0xe2c20687690789 0x9d402e833104a2 0x1760b386b90776 0x125c032c24f08f9) (w 0x108441c83e1099e 0xf141c588d306ae 0x20b419782190ed2 0x17440e80ab0162)) (q (w 0xaac0b3820f0d72 0x21041ed83fa81c7 0x184c07183b7022f 0x83c02e80af103a) (w 0x11435c805702ce 0x33c04e40578556 0x4bc08980f101c7 0xee41268273116e))) (q (q (w 0xeec44085490556 0x234a0d7c12f0772 0xf14100c2910326 0x934069840d040b) (w 0x3cc20842b98156 0xd3c3ed40f38c36 0x207405780f306a2 0x93424382b90156)) (q (w 0xb7c28782c0857f 0x9340b0826f02ae 0x232c29f844e85b3 0x1cc0fb432d8326) (w 0x133c15a82d703a6 0x9c40fbc32d06d2 0x3e41ab836d05b2 0xafc3f984070816)))))))) (q (q (q (q (q (q (q (w 0x93424382b902a2 0x173c2cf881d015e 0x160c00385990ac6 0xad635c80ab0ace) (w 0x93407980d30409 0x3ce055881d015e 0xa3c0c9853d0f39 0xefc0fb42058522)) (q (w 0x3e416c8271040a 0xdbc079840f02a2 0xedc1ed83fb0f9a 0x184c0578487056a) (w 0x158c2e7859f103a 0x159c2c180070b32 0x4bc02281af0156 0x15c155824d116e))) (q (q (w 0xefc10040f38d72 0x195c201870481f3 0x153426884fd0a62 0x230442241af8a2a) (w 0x7de197816708c6 0x53e0b3814f0f4d 0xf84267842903ed 0x18c430686b906ae)) (q (w 0x934243814f065e 0xe4c1c881ee829f 0xae40a8814f0712 0x20740578167049a) (w 0x2ac2b185cf0b3e 0x101c474414f8d72 0x45c1db832f029e 0x2bc0b3824d090e)))) (q (q (q (w 0x9c435c881d0c26 0x22dc07981670ec2 0x11402b824d025e 0xbac38e40578556) (w 0x7642428629081e 0x1ae4128883481e7 0x1044259844e822f 0x57430a80cd031e)) (q (w 0x18042e485950ae6 0x17bc0cc414f86ae 0xd040c7844e83b3 0x7642e381990bce) (w 0x133c1e2814f0722 0x58416485210bd6 0x45c243827504e6 0x22041dc83f10fae))) (q (q (w 0x45e35c82ab0776 0x124a0a7c51d1035 0xdc0df81990bd2 0x1c9c1c583c50062) (w 0x1ae41278267029e 0x17fa0a7c2ab041e 0xdc22781990bda 0x1c9c26783c50722)) (q (w 0x121c13985210bd6 0xfc43eb8117029e 0xaac1dd88810772 0x91438e41178d72) (w 0x253a0a7c4850c52 0x8cc105814f05d2 0x704266824f059e 0x6c13a8277037a))))) (q (q (q (q (w 0xfc408b800102ca 0x1ae41dc83bb1102 0xdcc41a41178556 0x9a426583b50a56) (w 0x2ac058826b041e 0x1da4482414f8d72 0x83c2b482190a8a 0xfc435c80ab0162)) (q (w 0x53c1db80f302cb 0x9ac10780070bbe 0x2c415586b9049e 0x1532079c1170156) (w 0x14b20a7c4ff05fe 0x4c404641d984de 0x6ec02683c5042a 0x11f4337871f04b2))) (q (q (w 0x9c416482cf0b8a 0x14dc155841103b2 0x159c2da85630aee 0xdb41b983750d72) (w 0x25340cc834d069e 0x20742f785fb0c36 0x121c05580b10d72 0x7be08b83b501e6)) (q (w 0x124a0fbc0b10e4d 0x17a41a084cf0a16 0x6fc22781990bce 0xe441e28031006e) (w 0x2c435c81f70716 0x9bc42981f3090e 0x3cc1da81ef041e 0x1141558057022e)))) (q (q (q (w 0x7ce06b83c483df 0xd5c2c9838b081a 0x2c435c881d000e 0x5540a041f78156) (w 0x165407d8235041a 0x6fc0ae84cf0a16 0xcc01d833f006a 0x16942ce80d1078a)) (q (w 0x3ee24386b906ae 0x5740ca833f0ccd 0x3ec2088507099e 0x1ae42a285c90c2a) (w 0x3ee1f883db090e 0x165c2e182ef11d9 0x147c267815d0bba 0x6fc22784bf046e))) (q (q (w 0x10341e28031006e 0xe2c1c483910816 0x58413781f701f6 0xedc1ed83f102ca) (w 0x2ac079848703de 0x15c3eb8045022e 0x127403240f38556 0x234c2108839099e)) (q (w 0x1da41a883e1078a 0x2c4055821903ee 0x20cc416820f00ba 0x11435c80f302ce) (w 0x20d202ec0570556 0xfc42f583c5019e 0xee41dd888104e6 0x22dc243812f0fae)))))) (q (q (q (q (q (w 0x20a032c2ab049a 0x14bc0c687a3041a 0x15f4126816100c6 0x9c2079c6b90ac6) (w 0x133c28580f30a42 0x10340a884b506d2 0xe2c1c483930722 0x121c3eb83f10a8a)) (q (w 0x158c2cf8569103a 0x93445b80650156 0x3ce155812f0d72 0x214c0c9826f0259) (w 0x15a41f084cf06d2 0x19440e812f0156 0xaac1268487116e 0x45e30d841081f7))) (q (q (w 0x3ec08b834d0331 0x253407983b70572 0x1ae4032881d0bde 0x121c0978057008a) (w 0x174155824d116e 0x1e9c10687a280cb 0xb3c29b85c5031a 0x1d8413880ab0592)) (q (w 0x121c45b806502ce 0x15c02e824d025e 0x1a4a02bc6b90556 0x1874369880b1276) (w 0x6f4223884e80bb 0x1ae42e685bb0e3e 0xfa402e840f03e6 0x62c35c85c90b22)))) (q (q (q (w 0x6c2df891d037a 0x66400b80030046 0x1ae42e685c10bce 0xeec1b888810496) (w 0x16e438f40658772 0x1da42c980230036 0xf14224809b01ae 0x1941c58391081a)) (q (w 0x1961dd84cd0d72 0x83c45785af1249 0xdc403280050002 0x1a62032c3b90776) (w 0x3ce38686ad104e 0x1ea07dc0e10c65 0xbf40a6807500f2 0x18cc20780e10cda))) (q (q (w 0x1e5c3aa80b70e1e 0xfa438686ad0d32 0x1ac02b8045080a 0x1c0c34c82990772) (w 0x19403ac06b00ae 0x1961258057008a 0xee41f482ed0e0d 0x1940228725080a)) (q (w 0x3bc066809c80cb 0x14ec255850480f3 0xdc494893e80f7 0x41c583c50062) (w 0x45e000872701df 0x1dd435182090d25 0x4b627184e1043e 0x4b4350825b0d69))))) (q (q (q (q (w 0x6c0de818b00ba 0x1e42b980170046 0x17620286b90822 0x1ae424383710e4d) (w 0x4b61dd88810772 0x6c06b83210789 0x164409680030046 0x185402e840f0c16)) (q (w 0x45c1ab890f0b92 0xfa435c848706e2 0x1761dd88810772 0xa8c06bc04310dd) (w 0xbf406f814d125a 0x172096c6b50cee 0x176022805700ca 0x32c18487b7089d))) (q (q (w 0x10341e289450e86 0x1741c583910816 0x15c02283b907d2 0x1ab412d869880bb) (w 0x15c02e806b00ea 0x103408b88b280bb 0x8439340658812 0x1a4a03ac409081a)) (q (w 0x1e44097c6a3058e 0x1ae43934155843e 0x57c10741618042 0x1c4c04b894b04fe) (w 0x29c35c81db090e 0x59e05487e282cb 0x1f7c0538791120d 0x1ab43cb869883b7)))) (q (q (q (w 0x15c0ed41ef8e1a 0x155c097405d80ba 0x95403c41db8d46 0x256c12c407980ca) (w 0x172403c85f30006 0xf1415e8117121e 0x2204069840f081a 0xee41dd837107d2)) (q (w 0x33c3f840798552 0xf4c25083ae83ef 0x19e420e8533100a 0x258437087550e36) (w 0xaf410f884d070a 0x7da100c4050d72 0xf12102c25511aa 0x6c0de82590512))) (q (q (w 0x81426785730046 0x6f2104c40b0bfe 0x22fc2b980230036 0x6c11d81c08417) (w 0x143c2b987330046 0x64c2ff8209040a 0xd5c2f9820b031a 0x1ae408b85cd0b92)) (q (w 0x92c37742158816 0x80410a84870e0e 0xfa4440890709e2 0xaa41dc83bb06e2) (w 0x80637086b900f2 0x1cc410ac55b10ed 0x47210cc70d0cee 0x7040f6823902a6))))))) (q (q (q (q (w 0x1ccc011801b003a 0x81428780fd0ae6 0x6340c985ff0412 0x16842f985990416) (w 0x17342e485cb06ae 0x45c10c840b121e 0xdc403c82010e4a 0x1ae41dc83bb1102)) (q (w 0x84469401b8552 0x1e610f8282803b 0x47637087e70629 0x29c2078079120d) (w 0x24fa100c7df0036 0x8e60c882358066 0x3540c882350789 0x61a11ac5a90ace))) (q (q (w 0x64c12c41878946 0x179c11c820b0be2 0xd543ed81990b62 0x20ec2a74245869e) (w 0x12d422684a9099a 0x914208424f8326 0x1ae411a861504cf 0x1e603c86a284d7)) (q (w 0x2a40fb82db035d 0x87c010840504d6 0x24520d7c0a700f2 0xcfc45f8007048a) (w 0x8435c81af0326 0x10441a78834835f 0x25406a82350c2a 0x8435c81af078a)))) (q (q (q (w 0xf1404a8834835f 0x6bc1a6838b01de 0xbe20d7c0210d72 0x1b840f3426b8dc2) (w 0x9c637082f683cf 0x129a0d4c6e10351 0x1b8431b42778dc2 0xa0e370829684ff)) (q (w 0xe6a0dac6e10369 0x1b8400642978dc2 0x88e3708222801b 0x90214cc6e10f05) (w 0x1b8400842418dc2 0x4e37080128023 0x1daa151c6e11105 0x1b8444742ab8dc2))) (q (q (w 0x68637081a0856b 0x1c1a15cc6e10d7d 0x16ac24942bf90ba 0x22dc11c88fb04a6) (w 0x8d400e82398be6 0x124c3e742c78042 0x14fc16f815d11ea 0x2a40fb82050c8e)) (q (w 0x102c34c869d058e 0x173424d84c085af 0x17fc0ae85c30926 0x8140c6853f05be) (w 0xafc16388bf03ee 0x101c05386b905ae 0x6c10081af0816 0x2d78552))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,963870386419851397),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,6752210975542492561436),(13,168800160675839940233240607665914479190036),(14,252563344687448504474666156038),(18,12147826821),(31,9076843046387410083975),(34,50779349004306307181355049),(43,50779349004302458756177961),(45,92918800089233),(46,3407751859117066822048974518009897),(50,79328117737031995728575909032005172322423749023514628),(51,120957890175109),(53,15099961385),(54,52507021154371139899619777536921403418),(56,8301845577867704303646),(58,2150183034710132432621166083170325),(60,1144053403506163764),(61,14905541229739600764978),(64,9371612591466857545780),(65,1159747649986576731346121217919306581141405700),(66,6076884335794808633976547428017270797128859793317693153656836),(67,4058752126109329522725),(76,10404368998033204142103),(93,134154714259603),(100,954862087519248519),(107,1112489724550111375),(113,3209981194294503047187),(115,14295670953),(119,141574081916102050042008633989984556490759),(120,30226281734106831722168324),(121,1008896484806410292),(124,1059403828155306259218033078238254245192187908),(125,1008906931979567236),(126,1270082716897075218),(131,9224227823600260079763),(136,15053110685878018875453),(139,9683608122196288601960392003058643353143500677127),(141,68726725247027),(142,1153061707440365716),(150,76170517805334264900141086),(151,77380587507735645993222196),(154,77380661420812728787173406),(155,21103401202440462021043841292199944210),(161,8032106581893267862889342724923406),(167,1153061709118423223),(170,9335052381786625982516),(171,11601851321933478112127283614826985679610540244996),(172,10847144907794660253702),(173,15089697890763104739346),(174,218259904036963),(176,32040223973969267557703701),(178,2040764567879736838734399338906848013142106116),(179,262471398990104467994314973190),(180,3984965149810598518789),(182,3726494533608875917317),(183,247607956756593339174915981316),(184,10773348927599370608644),(195,76473302878739515617616004),(204,1459221259950268420),(205,10847144912193109417990),(208,1040433780048076967),(212,1040435979809554582),(214,609136625549358428175966994566),(215,189328586578464700329621381306093179229272336786243605),(217,1008927271266779188),(218,140200551833772),(225,1035925232752582793),(227,123155973857412),(234,37782916774042337309810726),(235,1159747649986576731345516755009499266554052612),(236,4612172457768235868181),(237,9335052399378812026932),(238,1769972931565568044),(242,77077544414117043620905126),(243,12483674284),(247,1008887688713388084),(249,84023554511967215847358470),(251,391847256200241171),(256,168800160675839940233240607665914479190047),(258,38387010762492720483590163),(259,1067474069576982676),(260,20541153634933022055574823531350588447253823550984665073786886),(261,67958890870525027017198196204792758278),(263,3837314611288245305351),(264,14610298722576975142956),(266,17114603679),(268,138546921832478),(270,3615827581615103950886),(271,17249050750),(273,1153060608130064552),(276,1107986125795221654),(279,215421516141055859897210675204),(280,16040902799),(282,534941162792116850352117637641287260848132),(284,293338908226986458673396316417528754294593506909413380),(288,12483698833),(290,637592982562721881297641930290839706728731993324409659396),(295,5192928275054083547759193950183465),(300,1468229558850871302),(307,143987976721747781025447027033329479712654052831486677333238333444),(309,17114325164),(312,12819202207),(315,76171329691790631067287748),(316,12148048020),(319,17114833125),(321,105015844151461),(331,1148518522441531542),(332,9445872510600199151790),(333,104465886920854),(337,140749636329620),(341,12483698857),(345,1182081069604039128553248207545845607783718933),(346,11812569247),(348,9408695262137929769110),(349,713081270135974587591544668172),(350,990861195576434740),(351,139100368830571),(355,649855940684509565538185385694696914019977482774167855122),(358,138546921832502),(363,189328404080321813835475829964848991390561898148036649),(368,69825297080351),(371,4686017978109585170463),(377,105011816611870),(384,249),(385,9445881505701805940886),(390,8032148677598882970545627991564341),(398,80273342496835),(401,216060880781411),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,13503584176538181550126),(411,1067469673342738564),(412,1026937276964839556),(414,1490998),(416,213861857525859),(418,963883583378350214),(421,69823140833611887920095368),(427,15053020595190753755202),(429,112709740839044),(431,113809252466820),(433,8412706189046654468124),(434,120406322233476),(435,999899734335545494),(436,224307217989731),(445,1148557008704356511),(446,74959230559260181256658999),(458,139654017458350),(460,40878466961410820634091620507504132230),(466,12396576851988689854505),(469,1393962650317419330517230361919151664936402950),(470,76169005032684441536217118),(472,4464575992130506661895),(484,76473561092595009954095198),(488,1148544910854865065),(497,2080894),(508,262471399174598936929398964252),(511,633901773896676366566932848812),(529,100616656642183),(538,17614380564842425028692158333682303012),(549,6752183940747769995358),(554,1071984270166769830),(556,495452590638030889),(557,69825297096763),(564,1035953266741813289),(575,140200014946454),(579,876594),(581,130307430383788),(582,1837524728295251974),(583,15235195044),(584,572025877991768095),(585,1783483730447704105),(588,563007133730840624),(594,136901480063140),(599,572024230133956687),(602,4058752127206894788649),(603,1040442026653720711),(606,139654017433774),(609,32644834412681078973472776),(628,77078356151936474907336882),(630,136901345820820),(652,140204578291884),(653,4219236426774196408931560109162628),(667,1823994134176776196),(674,119688268305299409180672066),(679,1153061708313116862),(680,125355601207437),(681,77078245480485827631570966),(682,262474119626695511910847709250),(689,1751936540138848260),(690,1556529),(691,1769950938648330244),(692,1787965337157812228),(693,68727664713805),(694,1751958533056086060),(695,14757656497436332810258),(696,3318039),(697,1842008532686258180),(698,75566866777478066511241399),(700,3252489),(701,3350793),(704,3350797),(708,3252501),(710,3318037),(711,3350805),(714,262470492037476332793191841836),(717,3318043),(718,3350811),(724,3219749),(725,3252517),(726,3285285),(728,3350821),(729,144296839210555928168030771995941166981159),(731,3252519),(734,3350823),(736,14352044320389790793794),(737,1783483730447679532),(738,1819512527466643500),(739,1842030525603495980),(740,14499618272979467206722),(742,14942340130748496445506),(744,3219773),(747,3350845),(753,3350847),(754,756685010740740136),(757,1182075623922992485173781906040528981559836676),(762,3252551),(763,3285319),(764,3318087),(766,1153060604975915181),(767,222108194734179),(768,14610298737421724516418),(769,140204712960173),(770,4612176960270029594628),(776,14610298719827592028177),(780,1026900988382969956),(783,109960961769604),(784,954843394345042004),(785,1134987379439861884),(786,981902380337037398),(787,819735405523927094),(788,8456593462),(790,1035908187637710950),(793,123155101302916),(794,810728206269186100),(823,144297004714941533521980218647653612830724),(825,15100969012),(829,9335097462319832539309),(830,125906632220841),(833,1117012568181407864),(842,1116993323036344440),(850,8560329705973257527465),(860,67),(861,544968543952085012),(864,122407650373614628820762655),(866,1144039658134380649),(867,125357748330601),(868,1026937271394050132),(869,10134208599),(870,1116972980930379896),(877,134152566751365),(889,981901280825409620),(895,100616455315606),(900,262474119257666047147430658054),(906,1026940575633997924),(910,69827377872958),(911,5963285945831437142463892603076614),(913,1099003665954807976),(915,262473514794756239832709087236),(917,8412706189046654935188),(921,2576128491667288936085707345477676),(922,99517144998021),(923,69827377741886),(924,572025877991710751),(925,131401304367238),(926,69827377815614),(927,544969643463712790),(928,3210012722792375951391),(929,9297726534876007923742),(930,69827377725500),(931,69824827088918),(932,69824827285535),(933,16577372308),(934,134702322122872),(935,2031736),(936,120),(937,140204713083100),(938,140204712886453),(939,15034032212),(940,1835092),(941,84),(942,86),(943,9297978755151536250903),(944,544965795038658580),(945,1294366),(946,1153061709319930092),(947,1139515171880190106),(948,19949268407121976427069444),(950,12080578612),(951,1277980),(952,109961162686516),(953,99517413531796),(956,4612172464368527310884),(957,855784545856962695),(958,9335097462319832473764),(959,1148541610709139598),(963,134152700993684),(964,20771337617170997999964174930765987844),(965,855784546259771542),(967,563009333223710749),(968,139100368830518),(969,9445881522749001416894),(970,1044934630963486856),(971,139100503318676),(972,563017029805056045),(973,1433767),(975,270246767659229220),(976,139654017376430),(977,279253966913970214),(980,4612068857384821760029),(981,69827377856604),(982,134152700993700),(983,12752068753),(984,1107986125593870486),(985,563007134804508732),(986,125906363785364),(988,13221199957),(989,544965795038674966),(990,990879339733221523),(991,1040432131183288470),(993,9999974485),(994,68727664844892),(997,134152566751389),(1001,9335079445721897148584),(1002,68725181227028),(1003,68725181423645),(1006,7181500464),(1007,2064508),(1009,2150165700526935801809428260470790),(1010,309517654655811806193758052380),(1012,3837174991453258162181),(1013,495453140528439334),(1014,2576128490155799620174094440783916),(1015,12147916837),(1018,69827377872990),(1019,74357424264358147099336872),(1020,68727664844860),(1021,9076838540034976899143),(1022,563007134804508708),(1023,9372081014208897974367),(1024,12148048029),(1025,15453999626671632325760431472930643974),(1027,1107986125593763990),(1028,48851238468251133071095738901568192518),(1029,140200014921894),(1030,549499084701474866),(1031,15100985398),(1032,1026918033095172228),(1033,1044935730676441223),(1035,12282364063),(1036,69825297080375),(1038,15089819494550180372486),(1039,8389484636),(1040,68725651234845),(1041,69827176046639),(1042,1010197459362776192571587182654),(1043,139100503318692),(1044,571989592027619366),(1046,58830852235300),(1047,252231818991230998),(1048,68725651152941),(1049,68726255427661),(1050,30225949706249592599789572),(1051,468430992873758767),(1054,11732696752056516853790),(1056,468429892825489444),(1061,3837174995301750185989),(1062,311992929939422357805041467422),(1065,68725584339004),(1067,77078245480477032680317118),(1068,14295670962),(1069,262463237744553761983627837444),(1070,139103321890964),(1071,17114603703),(1072,15100870696),(1073,1026913082138239016),(1074,17114833079),(1075,120956816294021),(1078,125906229543060),(1080,9076870067985376010409),(1081,1376296),(1083,17181958303),(1084,9408830369026970452008),(1085,6087988553658181394524),(1087,59380540940324),(1088,52232909922324),(1090,125906229469332),(1092,544996034964398118),(1093,999903581552361607),(1094,2435051291319650533380),(1096,4612230984222426505236),(1097,100616656552071),(1098,67076786413621),(1099,9003056070092773687460),(1101,17181253777),(1102,9335097462319832506541),(1103,120958427046042),(1104,10067443733),(1105,82472499585092),(1106,140200014823574),(1107,36573843213834234657816612),(1108,139654017433777),(1109,74961665921338910543364244),(1112,1040457421293019305),(1113,262470492037476332790507159556),(1114,138551216816252),(1115,391843957598208007),(1117,5030592243528567699616438646718551),(1118,1139511323186798761),(1119,391843957598109715),(1120,13503584176538181550119),(1121,19949194611137382822494212),(1122,10773348927599706152964),(1123,172884213733436579276844224387677927432245),(1124,19949194611138482535448580),(1127,67076786446391),(1128,69825565515831),(1129,30830486412040401280090116),(1131,92919269867653),(1132,15100870713),(1133,104465886920863),(1134,2454426608218827128124894301577254),(1135,468429893160902701),(1136,56630687752199),(1137,16577372324),(1138,69827377856572),(1139,59380607868999),(1141,68726725271643),(1146,139104060448925),(1147,140204712640688),(1149,807168341448865030436876058665),(1153,2150187984959132308635026756648966),(1154,52232641437718),(1155,1474612),(1157,66496454669535249728700444),(1158,69827377684559),(1159,307041169708493860410606764060),(1163,95044101807836033148280069631324533193782702654349367),(1164,1148625866756142866285768114191956277628813316),(1165,1013408880661020724),(1167,117571947095157761389420610),(1168,5111615385245555927901171704315924),(1171,68726724984891),(1173,139100503277598),(1178,67076786462779),(1179,1159777602145984871263846645736545161048014852),(1182,125352782102582),(1183,5922721126019670882801484392628228),(1184,11732696745459447185438),(1186,6641395388261832491038),(1189,163425616602537183589726994436),(1190,1010197460063806521014512951362),(1193,8412728728486141034620),(1195,8412724224886513664028),(1197,141574580477985279700171504205927859503110),(1198,16980385968),(1204,17181368479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2449617,get4 s2449617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2449617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145410f87550269 0xedc1f480a700f2 0x15c00d8201035e 0x147402e82a9008a) (w 0x130c17841358362 0x186c12980190bc6 0xa44461837706de 0x1f8c42684110526)) (q (w 0x22fc470838b077e 0xaf409a8193049e 0x6bc1db83e907b6 0x101435c821f00f2) (w 0x6c05382010552 0x11402b851d00ba 0x1b42e341358362 0x166c1b480990bae))) (q (q (w 0x8ec29d807b099e 0x6341458289097e 0x6400f884b037a 0x243c117837706de) (w 0x35448382bf0fc6 0x80435c83c5012a 0x101c02b801b014e 0xedc02281350816)) (q (w 0x6c428e805d0552 0x171419188d080db 0x20bc11d85f30bf2 0x6be000884b04b2) (w 0x6bc11a823911a5 0xaa409a840b0d72 0x29c15f806d077e 0x15c28e805d0036)))) (q (q (q (w 0x9620d7c1b1008a 0x1410285ff0bf2 0xaa409a840b035e 0x114036851d00ba) (w 0x6c402b89070362 0x1ec129849280db 0x18420d7c4bf098e 0x15a444681b91052)) (q (w 0x7b415d41b98d72 0x143c07e866f0c22 0x6e449f8289099e 0x1c2cc8569118a) (w 0x6f635c85630b4e 0x17140eb811503f5 0xa340c681b700e6 0x14dc267850f0a7a))) (q (q (w 0x57c14041b78d72 0x13c412582890376 0x47c045815283af 0x55c0c681f100e6) (w 0x143c07e81c1037e 0x6f40eb84cf036e 0xd5c1b6837306ea 0xed405382a9057e)) (q (w 0x25400385990ae6 0x6ba003c6b90042 0x1a741ab836d06e6 0x16841b4800700e7) (w 0x15cc2b485370b06 0x25406a822f046a 0x1b401082d7078a 0x80400d82a90d72))))) (q (q (q (q (w 0x101c28e805700ba 0x6c402281350816 0xa3429f84b4800f 0x57c140824b01f2) (w 0x13c415f81b90376 0x24fc09a840b014e 0x1ae447085630b4e 0x840038193117e)) (q (w 0xaa402280570036 0x1cc0d8851d00ba 0x8410585690a6e 0x101c02b801b0d72) (w 0x22fc02281350816 0xaa4003819311c2 0x1b60d8851d00ba 0x230c0b382bf0d39))) (q (q (w 0x238403683b70fd2 0x102c0038193117e 0x11400d80a7026a 0x17415486b900ae) (w 0x872003c1b10a3a 0xdec34d406d84a6 0x133a039c6630d46 0x1fa4059408b907a)) (q (w 0x22c0fb40f9917e 0x82c2b9818d012e 0x2022045c5e30042 0xb540e9883103e2) (w 0x17cc2fd85d10b7a 0x1ae446483c504b2 0x47e0fa817081fb 0x1a6207dc0db01f5)))) (q (q (q (w 0x4d635687030f6a 0xac42b7415380d6 0x169c2d68341099e 0xf844758853023e) (w 0xed402e881f02c2 0x3bc10780050042 0x47e0d8804500ae 0x25c2f38341099d)) (q (w 0x5841f087890332 0x6c402e86b9008a 0x1da20abc11f0042 0x1ac20d7c6b9012a) (w 0x24120b2c69d02ca 0x11408f8157035e 0x6c402b802102ca 0x55e018893e823f))) (q (q (w 0x23ec0dbc3c5006e 0xf120dcc20f118a 0x6e40d781bd84b2 0x185430b85a90bee) (w 0xd3c1b987ab0822 0x15c022811f069a 0x841da81b100ba 0x43c08a8140823f)) (q (w 0x15b4106852d021f 0x7ac2c680b30f1e 0x24fc0df85a70b5e 0xf1401980350076) (w 0x54c002820f01a2 0x18440464035814e 0x24dc2b4878f111a 0x254098813d1192)))))) (q (q (q (q (q (w 0x3f4296403b8d72 0x17cc19184cf0a16 0x7412c80a9012e 0xdd401a803b078a) (w 0x103403a836d06e6 0xed40108165023e 0x54c02e80450d72 0x760d88057014e)) (q (w 0x17042d6838b036d 0x2cc0b285870b16 0x635c80050002 0xf1401ac38b0e11) (w 0x23635c81af0077 0x17242b8838b03e5 0x7c38f85b50b76 0x1ae404680030032))) (q (q (w 0x1ed435840038002 0x54c001869d0e26 0x8dc2634003814e 0x240a046c4bf0666) (w 0x3f635c86291192 0x3f400c801f0e3d 0x103431485450b6e 0xfc40008003081e)) (q (w 0x741db83f507b6 0x1ae402b805d02a6 0x605381b1008a 0x35408b82450789) (w 0x6c435c8057008a 0x1ae441a80038552 0x6407788348033 0x11435c80570152)))) (q (q (q (w 0x8400082a90362 0xbc415785288033 0xf8426783690bc6 0x7e43f6401d909a) (w 0x7420387450f56 0x25c45f81f7031a 0xf141c580031186 0x15c0228019045e)) (q (w 0x415481b10d72 0xed440f8021076a 0x15cc0ae82048007 0x102c08b83570c02) (w 0x1c3410a8731080e 0x15c00187250cee 0x1c0d880450d72 0xe01080010552))) (q (q (w 0xc8c2fb81b90115 0x185430b861b0b52 0x1f7a00cc0210822 0xd3c1b980190f56) (w 0x15c0228003069a 0xaa400381b10d72 0x472001c3b50002 0x10340b040198ab6)) (q (w 0xc0d880450812 0x1c4c125886c803b 0xb1a010c69d090e 0x103435c87e50152) (w 0xdcc1b680d3078a 0xc1008021003a 0x415483b5008a 0xe0d88057014e))))) (q (q (q (q (w 0x1ae442683f10431 0x8ec399401d87b6 0x133c46182531096 0x5740c8818d040a) (w 0xfc42a2858f01f2 0x15c4a6850707ea 0x6c402282a90d72 0x2b40dc816681fb)) (q (w 0x180448785b10bea 0xf6c35c805706ae 0x4760d88045076e 0x80c03482410569) (w 0x49c13c81010052 0xfcc32e86a1113e 0x3f433b811d06d6 0x6c402b8045003a))) (q (q (w 0xedc1f480a7000e 0x7600082a90006 0x16742e380990581 0x147c29184cf06d2) (w 0xa24145823b097e 0x8bc42587e9031a 0xf6c35c805707ea 0xe240018391076e)) (q (w 0x11400e838b078a 0x86400082a90362 0x114003801d0816 0x8ec260401d8362) (w 0x133c16e851f0b8a 0x233a04cc09703ee 0x8ec42540fd8a16 0x2cc1548098823b)))) (q (q (q (w 0x63407e85c5023a 0x57431780f91182 0xfc42a286c10b12 0x103c206820107ea) (w 0xedc35c8057003a 0x11400082a90006 0x1f2c32c40018362 0x1c9412584f307ea)) (q (w 0x434e84870e26 0x6c402b8003076e 0x8cc0dd4001800e 0xe13c831302be) (w 0x15c03582a90269 0xa00ec0a70362 0x65441a400385e6 0x2a405386b90006))) (q (q (w 0xe1fa83b7015a 0xcfc0ca81570789 0xa04cc5a90ace 0x18540228411069e) (w 0x1ae405480ad0132 0xf12001c1b100ae 0xd341c580ef035e 0x26400180008133)) (q (w 0x7405683f5076e 0xe0d8804500ae 0x156c2a782310299 0x198c35180df061e) (w 0x15c00186990d26 0x11040d88045080a 0x5c410740038002 0x20c424985ab0ad2))))))) (q (q (q (q (q (q (w 0x6c435c80570932 0xc03a83730f1e 0x2a40d880450d72 0x741fa83b7015a) (w 0x141c2b581608007 0xedc00184070816 0xe0d8804507ea 0x1ab203ac7870d6d)) (q (w 0x13cc03a80190f0e 0x138c3fb4075927a 0x13fc17f814f0632 0x1a6434986a30ab6) (w 0x222c313409980ea 0x6141208249044a 0xc4c12e825f0302 0x199432487cb04f2))) (q (q (w 0x13cc39e82db0f0e 0xfa448380ef86c6 0x141c2b58161076e 0x26420784070816) (w 0x11420280570006 0x422080a70362 0xa3425682f08007 0x12d422684cd1042)) (q (w 0xe2c13340998326 0x8d430a85db0132 0xedc0228573129a 0x1ae43f488c307ea) (w 0x22fc47081b100ae 0x7400180010326 0x4fc04280828133 0xf141b683750266)))) (q (q (q (w 0x11406980650526 0x15c35c87e91186 0x64c45f88e10362 0x230c1fa83b70132) (w 0x64c45f88e10fd2 0x6c435c80570006 0x15c010801d0002 0x1c3ef80a70362)) (q (w 0x17d40c982088003 0x1f2c32940038416 0x1ab4279825b0faa 0x6c402b87030d32) (w 0x5432440078002 0x242c05f80c3016e 0x1f541f4891b00ea 0x6c402b80070772))) (q (q (w 0x15940e040078002 0xf8c3b18023060a 0xeec076804b01e2 0x190c10a865e802b) (w 0x33c00a80bf0ca6 0x21341c583c50196 0xeec35c8057022e 0xee41f880451102)) (q (w 0x1c15487d50362 0x85433840158002 0x5600a87070e52 0x954071813b03ed) (w 0x45c4ad8708803b 0x6c435c8057008a 0x2fc00c40218552 0x8438387290cb2))))) (q (q (q (q (w 0x34c20683c5003a 0x11444083bb002a 0xee41f887d50362 0x241c00080070552) (w 0x172003c1b100ae 0x11400380158036 0x1e00081b100ae 0xa6c14f80d70299)) (q (w 0x190c12d80df05fa 0x5742a2401b8c92 0x1e1c12584cf0d62 0x6c05f87cb01de) (w 0xfa4283836309e6 0x219a00dc6b90362 0x79c31a831303fe 0x8ac08080ff0086))) (q (q (w 0xbf414d8149029a 0x1a4c323866301be 0xa00dc3e90036 0x25342a285cd022e) (w 0x102c20386b900ae 0xfc428381b1008a 0x13cc3e540038552 0x1964125869d003b)) (q (w 0x6c00184870e26 0x15c1dc87d50776 0x102c2078001080a 0x540d88045000e) (w 0x6c402b80450002 0x1ae406888c88003 0x12543f787788007 0x560358699000f)))) (q (q (q (w 0x43c1e2820d11f5 0x15a403783b101a2 0x180442685950bea 0x83c4a584ce8037) (w 0xf84475842f0852 0x10bc00d852c8043 0x18042b4820f02c6 0x10bc25f401b9042)) (q (w 0x10341e281af041e 0x6c1c583890722 0x1ae402b80150042 0x2a405381b1008a) (w 0xedc0008833015a 0x56c406401b9042 0x6c283894d0f56 0x15c02283b71042))) (q (q (w 0x2a400081b10d72 0x8646f82d48037 0x12e2d988370375 0xf141c587090b2a) (w 0x10bc24e820f1192 0x214c294852d0a16 0x6c435c8057008a 0x41db83311066)) (q (w 0x196285802080bb 0x25c3848421099e 0x175c1e280b3000a 0x18041ab80030b12) (w 0x230a001c6b9109a 0x10a410784cf012e 0x1ae41f088eb085e 0x1754032852480df)))))) (q (q (q (q (q (w 0x83c2c6842d085e 0xf1404a81af0166 0x1bc001838b081a 0x11402b801500ba) (w 0x20cc00d80a70362 0xe00083b70662 0x10a40598097099d 0x141c4a687ab0b1e)) (q (w 0x1141db83310006 0x40d886b900ae 0x1a62001c3b90036 0x1ecc000401592ae) (w 0xea00dc003076a 0xf6c35c8005012a 0x10c421083f1008a 0x6c400183b50a46))) (q (q (w 0xe44043403b8002 0x2cc2c385c10712 0x5a421884370076 0xf6c35c801b0a46) (w 0x41fa83f1008a 0xc1da81b100ae 0x85c109871c8037 0xee28388230376)) (q (w 0x133c12b804b0b89 0x1084219851f093a 0x63c25687ea8097 0x142c49a892680bb) (w 0x58c217805d0b2a 0xf1438484210096 0x1ae442685cd019a 0xfa400a88d907b6)))) (q (q (q (w 0x17600281b1084e 0x12fc032c51f1019 0xe241c883c50136 0xfc4022805d0716) (w 0xc1fa801b0776 0x17600081b100ae 0xf1447d83a50119 0xec410780d1085e)) (q (w 0x17d42b4862f0c12 0x213430085cd0b82 0x5446c80450d72 0xcc40d88057084e) (w 0x8cc038406f8002 0xc41d881bf1242 0x10341e28769006e 0x1ae402e806f0716))) (q (q (w 0xfc402283db0a3a 0x236400d83bb0662 0xc1f483f5002a 0x40d88057084e) (w 0x149c217804a8063 0x95c04d8021078a 0x6ea025c421099e 0x1c7c0cd804d047a)) (q (w 0x26c267842d0076 0x140258709078a 0xee35c85cd0a0e 0x133c29382b102b5) (w 0x15cc107842d085e 0x16f42bd85d70076 0xc42058507129a 0x236400d83bb0662))))) (q (q (q (q (w 0xf6c1fa83f1002a 0x15c022800307d2 0x421381b10d72 0x9e40af882c8007) (w 0xfd440f401b817e 0x6e34e801b0cb2 0x40d880570006 0x1a6440086528007)) (q (w 0x10a4157852a8063 0x101c2f1808b05e2 0x1c24246840907c2 0x22fc0fb818d0326) (w 0x20cc15486b9000a 0x400183b70772 0xee0d880450716 0xa4c0b18211037d))) (q (q (w 0x644107803304a6 0x2cc4618589116e 0xcc411783c50076 0x1ae402b83b9076e) (w 0x400182a90362 0x165416e884c8067 0x64c01a403b8fda 0x1406788bf078a)) (q (w 0xc41982a90d72 0x6c402283db0002 0x3f43378142806b 0x15a4214849d00ca) (w 0xe441e284bf0d72 0x15141c583890726 0x11435c820f0ad2 0xd40d880030552)))) (q (q (q (w 0x12e00083310066 0x83414684cb0a4d 0x10340c681510106 0x18c01083890726) (w 0x168c2e985450b86 0x11435c85690afe 0x6c402b88330552 0x58c1988033006a)) (q (w 0x12c21680fd085e 0x2132010c0030002 0xe2c48b803b05c6 0x6441e284cb0526) (w 0x10b401080d5116e 0xaa435c804b02c6 0xf6c00080031066 0x860d880450066))) (q (q (w 0x161a025c0010ffa 0x8bc05983c5123e 0x841dd804b003e 0x11401983db006a) (w 0x20cc0d886b900ae 0x229a00fc0010006 0x8633785c3031a 0xaa4214849d01fa)) (q (w 0x82019c6b90ad2 0x8635c85690552 0x8426482d30a55 0x83c019878f0866) (w 0x23ac30040218552 0x15a40228833085e 0x2a405680210d72 0x7c1fa83b70faa)))))))) (q (q (q (q (q (q (q (w 0xce00180010362 0x75201ac3f50a59 0x45408c8083041a 0xcc1c48393006a) (w 0x1ae42b485c3031a 0x3f40b182a9008a 0x2b4010842f085a 0xedc0d887d50152)) (q (w 0x4001801f07ea 0xcc08d88b68067 0x2a40568021085e 0x7c1fa87d5076e) (w 0x6c00080030552 0xe00081b100ae 0x15c1dc80a703dd 0x6e03580030362))) (q (q (w 0x10d200fc1550599 0x1fac0c785b302c6 0x1084267853b0a1e 0xe2c00f84070e12) (w 0x29c04b8095078a 0x1ae402b80050772 0xc0d88045080a 0x251200fc001065e)) (q (w 0x1a82010c7430f22 0x2042ad8279025e 0x15a4107815f01e6 0x8420684090c02) (w 0xeb2010c4050d72 0x1e4435a87ff01be 0xec40af80f30ce6 0x102c3008569041e)))) (q (q (q (w 0x8429c840f080e 0xef4198832f003e 0x6c435c8057008a 0xee405380030002) (w 0x6f200dc3b70036 0x7e00280cf1232 0x8618a821f1169 0x82019c0730d41)) (q (w 0xb6c1c58709080e 0x22fc0fb83c50326 0xaa435c8005019e 0x1b44a088dc800b) (w 0xaa421084590326 0x86410f82228043 0x10140d880210066 0x10243004021884e))) (q (q (w 0x1ae42ee8021081a 0x176c0104033865e 0x83401d81dd0812 0xa4c0b1838b11f6) (w 0x83c1d883c504a6 0x15a406a88b70322 0x1415480330bea 0xedc19786b90662)) (q (w 0x15c001801b0002 0x1cca010c1b1008a 0x94c149816305ca 0x35445b8191041e) (w 0x101c20586010ad2 0xcc419780050042 0x11400d82a9076e 0xc00081b10d72))))) (q (q (q (q (w 0x254c0ed86a0800b 0x141f484050366 0x15c00084270006 0x204200dc1b1008a) (w 0x1ab4079892b0056 0x8609687910fa6 0x198c015c55d12d1 0x8434c86a10d26)) (q (w 0x101402b801b081e 0x421381b1008a 0x6e00283e90006 0x6cc000842712a5) (w 0x15c001800507d2 0xfa40d986730362 0x6c402b8003000a 0x109c4a9870c8043))) (q (q (w 0x400283e90006 0x57c13d40038362 0xce45b820f0496 0xeec198801f0ad1) (w 0x18042fa803302ce 0x1ae402b801507e6 0x141ed83e9084e 0x102c000801b0552)) (q (w 0x13c40d880450042 0x109c00187d30006 0x6c400283e90002 0x60d88057120e) (w 0x14d41c182070915 0x36c3114003824e 0x14542788002800b 0x1c1c1e986de8007)))) (q (q (q (w 0x6434340018002 0x93415388b6802b 0x1b9a00fc81d0037 0x29c003402187a6) (w 0x1c00c870c800f 0x9ac18a4007814e 0xee2019c31b0486 0x7643bc4007800e)) (q (w 0xd634c83b9092a 0x1de4296826f0d2d 0xee401a83d3092a 0x1e1f180070fbe) (w 0x21ca01ac8850e05 0x6401a40458002 0x1cec2a9404b814e 0xb1406580dd09c2))) (q (q (w 0x146408081490296 0x8fc12382430556 0x194c026c3050626 0x15e019855b0cda) (w 0x1d04356405d880a 0xc4c2ad82db05fe 0x8cc296826d0066 0x2c41db82b30c0a)) (q (w 0x1743ef8409081a 0x12c48380af0d72 0xee41f18045000e 0x9c41558312800f) (w 0x1762ab80328097 0x742035c007008a 0xaaa036c2b502ee 0xc6c18a81230586)))))) (q (q (q (q (q (w 0x1e4057865f0806 0x1be387821f014e 0xa6433e851707fd 0x257411f85fd0556) (w 0xbd4155407189e2 0xee2039c31b062a 0x4035869100de 0x171c1b44007800e)) (q (w 0x1be23a889680d7 0x193203ac44502b1 0x139422b407987a6 0xce2ad80328103) (w 0x19b2001c8850005 0xa8a026c687009a 0x13405f889f0ab6 0x194a026c00107d2))) (q (q (w 0x402686450066 0x20e4558686809b 0x13600384050099 0x6cc000803310f1) (w 0x1c1f4804d07ea 0xbc43f8902809b 0x9e424a863302be 0x1c3444f80350146)) (q (w 0xfc432980bf0006 0xc041870d0016 0xef41d98653017e 0x1ae41ed83e90a06) (w 0x4343840d0252 0x6ca001c6ad01a6 0x1c1f4800307ea 0x2fc00a4003809a)))) (q (q (q (w 0x2e1fa80010c8a 0x56279817b00dd 0xc00380330015 0xfa400088788017) (w 0xc0058033000e 0x5e407d82968007 0x209c386400b82e6 0x1a1c005803107ea)) (q (w 0xe00180070002 0xcc005c00110c1 0xcc33f40038006 0xe00186990002) (w 0x1aec17182cf0075 0xd5c153801f0e82 0x69423b80808063 0xcfc36c870507a2))) (q (q (w 0x13fc06883c50676 0x165441b8088806b 0x4ac09c80f500c6 0x94443f809d02d6) (w 0x15a402786050e4e 0xf143198709002e 0x224c07680cb01b6 0x1b0c1ab85810af2)) (q (w 0x1dea01dc68700be 0xec1ec404d81c2 0x2f4319403b877a 0x1ebc31f404f816a) (w 0xeec026804f0076 0x1ab417f8035103a 0x151442683570062 0xfc436185030766))))) (q (q (q (q (w 0x434383db0006 0xe00383f50ca6 0x1014001840d00ad 0x1c1fa80010d0e) (w 0x19dc21186228007 0x17438640078d1e 0xe00080030d0e 0x442f80330d01)) (q (w 0xd602e86b48063 0xa005c00b0005 0x133a001c00b0066 0x5cc3d8400b80ea) (w 0x79a01dc2790e96 0xf8a02bc30b060e 0x32c23f40038006 0x19fc34080638786))) (q (q (w 0x29c45540758002 0xae2042c3b90103 0x21943474087836a 0x44426740898d02) (w 0x9cc0b68573085a 0x122045c3bb04ea 0x1ab2024c19f00ee 0x1b2c043408d8066)) (q (w 0x156c17f83190486 0x1d40468699012b 0x18e03a808d00c6 0x156c06988770cc1) (w 0x1d600086870786 0xee405380331155 0x32c28183bd0766 0x22ec329408d8786)))) (q (q (q (w 0x1d54019870d07ea 0xfa428183bd0766 0xc0318075011a 0xcc42b44063920e) (w 0x194c02788aa80eb 0x1f5c47b870c811b 0x21c0268243011a 0x140c1de83b305fe)) (q (w 0x21e36580010d0e 0xfac267842d0bd5 0xeec1e080230a42 0x1d8413987d70772) (w 0x22ac38680a7012f 0x1ab4153824d00ba 0xef41d986cb010e 0x434386c30a06))) (q (q (w 0xc4043c0630006 0x49c20080108063 0x79c12081ff00fa 0xe840808103062e) (w 0x1dfc18181490a9e 0x19142ad8413060a 0x32c06980330cc2 0xc00080310786)) (q (w 0x21c03180af014e 0xa9c126809680fb 0x1ae403180030062 0x25401a403180fa) (w 0x5ba01ac0010112 0xeec01181f10116 0x33c3b082730772 0xa9c126801b0786))))))) (q (q (q (q (q (q (w 0x403e8031006a 0x1ae404380630006 0xc617a81e68007 0xc01080030e1d) (w 0x1efc27286a48007 0xf4c343402188ee 0x18b423b86a4806b 0x52c020814880c7)) (q (w 0x12e080804a8083 0x10602582710081 0x1a203ec04b0245 0x4841898381048e) (w 0x1f6025827100fa 0x1c32038c55d00e1 0x1d9a043c6ad0f2e 0x5e431982ab0142))) (q (q (w 0x108c17e825b1256 0x19b4356870d01e6 0x22e03886b48113 0xa4429e82e50015) (w 0x110c2ff400b851e 0x249c15b8065099e 0x196283854108b6 0x25626784430e11)) (q (w 0xe417580cd026e 0xc7c2e685e10436 0x25e1e08541071a 0x19404b82870129) (w 0xc7c01c838d0b9a 0xfac1dd83c10a82 0x1cdc1dc83c307e2 0x1ca04ac0030a0e)))) (q (q (q (w 0x71c33640978aba 0x37430f40998106 0xad40e280ed01b2 0xf4c13c817902e6) (w 0x5e404c83d30cd2 0x140c1de83b304f2 0x266001840f0002 0x26e1e980710dc9)) (q (w 0x1dba04ec0a70131 0x2743ea8099017e 0x22c03880068147 0x65c21a40078112) (w 0x1c0c15684211112 0x57c0b9817b03ce 0xb6c0c582948113 0x97415583130392))) (q (q (w 0x12ac044827b0496 0xf1419d87090092 0x103c336840b080e 0xaac0e84049805e) (w 0x2260bd867d08f6 0x1241dd80cf00e9 0x1c0c1dc83f30c02 0x14406e83d90112)) (q (w 0x194c31984f1005e 0xef41d9866d0e1a 0x102c20386b90a06 0x28c04e8003081e) (w 0x26406180b7017e 0x124051809a8093 0x26405b80c3000e 0x103c00080450146))))) (q (q (q (q (w 0x37407640078006 0x6940e1404980a2 0x236c18980ed033a 0x241a03ac2fd01be) (w 0x90c1384007800e 0x157404cc3150636 0xc617d8030813b 0x239a051c8bd009a)) (q (w 0x15a4300838d0792 0x71418940a98662 0x32c07680ad84f2 0xc39b83c305b6) (w 0x1ec2059c045000e 0x22c12d8893000a 0x5cc3a580870f22 0x20a002c27902f2))) (q (q (w 0x140c1de83b30d96 0x9c405640838002 0x5cc065875f01da 0x20c03883c304f2) (w 0x1c0598005050a 0x2a43814005808a 0xeec1e083d90112 0x33c1f483f307da)) (q (w 0xef41d983c30772 0x194c35c80030a06 0x1ab4028802f09e2 0x26c38686330146) (w 0x2fc05b80c3012a 0x1c0228005014e 0xecc36588aa800b 0x1a4a017c503077a)))) (q (q (q (w 0xba041c07301a6 0x1402280070ce6 0x21e0028698805f 0x157433180830e8d) (w 0x2543508087013a 0x1c002802f014e 0x187a002c003008a 0x187a003c32b00c6)) (q (w 0x1e84438402f8f7a 0xba031c5011162 0x37c076802f80b2 0x224c1e980790cd2) (w 0x20e05380af00f3 0xeea043c0970fbd 0xfa420780050106 0x37c45140838006))) (q (q (w 0x20c36c866d00be 0xcf41db8003081e 0x187a041c00110e6 0x1e405e80b50846) (w 0xf4c1f483f50ede 0x1d8c001840f010e 0x1d203cc003081e 0x1d603c83b9014e)) (q (w 0x103c03a83d30cd1 0x108c02740758006 0xecc3eb86531156 0x37c0028503077a) (w 0xc20780750cda 0x222400b819880f3 0x28438286330956 0x1bfc0a4818b034a)))))) (q (q (q (q (q (w 0x17042f3800305fa 0x37c45580c9063e 0x4341de85030cda 0x243c00282650766) (w 0x102c203840506e2 0x214001840f063e 0x1d433680df00f2 0x103c28183bd0766)) (q (w 0x1d619e80830006 0x79a03cc4b10981 0x40407f85e500ce 0xa6c0a681490086) (w 0x37c1f4836705fa 0x10a439340438d02 0xee413480b1099e 0x191402187450f56))) (q (q (w 0x14283856b0fae 0xc7c2058407080a 0xc20786610106 0x1a02021c00100ea) (w 0x1984021868f0056 0x420780750d0e 0x15a42a2402b8006 0xeec1db80ab0162)) (q (w 0x2d408280a48087 0x137c1e9861f0c9a 0x1e2c14f808d03ce 0x92c00b833d009a) (w 0x7a406684cf0ae6 0x9642e282eb0886 0xd5c2fa85db00ca 0xfac2a285c90b9a)))) (q (q (q (w 0xb6c28183bd0766 0x1f5c283856b0196 0x1fd41c680430436 0x10e35c83c10072) (w 0x116c05580b110b5 0x10c3a283b90f32 0xf043fa80390436 0x141c39b86b90786)) (q (w 0x21c01580050006 0xf6401087048073 0xf04225833b0766 0x140c1de83c30196) (w 0x8601c802b0006 0x8601086ad101e 0x84343800110c2 0x111412c40218002))) (q (q (w 0x16ec29e85f9099e 0xefc0058291051e 0x231c1d5400b8816 0x1ae412682a70a0e) (w 0x16c02c80688057 0x23d410381271142 0xf4c1b586e50c9a 0xfa405380af121e)) (q (w 0xdc401188b28073 0xe4021c3bb04ea 0xf1406580cf0056 0x4203840b0016) (w 0x1ae400d824d054e 0xae01080050006 0x19a44508049005d 0x29c05783d30c9a))))) (q (q (q (q (w 0xb94412402f8776 0x7c42b985690b86 0x9d401cc45b0046 0xbc1da83711006) (w 0xf041e180cb019e 0x6c12682a70056 0x1400182e70d72 0x10a015c3e90042)) (q (w 0x32c067805f1142 0x102c36c800b078a 0x9341538001080e 0x1400186b90036) (w 0xe2005c02b0042 0xeec13a827306e2 0x33c04086b9049a 0x2c1e083c30196))) (q (q (w 0x140c1de83b30056 0x14001801b054e 0x1ec25f400b8042 0xd5c197836d06e6) (w 0xc12684070816 0x2c429b801f076e 0xee405586b90036 0x7e00280210016)) (q (w 0x1cdc3a282df0619 0x19a404e86e48057 0x29c1d988ab07a6 0x7c1e180cb0056) (w 0xee405580b10ad2 0x6c28183bd0016 0x1400182e70d72 0x1f72001c0450042)))) (q (q (q (w 0x12242a182db0aca 0x1c1a002c003090a 0x1ca4000868d0066 0x13b2000c003000a) (w 0x29c3a7800384b6 0x2e2af8072800b 0x1600080050ed9 0x7e00087350d29)) (q (w 0xc2010c25b0075 0xa8414d88e302e6 0x8405c86cd0346 0x96c0008735003e) (w 0x7c05f8002803f 0x1e5c3ea872c803f 0x38406186cc8043 0x432d8021013e))) (q (q (w 0xbe3ea874c8057 0x68c16280a10d99 0x136c3c5829b03ce 0x1eb40b987b10062) (w 0x84015802f0db6 0x8612d80010cb6 0xe01080e90005 0xc3d881730949)) (q (w 0x96c00f802109f6 0x5c29b4003800a 0x2e0058698800b 0x5e1fa85070f89) (w 0x4001800b0d3d 0x2e0bb877c8007 0x2fc39a877300f9 0x1acc39c8675003f))))))))) (q (q (q (q (q (q (q (q (w 0x1f12010c0010006 0x141c010865b07ea 0xcc39740218002 0x438580010042) (w 0x1cb4038870a8043 0x2212010c0010042 0x7c32d83f50f86 0xcc39787390cea)) (q (w 0x1c5c00186b30e16 0x2572001c0010042 0x1cb438b867d0556 0x7e000870b0002) (w 0x7a015c77d03cd 0xaa001c0210006 0x744110867d091e 0x5ec02f847b039a))) (q (q (w 0x861388314803f 0xae36c83d50005 0x1952017c3370875 0xf5c01540398faa) (w 0x208c03c40038006 0x10ec01683368057 0xce41a5402d887a 0x89c454839506b2)) (q (w 0x69c25b834308aa 0x43b6403b80aa 0x85c2a140038006 0x2214247802c8087) (w 0x1162548454805b 0x1d42020c2430081 0x12c09240558002 0xfac2ca405b8486)))) (q (q (q (w 0xc2c152406587e2 0x1aca031c1a500c6 0xcec022406786fa 0x3c401183ba808b) (w 0xc44409402384ea 0x1a402d404d809a 0xe7c20a835d07fa 0xc44020804b028e)) (q (w 0x235c0368243048e 0x12e28080628083 0x1e4a02dc60304d5 0x18e28a854b073a) (w 0x257418a85fd04e1 0xc5444e803080db 0x3b203ac4250636 0x61c21e405380a6))) (q (q (w 0x218a03cc4ef0872 0x11c4342407b88e2 0x20423880348103 0x1d8a01ac0550ea2) (w 0x1d2419e40838132 0xd601a80730106 0x1a42039c2ab039d 0xc9403c408388e2)) (q (w 0xf9c0088013001a 0xdfc02d879300c6 0x20c27e87530eca 0x117403d84ef084a) (w 0x18e235870280b7 0xf8a03cc05d0d89 0x16e132805b00ba 0x1c84238805d0d15))))) (q (q (q (q (w 0x1d4402a803500b6 0x16e238867e806b 0x1d433087490d01 0x117433d84710042) (w 0x15402d807b084a 0x72a02dc0350ea2 0x5ec00582ab0342 0x18a03ac4250cfa)) (q (w 0x1174483807500e2 0x15402d80350ea2 0x1a2c038870480b7 0x15402d869b08e2) (w 0x20a02dc0350ea2 0x1a8a038c07b04fe 0x1d403c405d80ba 0x1c4202ec45d00ba))) (q (q (w 0x1b7434d801f08d6 0xd402d807100ba 0x6a200fc75100aa 0x1a1a01ac03101b6) (w 0x1d4402a855d08e2 0x5f4037405b803e 0x374020405d866a 0xef4336807d009e)) (q (w 0x1063a485570aba 0x8c139811301c5 0x194c12680af0772 0xa9c12688b70082) (w 0x18ca020c4270aba 0x104356804d006a 0x13bc2ae805f00ba 0xf6422e84250016)))) (q (q (q (w 0xc041de83b300c6 0x87c2ae86990aba 0x2dc23586188017 0x117436d827d0076) (w 0x68403940358d8e 0x17c3ca803504ba 0x2c27880750d8e 0x155c3a886b90766)) (q (w 0x15422e805b003e 0x2e00f855d0e0a 0x1d4400fc4650001 0xbf4336400b8016) (w 0x34008861e806b 0x5ec016400d8026 0x4e02b81a88023 0x1ea2008c4f30021))) (q (q (w 0x1184345402d85a2 0x1b7201dc4690d12 0x14041cc404188ca 0x14341f2404d834a) (w 0x1fec1e04057880e 0xc40d4405b8a8e 0x1be20b814c80bb 0x1a5a038c3cf0dcd)) (q (w 0x1b62039c3cf01ce 0x1cb203ac3cf079a 0x9da033c00b00ce 0x188203cc4d109ba) (w 0x1bca03dc0750016 0xf0203ec6250016 0xaaa022c7f5008a 0x1aa2041c2a104c2)))))) (q (q (q (q (q (w 0x1d62042c6ab0016 0xf2c30f40878016 0x2361e7861e8117 0x188204ac3d70c3d) (w 0x13c42744097879e 0x115c316409984b6 0xc9c195845d08ca 0x114411684bc8137)) (q (w 0xa0c18d409d88ae 0x9dc38a409f862a 0x1c52050c45d08d6 0x28e23580a109e6) (w 0x2a623c84eb04ed 0x1b342388001012d 0xd7c045862507ae 0xd94006836506b6))) (q (q (w 0x22aa055c35b06be 0x32c01180a707a6 0xa9c45b8291117e 0x1c0c58627049a) (w 0x1b3402a84650136 0xcac38a80a900f2 0x341938325063a 0x189431080ab0bca)) (q (w 0xd94045808d00fa 0x282003c35f06b6 0xcac366805509ee 0x1f43108625064a) (w 0xd7c1ad83650116 0x34003842707ae 0xd6c1b2808d04ca 0x117402a400786be)))) (q (q (q (w 0xd940458625000e 0x234310835b06be 0x28c0018096800f 0xcac19280070c6a) (w 0x1b34045862500f6 0xd7c1b2800d012a 0x234310402386b6 0xd7c04586250002)) (q (w 0x1a0a02ac36506b6 0xd7c1b28055012a 0x26404e405586b6 0x18b405484f9035a) (w 0x11b423386830e2a 0x179402a845d08e2 0x3400386350046 0xc9c19283650656))) (q (q (w 0x1e194835b06be 0xb2c169802b0b29 0x12bc3fc83f707de 0x3624a85070f56) (w 0x73a011c0710ded 0x22c401f80470106 0x215a015c501084a 0x1a01fc345072e)) (q (w 0x1b8a023c0b9018e 0x157403640558102 0x1cdc10d87f480db 0x1e627a80ba80e3) (w 0x1fa006c46b0019 0x1ee049808f044a 0x13203ec3d30d8d 0xa9c35381a50056))))) (q (q (q (q (w 0x117402084250d2e 0x1174008807d11b2 0xef41e9807d11b2 0x152008c0010766) (w 0x41e985030066 0x1a5c3dc80148057 0x1b1c2818055005a 0xa02016c3f50082)) (q (w 0x1a5c279817b008e 0x140c02a824b049a 0x3dc02b40338d8e 0x5742cd85cd0a8a) (w 0xa3426782df0bfe 0x62c45f8033090e 0x19342838441084e 0x13435387390d72))) (q (q (w 0x11742818055077a 0x1b9402086c7084a 0x133a023c0010016 0xcc02bc4870aaa) (w 0x1a9c0238045080e 0x11741de804d0d72 0x1b1c212842700aa 0xb432680410882)) (q (w 0x2434283856b0a06 0xb6000800b0dca 0x13cc00a817b005d 0x3940254015884a) (w 0x15c125824d0d4e 0x19a400a86970d72 0x69c022840f080e 0x15ac486802d0012)))) (q (q (q (w 0x1b9c21384410a0e 0x15436380410dca 0x1174281800b0766 0x441e9802b0002) (w 0x23940fa879e8013 0xc414e4011859e 0x11cc19a843c802b 0xb606182788057)) (q (w 0x72a008c2a70021 0xbe0bd867d0556 0x1c341ea80090e59 0x79c28c85748067) (w 0x11e33e8906808b 0x12e138818104f1 0x22ac02480d9000d 0x222026c27902f2))) (q (q (w 0x36c003405780be 0x1c0400486f680fb 0x1944004864e8103 0x2260bf802c8107) (w 0x1be2045c0010dd5 0x13b44834087810e 0x2c3ea8032811b 0x24e05f8906811f)) (q (w 0xfe204ac25f120d 0x1eac257884107b6 0x1b2424a8737001a 0x1af40af81810dda) (w 0x241a04bc5070de2 0x9f4483409982e6 0x27606289068137 0x241a050c279120d))))))) (q (q (q (q (q (q (w 0x30c48340a3816e 0x2ae27889068153 0x241a056c4f5120d 0x5e448340af89e6) (w 0x2ce12d89068163 0x241a05ac25d120d 0x61448340b78302 0x2ee3ca89068173)) (q (w 0x241a012c025120d 0x1e5c48340bd8e46 0x30e3c38906817f 0x241a062c72b120d) (w 0xa8c48340c7910a 0x33e44f89068193 0x241a069c229120d 0x7448340198032))) (q (q (w 0x35642e8906803b 0x241a06bc74b120d 0x216448340e39002 0x1e603c890681cb) (w 0x241a036c06d120d 0xb4483402f805e 0x1360268906805b 0x241a025c04b120d)) (q (w 0x15c48340898112 0x25e04b890680af 0x19e37e80670e5d 0x21ea015c4250055) (w 0x125406280a107d2 0x19ac03686ea81cf 0xf2c374406d8e92 0x2c019406d80da)))) (q (q (q (w 0x20e041865a8067 0xb2074c0950135 0xdc39f402d8172 0x2c405040378f46) (w 0xb9402187a28163 0x11c0d0802e8087 0x2c380402f88ea 0x2435540478dee)) (q (w 0x26a05cc6ad0d52 0x139404d40ab8156 0x2d414140ef89aa 0x74078c31b062a) (w 0x28c07440e381c6 0x14e06e805281d3 0x1d741de80730099 0x3ce03a83d8809b))) (q (q (w 0xf6207ac75d077a 0x14c00340f780f2 0xec04540f581ea 0xd1c1a48817035a) (w 0x3dc05780ed1022 0x3c03c80e901b2 0x2843ae83bd01ea 0x3e02680ef01ae)) (q (w 0x2c023806d0109 0x1d741de83cf0ac2 0x3b406f80f3062a 0x3c044802504e2) (w 0x2e385875d077a 0x3e26984e30135 0x9637580630001 0xee04680190e15))))) (q (q (q (q (w 0x6404f85590e15 0xee01d80b50142 0x11c4023c0010eb1 0x9203cc75d009b) (w 0x1d7400c8073018e 0x6403c40858076 0x6604288730076 0x1d4354806d0da9)) (q (w 0xcc05f80190046 0x27a011c7df0eba 0x940568073017a 0x1d4428185610142) (w 0x1d7400c80230a3a 0x2bc078809a804b 0x1d442818561004a 0x8e05080230a3a))) (q (q (w 0x226c03440258032 0x48401485510702 0x27c06481e1019e 0x19aa014c0a101c6) (w 0x2404080b90e72 0x19c37a403b877a 0xee3ae83bd0076 0x2cc449807d0f61)) (q (w 0x2c41e6803b00cf 0x1f7c00c80d70132 0xa42af80a101aa 0x2cc00e4069804a) (w 0x10641e680c50076 0x157c06a87df0032 0x7601280690052 0xb1403d83610211)))) (q (q (q (w 0x1e6c20d81e70492 0xc400a83150626 0x3ac06d80070112 0x1fa00ac0b301c2) (w 0x106c048810b06c2 0x1c04f8061014a 0x9c0f081fd007a 0x3b43d880d30542)) (q (w 0x135c0578551002a 0xf5401d80b30186 0x3c06b83cd07a6 0x28406a87df0032) (w 0xea00ac01d004a 0x1f7c00c808d01ca 0xf3401d401d81aa 0x7405a809f0abe))) (q (q (w 0x5404c80b100ce 0x35c01280d50fbe 0x41a00ac0190142 0xad400382ab012a) (w 0x264058804904e2 0x3e00a80a1001e 0x5141e9841b0a35 0x1c06c80a501da)) (q (w 0x2404b8080803b 0xb6c00e80530dc6 0x20440c483130636 0x2ac3ef80e5077a) (w 0x23400584d70eba 0x2bc2a880150032 0x7600780a10136 0x204378800d0dd9)))))) (q (q (q (q (q (w 0x1c5a006c3bd0012 0x3439786f5002e 0x8420c80c50106 0x2c057801d0112) (w 0x234072809b0fbe 0x1d741de86b90156 0x2e00780150032 0x3437680e70105)) (q (w 0xef435c86e30012 0x643ae80d50fbe 0x27c2af800f00aa 0x36050800b016a) (w 0x79c06e807700dd 0xb405b804b000e 0x2c05a809f012a 0x32005c0150142))) (q (q (w 0x8c1e6800b07a6 0xf4c36a400b8032 0x3400486e2801b 0xf4c1e6875d07aa) (w 0x3e2388000801b 0x1c2a004c0090eb5 0x119c006875d0002 0x3404e86eb07ae)) (q (w 0x1d7200ac8730016 0xf5c38b40038006 0x1d7400f800308be 0x274375801500ae) (w 0x2a001c00d0016 0x194a001c0030ee2 0xc04980a7011e 0xe005800d0eba)))) (q (q (q (w 0x24c053802f0071 0x14405d80330016 0x363ae800f10e6 0x3402080570e21) (w 0x1c007846b10e6 0xc00580a30152 0xe3a8875d08ba 0x24c32d80a7011d)) (q (w 0x1d7400180010016 0x2c04e86eb0007 0x2c001877107a6 0x73443940038602) (w 0x3612188728017 0x21ca007c17510e5 0x11dc439401588ea 0x6602f8872802f))) (q (q (w 0x21ca00ec05910e5 0x694439401f834e 0x8e0d188728043 0x202a012c1c910e5) (w 0xa9c00140278042 0xb6c272805a8053 0xf0c065829b0542 0x92016c5010042)) (q (w 0x8c452400f801e 0x43ad402381c2 0x1194180870b004b 0xb2017c3010e16) (w 0x37c016c66d081e 0xb2018c02f0e0a 0x84018829b05fa 0xd2016c02f0e0a))))) (q (q (q (q (w 0x1c3414d82db0922 0x92018c3bd010e 0xc04385802d08de 0xb63658030804b) (w 0x98c2e280050c65 0x33402e829f03d2 0x6ac3a380cb01a2 0x1c417082db005a)) (q (w 0x1c1c361840f0922 0x1c3401787050a02 0x1b62002c3bd010e 0x98c31981830056) (w 0x4c012870309b2 0x19b406f80310356 0x201c0178705000a 0x1404002866d01be))) (q (q (w 0xeaa002c02f0e0a 0x206416f82c903ee 0x2254035824d0a0e 0xc00880430036) (w 0x1c1c3618427121a 0x1ab4014802f0a0e 0xef4043870d000a 0x1d6a009c3010e16)) (q (w 0x1c1c24a852500ca 0x10c00880130e06 0x1c3401486c30a0e 0xef4180870b010e) (w 0x1c3448680050d5a 0xeaa008c3bd010e 0xb2420581f7006e 0x934008881905be)))) (q (q (q (w 0xa428387070d86 0x21c38680050d5a 0xc180870b077a 0xc04026870a800b) (w 0x3400e800e8023 0x139c1318045000e 0x8c01084d909ca 0x5c1ec4007804e)) (q (w 0x57c329800b0182 0x3b405387611122 0x2e38580870e1a 0x2a006c0190db1) (w 0xc041de80030196 0xcec1e2400b801a 0x13f400a842508ae 0x11a007c0050e1e))) (q (q (w 0x1c2c005800f00c6 0x2244329400b8602 0x32c07680a7009e 0x2c0c5801f0f76) (w 0xef4043870d001a 0x134180870b0006 0xfa001c3010e16 0x13940f28453002e)) (q (w 0x77c0f184b909c6 0x1c01380230042 0x1ab400882ff09fa 0x1438783bd0006) (w 0xc04232870a8007 0x1d5a001c0030e0a 0x1c2c36c80030002 0x1d443ae80090602)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h41 h44 h48 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449617 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),Z2370,Z3665⟩,⟨Z359,(R Z1339 u94 94),(R Z2699 u120 120),Z4018⟩,⟨Z647,(R u96 Z1587 96),(R u121 Z3040 121),Z4132⟩,⟨Z927,(R u101 Z1940 101),Z3380,Z927⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u57 Z2490 57),Z3769⟩,⟨(R u65 Z437 65),(R Z1391 u92 92),Z2796,Z4048⟩,⟨(R (R Z718 u80 80) u94 94),(R u37 (R u1 Z1672 1) 37),Z3168,Z4153⟩,⟨Z969,(R u101 Z2000 101),Z3470,Z969⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1216 96),Z2594,Z3916⟩,⟨(R u76 Z498 76),(R Z1470 u157 157),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4084⟩,⟨(R Z745 u143 143),(R Z1788 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z745 u143 143)⟩,⟨(R Z1015 u148 148),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3519,(R Z1015 u148 148)⟩⟩,⟨⟨Z190,(R u121 Z1274 121),Z2649,Z3963⟩,⟨(R u76 Z546 76),Z1569,(R u121 Z2938 121),(R Z4109 u36 36)⟩,⟨Z894,(R u101 Z1895 101),(R Z3311 u120 120),Z894⟩,⟨(R u85 Z1062 85),(R u37 Z2290 37),Z3611,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1129,Z2395,Z3689⟩,⟨(R Z374 u136 136),Z1355,(R u37 (R u21 Z2720 21) 37),Z4026⟩,⟨(R Z666 u69 69),Z1592,(R u57 Z3111 57),(R Z4136 u48 48)⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3415,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),Z2547,Z3816⟩,⟨Z466,Z1403,Z2806,Z4054⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4160⟩,⟨Z980,Z2046,Z3489,Z980⟩⟩,⟨⟨Z139,(R Z1231 u120 120),(R (R Z2615 u59 59) u179 179),Z3945⟩,⟨Z510,Z1507,(R u57 Z2923 57),Z4090⟩,⟨(R Z773 u80 80),(R u108 Z1864 108),(R (R Z3237 u59 59) u191 191),(R Z773 u80 80)⟩,⟨(R Z1036 u92 92),(R u108 (R u76 Z2256 76) 108),Z3559,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1294,Z2656,(R Z3969 u36 36)⟩,⟨(R u108 (R u76 Z595 76) 108),Z1573,(R u121 Z2945 121),Z4114⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z3321,Z899⟩,⟨Z1076,Z2329,Z3635,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R Z2406 u48 48),Z3746⟩,⟨(R Z403 u80 80),(R (R Z1365 u59 59) u155 155),(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨Z678,(R u96 Z1641 96),(R u57 Z3124 57),Z4141⟩,⟨Z944,(R u37 Z1972 37),Z3424,Z944⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨Z479,(R u21 Z1452 21),(R u56 Z2815 56),Z4059⟩,⟨Z731,Z1732,(R Z3207 u94 94),Z4167⟩,⟨Z989,Z2112,Z3496,Z989⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1245 57),Z2641,Z3951⟩,⟨Z530,Z1519,(R u121 Z2930 121),Z4101⟩,⟨(R (R (R Z800 u12 12) u32 32) u48 48),(R u37 Z1879 37),Z3262,(R (R (R Z800 u12 12) u32 32) u48 48)⟩,⟨(R Z1041 u92 92),(R u108 (R u76 Z2265 76) 108),Z3599,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1310 u58 58) u154 154),(R u56 Z2665 56),Z3975⟩,⟨Z621,(R Z1577 u32 32),(R u121 Z2979 121),Z4118⟩,⟨Z908,(R u37 Z1910 37),Z3326,Z908⟩,⟨(R u21 Z1081 21),Z2346,Z3642,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1143 21),(R u108 Z2473 108),Z3756⟩,⟨(R u1 Z417 1),Z1385,(R u56 Z2767 56),(R Z4041 u48 48)⟩,⟨Z688,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u121 Z3144 121),Z4146⟩,⟨Z959,(R u101 Z1996 101),Z3446,Z959⟩⟩,⟨⟨(R u1 Z103 1),Z1194,Z2588,Z3868⟩,⟨Z491,(R u21 Z1461 21),Z2850,(R Z4079 u36 36)⟩,⟨Z739,Z1763,Z3211,Z739⟩,⟨Z995,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3503,Z995⟩⟩,⟨⟨(R u76 Z181 76),Z1256,Z2645,Z3955⟩,⟨(R u76 Z539 76),(R Z1526 u32 32),(R u121 Z2934 121),(R (R Z4105 u36 36) u48 48)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u96 Z3297 96),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1052 21),(R u108 Z2270 108),Z3606,(R u21 Z1052 21)⟩⟩,⟨⟨Z344,(R (R Z1335 u92 92) u94 94),Z2687,Z3980⟩,⟨(R Z640 u5 5),(R u96 Z1583 96),(R u121 Z3027 121),(R Z4124 u48 48)⟩,⟨Z923,(R u37 Z1914 37),Z3353,Z923⟩,⟨(R u21 Z1085 21),(R Z2351 u48 48),Z3649,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),Z2371,Z3666⟩,⟨Z360,(R (R Z1340 u92 92) u94 94),(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨Z648,(R u96 Z1588 96),Z3052,(R Z4133 u48 48)⟩,⟨Z928,(R u101 Z1941 101),Z3384,Z928⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1157 85),Z2511,Z3773⟩,⟨(R u65 Z443 65),(R Z1392 u92 92),Z2797,Z4049⟩,⟨(R (R Z720 u80 80) u94 94),(R u37 (R u1 Z1678 1) 37),Z3178,Z4157⟩,⟨Z970,Z2011,Z3471,Z970⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1219 96),Z2606,Z3940⟩,⟨(R u76 Z499 76),(R u85 Z1487 85),(R (R u56 Z2882 56) u184 184),(R Z4085 u48 48)⟩,⟨(R Z748 u143 143),Z1801,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z748 u143 143)⟩,⟨Z1021,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3521,Z1021⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1277 121),Z2651,Z3964⟩,⟨(R u76 Z548 76),Z1570,(R u121 Z2941 121),(R Z4111 u36 36)⟩,⟨Z896,(R u101 Z1896 101),Z3317,Z896⟩,⟨(R u85 Z1066 85),(R u37 Z2296 37),Z3612,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),Z2399,Z3690⟩,⟨(R Z376 u136 136),Z1358,(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R Z668 u69 69),Z1596,(R u57 Z3112 57),(R Z4138 u48 48)⟩,⟨Z936,(R u37 Z1969 37),Z3417,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2548,Z3817⟩,⟨Z469,Z1409,(R u56 Z2811 56),Z4055⟩,⟨Z728,(R u101 (R u65 Z1704 65) 101),(R (R Z3183 u58 58) u190 190),Z4161⟩,⟨Z982,Z2048,Z3491,Z982⟩⟩,⟨⟨Z141,Z1235,(R (R Z2616 u59 59) u179 179),Z3948⟩,⟨Z512,Z1510,(R u57 Z2925 57),Z4094⟩,⟨(R Z774 u80 80),Z1867,Z3259,(R Z774 u80 80)⟩,⟨(R Z1037 u92 92),(R u108 (R u76 Z2258 76) 108),Z3560,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1296,(R u56 Z2658 56),Z3970⟩,⟨(R u108 (R u76 Z600 76) 108),(R Z1574 u32 32),(R u121 Z2974 121),(R Z4115 u48 48)⟩,⟨Z901,Z1905,Z3322,Z901⟩,⟨(R u21 Z1077 21),Z2335,Z3637,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),Z2418,Z3749⟩,⟨(R Z405 u80 80),(R (R Z1366 u59 59) u155 155),Z2753,Z4034⟩,⟨Z681,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z3129,Z4142⟩,⟨Z945,(R u37 Z1973 37),Z3427,Z945⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨(R Z480 u12 12),(R u21 Z1455 21),Z2823,Z4062⟩,⟨Z734,(R Z1735 u36 36),(R Z3208 u94 94),Z734⟩,⟨Z990,Z2117,Z3498,Z990⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1248 57),Z2642,(R Z3952 u48 48)⟩,⟨Z531,Z1520,(R u121 Z2931 121),Z4102⟩,⟨(R (R (R Z802 u12 12) u32 32) u48 48),(R u37 Z1880 37),Z3263,(R (R (R Z802 u12 12) u32 32) u48 48)⟩,⟨(R u21 Z1044 21),(R u108 (R u76 Z2267 76) 108),Z3601,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z1311 u58 58) u154 154),Z2676,Z3976⟩,⟨Z622,(R Z1578 u32 32),(R u121 Z2981 121),Z4119⟩,⟨Z920,(R u37 Z1911 37),Z3327,Z920⟩,⟨(R u21 Z1082 21),Z2347,Z3644,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R u108 Z2478 108),Z3757⟩,⟨(R u1 Z420 1),(R Z1388 u92 92),(R u56 Z2769 56),Z4043⟩,⟨Z689,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z3155,Z4147⟩,⟨Z962,(R u101 Z1997 101),Z3447,Z962⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1195 56),Z2589,Z3872⟩,⟨Z495,(R u21 Z1462 21),(R Z2855 u120 120),(R Z4080 u36 36)⟩,⟨Z740,Z1765,Z3225,Z740⟩,⟨(R Z1011 u148 148),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3505,(R Z1011 u148 148)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1265 121),Z2646,Z3958⟩,⟨(R u76 Z541 76),Z1553,(R u121 Z2935 121),(R Z4106 u36 36)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u96 Z3300 96),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1057 21),(R u37 Z2278 37),Z3608,(R u21 Z1057 21)⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z1336 u92 92) u94 94),Z2689,(R Z3993 u36 36)⟩,⟨(R Z643 u5 5),(R u96 Z1584 96),(R u121 Z3029 121),Z4128⟩,⟨Z924,(R u101 Z1937 101),Z3359,Z924⟩,⟨(R Z1102 u150 150),(R Z2353 u48 48),Z3651,(R Z1102 u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),Z2382,Z3668⟩,⟨Z370,Z1341,(R u37 (R u21 Z2716 21) 37),(R Z4022 u36 36)⟩,⟨Z650,(R u96 Z1589 96),Z3105,(R Z4134 u48 48)⟩,⟨Z929,Z1958,Z3385,Z929⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R u121 Z2516 121),Z3774⟩,⟨Z455,Z1393,(R Z2802 u120 120),Z4052⟩,⟨(R (R Z721 u80 80) u94 94),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4158⟩,⟨Z971,(R (R Z2033 u36 36) u48 48),Z3475,Z971⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1222 96),Z2610,Z3943⟩,⟨(R u76 Z501 76),(R Z1496 u94 94),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4086 u48 48)⟩,⟨Z764,Z1813,(R (R (R Z3234 u59 59) u64 64) u191 191),Z764⟩,⟨Z1027,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3524,Z1027⟩⟩,⟨⟨Z284,Z1288,(R u56 Z2652 56),Z3965⟩,⟨Z555,Z1571,(R u121 Z2943 121),(R Z4112 u36 36)⟩,⟨Z897,(R u101 Z1898 101),Z3318,Z897⟩,⟨(R u85 Z1068 85),(R (R Z2299 u41 41) u173 173),Z3613,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),Z2400,Z3696⟩,⟨(R Z377 u136 136),(R (R Z1363 u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),Z4028⟩,⟨Z671,Z1597,(R u57 Z3117 57),(R Z4139 u48 48)⟩,⟨Z941,(R u37 Z1970 37),Z3418,Z941⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2551,Z3823⟩,⟨Z477,Z1447,(R u56 Z2813 56),(R Z4056 u48 48)⟩,⟨Z729,Z1712,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4165⟩,⟨(R Z983 u81 81),Z2055,Z3493,(R Z983 u81 81)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1239 57),(R (R Z2618 u59 59) u179 179),(R Z3949 u36 36)⟩,⟨Z525,Z1517,(R u57 Z2927 57),Z4098⟩,⟨(R Z775 u80 80),(R u37 Z1873 37),Z3260,(R Z775 u80 80)⟩,⟨(R Z1039 u92 92),(R u108 (R u76 Z2262 76) 108),Z3561,(R Z1039 u92 92)⟩⟩,⟨⟨Z308,Z1300,(R u56 Z2660 56),(R Z3972 u48 48)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1575 u32 32),(R u121 Z2976 121),Z4116⟩,⟨Z903,(R u37 Z1906 37),Z3323,Z903⟩,⟨(R u21 Z1078 21),Z2336,Z3639,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1141 21),Z2429,Z3752⟩,⟨(R u1 Z408 1),(R (R Z1367 u59 59) u155 155),(R u56 Z2764 56),Z4037⟩,⟨Z683,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u121 Z3132 121),Z4143⟩,⟨Z946,(R u101 Z1987 101),Z3428,Z946⟩⟩,⟨⟨(R u1 Z101 1),Z1188,(R (R Z2565 u58 58) u178 178),Z3865⟩,⟨(R u76 Z486 76),(R u21 Z1456 21),Z2824,Z4063⟩,⟨Z735,Z1754,(R Z3209 u94 94),Z735⟩,⟨Z991,Z2135,Z3500,Z991⟩⟩,⟨⟨Z177,(R u57 Z1251 57),Z2643,Z3953⟩,⟨Z532,(R Z1521 u32 32),(R u121 Z2932 121),(R Z4103 u36 36)⟩,⟨(R (R (R Z803 u12 12) u32 32) u48 48),(R u37 Z1885 37),Z3293,(R (R (R Z803 u12 12) u32 32) u48 48)⟩,⟨(R u21 Z1046 21),(R u108 (R u76 Z2268 76) 108),Z3603,(R u21 Z1046 21)⟩⟩,⟨⟨Z331,(R (R Z1312 u58 58) u154 154),Z2677,Z3978⟩,⟨Z630,(R u96 Z1580 96),(R u121 Z2982 121),Z4121⟩,⟨Z921,(R u37 Z1912 37),Z3328,Z921⟩,⟨(R u21 Z1083 21),Z2348,Z3645,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1145 21),(R Z2485 u80 80),Z3765⟩,⟨(R (R Z429 u41 41) u137 137),(R Z1389 u92 92),Z2771,Z4044⟩,⟨(R Z692 u142 142),Z1659,Z3158,Z4149⟩,⟨Z967,(R u101 Z1998 101),Z3449,Z967⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1201 56),Z2591,Z3902⟩,⟨(R u76 Z496 76),(R u21 Z1464 21),(R Z2856 u120 120),Z4081⟩,⟨Z742,Z1782,Z3227,Z742⟩,⟨(R Z1013 u148 148),Z2170,Z3506,(R Z1013 u148 148)⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z1268 121),Z2647,Z3959⟩,⟨(R u76 Z543 76),Z1565,(R u121 Z2936 121),(R Z4107 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u96 Z3306 96),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2284 37),Z3609,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1337 u92 92) u94 94),(R Z2694 u120 120),(R Z3999 u48 48)⟩,⟨(R Z644 u5 5),(R u96 Z1585 96),(R u121 Z3036 121),Z4130⟩,⟨Z925,(R u101 Z1938 101),Z3372,Z925⟩,⟨(R u85 Z1103 85),Z2365,Z3661,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1112 85),Z2394,Z3670⟩,⟨Z371,Z1353,(R u37 (R u21 Z2719 21) 37),(R Z4025 u48 48)⟩,⟨Z656,Z1591,(R u57 Z3106 57),(R Z4135 u48 48)⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3412,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2541,Z3811⟩,⟨Z459,Z1398,(R Z2803 u120 120),(R Z4053 u36 36)⟩,⟨(R (R Z723 u80 80) u94 94),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4159⟩,⟨Z972,Z2042,Z3488,Z972⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),Z2613,Z3944⟩,⟨Z502,Z1506,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4088⟩,⟨(R Z771 u80 80),(R u108 Z1853 108),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z771 u80 80)⟩,⟨Z1031,(R u108 (R u76 Z2253 76) 108),Z3525,Z1031⟩⟩,⟨⟨Z290,Z1293,(R u56 Z2654 56),Z3968⟩,⟨Z564,Z1572,(R u121 Z2944 121),(R Z4113 u36 36)⟩,⟨Z898,(R u101 Z1901 101),Z3319,Z898⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2304 101),Z3632,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1132 21),Z2401,Z3742⟩,⟨(R Z401 u80 80),(R (R Z1364 u59 59) u155 155),(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨Z677,Z1598,(R u57 Z3118 57),(R Z4140 u48 48)⟩,⟨Z943,(R u37 Z1971 37),Z3420,Z943⟩⟩,⟨⟨Z88,(R u85 Z1170 85),Z2560,Z3824⟩,⟨Z478,(R u21 Z1449 21),(R u56 Z2814 56),Z4057⟩,⟨Z730,Z1729,(R Z3206 u94 94),Z4166⟩,⟨(R Z985 u81 81),(R Z2060 u120 120),Z3495,(R Z985 u81 81)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u57 Z1242 57),(R (R Z2619 u59 59) u179 179),Z3950⟩,⟨Z528,Z1518,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4100⟩,⟨Z779,(R u37 Z1875 37),Z3261,Z779⟩,⟨(R Z1040 u92 92),(R u108 (R u76 Z2264 76) 108),Z3598,(R Z1040 u92 92)⟩⟩,⟨⟨Z317,Z1305,Z2662,Z3973⟩,⟨Z619,(R Z1576 u32 32),(R u121 Z2977 121),Z4117⟩,⟨Z906,(R u37 Z1907 37),Z3325,Z906⟩,⟨(R u21 Z1080 21),Z2339,Z3641,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),(R u108 Z2467 108),Z3754⟩,⟨(R u1 Z414 1),Z1384,(R u56 Z2766 56),(R Z4038 u36 36)⟩,⟨Z684,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z3138 121),Z4145⟩,⟨Z954,(R u101 Z1995 101),Z3445,Z954⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1189 56),(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨(R u76 Z488 76),(R u21 Z1458 21),Z2832,Z4064⟩,⟨Z736,Z1760,(R Z3210 u94 94),Z736⟩,⟨Z992,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3501,Z992⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1254 57),Z2644,Z3954⟩,⟨(R Z533 u12 12),(R Z1524 u32 32),(R u121 Z2933 121),(R Z4104 u36 36)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u96 Z3294 96),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1050 21),(R u108 (R u76 Z2269 76) 108),Z3604,(R u21 Z1050 21)⟩⟩,⟨⟨Z343,(R (R Z1314 u58 58) u154 154),Z2683,Z3979⟩,⟨(R Z639 u5 5),(R u96 Z1582 96),Z2998,Z4123⟩,⟨Z922,(R u37 Z1913 37),Z3351,Z922⟩,⟨(R u21 Z1084 21),Z2349,Z3647,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1154 u151 151),Z2488,Z3767⟩,⟨(R u65 Z434 65),(R Z1390 u92 92),Z2778,Z4047⟩,⟨(R Z695 u142 142),(R u37 (R u1 Z1666 1) 37),Z3166,Z4152⟩,⟨Z968,(R u101 Z1999 101),Z3469,Z968⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1213 96),Z2592,(R Z3909 u48 48)⟩,⟨(R u76 Z497 76),(R u21 Z1467 21),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4082⟩,⟨Z744,Z1785,Z3231,Z744⟩,⟨(R Z1014 u148 148),Z2188,Z3517,(R Z1014 u148 148)⟩⟩,⟨⟨(R u76 Z187 76),(R u121 Z1271 121),(R u56 Z2648 56),Z3960⟩,⟨(R u76 Z544 76),Z1566,(R u121 Z2937 121),(R Z4108 u36 36)⟩,⟨Z883,(R u101 Z1894 101),(R u96 Z3309 96),Z883⟩,⟨(R u85 Z1060 85),(R u37 Z2285 37),Z3610,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1338 u92 92),(R Z2698 u120 120),Z4017⟩,⟨Z645,(R u96 Z1586 96),(R u121 Z3038 121),Z4131⟩,⟨Z926,(R u101 Z1939 101),Z3375,Z926⟩,⟨(R u85 Z1105 85),Z2369,Z3663,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
