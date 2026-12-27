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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702215196) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 7896134315035445444742) (lf 7315693645)) (node (node (lf 13490069641) (lf 139650057355316) (lf 13490069641) (lf 13490069641)) (lf 7315267629) (lf 663631) (lf 9298276040562678857908)) (node (node (lf 10182836931262867980292) (lf 138553901154406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 8389369885) (lf 17249067257)) (node (lf 33537319477269) (lf 69823216705591) (lf 486445941139210276) (lf 3244351))) (node (node (node (lf 1409392645) (lf 116558836432926) (lf 1409392645) (lf 1409392645)) (lf 100616656707719) (lf 745551) (lf 7449927727)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 14295916693) (lf 8389615675)) (node (lf 117110136348821) (lf 34638441930775) (lf 1826911) (lf 3244301)) (node (lf 34636831121431) (lf 17114325151) (lf 495453140528414790) (lf 3195211))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 3837138962656239321096) (lf 6241755205) (lf 60480388137008)) (node (node (lf 1187857) (lf 14362935382) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 122609976533143) (lf 68727664902236)) (node (lf 12282224791) (lf 9076653868811560468630) (lf 69825364353055) (lf 3211553)) (node (lf 2214846493) (lf 565315) (lf 66527500755045) (lf 3260783))) (node (node (node (lf 7305658333200028598407) (lf 15771959336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 7449747535) (lf 2056419)) (node (node (lf 225194276496244755) (lf 125358687682646) (lf 225194276496244755) (lf 225194276496244755)) (lf 11879686289) (lf 14967087323) (lf 69826438225983)) (node (lf 32437673631771) (lf 16845889723) (lf 51683221176352) (lf 3162411)) (node (lf 55528894275589) (lf 125908377182341) (lf 128108474212521) (lf 116557896908816)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 14027399367) (lf 68726792429645)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 114912858284177) (lf 17114783975)) (node (node (lf 14295408787) (lf 16912449643) (lf 14295408787) (lf 14295408787)) (lf 270246767524986916) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 2213753419977885646860) (lf 69823216672799) (lf 9003074085041039229124) (lf 3350935))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1794253) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 15302418532) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 6308945990) (lf 17114833147)) (node (lf 47830836371475) (lf 279253966913945638) (lf 6376054863) (lf 3227925)) (node (lf 34636696838159) (lf 105015642808479) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 2617434119) (lf 16912449571) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 7315496973) (lf 1007667)) (node (node (lf 97316511015053) (lf 1925320) (lf 97316511015053) (lf 97316511015053)) (lf 26941189333009) (lf 16711868617) (lf 68726725247036)) (node (lf 14429905047) (lf 66524279119913) (lf 140202699579599) (lf 3178789)) (node (lf 303139) (lf 1630403) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 100067638165556) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 483363) (lf 7449862223) (lf 1859763)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 1810525) (lf 69826371108926)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 6913040483) (lf 3309867)) (node (lf 99517413531813) (lf 1630279) (lf 1117020815994978472) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 15638012101) (lf 139104127590605)) (node (node (lf 86321394720901) (lf 12214689846) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 14430134419) (lf 16577781943)) (node (node (lf 10537312389) (lf 138555109113976) (lf 10537312389) (lf 10537312389)) (lf 99517749035156) (lf 139103053717709) (lf 3260675)) (node (lf 121506572230805) (lf 12819325111) (lf 9003074083391570215076) (lf 3260741))) (node (node (node (lf 11074117765) (lf 139648580960286) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 113810124972175) (lf 1925315) (lf 113810124972175) (lf 113810124972175)) (lf 4058562945784431820814) (lf 14967038163) (lf 17114816699)) (node (lf 47832447049751) (lf 279253416822489110) (lf 6375989279) (lf 3227927)) (node (lf 122606218076311) (lf 17248542897) (lf 9076870068535266394310) (lf 3195235))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 15906480325) (lf 2056437)) (node (node (lf 936845489248256140) (lf 117661971955796) (lf 936845489248256140) (lf 936845489248256140)) (lf 3288703017) (lf 2040021) (lf 1153060609606975708)) (node (lf 118209782210711) (lf 4094124059) (lf 1144036915530088654) (lf 3309861)) (node (lf 1351717) (lf 55531042086981) (lf 8121032745) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 116560312827956) (lf 11342520455) (lf 11342520455)) (lf 1925293) (lf 14027448463) (lf 16712114405)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 68725718605909) (lf 141304358756543)) (node (lf 102814874558611) (lf 68723570810925) (lf 1876069) (lf 3178813)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 876643) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 100066161770526) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 1135037413930401964)) (node (node (lf 112711552868493) (lf 139650191573046) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 6174711876) (lf 1153058410315284712)) (node (lf 14295408773) (lf 1098977826827436180) (lf 1135028616763703500) (lf 3350935)) (node (lf 120956816408716) (lf 12819292319) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 1679437) (lf 7449976881)) (node (node (lf 113811198828687) (lf 16913031292) (lf 113811198828687) (lf 113811198828687)) (lf 16040468655) (lf 16577716439) (lf 68727732019293)) (node (lf 10671546515) (lf 1107989974220161190) (lf 69825364451359) (lf 3195163)) (node (lf 999886538786652302) (lf 17181425840) (lf 9076870068535266164902) (lf 3260781))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957412) (lf 15906480269) (lf 2056439)) (node (node (lf 1543675923) (lf 15772319828) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 6376104027) (lf 2089087)) (node (lf 1237129) (lf 8254906427) (lf 6376103969) (lf 3227943)) (node (lf 55528894308389) (lf 125908377215173) (lf 136904835915977) (lf 98965710602256))) (node (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 128655344124076) (lf 16040845519) (lf 16980549813)) (node (node (lf 29139004465157) (lf 139653278580836) (lf 29139004465157) (lf 29139004465157)) (lf 12148170899) (lf 8389369941) (lf 9445881521099197104318)) (node (lf 981886983818403986) (lf 11658900734477227884572) (lf 59930162274341) (lf 3309885)) (node (lf 125905692565637) (lf 127007083520135) (lf 1925347) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 1368103) (lf 8486430125394151096454) (lf 7315693613)) (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 663629) (lf 17114800375)) (node (node (lf 10182981046450943836164) (lf 139653412798566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538661834773) (lf 68725718556749) (lf 17249050873)) (node (lf 51129505521685) (lf 69823216705567) (lf 130307497681061) (lf 3277119))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 12175328519692063703106) (lf 8523735119)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719375) (lf 9003002017000365523092) (lf 8523833435)) (node (lf 7822230220957683957892) (lf 34638307680279) (lf 6376087639) (lf 3326221)) (node (lf 52229017165847) (lf 105015911309471) (lf 495453140528414758) (lf 3244363))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 3837174991453258285064) (lf 7315497029) (lf 60480119504944)) (node (node (lf 1771031555610981269512) (lf 15302459492) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16040583343) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 14429708439) (lf 31339772813353) (lf 140202699612375) (lf 3244321)) (node (lf 2214846481) (lf 581699) (lf 57731273498665) (lf 3285391))) (node (node (node (lf 1122313) (lf 136350717116456) (lf 1122313) (lf 1122313)) (lf 483373) (lf 6375989319) (lf 2056403)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 11879653521) (lf 14832853147) (lf 69827176546398)) (node (lf 10404368998033204142098) (lf 12550824091) (lf 6308986912) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 136904835670185) (lf 117657408552976)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 15638012103) (lf 68726792429613)) (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 7315365933) (lf 114912724066449) (lf 17114783959)) (node (node (lf 99516339626131) (lf 16913358972) (lf 99516339626131) (lf 99516339626131)) (lf 270246767524986900) (lf 139103053766869) (lf 3195139)) (node (lf 3394345040695296950284) (lf 69823216607263) (lf 9003074085041039229092) (lf 3178821))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 96216999387271) (lf 15435874371) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 6308945942) (lf 16980599003)) (node (lf 47832446984211) (lf 279253966913945622) (lf 8523604055) (lf 3277077)) (node (lf 52231030431767) (lf 140200551833775) (lf 131407143526599) (lf 3277149))) (node (node (node (lf 4764917767) (lf 17046683683) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 14832771277) (lf 811059)) (node (node (lf 97316511015049) (lf 16644636792) (lf 97316511015049) (lf 97316511015049)) (lf 3288719401) (lf 1761481) (lf 141304224653533)) (node (lf 118209782145171) (lf 1531963) (lf 122609976598687) (lf 3195173)) (node (lf 319523) (lf 1728707) (lf 8121032805) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 12080144436) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 10994736881380318609442) (lf 6375989263) (lf 1728691)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 6241869909) (lf 141304358985967)) (node (lf 87421711769747) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 95119098552453) (lf 56630687948871) (lf 1925227) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 13490495625) (lf 139104127590573)) (node (node (lf 95117487743109) (lf 15772074038) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 12147990677) (lf 139654620758136) (lf 12147990677) (lf 12147990677)) (lf 134152566751396) (lf 121510330736797) (lf 3293443)) (node (lf 121506572181645) (lf 12819325087) (lf 9003074085041038983332) (lf 3293509))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 1794243) (lf 1144045712696787118)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 14430134471) (lf 16846119099)) (node (lf 47832446984199) (lf 100617327796375) (lf 8523603999) (lf 3277079)) (node (lf 122606218076303) (lf 1556656) (lf 9076870068535266394278) (lf 3228003))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 13758931085) (lf 2007267)) (node (node (lf 936845489248256136) (lf 125358553464916) (lf 936845489248256136) (lf 936845489248256136)) (lf 3288670225) (lf 2040009) (lf 1153060609606910172)) (node (lf 118209782145159) (lf 8254890043) (lf 1004422578034032798) (lf 3326245)) (node (lf 29140078370853) (lf 55531042021381) (lf 136904835916005) (lf 86871082516496))) (node (node (node (lf 13490004103) (lf 117659824472116) (lf 13490004103) (lf 13490004103)) (lf 1532079) (lf 14966972615) (lf 16712114357)) (node (node (lf 29139004465171) (lf 15772450916) (lf 29139004465171) (lf 29139004465171)) (lf 92484965266054652776169490) (lf 51133398294557) (lf 9445881521099734106334)) (node (lf 120409073885339) (lf 68723570810909) (lf 59930162520133) (lf 3195197)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 1007723) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 10603749406) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 647245) (lf 1957999)) (node (node (lf 95118293049477) (lf 1638467) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693858444) (lf 6174711828) (lf 2056315)) (node (lf 14295670933) (lf 134152566636692) (lf 995415378645057692) (lf 3178761)) (node (lf 120956816359564) (lf 17114325175) (lf 61029808365607) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 1638435) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 31339370061863) (lf 5436448837) (lf 7315726417)) (node (node (lf 927828394321764486) (lf 17046683715) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819226791) (lf 14967038103) (lf 68727732019261)) (node (lf 12282159251) (lf 1107989974220161174) (lf 69825364418639) (lf 3244315)) (node (lf 999903581552459926) (lf 17181425840) (lf 9076870067985174806694) (lf 3309933))) (node (node (node (lf 11208417415) (lf 125355600674856) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 1695823) (lf 2023651)) (node (node (lf 3422724115) (lf 136353669906516) (lf 3422724115) (lf 3422724115)) (lf 11879702673) (lf 8255152219) (lf 69827243663455)) (node (lf 1220745) (lf 8254873627) (lf 6376005665) (lf 3260711)) (node (lf 55528088969221) (lf 125907571875973) (lf 136904835915945) (lf 100065222246416))) (node (node (node (lf 13490004101) (lf 15772057652) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 14966972559) (lf 16443547861)) (node (node (lf 46731190509573) (lf 15435915366) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 6241820701) (lf 9445881518900173848766)) (node (lf 981886983952621714) (lf 11658900734476825231388) (lf 486445941139456068) (lf 3326269)) (node (lf 125906229436549) (lf 127008023109831) (lf 2056427) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 13490512069) (lf 8389501005)) (node (node (lf 13490266249) (lf 13087719478) (lf 13490266249) (lf 13490266249)) (lf 3020201997) (lf 5436448785) (lf 16712130791)) (node (node (lf 10537312403) (lf 16643981419) (lf 10537312403) (lf 10537312403)) (lf 29140480991253) (lf 68725718556701) (lf 141304291885304)) (node (lf 51131384602653) (lf 34638307647519) (lf 130307766132901) (lf 3309887))) (node (node (node (lf 4630683653) (lf 125354929586206) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 1695949) (lf 8523735087)) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (lf 7449485359) (lf 1761367) (lf 8523833403)) (node (lf 1237015) (lf 30239992635415) (lf 8523604059) (lf 3211535)) (node (lf 52231030448159) (lf 140200551866551) (lf 468430992672604198) (lf 3260747))) (node (node (node (lf 1543626759) (lf 1925155) (lf 1543626759) (lf 1543626759)) (lf 3837174995301750325256) (lf 5167947789) (lf 59380607877168)) (node (node (lf 2951695233922430500872) (lf 15436677222) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452239) (lf 16711868629) (lf 68727664771132)) (node (lf 12282159239) (lf 66524279136309) (lf 122610245099679) (lf 3277089)) (node (lf 2214830097) (lf 811075) (lf 8121032807) (lf 3309935))) (node (node (node (lf 22541129293831) (lf 138549740404776) (lf 22541129293831) (lf 22541129293831)) (lf 385059) (lf 7449731143) (lf 2056371)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 14967070875) (lf 69827176546366)) (node (lf 10404369013426501156891) (lf 16845856923) (lf 6308888608) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 1117020816129425608) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 13490512009) (lf 68726792233005)) (node (node (lf 9887797121270329483268) (lf 125356540198966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 114912791199944) (lf 17114783927)) (node (node (lf 117108525670547) (lf 17046683755) (lf 117108525670547) (lf 117108525670547)) (lf 252230719546621972) (lf 121510733455517) (lf 3227907)) (node (lf 3394471143134332141580) (lf 11732412989545260630046) (lf 8707908163813707907236) (lf 3195205))) (node (node (node (lf 13221568645) (lf 136350046027806) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 1695939) (lf 140203773452495)) (node (node (lf 113809185431687) (lf 15436636262) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 5839044630) (lf 16980598971)) (node (lf 30238650327047) (lf 252231819058266134) (lf 6376054815) (lf 3326229)) (node (lf 3468267126628559306766) (lf 140200551833759) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 14027432077) (lf 8188084274)) (node (node (lf 792713258540826760) (lf 16913072252) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288719377) (lf 2040023) (lf 9445872513900345131228)) (node (lf 100615985488007) (lf 4228358203) (lf 140202699579551) (lf 3227941)) (node (lf 417827) (lf 1859779) (lf 7047258153) (lf 3277179))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 14966989007) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 8389369947) (lf 141304358887647)) (node (lf 102815008792731) (lf 68723570860061) (lf 15504023779) (lf 3178801)) (node (lf 125905692598437) (lf 56630151012359) (lf 893035) (lf 138548129792016)))) (node (node (node (node (lf 1597587) (lf 92369580261406) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 15638077641) (lf 130307497500845)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 1744981) (lf 2039929)) (node (node (lf 14295474325) (lf 139654889193596) (lf 14295474325) (lf 14295474325)) (lf 134152566751380) (lf 139103053717661) (lf 3318163)) (node (lf 86321998758028) (lf 17114325179) (lf 1892455) (lf 3342661))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1925339) (lf 7449976937)) (node (node (lf 96217938911367) (lf 16644595832) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 14430134423) (lf 9372081034554964132026)) (node (lf 10256632915856606773254) (lf 105015642742935) (lf 69825364451415) (lf 3293463)) (node (lf 105014031999119) (lf 17181425840) (lf 8781695141208057757862) (lf 3309923))) (node (node (node (lf 10134610055) (lf 13423149096) (lf 10134610055) (lf 10134610055)) (lf 128104447385737) (lf 15906611405) (lf 2007251)) (node (node (lf 936845489248239752) (lf 126458065109076) (lf 936845489248239752) (lf 936845489248239752)) (lf 11215841098488869093392) (lf 136353804878024) (lf 1139548161054703836)) (node (lf 7896026205551422750854) (lf 4228341811) (lf 1144036915530023070) (lf 3162407)) (node (lf 55528357437477) (lf 11953868503918561476612) (lf 128108608659657) (lf 9663963152))) (node (node (node (lf 110512261111943) (lf 125356405981236) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 16040714439) (lf 16980549861)) (node (node (lf 46731190509587) (lf 136354743648356) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 68725718605853) (lf 9445881521099734106302)) (node (lf 120409073901723) (lf 68723570745373) (lf 55531981545509) (lf 3244349)) (node (lf 99517413499013) (lf 127007486189767) (lf 1941739) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 745549) (lf 8523735143)) (node (node (lf 112710479093893) (lf 1638595) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 5704810516) (lf 8523849851)) (node (lf 99516339626117) (lf 1499191) (lf 1135028616763703452) (lf 3211529)) (node (lf 1302559) (lf 12819226783) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (lf 2066251531580122365960) (lf 6241787981) (lf 7315529777)) (node (node (lf 927837190414786694) (lf 17047249022) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 16577650887) (lf 68727731888189)) (node (lf 14429642899) (lf 1107986125593821334) (lf 52232641437727) (lf 3326235)) (node (lf 999903581552459918) (lf 2097328) (lf 1908841) (lf 3342701))) (node (node (node (lf 13355901063) (lf 126455112319016) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 5436465223) (lf 2023635)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 8255168603) (lf 69827243663423)) (node (lf 10067542152) (lf 4501284810151336230938) (lf 6241787937) (lf 3309863)) (node (lf 29140078338053) (lf 125908377247941) (lf 128108608430249) (lf 13087408144))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 16040714383) (lf 16443547829)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 8389369933) (lf 9408965512754617893054)) (node (lf 1286173) (lf 1564735) (lf 486445941139456036) (lf 3162431)) (node (lf 810742502202318980) (lf 118211393151111) (lf 1941613) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 25841275035655) (lf 110514274869385) (lf 8389500973)) (node (node (lf 7379454313395251101828) (lf 13423263798) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 663569) (lf 16712130743)) (node (node (lf 12147925139) (lf 16644923512) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 68725718491165) (lf 3162371)) (node (lf 33537050976269) (lf 69823216672815) (lf 130307497435301) (lf 3326271))) (node (node (node (lf 4630814725) (lf 126454441230366) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 1679555) (lf 69826438291535)) (node (node (lf 9961593105864873598982) (lf 15301640259) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 52232641372183) (lf 114248139091603012690067514)) (node (lf 30238650327059) (lf 34638307581975) (lf 6376087583) (lf 3178773)) (node (lf 34636696870935) (lf 140200551866527) (lf 495453140528185382) (lf 3293515))) (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 3837174995301750308872) (lf 7315628109) (lf 1007715)) (node (node (lf 2951695242168969052172) (lf 1638507) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450033) (lf 1761493) (lf 563017030879117372)) (node (lf 14429642887) (lf 66524279136297) (lf 140202699612319) (lf 3293473)) (node (lf 1297054836638056464) (lf 1614019) (lf 7047274537) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 139649252048936) (lf 22541129293829) (lf 22541129293829)) (lf 483375) (lf 5302181903) (lf 1859795)) (node (node (lf 14161191059) (lf 15772336214) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 10404369013426366930962) (lf 1126004372998078618) (lf 6174670880) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 8412670172895966150788) (lf 1117020816129196200) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 128106595147913) (lf 110016824868412175078228012)) (node (node (lf 9887797121271134789636) (lf 126456051843126) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 14698602707) (lf 16577781975)) (node (node (lf 117110136283283) (lf 17047576702) (lf 117110136283283) (lf 117110136283283)) (lf 270246767524872212) (lf 139103053766813) (lf 3252619)) (node (lf 3394471143134332092428) (lf 11732696719070832476190) (lf 9003056068993060733092) (lf 3227973))) (node (node (node (lf 10000375941) (lf 138549069316126) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 1794255) (lf 140203773452463)) (node (node (lf 96217938927759) (lf 1925187) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 51682885550102) (lf 17114816731)) (node (lf 47830836371463) (lf 279253966913847318) (lf 8523604047) (lf 3211543)) (node (lf 3468267126628559273998) (lf 9371806279240076607646) (lf 135805189808295) (lf 3162467))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (lf 128104447402121) (lf 14832738501) (lf 2023669)) (node (node (lf 936828446616682632) (lf 17047289982) (lf 936828446616682632) (lf 936828446616682632)) (lf 26941055115281) (lf 1745097) (lf 1153060609606975724)) (node (lf 118208171532423) (lf 4094124083) (lf 140202699514015) (lf 3260709)) (node (lf 811043) (lf 1613893) (lf 66527500738601) (lf 3342715))) (node (node (node (lf 110510650499207) (lf 13423247412) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 16040730831) (lf 16980582645)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 6241869853) (lf 141304358887615)) (node (lf 120407194837147) (lf 33538661785629) (lf 1053968771944571074) (lf 3309875)) (node (lf 99517145063557) (lf 56630687883271) (lf 909419) (lf 139647641436176)))) (node (node (node (node (lf 106662426886276) (lf 98966650126366) (lf 106662426886276) (lf 106662426886276)) (lf 88859811084653856798556166) (lf 15638012041) (lf 1067481769849749676)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 51132995510293) (lf 17249018089)) (node (lf 12147925125) (lf 1098977826827436180) (lf 139103053652125) (lf 3326211)) (node (lf 120956816408724) (lf 12819292335) (lf 57731273252903) (lf 3211591))) (node (node (node (lf 13221666949) (lf 12214255651) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 1053962173398220994) (lf 7449976913)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 14967038151) (lf 2072701)) (node (lf 10256777031044682629126) (lf 855784546461073558) (lf 52232909938719) (lf 3326231)) (node (lf 855771350710796430) (lf 2097342) (lf 9076843046387410583718) (lf 3342691))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 792726454291169416) (lf 14832738445) (lf 2007219)) (node (node (lf 1204243) (lf 14227955796) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 1794139) (lf 1153060609204256988)) (node (lf 1237141) (lf 4228341787) (lf 6376104017) (lf 3211559)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 128108608659625) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 1925307) (lf 13893165199) (lf 16980549845)) (node (node (lf 46732801122323) (lf 138553766936676) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 6241820749) (lf 9445881521099733975230)) (node (lf 981871590655615122) (lf 11658617006051033448476) (lf 59930430971973) (lf 3277117)) (node (lf 125906229502117) (lf 127008023060679) (lf 1958123) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 13423067166) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 876621) (lf 7449927759)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 50583239688212) (lf 8389615707)) (node (lf 117108525670533) (lf 31339772796951) (lf 1135028616360984732) (lf 3326217)) (node (lf 34636831121435) (lf 17114325167) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 1543577607) (lf 14362001443) (lf 1543577607) (lf 1543577607)) (lf 3837174995301750325284) (lf 7315529805) (lf 60480388137040)) (node (node (lf 927837191354310790) (lf 14228717652) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 14430036119) (lf 68726792364093)) (node (lf 10671546503) (lf 1107989974220062870) (lf 69825364418591) (lf 3178785)) (node (lf 999903581552427150) (lf 1597507) (lf 7047274597) (lf 3211631))) (node (node (node (lf 13356032135) (lf 11275165736) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 6376005711) (lf 2023603)) (node (node (lf 3422740499) (lf 139652204838996) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 549490837760466970) (lf 69827243532351)) (node (lf 1269787) (lf 12819325083) (lf 6308986960) (lf 3326247)) (node (lf 55528894341157) (lf 125907840311429) (lf 136904835899593) (lf 13422952464))) (node (node (node (lf 11342585993) (lf 138550545711156) (lf 11342585993) (lf 11342585993)) (lf 4094042157) (lf 1712209) (lf 16443416757)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 6241755165) (lf 17249067261)) (node (lf 33537051025429) (lf 34638576148511) (lf 468429893160960036) (lf 3211583)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 8389501029) (lf 13423050780))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a2353c5f30d4d 0x223a48bc3eb0a52 0x197c19f49198b8a 0x195c18d4337866e) (w 0x4740fa83118622 0x246e17a833a867f 0x47448ec1ef0621 0x247e34e86e6823b)) (q (w 0xa540ca49218712 0xe541cf82789247 0x24962ee8418873f 0x1b4a493c4530141) (w 0x2482369c6d70ca2 0x194c2c946d78a66 0x814194458d8b1a 0x1d940f2826b070e))) (q (q (w 0x1c34384870f0e92 0xeca2c9c0090e0e 0xb1405e49298496 0x197c33485b29257) (w 0x24be30e86e4925b 0x1b9c498c6490655 0x24d6174832a9267 0x1a7436249378262)) (q (w 0x4e409f80169273 0x24f609884ac9277 0x4c449fc53f0955 0x250e32783149283) (w 0x251617e82fb02f1 0x24423adc7c30eb5 0x9e24a3c6730cf2 0x16821c9c393073a)))) (q (q (q (w 0x134c45f439d8ad2 0x133c46d494989a2 0x25364a4894b9196 0x253e43784cf10e1) (w 0x254635486ff0da1 0x254e38087031229 0x6da3dcc7c30f71 0x19e44a849558742)) (q (w 0x25662e2864292af 0x254c48886ff1225 0x256e1d6833692a7 0x257634683ad0675) (w 0xcea4afc3450619 0x1aa436749618d26 0x7c4479827892c7 0x133c444496583d2))) (q (q (w 0x1f2c39c4967910e 0x25a639781348e73 0x25ae3fb811b1001 0x21f24b6c2dd04f1) (w 0xca24b7c86f09a6 0x1b524b8c2ad0552 0xba44af497388b2 0x25d6365858892bf)) (q (w 0x25de45f811b10dd 0x25e6434811b1111 0x25ee43e811b11b5 0x1e9a38ac7150e69) (w 0x9ac21187690f5a 0x19e4337887c8e6b 0x25fe17c831492fb 0x119c254410f821e))))) (q (q (q (q (w 0x260e0f483109303 0x1daa4c2c3a10775 0xcea3b5c26b0e32 0x88419b49878d1a) (w 0xed24c5c3991313 0x263e0f4898d873e 0xeda4c8c2fd0675 0x1ab413c49938736)) (q (w 0x1cc63e38730932b 0x25ac089811510e1 0x265e17a831492d7 0x9e239bc7190e6d) (w 0x22d400b4999851e 0x132c26988e8916b 0x232c26688c09337 0x86c19b499d9336))) (q (q (w 0xe961d28278933f 0x1b9a4d0c5fd0da5 0x19ac19e49a38d46 0x1a3419e49a58cba) (w 0x1da63b4826a934f 0x9724d4c61d0dd1 0x97a4d5c5dd044a 0x5a4d6c2dd03d2)) (q (w 0x51c09e881d903a 0x24ec41149af8286 0x20824d7c9af114a 0xcf249dc8a11276) (w 0x19e418a49b18d26 0x5a4dac2f51367 0x15924dbc1450276 0xfd446049b98a56)))) (q (q (q (w 0x140436249bb87f6 0xaec15983b2937b 0x11cc2728550937f 0x1bca4e0c1bf036e) (w 0x1f1c38649c38d52 0x271e0048765138b 0x16242c782970c31 0xa4c14b825e9393)) (q (w 0x27143d149cb8c32 0xc224e2c4230012 0x1f1c3d149cd85d2 0x274629584a8939f) (w 0x139e0b7850f09cd 0xca24e9c2f704f1 0x7642bf49d585d2 0x1c5e38c871693af))) (q (q (w 0x25fa38cc2fb0cd9 0x1a6c373497f8216 0x8fa4edc37d13b3 0x277e2e689dd83b2) (w 0x1b024f0c2fb04f1 0x1aac33649e38d3a 0x13ec07e849a93cb 0x27a61c883b693cf)) (q (w 0x15924f5c6b104f1 0x19cc34c49ed890e 0x1c3c386800893df 0x1c3e33885888e1b) (w 0x230a4f8c16d0375 0x110c36049f38bfe 0x8a44f0833a93eb 0x27e617a831293ef)))))) (q (q (q (q (q (w 0x9e24fdc21f04f1 0xb8c1d949fd82da 0x271e4e3826a93ff 0x9aa500c1f713f1) (w 0x191c2bd47658eca 0x1e8e3d184229407 0x1f7a502c0350629 0x2440cd4a07890e)) (q (w 0x282e309858a9413 0x22506c6490dcd 0x6ea383c7090e0e 0x13ec24d470982d6) (w 0x158a508c80f141f 0xe6c37a4a1389f6 0x27ae2fd89ea942b 0x126250bc5470df9))) (q (q (w 0xbec1b34a19879e 0x287635486f49437 0x163a50fc2e90659 0xeb437e4a2187c2) (w 0x28960b581969447 0x289e18586490d89 0x219a514c125037d 0x33a515c8590a56)) (q (w 0x4940ae4a2d80ee 0x28c62ff86c8945f 0x28ce1b980fd0615 0x158a51ac0f10935) (w 0x17fc3604a378382 0xd941b1866c9473 0x181c1b886c286c7 0x28f61f489d09477)))) (q (q (q (w 0xf2426984011376 0x57251fc4cd00be 0x290e0928a4180c6 0x28fc522c4d3119d) (w 0x291e15e80bc947f 0x158a51fc701147d 0x27444ce4a49838a 0x134c46783e90d2a)) (q (w 0x134c20084730de6 0x1a1434c8651099a 0x16b42d4805f0792 0x192c2be45a9947e) (w 0x126a525c30d147f 0x293e07e8a4d8a0a 0xe7a528c2bd017d 0x1aa436783b70c26))) (q (q (w 0xef4170839e94a7 0xa3c1894a55876e 0x295e14986cf0cca 0x1b8a52cc0af01a5) (w 0xe5c13c4a5b8c3a 0x18bc13c4a5d8722 0xbd450289f894bf 0x29862b485a2940b)) (q (w 0xc4a3c6c7cb0f19 0x298e13782f703fe 0x299602e805f0679 0x18ca533c1d10621) (w 0x18743204a6988ea 0x189c314873494d7 0x29b62b685b28c4f 0x168a537c20d0b4d))))) (q (q (q (q (w 0x14fc4904a718c3a 0x29ce32385a09243 0x8c253ac69d0dc5 0xce419d82b3028a) (w 0x29e62ff86c294ef 0x29ee30d83e90b75 0x160253ec37d123d 0x44c1884a7f8bfe)) (q (w 0x2a0e02e85ba9503 0xedc1de82e10725 0x2a1e3328314950b 0xce2544c2930779) (w 0xe4413c4a8b8452 0x2a3e0b68366951b 0x2a46346839b0671 0xa6014802b0621))) (q (q (w 0xaec19a805b045d 0xcd630e88d48057 0x224a549c53f123d 0x266254ac907068e) (w 0x29344064999856a 0x266254bc0f10226 0xef418a831b05ee 0x52445289b68637)) (q (w 0x2a6615a82e4936f 0x2a6e32986690625 0xeda38bc7170011 0x13c424c4a9d86fa) (w 0x19443278a14953f 0x2a86116833c942b 0xe92551c2d30fc1 0x7ec18b43a58756)))) (q (q (q (w 0x186c37a4aa58cfa 0x2aa615f8338954f 0xbd448d82bb0679 0x2aae32c86ad04f2) (w 0x246a545c6911515 0xdf419b4aad8d22 0x2ac63748aaf8406 0x6fa559c61b0df9)) (q (w 0x2ad61d48337057a 0xc4a55bc5690b49 0x1a6c36a4ab983ee 0x1a3448d4abb8bfa) (w 0xb4c3f64abd8736 0x2b0616383b2957f 0x2b0e02880570199 0xce2562c2d30fbd))) (q (q (w 0x4942554ac780b6 0x2b2e33286f49593 0xcda566c37d0dcd 0xd1c4344acf8732) (w 0xd0c44a4ad190fa 0x2b465688ad38692 0xf5c21189cf0f1d 0x2b562ff8605139f)) (q (w 0x2b5e17a814112b9 0xc6c33285f50d9d 0x1bea18dc3b7062a 0x7fa37cc6f90cb2) (w 0x24aa37dc031052a 0xcc493492b88fa 0x294602b8a50924f 0x1ad2523c057148d))))))) (q (q (q (q (q (q (w 0x17dc31846b58bf6 0x100e1e484028c63 0x10022b7c3cd0add 0xf2c24944018792) (w 0xf9e1e383e68927 0xf921f1c3c707c5 0x17dc31943e5878e 0x185e2fa86168c67)) (q (w 0x27e230cc5f50c31 0x1a1c48d4ad98ce6 0x29a62fb8a6895b7 0x183a56ec1130629) (w 0x197c4a1460f8bda 0x8560e582149287 0x85a10cc1cb0431 0x73417942178396))) (q (q (w 0xf5e1e083d685e7 0xfca1f8c3c307e1 0x7240f143f38786 0xf561e083d483c7) (w 0x15aa315c5ef0c55 0x7240f2456b8be2 0x79e0e481e683cb 0x26aa0a6c14d1315)) (q (w 0x19d4505498b80ea 0x282e33d8a209357 0x272a4fbc69113ed 0x14ec4c049cb8bea) (w 0x28862808a369303 0x189a56ac5ed15a9 0x19d452946278bde 0x164e0e4859294a7)))) (q (q (q (w 0x22389c7130011 0x1c44004470b8e16 0x1c463b0826a8013 0x9aa3b0c76304d5) (w 0x1dbc179426b8ece 0x1d8e3cf842285e7 0x108a3b3c7a10845 0x1e9c211476f8f4a)) (q (w 0x108e3d484228f3f 0x15aa3d0c7b30ad5 0x1ec42b547a58f6e 0x1ea63da856a8f4f) (w 0x1a9a2b5c7af0ad5 0x1f3c35347af8f9a 0x1df63e4877c8d4f 0x1c423aac7c90ea9))) (q (q (w 0x1f243b147118f92 0x15ae3e4856a8ec7 0x1dca3a5c7cb0e95 0x1f2c38547738f96) (w 0x1d863e587608e17 0x1e9a3b3c7cb0ecd 0x1f1c39447a78f96 0x1d363e3874c8e53)) (q (w 0x1e3a3acc7c70eb1 0x1f1c3cc478f8f8e 0x1e863e387a08f33 0x1f023a7c7c30e9d) (w 0x1f0c3c847b18f86 0x263e180088f23 0x1dba135c7c304d5 0x1eb43a3476f8f86))))) (q (q (q (q (w 0x1e4e3d687928e8f 0x1c4a3cdc7ad0f35 0x1eb43cf47138f5a 0x1e1e3c487868f3f) (w 0x1cf23a9c7890ea5 0x1e243af473d8f12 0x1c7e3c4871e8ebf 0x1dea396c7890e59)) (q (w 0x1e24391477b8f12 0x1e2645880168e47 0x5a216c42d002d 0xf1c00b43cb8796) (w 0x1eb641c8016878f 0x5a1dfc3bf002d 0xf3400b43c98792 0x109e2138016879b))) (q (q (w 0x5a219c433002d 0x22a400b47b390a6 0x1ede44e80168f6b 0x5a3e0c8a1002d) (w 0x22f400b47c39172 0x1f2645280168f8f 0x5a3e5c885002d 0x21b400b47cd915a)) (q (w 0x1f763ee80168f9f 0x10da00bc7fd002d 0x3c21b4015802a 0x4e0098436801f) (w 0x1e9221bc6731409 0x73c3d447a5839e 0x15ae0e7856a8f53 0x1e823d3c1cf0f4d)))) (q (q (q (w 0x19e452b47a1839e 0x20e64fb83368ffb 0x294a429c3c115a9 0x764525486d8dfe) (w 0x22760ec8580910b 0x75c17682eb138d 0x22d2450c30f0616 0x241c0078013002a)) (q (w 0x51409d83c6914b 0x51409d88b49153 0x88c34885b6915b 0x18745588a609163) (w 0x96c14782009173 0x22f611285dd1316 0xe244fbc345126d 0x292e174830a940b))) (q (q (w 0xe944c34a53868a 0xa04221873494af 0x2ac62be857f0bda 0x23e256ac5cb10e9) (w 0x172c4464adf8b96 0x2b8e2e588c295c3 0x234a572c5cb11ed 0x4ec3d94ae78b96)) (q (w 0x4ec3e74ae9828a 0x88c2d94aeb828a 0x2bbe0ec830895db 0xedc16d82e11519) (w 0xf3c2514a8d877a 0x29e43248aee95e3 0x54c561833c95e7 0x11fc06a4af58d26)))))) (q (q (q (q (q (w 0xad416080cc95ef 0x2be601a83128583 0x9e4531ca6305ee 0xef41db87fd056a) (w 0x1e2c1ea4afb8636 0xc4437d819a95fb 0x15f432386c095ff 0x115414b86169603)) (q (w 0x1b3c36883131607 0x2652582c6590cbe 0x265636986d10526 0x2c1e104820f138d) (w 0x2bea584c6a90ded 0x298c18a4afb8cf2 0xb6c13c4a6385ee 0xdf41d94b0b85c2))) (q (q (w 0x187410685a2961b 0x14944d14b0f8ad2 0x120424184229623 0x58e06e81629627) (w 0x158a58ac20d14c1 0xbdc54745278a4e 0x13a434d86d0962f 0x190258cc55f0dce)) (q (w 0x8fa58dc5ed0bde 0x139a58ec1cb0392 0x139e3558545091e 0x15164838b0b0fd5) (w 0x2c7e3cf87bb0c1d 0xcea590c2f10655 0x1a4c17a81510732 0x2c96078849c9647)))) (q (q (q (w 0x2c9e2e885cd11e9 0x158a594c4eb0931 0x2cb62758b2b8a4a 0x2c22597c219047d) (w 0x17f44b14b318d16 0x229c45d857b1667 0x206259ac3c1078a 0x20c259bc8990742)) (q (w 0x2cde59b83990736 0x185a293c4eb0a4d 0x193259cc6cf08aa 0x2c40684b3b8ae6) (w 0x2cfe370855e967b 0x1bfc2a683a11661 0x2cae2778b2a9663 0xa3c0ff4b419626))) (q (q (w 0xe2429986e89687 0x2d1e22a86d0968b 0x18fc55dcabb0dc5 0x19241944b498c46) (w 0x2d36105832c9697 0x16825a7c6ff1611 0x2540664b518c3a 0x2d561cc83b296a7)) (q (w 0x1b9a5abc4830acd 0x15f44204b598706 0x18fa5adc1c9039e 0x17fc2bd4b5d8c3a) (w 0x17cc361890896bf 0x1dc41bb4b618bda 0x2d961a9871116c7 0x2d9e2ff84f91601))))) (q (q (q (q (w 0x1e0a5b1c76316c5 0x2da61a6838f04d6 0x1b2436085f316c9 0x114c01983e496cb) (w 0x2dae2f986c087cb 0xdb45b6c6a10d89 0x2dc634586fc96df 0x2dce15082a50dc9)) (q (w 0x1ba25bac3c10931 0x258a5bbc2a1054a 0x2d2c5b94b798dfe 0x16025a5c2a1053e) (w 0x1c5c3ca4b7b804a 0x2df61e0802507aa 0x15f25bfc3ad1611 0xa7c1974b818be2))) (q (q (w 0xa841944b838542 0x2dae2f68b6a970b 0x2e1e0e581c90485 0x12625c4c27f0d91) (w 0x280c3604b8b87a2 0x2e3e02585a4971b 0x2e46152829f14c1 0x2e3a5c9c5690af9)) (q (w 0x15344174b8f8092 0x2e5e21d83d4972b 0xca25cacb951229 0xd641c74b9986fa) (w 0x2dee0ed8b7a9737 0x16025cec67913f1 0x1b8a5cfc441088e 0x24325d0c5f30bde)))) (q (q (q (w 0x2df25d1c90912ae 0x111c2bd4ba5892e 0x2ea633f88dc974f 0x1b8a5d5c3f70b61) (w 0x2eb6297856508c2 0x1b0a5c0c5ed1701 0xe41e34a039406 0x2ec60118242975f)) (q (w 0x3c00a80130f69 0x2e261408b889767 0x246a5d4c6791751 0x17c42bd4bb58d26) (w 0x1a94372457b8bda 0x2ee621d8498976f 0x1b125ddc7990f45 0x4c3e44bbd8d3e))) (q (q (w 0x2efe4738015001e 0x1b520bfc17f09bd 0xe8437c4bc18d5a 0x19fc09089969787) (w 0x2f1e2998562978b 0x2f2629785250f3d 0x2f2e29785250f45 0x2f36467854d103d)) (q (w 0x1bf25e7c5ff0c89 0x12142b34bd188ea 0x17ec379890e890b 0x2a143f04bd38bee) (w 0x1b025eac8d91042 0xafc1174bd78d3e 0x15ba5ecc5b70b62 0x2be418a456f8bf2)))))))) (q (q (q (q (q (q (q (w 0x2f6e161863095f3 0x18ca5eec0970335 0x1e4c3dd446f88de 0x84c19647bb87ae) (w 0x14c6298856497bf 0x191c37e861b0b45 0x10025f0c6c50d36 0x130602e84730982)) (q (w 0x14725f1c0e902f5 0x215228ec51f0852 0x14b440a451f899e 0x2f9e08d831497cb) (w 0xbc22b81930145 0xbe06780d30522 0xc6a0c9c0730f65 0x1a44550431b8cf2))) (q (q (w 0x2fa629684aa9543 0x158a5f5c5cb10b5 0x2f9442c4bed89f2 0x264e37f899297df) (w 0x17c15f85ad0461 0x2fce37f8a1c97e3 0x1eca5fac4870c89 0x2fa442c4bf785f2)) (q (w 0x4c42554bf9902a 0x4fc0a38bf897f7 0x4f45f74bf9824a 0x172c5b34bef8272) (w 0x7ec37f885b10ca 0xe8418883b703a2 0x215c515852d102a 0x218c2658859099e)))) (q (q (q (w 0x57409284ab09a6 0x2ff603d84cb10b2 0x1cc0ae8a2b1591 0xc5417c87b312ae) (w 0x13a427c88650cf2 0x132c42c84cf10ae 0x2fe40ae4bff97fa 0x1e2c1eb4bf980e6)) (q (w 0x19f418a4c018e0e 0x2fe43d982f91807 0x301e49586fc980b 0xc540df864f0ca2) (w 0x20540ae83a10102 0x1484515852d17de 0x27125f7c2f910b2 0x19341e989170d3e))) (q (q (w 0x4cc18f8b8b0932 0x2f6218fc5690956 0x5724e2c417081a 0x21744e28c099592) (w 0x194c33c8865063e 0x217c42888330c9e 0x30145f7885b01ae 0x2fe45fe87b3109e)) (q (w 0x133c42b885917fe 0x1ecc17c83150996 0x1fd206bcbfd17f2 0x246a18fcadd1492) (w 0x1f5c18f864f14fa 0x21944338a2b0102 0x4ec4da8abd02ba 0x2fe43d982f901ae))))) (q (q (q (q (w 0x35e5ff8bfd0996 0xc7e0e284870acd 0x3c40898a0f0fe9 0x35e267885701ae) (w 0x1ecc03d8a3502b9 0x256c0df82fd00ae 0x2cdc40a814112ba 0x14842958a2b0a5a)) (q (w 0x132c42c84cf10ae 0x1a4411849c5909e 0x28d442b4bef857a 0x70c2b14bfd899e) (w 0x30161cc881517ff 0x8c2605c6910676 0x301419b4c0d937e 0x2043eb8c0b181a))) (q (q (w 0x2ba43d9815d05fa 0x30225fccbfd17f2 0x21645fe8bf900f6 0x271642789c50996) (w 0xcec0ab8a0915d1 0xecc4308b0b05f6 0xb9414986d497f3 0xcdc19d89bf0cca)) (q (w 0x15940e188150282 0x2ff63eb84870766 0x2ff432b8ac90675 0x17145354bf997f2) (w 0x1b5442e85fd17fb 0x2fe432786590d22 0x1bfc16388671456 0x2fe642c83b70766)))) (q (q (q (w 0x119431286a50e69 0x301625486e90dce 0x9e44338a2b04f6 0xdf41cb83910736) (w 0x13ac43287f517f2 0x13a427c84f709f6 0x21341a2884f138a 0x215c431885901ae)) (q (w 0x218426784d30996 0x35e42f88511066 0xeca4e2c6a50dcd 0x19946034bf985c2) (w 0x302e27c855e980f 0x6fa06bc0d710a9 0x1a1434c4c0d896e 0x16c42d485b2981f))) (q (q (w 0x44403b815c8b53 0x174c2b6870e9823 0x2bc15980cc8e1f 0xb0c5544c13845e) (w 0x1a1c5638ada9553 0x11e43184ac785ea 0x18bc5658a9095b7 0x14544a84acb8452)) (q (w 0x305e1638640982b 0x1a142e9856d0b51 0x1a142e986989833 0x307614983b49837) (w 0xeca60fc3a1076d 0x7445804c219616 0x15a42df857c9847 0x309e26c849a984b)))))) (q (q (q (q (q (w 0x30a60e581cd0651 0xef41db835f1331 0x30b634e864c9857 0x2eba5bac4f916e9) (w 0x2ebe188831505f2 0x28da617c1c313d9 0xf0c49e4c318a5a 0x18b41fa85b09867)) (q (w 0x173c2bf43f58d12 0x30de0f88310986b 0x2eaa61cc3c313a1 0x9242d94bab8d1e) (w 0xf040ec8c349877 0x133c44d4c35878a 0x30fe37f8c1e987b 0x30cc45b88bb1036))) (q (q (w 0x132c4518b7513a2 0x30f444f889b0786 0x1bfc33a86d09867 0x30ae61583109883) (w 0x22aa621c08502b9 0x145436a4c45956e 0x19d44b14c478cee 0x1fc0ae4c498c26)) (q (w 0x313633983149897 0x130a627c4510c2d 0x2dd445b414f829e 0x314e269889a98a3) (w 0x2f6e3798bdb0ded 0x9721ecc3d90b11 0x132c44d4c5580e2 0x31661c983b298af)))) (q (q (q (w 0x57262dc3730615 0x46c18d4c5d80e2 0x220e619888298bf 0x316a619c2e90c99) (w 0x186262dc2e9068a 0x15b42c74c618532 0x319617183bc98c7 0x26aa60ac6771829)) (q (w 0xf0c2544c67851e 0x31ae1c489ae98d3 0x96a636c113032d 0x13e424c4c6f844a) (w 0x31ce62b88a298e3 0x14b445d8ad71035 0x228a63ac8830a56 0xf0c0928149095a))) (q (q (w 0x19d46284c779106 0x226a628c2970b12 0x18bc4fe4c798baa 0x163c37e81bb18a2) (w 0x22dc3fd86750d52 0x133c44f8b7513ce 0x21ac40d83ad1136 0x1a444578c750a5a)) (q (w 0x31dc63c856d1106 0x315c45184a90a42 0x30e463947fb8786 0x5723fdc7fb1176) (w 0xeb440d49fd81e2 0x186c354868d0dfa 0x22dc45d85210a5a 0x2dd44e884a90b42))))) (q (q (q (q (w 0x171444183c50786 0x132c26788a3113e 0x1fee3fd88ab1136 0x1fee3fd8c531165) (w 0x214410182231889 0x21ac40d8c3512b6 0x22ec63a852d024a 0x172c4e884a9095a)) (q (w 0x220c1e18c531166 0xcda3fdc7fb114e 0x1fec639481b8736 0x21ae111833c8ff7) (w 0x258a453c11b1369 0x13a436a48ab983a 0x574209889a96eb 0x31dc24e80f10ff6))) (q (q (w 0x1fee61e889f0782 0x19f40f88107062d 0xf141e18b50986b 0x30f614a81fc96a3) (w 0xd9a511c68d1445 0x1f412d4c4582e2 0x543e04c518bba 0x314e46c8013001e)) (q (w 0x1f0258bc3a7162d 0x1f0262bc107022e 0x18ca639c1050222 0xbdc1894c758572) (w 0xb5c4b64c7783e2 0x31e6348833892db 0x108a63dc6890b61 0x1c6263ec44709b2)))) (q (q (q (w 0xe1c39a47198d22 0xe40fe4c7f8702 0x320e2b688b09903 0x1c5a5e0cbc104f1) (w 0x5e2642c0f701fe 0x50405d435f86be 0x2ee523833700aa 0xc6a0dcc35f0371)) (q (w 0xdcc4de435f8e06 0x1352643c69d137b 0x1642644c15d0102 0x320a30ac3df0c2a) (w 0x2d340f24c838bae 0x1d94389874d0266 0xa1c3644c8b8ed2 0xb1423e8630991b))) (q (q (w 0xdc46468308991f 0xcb402684ac991b 0x11741f94c918266 0x2a9608b8aa49927) (w 0x20ea64ac61d1085 0x17fc5ad4c9789a6 0x326e33f8be69933 0x327641f84cb1075)) (q (w 0x327e0e781cd0c99 0xbd45f34ca18d3a 0x204c5f4883e9947 0x2af40928ad70292) (w 0x20f2650cca11096 0x283c3f94ca5914e 0xbd44da8add01e2 0x329465088490cf2))))))) (q (q (q (q (q (q (w 0x3ba650cca11092 0x45c3d64ca58caa 0x17fc5804ca7820e 0x32ae29084aa9953) (w 0x8a45364cad8dfa 0x32be27d8a3694db 0x29c251bc533146d 0xcb2538c1cf0396)) (q (w 0x2eba658c1cd0396 0x96c2c78225194e 0x26aa659c56d175f 0x1ff41c94cb583ee) (w 0x32de42283bd076e 0x32ca38fc71f00d1 0x210c420808503e2 0x17142e5883b1066))) (q (q (w 0x211c33c85bd0ba2 0x7c45d74cb3992e 0x15b42ea8679010a 0x2c7416383b4975f) (w 0x328441b8c2906fa 0x32dc4094cb99966 0x32ee65088370712 0x73c0e48b330af9)) (q (w 0x32ec4258cb30cf2 0x2cce65088371852 0x21041da8c7712d9 0xdf465c88331666) (w 0x20dc33c88451852 0x2ebc5ad4b339942 0x187431b88431076 0xe242998b451632)))) (q (q (q (w 0x204c1a388330cf2 0x20dc5998cb3196e 0x2c6664b88471942 0x31dc624896d1319) (w 0x212c4b185fd16b6 0xd1c4198cb31632 0x211464b88471666 0x263633c8ca1106e)) (q (w 0xc4418a81e913a5 0x16ac26149d3908a 0x1bfc4c645ab8cda 0x2636381898c9633) (w 0x2b744e989bf1259 0x329c4e94b338226 0x20fa4e9c21f044a 0xfa465383ff13a2))) (q (q (w 0x19e449685b9062a 0x2ebe274855e96b7 0x20fa653c5dd1075 0x196c34785b5147a) (w 0x20cc4e98ca716b6 0x19e46508837068e 0x2d6e0e289ec907f 0x2ccc17187f30faa)) (q (w 0x2cce33c8ca70766 0x2ccc4198ac11639 0x20fc614837d0dc2 0x210c4c688470c36) (w 0x20dc58c884b14e2 0x121c3ea483f9942 0x2cce16382e30c86 0x2ccc41983471639))))) (q (q (q (q (w 0x7a412c4b33858e 0xd1c41989d3194e 0x21141be83931852 0x20fc5998b451026) (w 0x29c4421898d108e 0x20dc58c884b0cf2 0x20fc59983b31942 0x328441b898d108e)) (q (w 0x198c261483f9966 0x1a742958a5a931b 0x1a7429586e293a7 0x2c6627c849a94e3) (w 0x3262599c6890ded 0x20fc42488410b96 0x1fca653cc97108e 0x46c089883d149a))) (q (q (w 0x32ce41f884901e2 0x1034042807317b1 0x212c3448cb302ba 0x327c196869d024a) (w 0x20dc0e681cb0baa 0x15b441f88491942 0x11444e54cb7994e 0x272e65b883a88a3)) (q (w 0x7c42c584510b1d 0x214653867d0ada 0xd1c419883b0bba 0x20fc65088371396) (w 0x31da228cc97108e 0x21412f49cb8cfa 0x272c4b681f10bc2 0x57263bc83b108a)))) (q (q (q (w 0x2e1c03181251966 0x328441b83471962 0x210c63b88330b92 0x2e1e64b884708a2) (w 0x170441f8c991091 0x11444218b871082 0x20ea228cc97108e 0x100241ec83d099e)) (q (w 0x21062d9883f88ea 0x16da5c3c14518b9 0x97a63bc22507f2 0x1eb413c807903d6) (w 0xbec110821b12da 0x21144c3833705fa 0x2a4c4094c998736 0xdf41cd83991096))) (q (q (w 0x30b6616884a9527 0x18ac2d284a70abd 0x9940e781cb0c7e 0x1ec41eb841b1772) (w 0x15f43bf87830f1a 0x1af435d838f0932 0x73464f83090d3a 0x9940e781c9000a)) (q (w 0x20f4228883504d2 0x20cc0788c42800b 0x72400285d112be 0xcb409881251852) (w 0x20d464b8847068a 0x20ec0e681cb08a2 0x99617d8338800b 0x20cc421896d0446)))))) (q (q (q (q (q (w 0x9a642285d10b8a 0x20cc24382e30fa9 0xb1c1348b1d0c8a 0x2a4c42583b30d1a) (w 0xc2464f869d0d76 0x114441a81c9039a 0x204a134c005106e 0x1aee092814117d2)) (q (w 0xcdc0ae824f1931 0x13e424d80f10d76 0xd24419883d0736 0x1441b8451106a) (w 0x73c0e68c2d04d2 0x93e171825c839f 0x9a61cd8701076d 0x211c64f869d1096))) (q (q (w 0x160028837039e 0x21141de89e912d9 0xd241a28833106e 0x185a0e7c451106a) (w 0x57235ec4590532 0x20ec04286bb8d76 0x57404284d48f1b 0xcb43eac1250f63)) (q (w 0x72c3c68837068a 0x12942288835039a 0x8f23c6c847092a 0x4940ae80631582) (w 0x72c614832d06fa 0x90a11ec1c9039a 0x7240e580630ba2 0x1aec22888350692)))) (q (q (q (w 0x20cc1a4823d106e 0x211c22888350f1a 0x8f60e385648397 0xc3235dc4f716ad) (w 0x114441a81c9039a 0x1ba44c58c94839b 0x14ac1be83b109aa 0x1bfc110884b066e)) (q (w 0x7341a481cf1066 0x257c3d68837028a 0x72c0788111020a 0x12940e489e70fe6) (w 0x20d424a80051092 0x1dda002c84708a2 0x7261bc83d70f22 0x1641e8c970009))) (q (q (w 0x158a0e5c2d914b1 0x1a8c32641cd8a56 0xb6621e8508839f 0x29b2228c45d13a1) (w 0xbec54745098d22 0x1a341cd8bf28f1b 0x14ac56483368f23 0x1fce1cb83368f5b)) (q (w 0x3272409c03907c5 0xe6c4c34005800a 0x1ea61e287a89067 0x1e923d0c3c50f41) (w 0xf142b547a5878a 0xf161e287a68ad7 0x312222cc45918c1 0x46c62b47a78dfe))))) (q (q (q (q (w 0x20de2e08ab6906b 0x16a241dc5c114c1 0x17b463e45a98d0a 0x210e2e38b0e907b) (w 0x2e2a422c5c11725 0x1bfc4c748478a06 0x212e00588bc9093 0x2c7a45ec64f1609)) (q (w 0x1a44565498f8bda 0x29662e58b5e93d3 0x16e22d5c68f0b55 0x30d22dac5b50cb6) (w 0x170c58a45b985f2 0x212e03a884a94db 0x2ee24f4c3ab13d1 0x173c4774a938a06))) (q (q (w 0x7644af4ab78b92 0x2c160f48b9c9597 0x2c3e27584f70845 0x66a4ebc56913ad) (w 0x2c5636986bd8d7a 0xd3406c8b8f138d 0x8fc18683090542 0x83417489d5065a)) (q (w 0x9fc18449c7800a 0x83417489c7047e 0x271c00d830c938f 0x17bc18e888305d2) (w 0x8342e1824314da 0x1e9432649c78ad2 0x7860f0830c963b 0x1a6258fc0051801)))) (q (q (q (w 0x1a345bf46998d0e 0xd341a7832896af 0x1aa437f8b3296bf 0x2dfe4798bb29667) (w 0x2e4e354868d0cd9 0x20ba5d9c6ff0da5 0x21fc44b891515ae 0x1c4110825a9773)) (q (w 0x4400581229803 0x2a7e54f84228247 0x30a60028717163e 0x30b609582f10659) (w 0x27d628189f50931 0x40261ac2ab0c55 0x310e00287070e4e 0x159a624c27d03cd))) (q (q (w 0x116401d4c57838a 0x318608d891c88b3 0x31f6299852d11d9 0x31f4411852b1061) (w 0x325628086c898fb 0x1eda64bca3111e9 0xc5417c84cf18aa 0x326616b811b0cfe)) (q (w 0xecc0aa82c31505 0x9542f28c5902ba 0x9d416b89bf1932 0x134426384cf18c2) (w 0x19a432f8997186e 0x7a433f831505f2 0x9e212ac11b0622 0xbdc26782551192))))))))) (q (q (q (q (q (q (q (q (w 0x46c18881e9062a 0x7143f842558cfe 0x70c3e847d38fa6 0x297a3e8c7d30382) (w 0x1f4e34485bb0bee 0x4c00780150fb9 0x4cc62147e98fd2 0xaac3214a5f8256)) (q (w 0x88c5484a83853e 0x190c140898e98c3 0x12409b4c998c7e 0x1cd264ec32b0652) (w 0x15fc2be84430c06 0x14d43714c9f800a 0x1e741f94ca18d46 0x159421e8562994f))) (q (q (w 0x189e00286269963 0x2c1a450c0051141 0x145584b07800a 0x1c1e00287069563) (w 0x1c2a004c0050011 0x1438b470b800a 0x1c36002870c8e2f 0x1da2389c0050e25)) (q (w 0x143b54769800a 0x1d9600287648ed7 0x1d82388c0050e21 0x141354761800a) (w 0x2d960028b6484d7 0x2e9239ac0050e69 0x145be4ba5800a 0x2da60028b6896fb)))) (q (q (q (w 0x31fa602c0051809 0x146424c7f800a 0x160028c8a990b 0x972645c1051169) (w 0x22d2659c0710442 0x1eaa65bc1050222 0x155216cc2d90ede 0x1c4c3b4455589c2)) (q (w 0x32e609784aa8f57 0x16ca65dc92d0679 0x32f62b682230bae 0x32fe47081d910b1) (w 0x9e2660cc850845 0x1994356833d0436 0x1c1c38d4cc38cb2 0x7943898750998b))) (q (q (w 0x332629d86e8998f 0x19343d7852b0dd1 0x332e38b84228f5f 0x7641864ccd88ba) (w 0x287432786cc999f 0x17742d94cd18d52 0xcea669c6690cbe 0x3356335865d0292)) (q (w 0xc241858023198d 0x2c2c04980cc998f 0x117c31f4cd780ee 0x25a266cc6230dc6) (w 0xffc2db49698e16 0x310a66dc68f044a 0x148c3d14cdd81b2 0x86c4f04cdf8a52))))) (q (q (q (q (w 0x289a4f0c33714ae 0x1bf2670c50501fa 0x1a444354ce3874a 0x17662ec88c890d7) (w 0x33962fc85f70b52 0x16ea673c2230b75 0x19d43674ce9845e 0x162a675c5f50bf6)) (q (w 0x17d421585891026 0x80c2d948138bf2 0x33be3488cbc99db 0x13a427c86d31215) (w 0x17541ec4cf18bea 0xf662fc85f50cf6 0xe644878c7d123d 0x33ce252837d0736))) (q (q (w 0x243c67ac52b123d 0xd1449b882b0742 0x33de1be8cf31126 0x17d42fd86770d9d) (w 0x33ee029840099f3 0x16c412484050b19 0x17e42fa85f70b66 0x92420285b499fb)) (q (w 0x33f4327858b0b12 0x33f62fc85f50bee 0x232467e85d110c1 0x33fe2de85cb11e6) (w 0x7440ec858d11e5 0x16c41018405047e 0x17e42fa85f70b66 0x340e67b890a9a03)))) (q (q (q (w 0x239c680864f0d9e 0x17d42fb85fb1756 0x1e2a680c3490bf2 0x125c5cb82ab0e22) (w 0x16043228641003e 0x2c044ef8247110a 0x17fc579837106d6 0x27f22c0c1d90692)) (q (w 0x23642dd849b0056 0x1b3c33b84e90c9e 0x2dfc2c0890b0da6 0x34042ea840b082e) (w 0x10ac2fb85fb10c2 0x17d42f584350862 0xcc2015c9070bf2 0x224c0ae82e9024a))) (q (q (w 0x3c410182230496 0x193c46c849b0b66 0x1b4c367867709d2 0x17e42ee85f50bf6) (w 0x2eac4738d030bee 0x17dc163802b0bba 0x241c67f837d0bf2 0x2752015c3b119ca)) (q (w 0x1a44576424b868a 0xae01588c88663 0x8e40ae80f112bd 0xba419589d5024a) (w 0x239a2c0c0630692 0x328c54a49fd99ee 0x12843364aed8cfe 0x17ec17a89970d22)))))) (q (q (q (q (q (w 0xcaa250c67f0bf2 0x74417382471486 0x954188831510c2 0xdf433f82c70236) (w 0xac43d84a11126 0x290e672890719fe 0x290c1a3825510c1 0x339448384a11126)) (q (w 0x30ea250c02b10f6 0x290e2fc85f704a6 0x17dc2d9805f0b61 0x29942dd4c3b8bf2) (w 0x29962fc85f7045a 0x29342bc83770d85 0x2dfc485849d03aa 0x19f433c80f10eea))) (q (q (w 0x7418983110e1a 0x192417782f103a2 0x2a54194823f048a 0xb1c101824d10c2) (w 0x22bc21a84310856 0xbc644985bd10f6 0x19e44058a4d1215 0x57433680f10226)) (q (w 0xffc029805d0926 0x30ec53282f10b76 0x17dc2fd8011007a 0x21ec1be85f9086a) (w 0x102c46442f191b2 0x19b4073878894cb 0x17e42fd8af9062a 0x16cc53285ba81cf)))) (q (q (q (w 0x202a532c5f90bee 0x328e0788a4d0226 0x8bc1248cff8622 0x236413a831d14ca) (w 0xbc407386791216 0x3394015887b0942 0x20ac299891e94cb 0x224c1cd8399121e)) (q (w 0x39c33c890b14ca 0x21ec672837d05e2 0xfca073c4a10056 0x242a178c7a30f32) (w 0x193c36783151946 0xec42fa85fb01ce 0x128446c802b10f6 0x9c452181fe81cf))) (q (q (w 0x1e8c3d0857119fe 0x17ac29a864d13ea 0x11a40058595115e 0x299648f869d0dca) (w 0x29945df83ff029d 0x1b6448f83af0a42 0x10c4215827704ea 0xca20a7c37d086a)) (q (w 0x80c1128861152a 0x17e42fb83ff0b76 0x2fec4734a659126 0xe84290882b14ca) (w 0xdf40a7890f17a6 0xb9c25088d919ca 0x21ec17a88930cd6 0x195c367890b0056))))) (q (q (q (q (w 0x197c2fa83b10bf6 0x12fc674414f81ce 0x45c188815d1486 0xa42fc82750bee) (w 0x53c3c482f50cbe 0xac43d80e705f2 0x102e20584008943 0x290c11785b30b76)) (q (w 0x1e2425081170622 0x197c17c82f5029e 0x17dc015887b01ce 0xae2fc843104ea) (w 0x2322073c347047d 0x14ac5e9414f89a6 0x2be2250c4ab0a42 0x1284521c64f0cbe))) (q (q (w 0x12ec37983ae94cb 0x29945df81430292 0x45c0ae81251486 0x9d42fb85fb0052) (w 0x10d4218842b04ee 0x1bce0a4833c8977 0x17d42fd86790d9d 0x339626588c894cb)) (q (w 0x2364282849b11b1 0xc5440580f10236 0x2362674c65f15ba 0x20aa651c11b1946) (w 0x33fe1d0852117f6 0x2594194834710c1 0x193437285690b36 0x166e13b82750d3a)))) (q (q (q (w 0x166c4878cff17a5 0xc54173831106fa 0x33a465189971126 0x3394473802b11fa) (w 0x166e1d88a651216 0x241a674c20d0651 0xe842a9459b8b36 0x10d4218890f17a6)) (q (w 0x166e0a7859a97a7 0x7fc2508251145d 0x193c33e8ca30622 0x9c467288e70b36) (w 0xec4532890b0976 0x12ee1748ce88943 0x1e222cdc3451269 0x1b3a49ac13b028a))) (q (q (w 0x53c4834a658cde 0x131c4fe890a99d3 0xfbc66049fd99f2 0xf445e989d11622) (w 0x126448b864f16fe 0x126c48586cf19d6 0x17d42f585fb19ee 0x33c4252837d115e)) (q (w 0x236421a842b0862 0x33945df49fd93fa 0x10c421589fd17a7 0xac47e83b1086a) (w 0x53c48384a110f6 0x128634e892e8057 0x24be2fa85fb14c9 0x27f60e284fb0acd))))))) (q (q (q (q (q (q (w 0x80c10683391125 0x126c18386c494cb 0x120463889cf0d3e 0x1bf4290855f0906) (w 0x17dc2fd870509f2 0x75c48588af0bd6 0x299443d88d9047e 0x19f433d86710cea)) (q (w 0xac163864f0cae 0x299647988610b8e 0x165434a84110bcd 0x33ac34b890699d7) (w 0x8fc0e8858b0b22 0x21842e385f90bea 0x33c634b85e699d7 0xe449a44118822))) (q (q (w 0x17e42fa84110b16 0x83444983370b2a 0xcda01cc20310c2 0x21841068893126a) (w 0x2fc06744118406 0x10c413a8141082a 0xcdc208800b0062 0x80c430820d1126)) (q (w 0xe42c4859119e2 0x16542fc85f500c6 0x20ac0a88bbe8073 0x187453a85330a56) (w 0x1c0c380890b121e 0x10d4218842b0bce 0xf6c49a44118b2a 0x7442c585910822)))) (q (q (q (w 0x224c19b8039048e 0x29946758203041a 0xac2fc85f5058e 0x171c13a827105ca) (w 0x204a01cc86111e6 0x2efc34b8671098a 0x10c42158a750a56 0x1874381890b086a)) (q (w 0x239a208c701121e 0x104420ac4c914e2 0x1c04485890f0c3a 0x1b5438244118e06) (w 0x2b7449a851b130e 0x27e40fd8aed05ea 0x2a541a4887b0cfa 0x17ec01c8411120e))) (q (q (w 0xac2fa84350856 0x322201cc8f310c2 0x12ac24d812501e2 0xe401583b68823) (w 0x131630387348073 0x132638086830de9 0x7440ec831310f5 0x834341c2c701ce)) (q (w 0x193c32f868d1126 0x241c43085c30dea 0x17ec2fb802b0992 0x8c419c48138072) (w 0x21ec651831094cb 0x218461281d103b2 0xe437f890b0bfe 0x83412248139026))))) (q (q (q (q (w 0x210c4494aed868e 0x10c421a8bd299d7 0x1c0c4974bd38856 0x33c60a48336925f) (w 0x1a1c56382f514c9 0x9d4015859519d6 0xe4409890f10c2 0x2b1e177864c94cb)) (q (w 0xfbc38687650d4a 0x30b453085a50c52 0x83407381db03aa 0x15a445785eb068e) (w 0x328c4854ceb8b86 0xc5e17a8b9d062e 0x193c18b8a4303fd 0x33ac44982f514ee))) (q (q (w 0x16540158271058e 0x243c43080390ae2 0x29944838bd31026 0x50449f882a862f) (w 0x8fc1018337024a 0x243c2e1802b058e 0xe40ec8bd31026 0xc5c43d88610692)) (q (w 0xd0c11f481399d2 0x7644098893041a 0x170c163831710f6 0x1b3a01cc8610072) (w 0x17d437f8bf30c9e 0xc5e2fd85f70056 0x242c2e1c5ff17e9 0xb8c3f482c7062e)))) (q (q (q (w 0xe421584350862 0xac26489070b8a 0x331a409c5fb0bee 0x954177887b068a) (w 0x13b435f88d90e6a 0x157c095813309f2 0x8d445785eb0956 0x21ec1b58a52927f)) (q (w 0x5e40ae8add01e2 0x6fc05e801100e2 0x10c413b82750376 0xdac1844a65886a) (w 0x290c0f2887b068a 0x4e409f87890032 0x193c32f82ef14ca 0x1bf441587350e9a))) (q (q (w 0x1484296852319be 0x181c310861f127e 0x17ac32289590c0a 0x13244838235115e) (w 0x1fa424385fb0bee 0x24fe21584350862 0x2364494811502b9 0x13e4567833b128a)) (q (w 0x154c2af814112aa 0x1a3405d86fd0a42 0x3394473893f1126 0x1fa424385fb0bee) (w 0xb1c21584350862 0x241c2e2803905c6 0x17ec2fb802b0992 0xc5c48544c99026)))))) (q (q (q (q (q (w 0x121c4ac43178992 0xb8c3f482c70993 0x187421584350862 0x204e18b890f0072) (w 0x242c409892f120d 0x187420a88c89027 0x241c30e84c8882b 0x1fa418b890f082a)) (q (w 0x10ac21a843105c6 0xe640982c70072 0x23f218bc717194d 0x162a20ac03919fa) (w 0x7642d988f30c9e 0x914123820303a2 0x13262fc85f50bee 0x1fa62c58c810b11))) (q (q (w 0x204e2fc85f504e2 0x2324479841510c1 0x16a448385cb0ba2 0x17dc2fc803911fa) (w 0x105620a88c8925f 0x24fe0ae81250959 0x96c1f48201006a 0x21418082710b6a)) (q (w 0x17dc2fc8bab11ce 0x5e408887889487 0x20ac0db815d01ca 0xba419681250262) (w 0x80c1118893068a 0x212c47380bd1486 0x10544648bab010a 0xac13b827505c6)))) (q (q (q (w 0xe447e85a9120e 0x17dc21884350bf2 0x12b447344158602 0x8bc19d81250292) (w 0x195c2d88c3b07d2 0x744479858b0c9e 0x9d4101823f13be 0x241c43083490bea)) (q (w 0x290e2fb85f90b52 0x12b2532c4cf11b1 0x16d41f48581064e 0x1a3c47386911126) (w 0x1a0c2fb85f90b66 0x1a44409889316fe 0x290c2d9892d0c9e 0x105443083490992))) (q (q (w 0xb1c2d48907125e 0x10d4218842b0bee 0xe447e802b0bf2 0x3dc46c44158602) (w 0x19322c0c70b0993 0x175446446838f42 0x277c497c8f31027 0x1c72521c34311fa)) (q (w 0x232403484cf0b02 0x22bc11c895f0036 0x241c521820b0182 0x105413a827105ca) (w 0x9c643082c70072 0x384290815f0375 0x250409584ab1056 0x91c0ec892e8b03))))) (q (q (q (q (w 0xe447e82c704e2 0x105443083430b7a 0xe42ec88fc84e3 0x9c620a82710bb3) (w 0x148429f86fd121d 0xfa4473882b095e 0x16ec09281490282 0x9c44498691066e)) (q (w 0xac2fc85f70bf6 0x572138c03911fa 0x24d44c8471d8222 0x204c47e492f8f12) (w 0x76447984150072 0x16f44838349047e 0x9c4163820310c2 0x9c620a85d9082a))) (q (q (w 0x23222ecc12b0955 0x23f420a82710bba 0x4945f442718072 0x20ac0a488e7082b) (w 0x23f4348891b0282 0x9c443d802b0072 0x1a242a986fc9027 0x17ec0ce8941121e)) (q (w 0x129421a84310bee 0x14841f484a89323 0x17ec34486fd18f6 0x12b2521c5f90bee) (w 0x291c25485211452 0x30ec1f4822f05c6 0x20ac13a85b30b62 0x17dc21885f91322)))) (q (q (q (w 0xe447e88131126 0x45c3c44a298056 0x1640df4a77820e 0x15c0df4bab80ba) (w 0x9241894c3b80b6 0xac13a8c3b045e 0x193c409827110f6 0x28f42da4c7b8cbe)) (q (w 0x17dc4c8882b18f6 0x204c521890f1126 0x28a4015803911fa 0x1a2434788e70aa2) (w 0x10d421885f70b66 0x28f601c88fd0bf2 0x16bc1fb8a2911cd 0x16be01c88fd147a))) (q (q (w 0x8bc17180bd1819 0x16bc2008b230286 0xac2188275147a 0x44c08381788b5f) (w 0x6fc05e80cb02ba 0x10c413b82750376 0x50c25b802b086a 0x32e21885af0816)) (q (w 0x32e065827110f5 0x239c40989911125 0x20ac01c88fd0056 0xfdc46440cb8196) (w 0x32e01c88fd0196 0x24f42908bab1055 0xac40988930952 0x32c1ff88e707d2)))))))) (q (q (q (q (q (q (q (w 0x572015c03911fa 0x934117805b00a2 0x9d42fb85bb0b62 0xac01c88fd0bf2) (w 0x9c443d811b1026 0x32c32f83148197 0x9c443d867f0236 0x13a436a890a8197)) (q (w 0xc54078849b149a 0x193c32f8add1016 0x1b521fbc5f50bf6 0x17ec48586790a36) (w 0x102e2fa84350856 0x21ec08980cb1946 0x16c028815d04e2 0x16ec2d8824d045e))) (q (q (w 0x9c4409887b07ee 0x23f42fc82750bee 0x32c46c802b0072 0x23cc4b2858a8057) (w 0x17e42fa827704ea 0x17e42fb83308073 0x93650683288197 0x339a138c0a3019d)) (q (w 0xcc62fc85f70d22 0xce21fbc141066d 0x19f401c442b85ea 0x129c197403991e6) (w 0xa2c2be45af906e 0x50c0ae48138506 0x239e32b833891b3 0x24f617582ed160d)))) (q (q (q (w 0x91a4b2c7170f39 0x3314034499183ae 0xfbc09984ac80d3 0x1e2608287889453) (w 0x78c51ec74d0ec9 0x1a7c27886c09487 0x193c32f83129647 0x31ee3108734981b)) (q (w 0x32062ff81d91849 0x157a651c69d0d85 0x180439a4cc58a56 0x16420146018c06) (w 0x339e175830880b3 0x15fe0ed83d30afd 0x83e10783ef106d 0x1c3241bc2030671))) (q (q (w 0x1b02674c7650416 0x1b0a675c69f09b2 0x1cd467bc6a106d6 0x23f41f4833099f3) (w 0xcdc02e840099fb 0x32c11183310bba 0x1a7452d43318862 0x190c140863e99ff)) (q (w 0x592681cb131a03 0x1d843ab416586ae 0x1b0421e863e86af 0xd5c10b443d8c0a) (w 0x29dc625823086af 0x6fc3488c3b148e 0x10c413a891b066e 0x101c2c64d058282))))) (q (q (q (q (w 0x1d7c10a4407881e 0x229c56e840a881f 0x341e17a86b70cf2 0x242c3828cf30769) (w 0x33ce0a7802b1a0e 0x82c4e88bbb1925 0x26a458884830902 0x13a41be855f049a)) (q (w 0x17ec33c86d50766 0xac45785f50bd6 0x1c141de45f58a56 0x17d40a7802b0bf7) (w 0x17d64878cf31126 0x2c360158b0d123d 0x2c322fac5f510c1 0x44c3d84b0d8a56))) (q (q (w 0x494586840b1a13 0x12942fa82550956 0x17d60a7890f0a56 0x296c586c6470b45) (w 0x80c47e8d0b8c3a 0x14ac25283f70662 0x26a467e89d08663 0xcc4686c37d19fb)) (q (w 0x30444a243318a56 0x8c4348833b125e 0x6ec19b80bb00ae 0x9d41cc8141037e) (w 0x1322497c4350862 0x74c479800507b2 0x294c184802303b2 0x53c48388af0bd6)))) (q (q (q (w 0x75c00243d985d2 0x6044af8acb0b02 0x17ac388877106f2 0xba40a78907115e) (w 0x13261c3838106fa 0xb4411f83270955 0x2d041bc458183a6 0x1c4426487710aca)) (q (w 0x1c1435b85810ed6 0xac45785eb0772 0x17d443d814f0a56 0x243c1c3838106fa) (w 0x141068c2c8993 0x8c0ec81d311fa 0x17ac529830907b2 0xba40a78907115e))) (q (q (w 0x14ac56484c887b3 0xf6446444c9921e 0x243c26483870702 0x327a1ecc5f510f6) (w 0x17ac2ea88f303b2 0x16d446484c9915e 0x1a9447e83e908ca 0x80c10289d10c8e)) (q (w 0x1ba458886e70976 0x24bc44983d913aa 0x10d421885510bee 0x21ec487852b094a) (w 0xeca1ecc8610bea 0x13242d845818056 0x26a431288fd0d22 0x232437485f90bee)))))) (q (q (q (q (q (w 0x191c35283e908ca 0x1ba458886e713a2 0x2814449858106fa 0x14ac43083d91056) (w 0x21ec0a78907121e 0x177412e43d98bea 0x27544d4820311fa 0x243c015858106fa)) (q (w 0xcc444988c9010a 0x14ac2fa887b07b2 0x33f41d744c9921e 0xf64264858106fa) (w 0x243c295827704ea 0x10c42a88d0484eb 0x12aa13bc4a5086a 0x14ac13b88930642))) (q (q (w 0x9de1be8275121e 0xd1443083311125 0x53c483890f0692 0x341c485432184ea) (w 0x243c2958277123e 0x1f52198c32110f6 0x95420584ab0226 0x247c1988a9510c2)) (q (w 0x1294190887b04ee 0x9d4487852b029e 0x2184686858084ef 0x241c679887b0692) (w 0x9d4487852b029e 0x9d45fd889284eb 0x243c29582771056 0x9de03c871c84eb)))) (q (q (q (w 0xac190c39b0765 0x13a40cb433184ea 0x13f424243d98abe 0x10c615786428817) (w 0xac21ac3a10765 0x14b45fd427584ea 0x121413a882a890b 0x1c3213ac3311126)) (q (w 0x21446443318266 0x275411b83088993 0x327400487328b03 0x9d613a8bd28bd7) (w 0x19122fac4f90d89 0x4443c445f78516 0x1e2602984c28bf3 0x9d23eac0ff0e19))) (q (q (w 0x20ae0a789070ba2 0x257a457c14f1a11 0x97c449890b83a2 0x3c42fc80711966) (w 0x16f40a789070056 0x22bc43d87b104ea 0x20ac430814f092a 0x262c53b87b08bf3)) (q (w 0xe446485c111fa 0x16f40a789070056 0x20ac430849504ea 0x202c4f3887a915f) (w 0x17e667285f9115e 0xe2405c82b10c1 0x202c0a789070b96 0x23ca01cc2750b7a))))) (q (q (q (q (w 0x24d447e81f30b82 0x16f40a789070196 0xd1450f40cb84ea 0x21ec06588931057) (w 0x97412f82030072 0x49413a85bd0056 0x202c0a789070bf2 0x2324532880b0992)) (q (w 0xe623286428057 0xfcc021804d0489 0xe622e80388197 0x12a40a7c04b19b9) (w 0x91a13ac7fb0956 0x324a0edc01b03b6 0x4cc38b44c992ca 0x2a4c30286448bf3))) (q (q (w 0xf445d384989017 0x1e541eb8a9e90c3 0x8fc0ea862690f7 0x119453a489394c2) (w 0x232664984a8915f 0x332a479c4f11779 0x8345368c2d0bde 0x204455e87f891fb)) (q (w 0xbce1aa82f2920f 0x20bc34883991235 0x862487c901112e 0x24be1218247053e) (w 0xe3a49ac04d0485 0xe8459949458efe 0x1b5434d86e292cb 0x1b0e35086c294cb)))) (q (q (q (w 0x79c12282610431 0x90a53bc92f1892 0x1d441068aed1892 0x226254ac713062e) (w 0x91254fc89712ae 0x2d92599c2431892 0x2d0632282cb1712 0x2c7a5d3c2af071d)) (q (w 0x9ac3bb4bbd803e 0x1dde13f826b86f2 0x14ec34e89f50845 0x75411f453b8a6a) (w 0x31260898afe97a7 0x90a672c1131369 0x2ef41068b1f004e 0x1d543a98a7699e7))) (q (q (w 0x1d4e1eb878b0f2a 0x21a23aac2d11809 0xf5a53bc8811036 0x1cd267ec7510f26) (w 0x2262682c3eb0412 0x3322683c81119ca 0x9c2328243064e 0x33cc5de8b1f05e2)) (q (w 0x1e52686c04b0256 0x1c7e1eb87530e3e 0x189c44981d51561 0x189e2b4859f0c52) (w 0x298437482090719 0x4a432686a50c4e 0x1e1c38b856901be 0x13ac0258b0f05e2))))))) (q (q (q (q (q (q (w 0x1fe455688068c4f 0x1194664837d1892 0x12a40928627122e 0x1d4e2b884fb09d2) (w 0xecc3b282c717a5 0xdf41c08387064e 0x1c3458784651992 0x12c3a9812b0e2e)) (q (w 0xa4c53247538952 0xcec1d988390cae 0x21dc664869106fa 0x21a4313891708ca) (w 0x21fc27484a9024a 0x39a313c02b09f2 0xc9c3b281d5059e 0x33240e38381070e))) (q (q (w 0x1d0c22e84650aca 0x4ac38b870d161e 0x1fec3a9862717f6 0x13ec25584a90096) (w 0x1d4e1cd833a8c4f 0x312440789571021 0x1174232863e9127 0x4ac38b8b0f1563)) (q (w 0x193c32b875310d2 0x1bfc5d986d10bfa 0x224c43f88810d52 0x1fec2b883d30c4e) (w 0x12c22084e9024a 0x13ec27c84ab0952 0xa4c14e82e48c4f 0xd6453283b3071a)))) (q (q (q (w 0x1b8c060867906fa 0x1df438f890f1992 0x4a43c5891708ca 0x49458f83d7139e) (w 0x1fec2548d0d0096 0x11942cf82f08e3f 0xb1c1d9837d0dd2 0x7c01382470486)) (q (w 0x12a402587fb0e3e 0xe6430988388e3f 0x119440b887714ca 0x2c7c4e78129122e) (w 0x19d4254804b024a 0x1d523bec02b10ea 0x91c16383b306fa 0x21a43be801f004e))) (q (q (w 0x1fec686871f10fe 0xbd456e471f8952 0x1df64838a9f0eab 0x71c30787b90e89) (w 0xb4c16887458c7e 0x117423282470aca 0x2ef458f82f1004e 0x1df45fd812b19e6)) (q (w 0x4943fd88930cfa 0x12a4025844109d2 0x13ec27c84eb0956 0x241e3548c408f73) (w 0x21fc487c88110ea 0x12ac313871f0f72 0x13e4275844109d2 0x2e045de82428c4f))))) (q (q (q (q (w 0x224418c832503a2 0x339408982e701be 0x2424404864d0cf2 0x189c2f985f110f2) (w 0x110402584f909f6 0x12ac24d849d0952 0x2abc4d440df8ff6 0x119453243199a16)) (q (w 0x22e40ff82f1052e 0x19e45ce82f515f2 0x1fec624880f0ff2 0x13dc27584e90ae2) (w 0x2e8409284fb09f2 0x1c5c58743258096 0x1ba440b84650252 0x189e025837d0732))) (q (q (w 0xb1c45c803905e1 0xc9456886270766 0x12a45d083d30096 0x1a542558125093a) (w 0xd1c27b84eb0ff6 0x264c568403981be 0xc96449887f1102 0x13a427c84fb0072)) (q (w 0x126c2b880df0d2a 0x189e0158aaa8073 0x201238fc22d0b6d 0x187417847b99892) (w 0x106423f863f08ca 0x16141f487ff00e6 0x5c31386d50bfa 0x2e7457c810703ee)))) (q (q (q (w 0x19e417a8ce5136a 0x7ec03987ca8b0b 0xc440ae80eb09aa 0x1fe40898c6d15ba) (w 0x3ae25286790b0a 0x19f44078755112d 0xf3c02587b901d6 0x49424e84a91742)) (q (w 0x1fec24a86950956 0x13ec27b84eb09d2 0x51400b40eb89f2 0x1df456e8af9020e) (w 0x2a7c33e82f5132e 0x13a401c80eb1126 0x37c1a384fb09f2 0x1b444ed83b681d7))) (q (q (w 0x1a6c566833a8b0b 0x297419d46278cb2 0x8ec68547558056 0x1d54348887714d6) (w 0x189c36a85fd0c26 0x2544440869515a2 0x26fc3f9423b8cea 0xbec36a861304f2)) (q (w 0x12ac092823b0cca 0x21fc43a8ad10cea 0x1a5427484f901d6 0x126c015803901be) (w 0x37e00d8bb08073 0x3ae00d8023048d 0x8ee2f985f10c99 0x31243bec67d132d)))))) (q (q (q (q (q (w 0x1d923dcc80f112e 0x9fc18742c98592 0x1a945ac47f383a6 0x1fcc5bb87649173) (w 0x1194351842293b7 0x2ef252ec6e90dce 0xc3c123864b1026 0xe2c3b281d3061a)) (q (w 0x276e45c89db14ba 0x4ac4af81d9163d 0x110425584a90096 0x91a532c49b093a) (w 0x75c5324a6b8c7a 0x11044ed4a6592be 0x1c5c386849b093a 0x25a425584a90096))) (q (q (w 0x12ac254804b0ff6 0x2a7e1cc83b693b7 0x2712063c0c700d1 0x74c2c94aab8702) (w 0xbb44ed459385d2 0x12740ec83d3061a 0x164e0ec8592955f 0x341453a84f306f1)) (q (w 0x1d643b8892f0b3e 0xa7c3f987650e22 0xc3c121824705d6 0x12c0eb801f061a) (w 0x127422084ab0952 0xe1c3b244f38936 0x1823b8c91f06e2 0x7044b44acd8152)))) (q (q (q (w 0x3643fd8a1301f6 0xbcc232879e96b3 0x2e843248a0d0dc6 0x1d6c48b892e85e7) (w 0x1d6e39787330ece 0x1d946828759125d 0x6842b24b9d8486 0x2e725d8ca5d08ba)) (q (w 0x1d6c09a88b905a2 0x12645948b7709ee 0x6c012802301d6 0x2e843fd8b5904ea) (w 0x12ac06c84a90096 0x2c7c4218c928eb7 0x1e7424c855f0876 0x1fec66e871709f6))) (q (q (w 0x12ac06c84a90096 0xb443b54bd38eb6 0x13dc3738a5d0d4a 0x90c24c8b77064e) (w 0x6c012802301d6 0x1fec01c875b17a6 0x1d6e5d084a90956 0x1b9a5e9c917139d)) (q (w 0x724620c6a5069a 0x74c4ed82ed0616 0x13dc24e89e703ae 0x2e8424d84f9155e) (w 0xbb427989da8393 0x2e843fd81c9061a 0x13dc5d88b0e8393 0x10ec52e44f39742))))) (q (w 0x158c2af89db8342 0x32144b484f30932 0x1fec0e480ff01ee 0x12ac254804b1742) (w 0x393 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(20,12147826821),(21,235),(23,8154397711225463095432),(28,3407744426338527382975780057587732),(44,1035941177416278159),(52,2435051291319650533380),(93,927845989125062799),(99,13293618715734915581385318191102738436),(101,807168341448865030436876058665),(107,11274756136),(111,3837174991453258162181),(115,36573843213834234657816612),(117,3837174995301750185989),(135,134154714259603),(142,99517144998021),(145,954862087519248519),(166,100616656642183),(167,21460868502579972841578500),(177,10404368998033204142103),(178,10404369016175280226331),(191,36875705900513244815269909),(201,7416347802642181816360),(220,549711270947250233615007760526),(228,2576123539604900380187849275121705),(229,7674633757517367353480),(230,69825163092000),(231,69825565777970),(237,31435797804511218035236869),(240,3726494533608875917317),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(263,4464575992130506661895),(266,10846928735012546469894),(267,10847144907794660253702),(268,10847144912193109417990),(285,876594),(286,10625747968804153163792),(293,544969643463712806),(294,4685896367175817945126),(295,1044928033423761544),(298,14295670953),(306,1107989974488637606),(308,17114800311),(309,37480611392548597035008028),(312,515044717905901143068024832132),(314,3468379727614158479364),(315,92919269867653),(352,860283745827127432),(356,119687567112827634096349201),(364,20605184100368234344513846969725632540),(376,262474119257666047147430658054),(377,21103401202440462021043841292199944210),(392,12148048020),(395,30830486412040401280090116),(396,6752183940747769995358),(397,140754468380820),(399,6174253073),(400,17114259632),(402,41210692803466421460003798491108548636),(408,119989097627488584571437060),(410,1035944471051493460),(411,104465886920854),(415,99517413433477),(427,262474118076930293647676858374),(431,139104932503700),(433,9076897086833086128283),(457,128655679651999),(462,495453140528439366),(463,140203437580460),(466,1148546560659218604),(479,80273342496835),(482,216060880781411),(483,108311694327940),(484,109411205955716),(485,116008275722372),(486,124804368744580),(490,1459212463857246212),(491,1459221259950268420),(492,707149813825388624),(497,954875284611965060),(498,125357748953229),(499,1026937276964839556),(504,1468220762757849094),(505,1468229558850871302),(506,9408884439714182586569),(507,104465886920863),(512,963883583378350214),(513,1035941177416278150),(515,8707894637619850805385),(517,68724644380689),(519,15089679871965743341574),(520,614082944838970559892852236373),(522,10134151199),(529,15053020595190753755202),(531,112709740839044),(533,1107989974220185766),(534,113809252466820),(536,468418345939894319),(537,120406322233476),(538,17114202271),(539,136901480063109),(542,563017031013433421),(552,69824827498575),(556,76171071275208273185276037),(567,139654017458350),(578,5838921759),(585,981902380739747986),(592,69827377815614),(605,3800308533151081603113),(608,122608969900183),(610,2535571103424878000936832075251758),(612,30830597092504843537399812),(627,1139531116677685405),(633,8275537583473048257746803903160343),(644,8781695141208258961583),(654,138553297895580),(655,14295564328),(659,50033483579423),(664,43985766973471),(669,1010197460063806521014512951362),(674,1116994974048518160),(682,1144036915731349662),(693,213861857525859),(695,15436906723),(701,58830852235332),(703,3837377684775725506565),(704,153522700824964436900501135401),(706,9445872510600198742110),(710,1062977070777794724),(713,1416241610797576531044503415009550893200752644),(717,544969643463712790),(724,1121527164670107874),(725,5071206587893929989214439466221718),(727,2454426608218827128124894301577254),(730,1071984270166769830),(732,125906229469331),(737,563007134804344849),(748,51682885427219),(757,14290539747243178506192709895837499396),(762,68727664713788),(763,468418345805676589),(764,123615875086332472095555588),(765,139654890193072),(768,269902968825080357342314709038),(775,13429788191944442740780),(778,73752924623204365970473093),(779,130307430383788),(780,138554371571884),(787,9261089781600605954142),(789,13503584176538181550126),(792,131407076245678),(793,139654017433774),(833,1787996129121304626),(844,1153058410180968631),(851,15053110685878018850874),(858,1144052860663316666),(861,5704884256),(862,1067478470777610388),(865,68726724984891),(873,140754468831452),(875,69827377422367),(889,1108003718115508390),(892,1153061708313116862),(893,125355601207437),(899,1751936540138848260),(900,8191210140077953040531),(901,1769950938648330244),(902,1787965337157812228),(903,1121526065091354820),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,75566866777478066511241399),(910,86321730224261),(911,74357498236005667501957255),(913,3350797),(916,3252501),(918,3350805),(920,3252503),(922,262470492037476332793191841836),(923,3350807),(924,3219739),(926,3350811),(930,168798332987345731440037528347044751835152),(931,3318049),(933,3219749),(934,3252517),(935,3285285),(937,1148553157192073366),(938,1107986125593870486),(940,3252519),(941,27916364077115822139875542208910622761),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(951,14794766178158820032578),(952,8032148677598882970545627991564341),(953,3219773),(955,37480611392548597236351004),(957,3350845),(958,125906363785364),(963,3350847),(964,74357129229057799958372487),(966,9224227823600595624093),(967,3252549),(968,140204713033911),(969,3318085),(972,3252551),(973,3318087),(975,14942340130748496445506),(976,218259904036963),(977,14610298737421724516418),(978,224307217989731),(979,140204712960173),(980,222108194734179),(981,262463237744553761983627837444),(982,855784545655447639),(983,8113270883839486950499624254128178),(984,9150548947439770058900),(985,756685010740740136),(986,1026900988382969956),(987,109960961769604),(988,623988277398388503946205773852),(989,1643868844672458756),(992,954843394345042004),(993,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,819735405523927094),(998,1035908187637710950),(999,810728206269186100),(1000,86871888756769),(1001,77077544414117043620905126),(1002,119989023840511190087385094),(1006,657604719426961424),(1012,604186074354943536044875022504),(1017,2066274053976775532564),(1021,67),(1022,1153060604975915181),(1029,563007133730840624),(1033,468429893160902701),(1037,140200014823574),(1038,711649014467035166),(1045,544965795038674966),(1049,140200014921878),(1050,99515802632276),(1051,1107989974220161063),(1052,8634116662475879710870),(1053,544996034964398118),(1054,15053034108739421585474),(1055,1076477972109123718),(1056,4990047236500344315685013342699654),(1057,572013784303329321),(1058,544994935452770340),(1059,68726255427661),(1060,77078356106875737340190885),(1061,8523422693281852891271),(1065,4612176960270029594628),(1072,468429893161099341),(1077,1040432131183288470),(1078,140204713001189),(1085,8275532635339926829490472726577156),(1089,1491011),(1090,32644834507256671550906388),(1097,68916889100670195148488732),(1102,3984965149812410720297),(1104,17613609731753707957505723451719188486),(1106,1117012568181407864),(1107,139102516601013),(1108,108314177495172),(1109,9445881522748866937005),(1110,1116993323036344440),(1111,572025878461669447),(1112,8560329705973257527465),(1114,1116972980930379896),(1116,69825297080351),(1118,1153060609405518005),(1124,12027736554903505084422),(1132,118208171507848),(1139,1108020211259728038),(1145,68725584339004),(1150,1148625866756142866285768114191956277628813316),(1155,140204712960220),(1157,743160462661034004),(1159,9335043392179557662772),(1163,6912925775),(1164,1035927977974374454),(1165,1107989974220185750),(1166,99517144924293),(1167,69827377741886),(1168,572025877991710751),(1169,779213455781740692),(1170,69823140833611887920095368),(1171,108313439240333),(1172,104464947404937),(1173,131401304367238),(1174,1071984270166614182),(1175,5963285945831437142463892603076614),(1176,553976842785579030),(1177,4685896367175817945110),(1178,31434690999862946835791879),(1179,3210012722792375951391),(1180,69827377725500),(1181,954846142989500446),(1182,2150190453584401461496005454520324),(1183,81372987973702),(1184,69824827285535),(1185,16577372308),(1186,14462814841979846115358),(1187,134702322122872),(1188,2039892),(1189,16643981396),(1190,983124),(1191,12080283700),(1192,140204713083100),(1193,141295700902008),(1194,1148505326489878670),(1195,140204712886453),(1196,544996034964226096),(1197,1148518521434792086),(1198,1148518522240098454),(1199,544965795038658580),(1200,968378385771675798),(1201,1153061709319930092),(1202,1148557008704356511),(1203,12214501430),(1204,19949268407121976427069444),(1205,81919253839900),(1206,128655344148649),(1207,12080578612),(1208,252231819058339855),(1209,9335178535359059959949),(1210,636377653753832155586510954692),(1211,109961162686516),(1212,819737051435286580),(1213,1116974629257904180),(1214,139104663568436),(1215,134152566579347),(1216,69824827482127),(1217,99517413531796),(1218,140754602557599),(1219,1148522370866495638),(1220,855784545856962695),(1221,1040442026653720711),(1222,9261373532570748764310),(1223,307042076661112988414421516332),(1224,31434137584033785293373445),(1225,17114833079),(1226,77380587606844530918564014),(1227,134152700993684),(1228,1053947328648847525),(1229,13489864790),(1230,983126),(1231,855784546259771542),(1232,140754468700269),(1233,69825297342526),(1234,116010759012502),(1235,1148518522240155798),(1236,69825901346878),(1237,9335097462319832473764),(1238,1044934630963486856),(1239,83021986971678),(1240,968374537145335958),(1241,139100369076372),(1242,139100503318676),(1243,100615448461398),(1244,69824827490336),(1245,127007486173270),(1246,68727664451613),(1247,1433767),(1248,76774685648313290404839566),(1249,9445881522749001547998),(1250,69825297104955),(1251,31133566349611409837727780),(1252,623995532908949338447685451972),(1253,125906632220841),(1254,270246767659229220),(1255,262473514794756239832709087236),(1256,8523538502),(1257,69827377815639),(1258,279253966913970214),(1259,3837386693623106936873),(1260,137997232881726),(1261,555361926459572833109540019335185274494999),(1262,31435797804513967284232230),(1263,3726494533608741871654),(1264,77077654932443652016119958),(1265,69827377856604),(1266,76473634987712128990462130),(1267,5704687645),(1268,1153061707843035311),(1269,140204578291884),(1270,6308495377),(1271,1153058410315186357),(1272,8191210155471250104470),(1273,125357748363373),(1274,68727664713805),(1275,4464503913093844607007),(1276,134152700993700),(1277,8634116660276118233255),(1278,46734613127185),(1279,12752068753),(1280,1099004215442186413),(1281,4612172464368527114300),(1282,4686017978109585170463),(1283,13422952529),(1284,990878239617589381),(1285,8560320698775009263749),(1286,69825297104947),(1287,5704491028),(1288,1134992876326526996),(1289,51682751021085),(1290,1153061708783009975),(1291,77078245480485829578571935),(1292,13221199957),(1293,1126004372998119578),(1294,9445881522749001547966),(1295,252231819259592726),(1296,68725785223197),(1297,9408965508355497320607),(1298,990879339733221523),(1299,4612100382582213353492),(1300,56630687752199),(1301,1144031964371345448),(1302,936828446616682629),(1303,9933226007),(1304,68726255484988),(1305,4612068855185597153309),(1306,9999974485),(1307,69825162633245),(1308,68727664844892),(1309,68727664451629),(1310,1319612968828518444),(1311,486445941139071012),(1312,10067542025),(1313,262460819671553603842240454660),(1314,17047691390),(1315,113260906021007),(1316,51683220758545),(1317,270246767659229204),(1318,68725181227028),(1319,68725181423645),(1320,113260906135695),(1321,544968543952085012),(1322,140754603032721),(1323,9408893420521936748694),(1324,563016480653590596),(1325,69827176489054),(1326,1010197459362776192571587182654),(1327,215421516141055859897210675204),(1328,495453140528439334),(1329,1099003665954807976),(1330,2454404321066510593167829147918356),(1331,12147916837),(1332,139654017376430),(1333,32947065872088335491825672),(1334,495452590638030889),(1335,4058752127206894788649),(1336,69827377872983),(1337,554003234286264390),(1338,69827377872990),(1339,6641575546545410326580),(1340,68727664844860),(1341,9076838540034976899143),(1342,105011884302430),(1343,563007134804508708),(1344,12148048029),(1345,57179973738535),(1346,140753193132177),(1347,138005085331604),(1348,17181810861),(1349,1040435979809603759),(1350,140753193328785),(1351,9224227823600260079773),(1352,140200014921894),(1353,68725181653069),(1354,90552450311710188280770736876116738880890148529160196),(1355,9150400294014497521749),(1356,860284847150923920),(1357,15235195044),(1358,2097215),(1359,17181368479),(1360,1040432131183132807),(1361,954842291477291049),(1362,125906229543045),(1363,9445881521099733713007),(1364,1108016912255041711),(1365,69825297080375),(1366,1040435979809628310),(1368,59380607868999),(1369,9408965512753543889007),(1370,999899734335545494),(1371,1035953266741813289),(1372,1099004215307944109),(1373,76473561092595009954095198),(1374,140200014946454),(1375,1134986279256465449),(1376,1556529),(1377,792725353370058887),(1378,109960826855465),(1379,67076786446391),(1380,10134208599),(1381,4464566959640202780692),(1382,59847953106111429574983815),(1383,100616455315606),(1384,1116992775226073129),(1385,1116992766971650089),(1386,1026919679208005684),(1387,140200014946463),(1388,136901480063140),(1389,131407076384942),(1390,134152566751389),(1391,1144039658134380649),(1392,1026920778719633462),(1393,125357748330601),(1394,1135032458745421929),(1395,1026937271394050132),(1396,824251100920053800),(1397,824257697989820468),(1398,36573843430010865532084232),(1399,3726512549656854413353),(1400,9003002017000365129797),(1401,4612140914978859687977),(1402,64986515114354796263473287),(1403,792713258406576209),(1404,134152566751365),(1405,9445872505103177916584),(1406,1747442840008957956),(1407,8412706189046654935188),(1408,4612172464368527310884),(1409,130307430523045),(1410,1139511323186798761),(1411,2150190453584585897409895756611588),(1412,9445881522749001416894),(1413,128655344148625),(1414,554003234286264358),(1415,15053020596840490975298),(1416,8523571262),(1417,1837526928123895874),(1418,9445872501804105965716),(1419,9408965480315199152285),(1420,8389304340),(1421,7181500464),(1422,1837535725022380082),(1423,30225949706249592599789572),(1424,279253966913716243),(1425,68726725238869),(1426,9999917124),(1427,136354743525417),(1428,6107603012),(1429,69825095532573),(1430,69825095966752),(1431,48851238468251133071095738901568192518),(1432,140204712845471),(1433,5922721126019670882801484392628228),(1434,77380587606841226074849347),(1435,105011816611870),(1436,77380587633871626778157228),(1437,549499084701474866),(1438,7674777876553733906572),(1439,572018181746065471),(1440,309517654655811806193758052380),(1441,1026918033095172228),(1442,69826370789407),(1443,9445872513900345139405),(1444,626471412470538318244406231119),(1445,571987942693019695),(1446,2066283061725517496327),(1447,1148557009710989502),(1448,69825968529475),(1449,6494033123002691993736),(1450,12282364063),(1451,9445881522747390484639),(1452,28412892950646640569655302),(1453,6308470801),(1454,572016533284118608),(1455,274752016621166630),(1456,16912310332),(1457,17614096554156082120650568836170743836),(1458,37782916774036839080493084),(1459,563007134804647972),(1460,38085074311364760144543774),(1461,8389484636),(1462,68725651243067),(1463,68725651234845),(1464,9408965508355497582782),(1465,69827176046639),(1466,1139548161054703709),(1467,69825296998447),(1468,140204713083116),(1469,3984965149810598518789),(1470,3099395315889445421062),(1471,1026940575633997924),(1472,58830852235300),(1473,252231818991230998),(1474,2066283061726054572070),(1475,100616656552071),(1476,68725651152941),(1477,55531511914573),(1478,4612172464368527310916),(1479,468430992672219143),(1480,468430992873758767),(1481,77078356151936474907336882),(1482,9298163434072474353694),(1483,1459212464192790532),(1484,860218318844739622),(1485,11732696752056516853790),(1486,5323619857106848708383788462363634827474636063214617493569542),(1487,468429892825489444),(1488,8523702366),(1489,990891432280555627),(1490,3431436709216217350150),(1491,11732696745459447185438),(1492,134702322122836),(1493,999908531435200647),(1494,69827176292384),(1495,14831829072),(1497,140204713017564),(1498,968378385771700374),(1499,69826370846779),(1500,9297726534876007923742),(1501,12064648055249806393410),(1502,30225949706249592599814150),(1503,981902380337037398),(1504,76473561164711435246616748),(1505,1153061708313116831),(1506,117110270763165),(1507,69825162641439),(1508,14942434715137905098818),(1509,14610393321811133169730),(1510,1004420927826411550),(1511,563007134804607024),(1512,77078245480477032680317118),(1513,2150190463861636149428988596994052),(1514,1153038058476781584),(1515,68726725247067),(1516,609136625549358428175966994566),(1517,77380661420849021262217422),(1518,990904628500660369),(1519,3800281511003225767943),(1520,42374132388109497791028127430919815206),(1521,981886983952621719),(1522,756691605192892456),(1523,134154714259634),(1524,5838725142),(1525,1026913082138239016),(1526,68725785665568),(1527,9113515823514512384134),(1528,131404995559591),(1529,1148557009711120574),(1530,59380607614993),(1531,6678527591384127406120),(1532,12752101521),(1533,51682885427231),(1534,572023680378134576),(1535,51683220774929),(1536,1044935730206638215),(1537,125906229543060),(1538,2576128491365168211191586305327148),(1539,631423777164660390964994629766),(1540,81372988031063),(1541,68725785665616),(1542,16577372324),(1543,1153058410180968679),(1544,86321730297989),(1545,450660955346230907172350394502),(1546,140204712829085),(1547,97314161918056),(1548,136905171460325),(1549,1153058410180960485),(1550,140753394712749),(1551,17181958303),(1552,128655612657809),(1553,6087988553658181394524),(1554,59380540940324),(1555,52232909922324),(1556,20771337617170997999964174930765987844),(1557,1153050159615271060),(1558,391843957598109715),(1559,6308487185),(1560,50583373602845),(1561,67076786413621),(1562,13503584176538181550119),(1563,125906229469332),(1564,8523538499),(1565,999903582089371783),(1566,810740302977540228),(1567,17114833055),(1568,69825297096763),(1569,19949194611137382822494212),(1570,9224227823600260063379),(1571,1139548160517644445),(1572,1026941673467609245),(1573,92918800089233),(1574,136901345820820),(1575,130307430326444),(1576,8523301078498788278405),(1577,981901280825409620),(1578,1044931881915957383),(1579,50582903824401),(1580,128654673019039),(1581,4612230984222426505236),(1582,92918800089223),(1583,140754468642997),(1584,1148544910854865065),(1585,9003056070092773687460),(1586,17181253777),(1587,9335097462319832506541),(1588,6308945987),(1589,5571511255235857735735),(1590,120958427046042),(1591,8560329674634894049415),(1592,8389304388),(1593,954849442665644116),(1594,139654017433777),(1595,74357498236005667703169159),(1596,1040435979809603750),(1597,2251609940426824538008949281472556),(1598,139652339318879),(1599,2576128490155799620174094440783916),(1600,563006585048571945),(1601,1040457421293019305),(1602,15089819494550180372486),(1603,69827377405981),(1604,9150548947438494974097),(1605,9150292207624044707960),(1606,4612100380382988746797),(1607,16040902799),(1608,391843957598208007),(1609,1468229559052197894),(1610,68726724984861),(1611,9150611950002508628028),(1612,2515291169097210980392989583048770),(1613,14295670962),(1614,688320656035441644330211852306),(1615,17614380564842425028692158333682303012),(1616,69826371084375),(1617,69827377856572),(1618,9039706321523815121043),(1619,1837524728295251974),(1620,563007134804705316),(1621,14965989398),(1622,77078245480485827631570966),(1623,51682751012893),(1624,6308864032),(1625,1044935730676441223),(1626,9335097462319832539309),(1627,1116979029250982008),(1628,51682885230599),(1629,74357719601440899416244374),(1630,9076870067985376010409),(1631,8412679160296561352741),(1632,2150158272886700134584118252052486),(1633,76473819410093227157823638),(1634,69825163092048),(1635,16616688734915021052845882554951286790),(1636,572017631654699070),(1637,262470492037476332790507159556),(1638,2150158271677700505475193753354244),(1639,3726494533608876089364),(1640,77380661434355422500454590),(1641,8781690621112601616550),(1642,118211661512887),(1643,8633913991144248819845),(1644,572024230133956687),(1645,8560329705974398263431),(1646,19949194611138482535448580),(1647,14610298740171107565634),(1648,4612068857384821760029),(1649,631424986976139924156146180268),(1650,139100503318685),(1651,270248416993779748),(1652,17613609726801645310645872814238875652),(1653,68726725271643),(1654,9076870068535266394151),(1655,1071983720276615337),(1656,118210252169382),(1657,141574580477985279700171504205927859503110),(1658,69827377684542),(1659,68726724976693),(1660,20771378196846996932004104412875571244),(1661,963883583378350217),(1662,1319609671501783044),(1663,69827377815646),(1664,60480119504941),(1665,123314492361827133067640877),(1667,9372085499664435429404),(1668,74961296977433194667417750),(1669,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c1bc827f047d 0x1ba42328316955f 0xc243b88aaf0976 0x1c343ba8aab0b26) (w 0xba40958a6501fe 0x1fec3ad89e70392 0x12ac254804b1742 0x119439b8b0e8393)) (q (w 0x1a9445c86e3026a 0x1d6e0258ba10ff6 0xe340e38b770189 0x1c5439887850e86) (w 0x117423381350aca 0x1fec58784f314ba 0x1d6c27b804b1742 0x1f644da87da89e7))) (q (q (w 0x1ee443f47159912 0x2ddc15582408e63 0xfcc2cf82408ee3 0x1dc43b48715059e) (w 0x30a3b8cba10dd2 0x6840d48769059e 0x1d9c3cb87710716 0x2e8409287fb0f3e)) (q (w 0x11742b241a98096 0x1cc438a81a90386 0x1d6c2798737026a 0x2ca427484f709f2) (w 0x9401080230932 0x3c406c8c430036 0xd241a3803916b2 0x494254804b0392)))) (q (q (q (w 0x129424a86950956 0x1e7c3d440218ff6 0x7263d4864c8353 0x13ce16882cb0ec9) (w 0x1e8a223c4470c1d 0xb2238ac50309e2 0x1a412142c9859e 0x1c343b282c9053e)) (q (w 0xdac67342cf8ff6 0x1d6e034892e8e6f 0x1dc6350836d0d8d 0xaa615382a90359) (w 0x8fc15182a10359 0x31c12242a38552 0x2c1c167823e818f 0x167411f42a98ff6))) (q (q (w 0xde4353827f0c9a 0x1c343ba82a906e2 0x1fec06347b98ff6 0x12742208b1e818f) (w 0xd4c3534a658936 0x75c4af44db89b6 0xab40534aaf81fe 0xab622186c8814f)) (q (w 0x1c3438a8c290932 0x2dde15087648e2b 0x2ec619483590c99 0x339e17782370aea) (w 0x2c7a5d1cba310f1 0x1a7c0bf4d058836 0x21120bfc50511e6 0x17bc31c876519ce))))) (q (q (q (q (w 0xc5c5368b9105a2 0x1b0231cc70d068e 0x339e1948b918c92 0x2422686c37b06b9) (w 0x241e48688f1120e 0x264658f8bbd1321 0x8ec3268bd30f51 0x74c3bd837906a6)) (q (w 0xc2c18687950f26 0xe00182ed07ae 0x2e7448689a71121 0xb9c1758203053e) (w 0x2abc3f9830d0486 0x2c7c5de899103ae 0x4943fd84970006 0x12ac254804b13ce))) (q (q (w 0xe27b84eb0692 0x59c11f82a30431 0x6b2151c2eb060a 0x1934353835b06b2) (w 0x99c3d742a38546 0x9141238219060a 0xa8c0d081c300d2 0x1c3439d800912d2)) (q (w 0x1fec06c870b0eae 0x8e4062823c8547 0x98c18489d5011e 0x193435384db06b2) (w 0x1ea415182e90262 0x245c22e846508ce 0x1d0c39087130692 0x12a402580d90e1a)))) (q (q (q (w 0xb243ad408f8ff6 0x1d5c38682eb060a 0x18fa11cc7fb0e16 0x19343538263088e) (w 0x1c4c3d487bd0472 0x160211cc7fb01b2 0x193435384db06b2 0x23c3d4823905d2)) (q (w 0x2c3c48b845d08ca 0x3fc6428713120e 0x13dc001849d01b2 0x279c3fd84e909d6) (w 0xd2425584a90096 0x2c7c21d855e8007 0x126c24c80d901fe 0x12a402587fb0006))) (q (q (w 0x21ea001c0210956 0x3fc642845d0876 0x126c24c8b6b0abe 0x12a4025800309f2) (w 0x341a001c7fb0956 0x1cc453b808f92ae 0x11943a285648473 0xb4416982f108ba)) (q (w 0x80c11c8131041a 0x8c12382430952 0x9d409280010036 0x13ac07887fb0956) (w 0x241c001803909ee 0x8427d84f909d2 0x1cc4047890e8473 0x13e427d8239068e)))))) (q (q (q (q (q (w 0xe4078802109d2 0x10ec2b0408f8006 0x1fec4b48b1f0382 0x8e6025802501b2) (w 0x2a542b081c500d1 0x1fec58f841b0876 0x9402582750472 0x12ac06c84990952)) (q (w 0x8e604780030072 0x12642548025029d 0x22620a7c7fb0956 0x2d6211ec881136a) (w 0xa8e25584a90096 0x8e41a382c9829e 0xe0018039011e 0xbac386877506f1))) (q (q (w 0x13e41e9828b05da 0x1274442830d061e 0x279c1a487fb0936 0x4c4497408f83b2) (w 0x190c1698069038e 0x275c22e84650aca 0x32144f38497161e 0x1c2c3ab870d0e86)) (q (w 0x23c07f80f70ff6 0x2e0425484ab0096 0x211211cc1d90692 0x121c649806914d6) (w 0x3fc0ec82390abe 0x23c642879d01ee 0x12a402587fb0006 0x3432047c3490956)))) (q (q (q (w 0x2ecc440416382c6 0x1d8211cc8930e62 0x1d0439c877302c6 0x8e40988327038e) (w 0x17f4169863d0aca 0xa7c140864b0c8e 0x76c2bf8b7b0486 0x9d42bd801b0046)) (q (w 0x13a427584fb092e 0x3c400185710042 0x6e255808f0072 0x324c034863915d9) (w 0x158c2af81c508ba 0x9d438b879d0546 0x1fec00d849907a6 0x23c01c80d90006))) (q (q (w 0x6e25584a90096 0x157c1e9817f1999 0x211c5b58499029e 0x12a4025801b09f2) (w 0xc3fd84ab01b2 0xc9200dc08f0072 0x24520b1c4e909f6 0x58c164417f847a)) (q (w 0xc2b880210d2a 0x6c1a3808f0072 0xc27c82c88007 0x23c01c801b068e) (w 0x6fc23e86fc8007 0x8602189348037 0x108c642812f095a 0x90a01cc53d0a6e))))) (q (q (q (q (w 0x842568049007e 0x23e22186448043 0x108a097c0311879 0x2d3a047cb13011e) (w 0x22340b1c68d0736 0x8e6332875283b7 0x8f6346839b1611 0x263a13acb37076d)) (q (w 0xb1c11f864503a6 0x50419b83b30406 0x1bfc44c8c7d166e 0x1bf213ac7fb04ea) (w 0xe6c34681410472 0x9d448a8897105e 0x13dc2ab8c990c36 0x305a11cc5210ff6))) (q (q (w 0x186c5bc83b90bfa 0x9d637f8b370df2 0x9120edc1db0cea 0xa8e101829f80c6) (w 0xecc19b815d058e 0x226463e8b370282 0xa7a0edc52103b6 0x32240ae8203157e)) (q (w 0x225c417814112b6 0x126c07881db122a 0x14b429485230472 0xc25284950d2a) (w 0x50464441db8692 0x76c29580028473 0x20f4176871683b7 0x1274442830d07a6)))) (q (q (q (w 0x12b2192c1d90936 0xbb4231853d12d2 0x1274186832507a6 0xaa2176c1d90ff6) (w 0x193430182a985d6 0x108c2b4884509ba 0x25a42568463062e 0x3fc5c083d10072)) (q (w 0x1fec1768c8501ee 0xc961a481d90042 0xc9424c8b9f19bd 0xbb407f80f70e1a) (w 0x76c0ec8b810042 0x76e1a480030ff6 0x273a070c12b01c1 0x127461384410a52))) (q (q (w 0xba411d8aaf0936 0xd4e33a858e864b 0xcac10686df1639 0xb4c0e3435b865a) (w 0x110c35d8645088f 0x337c58784990876 0x1c3439f852d0a52 0x3f407b8c850e0e)) (q (w 0x2abc00187fb064a 0xd241748c910476 0x2e2a233c1db064b 0x1c342948cdf161e) (w 0x7644af80f7190a 0x2abc11d8c9108ce 0xc3fd81db05d2 0x110c58f41db8692))))))) (q (q (q (q (q (q (w 0xc0c32484970d8e 0x3dc07f83050042 0x2c641a48c710ff6 0x1a341cd86f68607) (w 0x119e18386c8860b 0xc1c1b587b9062d 0x14b44b48715095a 0x14ec1eb841b083a)) (q (w 0x293c3fd8c850f2a 0xc0c11d80f701fe 0x273a20ecb190692 0x1a84279447d81fe) (w 0x1e2c3c7856b0c9a 0x12412285a707ae 0x118c23484ad007e 0x8ec07f87fb08fa))) (q (q (w 0x8418388f3055a 0x2c641818497083a 0xab6001834903b6 0x118c29e81350959) (w 0x321400484230e66 0x4d607b80ff0ff6 0xab60ed82ad18e1 0x2114326860b0551)) (q (w 0x137425683170ad2 0xe409a89690842 0x8417680ff01ee 0xab40ec88471702) (w 0x76c1a480030ff6 0x275209ac3250073 0x1da410289dd0542 0x3dc1b583710e26)))) (q (q (q (w 0x4d40ec895f0612 0xba4557823b1922 0x1fec1a481db0072 0x1b6c30e81c88073) (w 0x12467e8b32826b 0x423184ad007e 0x2fba000c001139e 0xeb455941c980ae)) (q (w 0x205c354868d1932 0x341a0edc88110d2 0x13dc0ed867904ea 0x1fec24d84fb0aae) (w 0x2ee429185290a42 0xe4001852b0a5a 0x9d60a287c283b7 0x8f6440823d10d1))) (q (q (w 0x94154c7fb139d 0x1a341d68b4e855b 0x14844408869102e 0xeda176c52b0a5a) (w 0x226459b83038dfe 0x14b407882ed136a 0x1bfc11e42ed8a56 0xbb45dc423d9102)) (q (w 0xc0ed852d0a56 0x4ac59041db8072 0x9c00f824285db 0xc5a00fcc2d0e2e) (w 0x10c5994325804a 0x12b2210c20b083b 0x1c2c099820b083a 0x184c0fe441d8e96))))) (q (q (q (q (w 0x192c5cc86f888d3 0x83453785a50c36 0xe7e015839e88fb 0xe4a13cc02b04f1) (w 0xac42443938056 0x14f601588388a77 0x21b22b0c02b1391 0xac4cc456b8056)) (q (w 0xe9601583a48af7 0x295a2bfc02b1509 0xac00745818056 0x16960158afa801f) (w 0x295231cc02b1519 0xac4ca463d8056 0x1a9e0158b0a8c97 0x52009c02b0025))) (q (q (w 0xac61040158056 0x1b7e0158c2a8db7 0x2f0238ac02b12d9 0xac62c47218056) (w 0x1ce60158ce28e63 0x27ea39dc02b19ad 0xac4f0473f8056 0xae0158cc28e83)) (q (w 0x32c177874d09e5 0xc943cb8c910842 0x2ec2192c025083a 0xa94315442185de) (w 0x10ec221863f0c8a 0x14ac29487170846 0x10743df80030a46 0x1adc0ed8347004a)))) (q (q (q (w 0x107611a87fb0072 0x107409983250959 0x76c1a387fb0072 0x8d400185290d6e) (w 0x23c42b5890c864b 0x8d4001852b064a 0x22044b28876864b 0x2e6c326441d902e)) (q (w 0x1e741e2878709e7 0x12b410283f30f2e 0x4ac06d8c2d05da 0x76c1a38325000e) (w 0x14ac294852d0d6e 0x1a2192c2350006 0x14a4211843b18ae 0x310c24b80030a46))) (q (q (w 0x1c1c3a48b33003e 0xe43fd8c2d1452 0x76c1a38025041a 0x33ca1e2c2350d6e) (w 0x30b451483c5083e 0xd1c3fd8325041a 0xc9611a86b703b6 0x4021e2c6b71931)) (q (w 0xf1220fcc2d01be 0x107c1e2c20d186a 0x1e7c3b187c50e4e 0x13ec2ab84f71746) (w 0xe4192849909d2 0x1adc0ed83470ff6 0xc291852b0a52 0xf1400f4325846a)))))) (q (q (q (q (q (w 0x1e7c0008b0f0f8a 0x13a42ab84f71746 0xe4192849b093a 0x1adc0ed83470ff6) (w 0xc291852b0a52 0x17542b04325846a 0x19f41e78439119a 0x13cc17643c58ada)) (q (w 0x7c38b820501b6 0x4279c787004a 0x14b42118cdf0f42 0x18ae291852b0a52) (w 0x21fc47b83c51201 0x13cc65384ac878b 0x191c0c08c9114be 0x27d436485670c92))) (q (q (w 0xe421d8443078a 0x14a429683250ff6 0x125c11a80030a56 0x2dac48443c5804a) (w 0xc1e2862a8e8b 0x1d1411a87fb0072 0x2cba1e2c325092e 0xddc1308b890506)) (q (w 0x1e5c3ce87730ebe 0x1fec66e84ad07e6 0x1cac3a781e68c57 0x1c01081010506) (w 0x159c35081810c56 0x10ec22189f50d92 0x1d141e281db055a 0x148c29483250072)))) (q (q (q (w 0x9424b82350006 0x31f40a0815c83cf 0x6045a043c59132 0x10ec22185670d92) (w 0x273c24b82350072 0x79c1a381db0e8a 0xc943fd8497004a 0x8d400185230a52)) (q (w 0x18ae61a8c9883cf 0x1e7c39687c5083e 0x13ec2ab84f7161e 0x76c48483470932) (w 0x14ac29181e718e2 0xc3fd80390a52 0x25a20f3c325046a 0x12b220fc7fb01b2))) (q (q (w 0x4e43e1472b87e6 0x23c41738c028e5b 0x2b1a3a2c8790476 0x60436447498d42) (w 0x273c21d84430ace 0xc29185290ff6 0x31c401284f9046a 0x10ec2218b408e97)) (q (w 0x31c43a2874b055a 0xd1c0ed874589f2 0x148c29480f10072 0x8fa3a5c2350006) (w 0xecc0e8874f858e 0xe43a2475b8622 0xc291852901e2 0xe843ad4745846a))))) (q (q (q (q (w 0x21fc4178915041a 0x14ac3a5874503b6 0x8d401c80030a5a 0x79e0f380f1064a) (w 0x1f3a3a2cc8f037d 0x79c58c474b801e 0x1f14106862a8eb7 0x2c3c000879f003e)) (q (w 0x126c24e855709ee 0x24241a385290a46 0xe4001875b03b6 0x79c19282350ff6) (w 0xcec0e481be8003 0xbd40a08399066e 0x72633e8adc803f 0x8d4001852b0001))) (q (q (w 0xc4464487d88003 0xfc12080c303a2 0x1f62022c125008a 0xc4443488170472) (w 0x11c12080c303a2 0xb2c02284ad0086 0x6040c38735040e 0x3c43fd84a506ea)) (q (w 0x337c3868b6f1462 0x1a5429685290a46 0x299c58040458ff6 0x125402240478bfe) (w 0x3d411a80030072 0x116000884701f6 0x1a84518881306ed 0x12b417885690c9a)))) (q (q (q (w 0x40400380d901b6 0x337c21187290ef6 0x148c63883d307a2 0xc3fd80390a52) (w 0x126c0228001046a 0xfe01f8244808b 0x112061c6b91675 0x7445c0404589f2)) (q (w 0x2daa06dc1130622 0x21e406d88090a0a 0x8d401c804501b7 0xd3436340458002) (w 0x1e1c279838f0ae6 0x329c29b84dd0a6a 0xbb4102820d05e2 0xd1c3fd8007185a))) (q (q (w 0x11424c849b108e 0x8d400184630002 0x7545bb824483b7 0x8402182ef065e) (w 0x310c3948c910416 0x297c25681db0202 0xe424d849907a6 0x1141a382350ff6)) (q (w 0x39a021c4f90002 0x39e1678765040a 0xd1c2b9860b0e92 0x39a080c7fb0e1a) (w 0x39e3fd870d068e 0x39c32383750d8d 0x8408087710afa 0x33ac3d140e7868e)))))))) (q (q (q (q (q (q (q (w 0x1c3400188470af2 0x3d407d80e70ff6 0x10c2828499149a 0x4060228001046a) (w 0x339a0edc5050d91 0x6040c380c70542 0x40422f846b03b6 0x1fec3868765040a)) (q (w 0x1d240ea83470006 0x3ec07385790aea 0x126411a8a4d01ea 0x402280430a0a) (w 0x31c5c88c90818f 0x3d407d80e70af2 0x10c2828a4d0932 0x36c0008045068e))) (q (q (w 0x10e00082350072 0x2d3c11e86ff1179 0x14ac0bf8b371772 0xe424d80f10a5a) (w 0x15c411a80030a42 0x1caa022c0430002 0x31e003812b11fa 0x75406582a10ed1)) (q (w 0x83c25682ef065e 0x4cc648820b0042 0x1e7c3cc80c70e1a 0xd1c294852319be) (w 0x31e20e887e8043 0x8342108ba70b5d 0x32e1a3856914da 0x12641e983d10041)))) (q (q (q (w 0x8d43fd8003008a 0x224c11e40218002 0x14b429584fb1772 0x21fa022c4e90a42) (w 0xe402240db847a 0x42b882350006 0x31a022c0210086 0x2c3c3c380cb1126)) (q (w 0x14b4294852b09f6 0x15c429087fb0072 0xc01084e90086 0x860008045046a) (w 0x15c448686ff0b49 0x8d401c88790002 0x14ac02180211212 0x78a000c2350006))) (q (q (w 0x17fc5b386c90506 0x2d9c2ff84668007 0x337c3a680028043 0x219463883d307a2) (w 0xe618087fb0002 0x4e409f891d0f85 0x1d34001882f0f62 0x12641e983d119be)) (q (w 0x1a54252849501e2 0x401c83010ff6 0x8442640398936 0x3242010c00110ca) (w 0xa021c2e9068a 0xe2ff8b6708ce 0x5740a08043112d 0x20bc4668c85010a))))) (q (q (q (q (w 0x108c3a6800310fe 0x12641e983d119be 0xe43fd80010042 0x126c07885230a52) (w 0x860218c848007 0xb7401cc39f076d 0x14b40014045877a 0xf0435d89ce8007)) (q (w 0xa940c08b64818f 0x202c364863f1712 0x941e089cf10a6 0x54009874a8197) (w 0x1fec40589ce81cf 0xe845608101804a 0x14b42948523102a 0x2194000849b0932))) (q (q (w 0x5fe001800110ce 0x30dc24c80cb11ed 0x126401280c70ab6 0x3c418085290a46) (w 0x197c4958cac830f 0x6f41b38125027e 0x1c544f5816d0376 0xecc16b82e305ba)) (q (w 0x32c43f41d58742 0x203c16381008197 0x3f41d081d50766 0x2a0c1b5876483ab) (w 0x10c4ea870d198e 0xdf459b834505d2 0x4041638b890766 0x1fec00081d5105e)))) (q (q (q (w 0x75607b8499004a 0x32a0edc2cd038d 0x94063855b03aa 0x14b429485230932) (w 0xc0bf81870a42 0x40416383bc818f 0x1a5429485230e0a 0x31c00189150932)) (q (w 0x76c3b240038936 0x301c0df40c78e86 0x5041d6895d1896 0xeca065c68d170e) (w 0x5fe1c981018e2a 0xc5429d82f70e29 0x1120c3c6790622 0x543d941d58dfe))) (q (q (w 0x110c31f41db801e 0x1c3438b8cdf1626 0xc6c42680f70086 0x126c24c80f1004a) (w 0x20541d086f90c36 0xc143fd8001109e 0x14b429086ff0d52 0x78e00181d50a46)) (q (w 0xbe409f81ef0f8d 0x79e18a87b10622 0x129424a8679146a 0x81e00088670d2a) (w 0x337c1e280430e19 0x126446783d1010a 0x3fc07887fb094a 0x24a41fb420f81ee)))))) (q (q (q (q (q (w 0x31f444c8b37078a 0x1cc40f6825e8473 0x1fbc05380c4847b 0x49416382e30656) (w 0x17840ae823d0876 0x111403588cf010a 0x1c2c211871b0e4a 0xba40218c850e0e)) (q (w 0x23e424c8239068a 0x3c407f80f7041e 0x14b400088670ff6 0x81c44085230a52) (w 0x29e24d84a518fa 0xef41db83910e29 0xc0f180a6841f 0x2dc0dc81be8007))) (q (q (w 0x24401d40a7827e 0x78e32483088373 0x318a11cc07f0fbd 0x78c36242418bae) (w 0x25404b86168543 0x1f0a152c19b0daa 0x1ec409c813f023a 0x20bc432880f0226)) (q (w 0x1a54252849512ae 0x13e429684e90002 0x1eca166c00309f6 0x260c1d242cf80f6) (w 0xdde27c8002864b 0x21341bb81d510fd 0x2622166c2cd0002 0x59407043c5828a)))) (q (q (q (w 0x1274013870d05da 0x10c1748021061a 0x213a070c73d068a 0x596000889703aa) (w 0x264c43280cb105d 0x2540b682788197 0x5921fbc19b032e 0x13dc3d180e106ee)) (q (w 0x13ec3fd8529161e 0xb3400184d90a5a 0x20bc0a687c282cb 0x414088899310ca) (w 0x75440740cb8196 0x40b280cb0fea 0xddc296800309f6 0x9f406240cb8a42))) (q (q (w 0x7a43aa4165850a 0x9e2142c3111286 0x402166c3a90746 0x50440881bb02da) (w 0x14b463e84fb166e 0xc44c8521094a 0x406065800110ce 0xc4433281f10549)) (q (w 0x79a152c679062a 0x38444086790226 0x13dc587881119be 0x14b42948c7d09f6) (w 0x136434a84a5092a 0x22ec00088670006 0x4040658377122a 0x32e16e83b28007))))) (q (q (q (q (w 0x2a3a070c0ff083d 0xb2424d41018cae 0x14416784d483cf 0xbf424d80f102ba) (w 0x1a341cd8753066e 0x1a542528495109e 0x3c43d842c98002 0x129424a849b059f)) (q (w 0x154a1d1c69506ef 0xea65848a1d08f2 0xb2220ec3a50e81 0xb2625581250746) (w 0x1086427899310c9 0x225c1cd80cb0839 0x1084255812503aa 0x32e16484f90002))) (q (q (w 0x157c64484870fad 0x126c07884a5092a 0x186c32042c98d2a 0x17f4163864f17e6) (w 0x1bfc5d983b912a2 0xb2427484f910ca 0x49409888150742 0xc06580010956)) (q (w 0x12ac09283a28593 0x15d426d864c8747 0x9c53284218e2e 0x3c44af8a53093a) (w 0xba43fd808502ba 0x203c684887f119a 0x494095813303aa 0x1a5425284950956)))) (q (q (q (w 0xb241d184fb09f2 0x1082065c0030196 0x1274186830b03c2 0x21dc48b87a28593) (w 0x15c41e9884b0e1a 0x110e05a80608843 0x1a7c26f421d843a 0x9d613a8896888b)) (q (w 0xc34164802714c9 0x21aa164c49d0936 0x4c0ed446785fa 0x11ae1c8827883b7) (w 0xe8a26cc0030955 0x13ec0f344db89f2 0x20420f3c8811a0e 0x20c41038d0909f6))) (q (q (w 0x136c48a81e70262 0x129424a84d9024a 0x443380030d2a 0x332a0f3c0cb1102) (w 0x240c47c891707a6 0x1354659898b0bc2 0xf1441883b10252 0x83c3e3804b029a)) (q (w 0x444082849d0952 0x13ac27d84f71022 0x1ec407888bb0936 0x219c00184ab024a) (w 0x129434a80cb0002 0x4ac1644207892a 0x22641a282e90086 0x4943d880f1040e))))))) (q (q (q (q (q (q (w 0x129424a84db0956 0x219c45d80030d2a 0xe0f380cb0002 0x22c2065c6210c85) (w 0x79e2ee886b0cd2 0x13e45f681c5029d 0x53c4d98864829f 0x1ec03987b305f2)) (q (w 0x494644815d0fae 0x129424a852b0956 0x3c4000884d0d2a 0x1ec0398bf6829f) (w 0x19e4089815d15ba 0x12ac43287f5024a 0x126c2958b1909f6 0x4426814f0002))) (q (q (w 0x129424a84d4829f 0xb261538216840f 0x215226ccc2d05da 0x53e0018001029e) (w 0x7a4050866512e5 0xc440cd8315054a 0x22c2152c11d0cf2 0x31e226ec7cd0bba)) (q (w 0x1540dd44f38446 0x5b40bf4537837a 0x5fc1c9853682ff 0x14ee0bf81968a6f) (w 0xecc22b82e30141 0x5fc1c9853b032a 0xd9c10d82788a77 0x1ea22b9c393159e)))) (q (q (q (w 0xd54061864d0b32 0x1a743718c410d86 0x19342cc82f08187 0xe3409482f306ab) (w 0x1e7c3c282af0096 0x12a437184650782 0xbcc191835485e7 0x12c232879f0186)) (q (w 0x127425486e30782 0x126c255850309e2 0x30e001869d123e 0x1d540a0813b1039) (w 0xc444a181e903de 0x1c5412f42f385ea 0xc8e0f889cb0bc2 0x5721aac52b0005))) (q (q (w 0xe4a281c071027e 0x15d61db83bd05ba 0xf14235c39708d5 0x2aec5584579960a) (w 0xf4c38687a308ca 0x13540958323100a 0x5c03885790ff2 0x45c0258679093a)) (q (w 0x274440780f1020e 0x13ec0928d090f62 0x12ac27484f709d6 0x129424a83a309b6) (w 0xd543fd80030d2a 0x13ec1d144db829e 0x166656487b08af3 0xd5434a84a5092a))))) (q (q (q (q (w 0x26a443b45af829e 0x182e1e281e706fa 0xb7432285fd0e41 0x106411e847f058e) (w 0x87443a86750bc2 0x4c409588170842 0xfa426a860b10d2 0x274401e8071079e)) (q (w 0x44408287cf093a 0x13dc27587f7024a 0xe8c2bc84ab09d2 0x1fec34a84a5092a) (w 0x30c43f8003029e 0x136c1aa85af01e2 0xf3426e87b68187 0x320c5348cbc829f))) (q (q (w 0xdf41e2421d8d22 0x136e31286408843 0x12ac09282cf0939 0xd5434a84a5092a) (w 0x1ba421087cc89bb 0x1ec42328111020a 0x79c40384eb05e2 0x279c1f4849509aa)) (q (w 0x494254804b0632 0xc34a84a50956 0x11041e083550186 0x31d42da442189ba) (w 0x17744c5822508b6 0xfa4443888f05e2 0x2c3c153840e8af3 0x15e41f589a91a16)))) (q (q (q (w 0x1ec408881050f96 0x1fe409284a90096 0x125427584fb0956 0x1b640008695094a) (w 0x11041e083550006 0xe8a207c42109ba 0x2b021d1c40f06aa 0x1ba4207c64306fa)) (q (w 0xc64178845d08ca 0x214400184f709d6 0x12a40258125109e 0x41d183550956) (w 0x32144ed80e08843 0x126424d85630abe 0x214406180030842 0xe8c25584a90096))) (q (q (w 0x29721d1c3550002 0x1c5c3868765070e 0x110462080270506 0xba424e830d0616) (w 0x312210c31d1106 0xc22062c28904fe 0x1d940e380c502ca 0x26041c383810aca)) (q (w 0x13dc5878a5d08ba 0xc7444182e9068a 0x1082062c7430952 0x596092812b059e) (w 0xf5c2118569039d 0x157c22e843b1926 0x1c6c03580c4838f 0x3fc010870d0e0e)))))) (q (q (q (q (q (w 0x12a4021842101fa 0x220c1aa84ab0256 0xc5028345063a 0x1ae00083a30186) (w 0x843ca879d038d 0x1ac24c849b01fe 0x10c17483550952 0x30c001831d1106)) (q (w 0x2b0458d40038746 0x17bc2f986e506fa 0x168c47d40218006 0x17c42f782030446) (w 0x12ac092833d00d7 0x30e000800310be 0x17cc2f684f90d81 0x13a451a8186818b))) (q (q (w 0x217c0628ba31212 0x8448688790002 0xeb419c40218006 0x14b448688290d1a) (w 0x442f806b0a56 0x193417382e91122 0xc01085f10be6 0x30c346890c8003)) (q (w 0xb9c2f780010dc6 0x17cc32682e91122 0x600180210be2 0xe2ed88410b6d) (w 0x1632010ca690b65 0xb0c534406b88b2 0x21ac66983370187 0xbca062c22303ce)))) (q (q (q (w 0x61e078882d029a 0x61a0e3c2f51899 0xbd4078853f189a 0x7a44568754830f) (w 0xbd41888943023a 0x158c0e0882c839f 0x203428287b10282 0x12544da8911039e)) (q (w 0x71c0c380f1094a 0x134c437418781e2 0x79e52487d8839f 0x22b20c3c18712dd) (w 0x3c44898abd123a 0xa2607882f5189a 0x21f44408701041d 0x61e00081870512))) (q (q (w 0x22b2144c5211565 0xa12179c001023a 0x7a4235428585ea 0x88419e8337181a) (w 0xbcc142810b116a 0xa1617a8001023a 0xa161428113038d 0xbce4da8a4d1221)) (q (w 0x38c0a281171169 0xd56000880d05e6 0x22d21d1ca4d128d 0x9e4110836701ca) (w 0x11ac32c899f066e 0x2be44fc81e90eaa 0x203417983550746 0x71a179c2f50002))))) (q (q (q (q (w 0x2b620e3c2f302ae 0x1a1c0e3875503d2 0x61c17a828505e6 0x24b406188b0838f) (w 0xcf433483370bb6 0x1c0c10740c38d0e 0x28e2142cb1910fe 0x14ac25542f38d3a)) (q (w 0x71c142887c86ab 0x303a0c3c001030e 0x7b44d541c78bb6 0x4e409f88b4850b) (w 0x4744c1853a8747 0x108608e83a287af 0x2484416811307ad 0x13760008187112a))) (q (q (w 0x137440685051471 0x2c5a26ec0010d3a 0xb7416b827913d6 0x20b22bcc3a10766) (w 0x329418a45af97d2 0x42e17c810b02d6 0x15e4305c4851059 0x13744898187112a)) (q (w 0x27fc3f545798002 0xe8440681c50c57 0x159c243862a8d73 0x440685050d72) (w 0x30c4416462b8742 0x2034282862b0d73 0x426e89130af2 0xc440f783a289bb)))) (q (q (q (w 0x10862108d088a0b 0x2292282c5050f61 0x151c0bc45798a8e 0x14ac0ea89128c57) (w 0x283a361c9110956 0x141440686c781e2 0x1b0c098882d0842 0x444a849509ba)) (q (w 0x22d2210c187094a 0x1376281815d00f2 0x20b2282c113186d 0x14144068c31086a) (w 0x1c5427c83551226 0x421088f51396 0x16e454b84dc886b 0x10d40928131105a))) (q (q (w 0x108447a8187112a 0x187453944358002 0x1416309827889bb 0x9e22dcc0010d85) (w 0x113c1f146f99356 0x184c2f086d50b22 0x1cc408b86651356 0x1c541888a9b0626)) (q (w 0x16e4098882d1396 0x19f40f884351222 0x225424a842111ea 0x8ca0c3c1870002) (w 0x177463742338bba 0x272c54d86f88843 0x178412d825f0566 0xeda159c1f1010a))))))))) (q (q (q (q (q (q (q (q (w 0x7445b344358726 0x27cc36045b99502 0x1ffc27d869d0ae2 0x1c6e38080448df3) (w 0x61c2dc86f9119e 0x1e403887c28b73 0x16e62dc88cc8df3 0x2c62390cc371185)) (q (w 0x16e4390872581e2 0x203c3638c368e43 0x1c8447b81f11502 0x16e60c384d30b72) (w 0xc4c17b87150779 0x16c2363c6730e06 0xd7c2dc472198ea 0x1c0c21a435f830e))) (q (q (w 0x1ffc27d8c31103e 0x1b1c0f4835f0226 0x61c26981870b72 0xd7e5b984da830f) (w 0x24922dcc0750841 0x31d4237842507ce 0x262c1fc85b50572 0x9e203ac075044a)) (q (w 0xc5418882f703d2 0x188410885a287cf 0x131630284c48d8f 0x25ba395c1390f9d) (w 0x71a0c3c1870002 0x191c64f47418e06 0x1d2e1f185608e87 0x146a2bcc54f0af1)))) (q (q (q (w 0x7c4606474d89c2 0x1cb609f872c8ea7 0x1bf23adc61b0b69 0x16323b8c1bf191e) (w 0x1dce2f081f307b6 0x11660f983db08b2 0x2312001c2230005 0x221a3bac5db0bc6)) (q (w 0x1bbc496477b89a6 0x1e16111886b066e 0x80c19647878bb6 0x14de16e85368f17) (w 0x66616e817f0331 0x13e4364830716cd 0x1e5627c849b0bfe 0x55c22c4797830e))) (q (q (w 0x214488879711ea 0x16ba3cbc0011196 0x409287970746 0x1e861538b688f2f) (w 0x13e41bb47a9865a 0xdde00087971222 0x8e60ae84d30471 0x12ac3cbc52b1489)) (q (w 0x1ebe1bb8701024a 0x157a3cbc7010f2d 0x3c411c87b9890e 0xddc3cb8b1909f2) (w 0x134c46642398f5e 0x1ebe2958ac88f2f 0x8e61bb82390f2d 0x99638a83b104c9))))) (q (q (q (q (w 0x157a1d3c3a713e1 0x279c40647bd9192 0xe34380028f7f 0x1a1e09d81450f6d) (w 0x134c0e386711185 0x1fce0ef87348f8b 0x29c4404c045119d 0x71c32985a90c36)) (q (w 0x71e3ba84d3118a 0x71c26989d31011 0x285410d8ada838f 0x195c3288a91060a) (w 0xddc11c81c6860b 0x22c4206825c838f 0x318418242398446 0xdda182c6990cae))) (q (q (w 0x332a0e3c1c70f2e 0x1eaa1bbc3ef07d6 0xfa43ad42138426 0xf141be89a887df) (w 0x1ec447f8105116a 0x20343d780c504ee 0x61c252849513ce 0x1d6e000852b0db2)) (q (w 0x29823bac52b1351 0x18741aa8775064e 0x41445a884b11fe 0x40c3830104ee) (w 0x1ec43df87af0ae2 0x12543ad88950f5e 0x1d6e0c38001094a 0xc3453280270939)))) (q (q (q (w 0xf141d88cb28eeb 0x1ec413b8c8a8f57 0x1eac405c7bf1013 0x204e00084a5092a) (w 0x10a428780a10331 0x5fc0db847b0aa2 0xb7417183b10a6e 0x20b20ccc277047a)) (q (w 0x20240cc853797f6 0x14ac36c84a5092a 0x225441cc7bf103b 0x23d42f087af1026) (w 0x40e381870eb6 0x1adc1038953010a 0x792103c001038e 0x14ac4a9475b947a))) (q (q (w 0x99412e47af8d6e 0x204e20085ba84cb 0x182a41ec4831809 0x210610788950aea) (w 0x244a103c2070002 0x2116290852b16ae 0x148429f81631225 0x21b6141826a9093)) (q (w 0x21144164879869a 0x1c0c10348458a5a 0x134c46241c7838e 0x2236269885490f7) (w 0x224e1a182e9199d 0xa7a2c9c1d70b25 0x192a14fc15d058e 0x1f7a45dc3b7056a)))))) (q (q (q (q (q (w 0x192c2bf84e90f72 0x12ac09884d3103e 0x14ac1de83b7056a 0x49418c48c98cde) (w 0x13a42b148fb8956 0x192c40f88fd8386 0x18e415a83990fbe 0x1dec26983bd076e)) (q (w 0x2326464852b0cde 0xe7a483c1d90af9 0x245e37b890f8f4e 0x233c1cf829312c5) (w 0x19bc1de84d3076e 0x8341a189d4923b 0x24a63d38038924b 0x2042497c57f0fdd))) (q (q (w 0x232448e493593ce 0x1bd423c8b089193 0x2a2430b491d8d52 0x27446508376928f) (w 0x20fe41f8bd892b7 0x192a464c7031191 0xb6c17086ad1672 0xcda4aec3b90d4e)) (q (w 0x26844424965857e 0xedc149839e92d3 0x270a4b6c3bd12c6 0x25be489862d1956) (w 0x14ac3fd83170951 0x260607f81e092e7 0x229447f835512dd 0x279c406850f0a2e)))) (q (q (q (w 0x25ca4b7c0011192 0x25ce25581330256 0x145c4c088a508b6 0xba44f3880d0a1e) (w 0x3fc4b949819192 0x764174830d12e7 0x262605a82789307 0x27c04e8427037e)) (q (w 0x5ac0b788a50aa2 0x2760cb819b02da 0x116c04e80f10619 0x260425581251306) (w 0x20344a0882d094a 0x218c0ec82e913ce 0x27e4648001040e 0x229422d89730935))) (q (q (w 0x14ac274850f0a2e 0x26464648001101a 0x254422a84e11149 0xe7c584891d12c6) (w 0x66a4cac6750f4e 0x163c2c480310d96 0x25cc22d809c8d97 0x203441684a501e2)) (q (w 0x279c4c8409d8002 0x266609984aa9323 0xe4c14989810da5 0xef44a0852b105a) (w 0x26064648343076e 0x20b45d9813112dd 0x1a241cf83a10526 0xef41db89811226))))) (q (q (q (q (w 0x25be464800111fe 0x211431c8c2f0fd5 0x25bc44a8a9f105a 0x2324000820710c6) (w 0x25be11688b4908b 0x81c42285a510f9 0x21162b888c90002 0xef24cac6891329)) (q (w 0x319c23548bb9176 0xc6a4cfc3bd076e 0xe4c35c49a18226 0x20341db83bd0ffa) (w 0x268440684fb1342 0x267e2b6899e8d73 0x192c2c884e91431 0xad44d3c613051e))) (q (q (w 0x19d41db83bd086a 0x447a8941105a 0xad44d3846a9357 0x225433a83b7077a) (w 0x2654489856d1356 0x23fc422800111ea 0x332215ac8c90002 0x260c311809f06fa)) (q (w 0x218c1a187af0dfe 0x1adc15a8953040e 0x1dd204fc8c90002 0x12ac092812b013a) (w 0xd0c4a082e91332 0x1fec103886313ce 0x276436a409d8002 0x2741be83930c26)))) (q (q (q (w 0x27c47a89910cea 0x1ebc37f8941105a 0x232435b82b512a6 0x1ec38e409d8002) (w 0x8b417e88b5013f 0x211634883370676 0x1b9c31286230e85 0x29223a1c8b90dd2)) (q (w 0x9bc406854509f6 0x5041d9853d108a 0x2b2442249838732 0x2972422c9e7101a) (w 0x3fc64283170836 0x126c65c89d101ee 0x13dc2758c048837 0xdf4235827b0836))) (q (q (w 0x23fc4c1882d108a 0x1b2a20dc0011196 0x1b2e33a83db0222 0x1fec04e841b1129) (w 0x1adc15a89530f5e 0x203204ec0011192 0x106e27484fb1892 0xe8c422c07302b9)) (q (w 0x44c4bf833f116a 0x129424a8410867f 0x410385710836 0x15c420d87b90fd6) (w 0x110a208c001040e 0xe8c1fc80730456 0x1b2c17b88b504f2 0x15b40e4897f067e))))))) (q (q (q (q (q (q (w 0x1094138433f8baa 0x2a40df855108da 0xc5407283a3116a 0xbdc1b3817515f2) (w 0x151404082e10d5a 0x129419f87b90fd6 0x1512138c3b10dfe 0x106e0e482f717fe)) (q (w 0x20b420d8c311019 0x14dc44a427184e2 0xeca221c46b0726 0x32d4000844304e2) (w 0x16da138c56d0baa 0x22d413c83f90456 0x25fc365865f05ee 0x9c427d880d0392))) (q (q (w 0x23d42b685d5196a 0x2744be887d0822 0xad43d788ff1196 0x25ca04ec0011192) (w 0x1dd424c80ff1a0a 0xd5409582e91332 0x8ae2e687fb0a56 0x9c62c484690b1d)) (q (w 0xad643185750a6d 0x104629588c91302 0x1044431820f1129 0x22ea208c8c90b9a) (w 0xc04568822b09d2 0x23d44cf88950cea 0x23fc04e85bd0822 0x267c44a82b51192)))) (q (q (q (w 0x2742de841111ea 0x8ae29588c911fe 0x15c44258ac91011 0x12942e688630602) (w 0x279c406852b092a 0x99215ac8cb11fe 0x9c2132c6910446 0x104c0ae42718cea)) (q (w 0x104613883cf164a 0x203441686cb0746 0xc042de89e71282 0xad447a856d1196) (w 0x225447f809d0456 0x2b2440e44139192 0x104c042852b0b7a 0xad447a88cb112a))) (q (q (w 0x27411589e7101a 0x31420844139192 0x20343658413115a 0xad447a856d13ce) (w 0x23fc04e85bd0456 0x1b6446488cb0602 0x2c9c0ea8862818b 0x3144a98913132a)) (q (w 0x232447f809d0d6e 0xcfc20d882c818b 0xad603988b48457 0xc540ae81fb05f2) (w 0x232c51a833f8622 0xf6c0fd858e8827 0x20b41d184128837 0x23fc2b6841b1862))))) (q (q (q (q (w 0x20342de88cb164e 0x32d422183b30456 0x232c59388ff0ada 0x16c2db422b8b7a) (w 0xcfc45a83f90827 0x2b74089897f0cbe 0x106c11584fb101a 0x232c59388ff0ada)) (q (w 0x1d445a422b8b7a 0x1b0a19fc117020e 0xacc19f87b1024a 0x1bfc3d7822b10c6) (w 0x129424a88cb0d72 0x23fc04e85bd0d6e 0x2324062887d12fa 0x1ef4642879c818b))) (q (q (w 0xd2406b422b8936 0x193c3298720867f 0xdf434d86d10772 0x116c2328cc90dc6) (w 0x13a427b84eb05e2 0x12ac1f4804b0456 0x110e36c852b13a2 0x215222dc5d117d5)) (q (w 0x1fec22144658ba2 0x26e2221c09d0b7a 0xb8c3ed84870386 0x15d410783bd1032) (w 0x14de17d8c7888d3 0x2172361c71504b9 0x83c44747218ba2 0x1c842ba88271282)))) (q (q (q (w 0x110e062809d0886 0x9c23dcc5d110cd 0x4c00a800f078e 0x243c584891d09c2) (w 0x1a244a8896308aa 0x116c33a856d0f72 0x75456f42718b7a 0x22641be89f69013)) (q (w 0x2076418820f076e 0x254458484e10751 0x207433a8689121e 0xea64048575094a) (w 0x9c2270c62f0b65 0x2172138c3010752 0x9c448185d103aa 0x9c6062809d0886))) (q (q (w 0x213a1d4c5d11099 0x10d44cf88151282 0x15b42de8cb50ba2 0x31404e83a908b6) (w 0x13ec618444384e2 0x1f6447e864a903b 0xef433a82e305ae 0x205c29f8575102e)) (q (w 0x96229fcad50aea 0x7c414287150e7e 0x20123ecc56d1396 0x14ac2e58825195e) (w 0x1f642ba89a11097 0x9c406285bd0a7e 0x212a221c09d0886 0x174442e85750566)))))) (q (q (q (q (q (w 0x110c46288771342 0x110e13880c5013a 0x14fe22d856b0f71 0x2022425c1d51101) (w 0x20262de884b0fb2 0x21dc15985cb11dd 0x110c29f8809118a 0x9c6062809d04e2)) (q (w 0x110e235813b0a79 0x1fd409286cb0821 0x174429589e70956 0x116c23285bd0602) (w 0x1322208c6ff0f72 0x157c06c80fb0096 0x14ac24d89d10956 0x21143d944c989f6))) (q (q (w 0x12ac089897f024a 0x174429584c90fea 0x15b420883a90836 0x1bfc3dc84650b7a) (w 0x1fec390845b0cea 0x104613880c5013a 0x9061ed81f30481 0x274425581650455)) (q (w 0x12541a282e91922 0x2b820b2c52b094a 0x2b8c042816504ca 0x4fc0cc422b8b7a) (w 0x161c5ba85628333 0x19643ed84190386 0xb8c16b881908de 0x262c0cc85b50b6e)))) (q (q (q (w 0x129421083f9044a 0x2142b686750dfe 0x1254082859884cb 0x9943e5441b894a) (w 0x320a210c6750482 0x106c21087ab0792 0x108633a82410a56 0x1fe43d58443002d)) (q (w 0x9040b289e70842 0x16f42b682850cea 0x129424a822b09aa 0x186c5a240179192) (w 0x8940cc85b5102e 0x108420d87cf07f2 0x14ac04286ff094a 0x79a115c6750482))) (q (q (w 0x79e27d823d05c6 0x13ec0f38c31102d 0x214295822b0fee 0x232400b886f15aa) (w 0x31f45fd40178b7a 0x1f1a0f3c4a51062 0x1bfc29d8199020a 0x1eac0f382648333)) (q (w 0x66463e841b0f8e 0x90404286ff094a 0x24d42b682850cea 0x5c467888115be) (w 0x5e37f85bd1192 0x1d408385cb0f69 0x2b8c2de8af9062a 0xbdc39f86c280eb))))) (q (q (q (q (w 0x2b8c04289ad00ea 0x125400b86790fb2 0x9c437f80c50ff6 0x5e04e85bd0822) (w 0x1d6082813b0f61 0x1d43e68ac904ed 0x201c0b2888f0f56 0x14ac191887713ce)) (q (w 0x172c481808511de 0x1fec2528495118a 0x232420880170b7a 0x9c437f80c5013a) (w 0x24344a08468802f 0x217c2ba882903aa 0x232448280010ba2 0x14ac5d04075802e))) (q (q (w 0x5c03a86ff121a 0xd0c54e84ba802f 0x23ea03ac20710c6 0x225454f882d1092) (w 0xae4318409d80ea 0x1a341da891d17e6 0x225404e89130736 0x21f203ac59500ea)) (q (w 0x218a03ac0750d72 0x5c03a85c71082 0x23ec44a40759192 0x3161068d0a813b) (w 0x27604e820710c6 0x59625581251071 0x1eac25581251015 0xacc43e8165112a)))) (q (q (q (w 0x16fc43188f5010a 0x1ebc04e85bd0b8e 0x1254465807512a6 0x5c46486b7094a) (w 0x2762e2800080eb 0x16da00bc01700ea 0x1a9c05040218042 0x596582846a80eb)) (q (w 0x5400780130f6d 0x79e2e288ee8333 0x1a2413c873f09c1 0x9063488cba8457) (w 0x9e2132c07b0569 0xa3c2c542718f1a 0x80c1f742778fd2 0xad63188a1c8567))) (q (q (w 0x14121dac2cd0a79 0xb3413843ef8d5a 0x1b32138c6d50c26 0x76a208c6110a2e) (w 0x164c184441b8a8e 0x110e025841e8843 0xfbe36883ef0da5 0x142215ac91d0569)) (q (w 0x187c63d44698c5e 0x5043a28a2288df 0x74c18444c9875a 0x14160888a0889c3) (w 0x204a272c4e502f5 0x2d605c80b5058a 0x2a9205cc11518e5 0x11045d242c585ea)))))))) (q (q (q (q (q (q (w 0x104633a84108a13 0x2bb229fc3c1163d 0x1a3439c46b98b92 0x1a63fd80688d97) (w 0x116218bc3c3062d 0x1c04182445980fa 0x1b362998c2e860b 0xbc21f7c67507dd)) (q (w 0x4405342f18786 0x1ce637f896c814f 0x131211cc5dd0471 0x17b430044c58bda) (w 0xdde1e183768c03 0x2d21e1c5ef08dd 0x199431340b5857a 0x1e00384d888df))) (q (q (w 0x9c226cc1d9138d 0xf0404742718cea 0x164e1a18592811f 0x313a313c67912fd) (w 0x19ac2518587052e 0x145418a86650daa 0x48609083110cf2 0x29a2c3c37319c1)) (q (w 0x41451240a7885e 0x23e58d808e8e8b 0x250a023c5cb008d 0x251c367478d8226) (w 0x196433283408f57 0x1ee614586408f5f 0x1a23e3cb4712c5 0x76122823f003a)))) (q (q (q (w 0x6ea0bac17506cd 0x19e4531416f82de 0x1fde07e87f88fb3 0x20263ff80fd10dd) (w 0x2adc42d85c110b9 0x93415986e89017 0xcea159c52b13a2 0x1ba2409c65b0cd2)) (q (w 0x19a430d834106fa 0xfa409285b70b6a 0x14ac34889d10956 0x79e2e581e68683) (w 0x8aa2dac5cb1009 0xe9463c866905f6 0xb0c10e48298446 0x20e62e28876843b))) (q (q (w 0x2312395c13f0e55 0x10410c48418b8a 0x142c28881da8083 0x142e1cd891c8433) (w 0x192e1dc82db0c95 0x20c4424c67712a1 0x11442b2485b9042 0x21762e7888488a3)) (q (w 0x47e048811f0335 0x1912058c0b1037d 0x30a43bc28704fa 0x22c2061c2230f0e) (w 0xe2ed800300ba 0x1e1e2b681f31415 0x23261e683c91161 0x137a10ec21d19dd))))) (q (q (q (q (w 0x1da226fc5350d46 0xc2a1b7c36906de 0x43451242eb85d6 0xcb402684ae821b) (w 0x4c20045358266 0xf742db85b308ea 0x1ab435584a30e7e 0x15b433b86590cc6)) (q (w 0x541e346ab8bae 0xf761f083dd0026 0x1239fc2230681 0x1a62002c1d903a6) (w 0x230a061c5db0186 0xba400248ef8b9a 0x154a002c31d1106 0x12a22a9c4250852))) (q (q (w 0x1c9c08144438886 0x1cfa383c7fb0e0e 0x107c25547278bba 0xe1c10289d4883f) (w 0x23f653d84a88e7f 0x1ba2233c13b08cd 0x2a406748fd91fa 0xd6c153876a926b)) (q (w 0x4ac61682ed0bb2 0xa0c1748acb0b26 0x2d321adc95f14a6 0xba41ad89478266) (w 0x82c389813486b7 0x2d7c5db8c4105da 0x2b2c0eb835b0702 0x2bba09ac2e912be)))) (q (q (q (w 0x2bc21adc1d9147e 0x11ac29e495381e2 0x3cc07c871292db 0x145458a497386de) (w 0xba4577497d822a 0x26062bc81ba92ff 0x782285c68d0a15 0xdde1bb898381f2)) (q (w 0x15424c8c38506ad 0x26560dd81b708f6 0x197632e866b0671 0x22724cfc131095d) (w 0xd0c06b495392a6 0x1e2e3c585b69343 0x1cfc4af894712e5 0x3c458a49a785d2))) (q (q (w 0x26ce1c087689357 0x1dde383877701d5 0x1cfc4d38c410bb2 0xba44a387fb0a56) (w 0x17641c08420934f 0x164a210c2e9128e 0x10841848947138a 0x10865d082e90bb2)) (q (w 0x1061238041047d 0x7041dc83a11029 0x205459e87d69373 0x159c296847f090e) (w 0xa4c14c89b90ac6 0x115427482190c2e 0x30544b189510fea 0x25f43fa42198cee)))))) (q (q (q (q (w 0x192c3eb89ed038a 0x1a6c373837d0cee 0x28ac43386770da2 0x20524bec4a50432) (w 0x7140e087d70afe 0x13a428a85630fea 0x129410c8a2b12fa 0xcfc4a989688433)) (q (w 0x2f9c44049538cee 0x17f4331866512a6 0x254436986d111f2 0x1aa43d549538cee) (w 0x15fc41849698cee 0x204424381c10fde 0x25a62b1855f12d2 0x10ec66f878f172d))) (q (q (w 0x217444e8b8116f6 0x14b4412881703b2 0x17f430b8293130a 0x10ee22d801712c6) (w 0x10ec63e8487125d 0x10ee22d8b35094a 0x1fc4565818106b5 0x261459b8825102e)) (q (w 0x17f430b8293183a 0x2bba149c45b12c6 0x2cdc1748acb0302 0x22040e287ef12ba) (w 0x159c14988f91022 0x36a0c0c52d0876 0x14840c0833f068e 0x13a433b86b712d2)))) (q (q (q (w 0x8644a985110a2a 0x161206dc5a508b6 0x60606d86770a56 0x1b3c30b827b1079) (w 0x30e43738b110d36 0x157c54e852b1742 0x60427485110a56 0x221a06dc0db0cee)) (q (w 0x133c4674181899e 0xa4e2ec87068433 0x207a1adcc170771 0x24a406d443b899e) (w 0x133c3ff40db8432 0x296c1ac838c8a23 0x50456743599352 0x4d418389a6871b))) (q (q (w 0x17445d08c390842 0x192c3ef41358a56 0x1b9c1be8677099e 0x27b427486d10d36) (w 0x36c29586770ac6 0x16161168c788843 0x18e454f85150fa1 0x259a2d2c6771176)) (q (w 0x147c09a85a5002e 0x253a30bc0170d6e 0x36c30b801718be 0x25e418d40db8842) (w 0x35c1a385a515a2 0x5c21080db067e 0x46c25140db8d2a 0x843))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,616563963369094323335022846103),(2,144294180105450492389471091393669242175492),(3,88859811269310238687559699),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,16979255381),(13,631424986976067851716553597078),(14,257508454903905801540231888902),(15,999899734738272415),(16,76775866388575340004229286),(20,12147826821),(21,9335183005420361162902),(23,8154397711225463095432),(28,17181958316),(31,31434137561511938664620039),(32,5963285945831437142467741565132836),(33,544983387359059975),(34,17181958313),(35,6678387956155306254428),(44,1035941177416278159),(52,81073589989720068),(53,623991905946860888497117528197),(58,7527109348922510909572),(71,15053011587991498956848),(78,66527366406229),(79,110511455912069),(83,999912927401312391),(88,8191286718314182787217),(90,609136323133382041685091147919),(92,86321663098964),(93,927845989125062799),(97,9187577554022310420630),(98,4685941425714630156329),(99,980480549788283978516755890204),(101,468430991464464431),(107,11274756136),(109,9445872493554278801495),(111,3837174991453258162181),(112,25691666153878105062809606),(115,981897982156111924),(117,3837174995301750185989),(128,9224475523229636878493),(133,815238954265788563),(134,990909026681462931),(135,134154714259603),(142,99517144998021),(143,990909026547146885),(144,139102516584605),(145,954862087519248519),(151,98967322140813),(154,2576173065366721073293992609095721),(166,100616656642183),(167,59848580340443732211957862),(177,140204712902839),(178,1139515721367593129),(183,8191340761509711290518),(186,9224358429639325401247),(191,774712055311868059),(192,14295679030),(195,761165517469425716),(201,7416347802642181816360),(204,119860593524936),(212,262474119626695511910847709250),(220,59243416400319521383055493),(227,1157518019946799189),(228,125906229543069),(229,7674633757517367353480),(230,69825163092000),(231,16711581748),(234,17114833065),(237,981897982156013608),(240,3726494533608875917317),(241,553975743273934884),(242,10773348923201055662084),(243,126459139006569),(259,1116985623300464725),(263,17181368489),(265,17614360195764928077432756408097587204),(266,10846928735012546469894),(267,10847144907794660253702),(268,17047396478),(270,9371986446865275478185),(277,77077581330138582339649705),(281,70427345403420581702197382),(284,8523413686082799534249),(285,876594),(286,8560320671284265738376),(288,8781695141205171814550),(293,544969643463712806),(294,4685896367175817945126),(295,1044928033423761544),(298,14295670953),(306,1117003218305491064),(308,17114800311),(309,37480611392548597035008028),(312,626473226191728011716364329117),(314,9297839136966555172918),(315,604186074354943536044875063464),(316,12483674284),(322,9335097462319832473769),(324,9408965512751395758175),(329,232759024621528827622867386372),(335,53500502207759377060143142),(336,4612100382582213353508),(337,6161829570946303131689),(338,9335043392732199624852),(340,32040223973969267557703684),(342,32040223973969267557703701),(345,70126220505415531538874423),(346,77380661434359820144066734),(352,860283745827127432),(354,125906363785349),(356,10847144917140509089798),(358,105015642783903),(359,9150548947439770058773),(364,20605184100368234344513846969725632540),(373,270248416993779732),(374,391847256200241171),(376,32040297760945562395926534),(377,69827377799260),(385,17114833086),(386,1148554809747890345),(392,12148048020),(395,3763487110841554223108),(396,6752183940747769995358),(397,140754468380820),(399,6174253073),(400,17114259632),(401,1031434827734524040),(402,9408699765738161119380),(408,119989097627488584571437060),(410,1035944471051493460),(411,104465886920854),(415,92367097372725),(416,8560329682331609587799),(425,9335097462319832662180),(426,8523538454),(427,262474118076930293647676858374),(428,96114288596280183905173534),(429,1153025965594345576),(431,572024230133956655),(433,9076897086833086128283),(439,14905446626656480772125),(443,1182079708640623532221770570456079410045100050),(454,12282282143),(457,12819202207),(462,495453140528439366),(463,17114325164),(465,1116980128896811128),(466,140200551833772),(467,9408839379524156366998),(468,810740300024455220),(474,1040432130780553366),(479,80273342496835),(481,33551491928950896100589612),(482,104465886945415),(483,108311694327940),(484,109411205955716),(485,116008275722372),(486,124804368744580),(490,1459212463857246212),(491,815244451958202516),(492,707149813825388624),(494,1031444175731146949),(497,954875284611965060),(498,125357748953229),(499,1098977826559041684),(503,1153060608197492910),(504,1468220762757849094),(505,1468229558850871302),(506,9408884439714182586569),(507,8117351106189076889745),(512,963883583378350214),(513,1035941177416278150),(515,8707894637619850805385),(517,68724644380689),(519,60480119504959),(520,9445872513899338244253),(521,74357498236005667501695111),(522,10134151199),(525,77077249176143169047486504),(526,1148518521837527190),(527,28412966737623485029335044),(528,9003002017000365523125),(529,15053020595190753755202),(531,112709740839044),(533,1107989974220185766),(534,113809252466820),(536,468418345939894319),(537,120406322233476),(538,17181278367),(539,136901480063109),(541,14295482398),(542,563017031013433421),(545,28412966737623485163675652),(546,563001636642578458),(547,10625545285380646092828),(552,572008835561676832),(556,9298190447976543060101),(557,125355600846953),(562,109962438058089),(563,127005875314835),(564,9408884439714383716527),(565,12819292332),(567,1130504121851306078),(574,5192928275054083547759193950183465),(578,5838921759),(585,981902380739747986),(592,69827377815614),(605,3800308533151081603113),(608,122608969900183),(610,37782953658532082238308398),(612,9408965503957450809503),(620,3800484173536549052457),(621,572016533283668015),(622,572024779621326918),(623,572007736318550042),(624,2213861519564692889641),(626,1004404982089474194),(627,1139531116677685405),(633,1040435979809603753),(641,92919404068999),(642,120956816334981),(644,418872699906048006),(645,1153061709319626935),(648,14295466012),(654,138553297895580),(655,14295564328),(659,50033483579423),(664,43985766973471),(666,3468379729814993911815),(667,1040435980078080166),(669,6346441157114823082116),(670,1040435979809554582),(671,3689691126247949647876),(674,1116994974048518160),(681,122609909473438),(682,1144036915731349662),(688,76171329691790631067287748),(693,17114833125),(695,15436906723),(697,619025334566753109030217138326),(698,17181253791),(700,9408956492908697215096),(701,105015844151461),(703,17181171857),(704,1148518522240204950),(706,1040435979809603719),(707,562996686424023069),(710,1062977070777794724),(713,21103644531929143198848045331077283846),(716,74961296977426596187848791),(717,544969643463712790),(724,1121527164670107874),(725,5071206587893929989214439466221718),(727,1116979577060253718),(730,1026906485068472348),(732,1040442026183917703),(737,563007134804344849),(748,51682885427219),(757,14290539747243178506192709895837499396),(762,68727664713788),(763,468418345805676589),(764,123615875086332472095555588),(765,139654890193072),(768,32946955232168386186657838),(773,1116979577060253751),(775,13429788191944442740780),(778,73752924623204365970473093),(780,138554371571884),(787,139100368904339),(789,77077249086046436683112594),(792,131407076245678),(793,139654017433774),(796,17181368465),(798,17181958289),(814,116011228913830),(833,1787996129121304626),(835,109963444936836),(844,1153058410180968631),(851,12483698833),(853,344407464538161138240792276410020205502612),(858,1144052860663316666),(860,4464575966839121977352),(861,5704884256),(862,1067478470777610388),(865,1044937379474096264),(867,468430992672481327),(869,9408965508355497320620),(870,8523079697),(873,140754468831452),(875,69827377422367),(877,12752208017),(879,140749636329620),(889,1108003718115508390),(892,1135000024628928636),(893,125355601207437),(899,3099179116718851145732),(900,8191210140077953040531),(901,1769950938648330244),(902,1787965337157812228),(903,1121526065091354820),(904,1751958533056086060),(905,1823994134176776196),(906,12483698857),(907,1842008532686258180),(908,75566866777478066511241399),(909,17114800297),(910,86321730224261),(911,74357498236005667501957255),(912,1035920281392980070),(913,3350797),(914,10000244821),(915,8523301086195570696279),(916,3252501),(917,810735354235617332),(918,1134994527406293116),(920,11812569247),(922,262470492037476332793191841836),(923,562982392772861988),(924,17114833140),(925,837764648178663557),(926,3350811),(927,4685725226541485776937),(928,1139547611298848937),(929,21103644626025583576110488168169766943),(930,120956950651027),(931,3318049),(932,68726053888055),(933,5111771404985539376773186914418820),(934,1004424227167240348),(935,6530615807243505156132),(937,135805055443113),(938,1107986125593870486),(940,3252519),(941,262473513614020486333089488900),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(951,14794766178158820032578),(952,631424986976103888759909769366),(953,1062975419631083653),(954,2028451430121187854737364215808006),(955,11327819770381442509541805058016730126481459658758),(957,16711598134),(958,125906363785364),(962,77682892794679635771465878),(963,8560329707623531487365),(964,74357129229057799958372487),(965,4990047236500344243548244802945046),(966,16577372317),(967,3252549),(968,140204713033911),(969,3318085),(970,563007134804647989),(971,16913473660),(972,3252551),(973,3318087),(975,14942340130748496445506),(976,38085074311364760010285086),(977,14610298737421724516418),(978,224307217989731),(979,140204712960173),(980,20937491025029295210289999065974554646),(981,9445872513900345065676),(982,855784545655447639),(983,1130507972356915350),(984,9150548947439770058900),(985,756685010740740136),(986,1026900988382969956),(987,109960961769604),(988,495453137709432877),(989,1643868844672458756),(990,12027736554903840677894),(991,1116978477548609589),(992,954843394345042004),(993,1134987379439861884),(994,1153058409308037220),(995,9445881522749270032589),(996,963850593599782998),(997,819735405523927094),(998,1035908187637710950),(999,810728206269186100),(1000,86871888756769),(1001,77077544414117043620905126),(1002,119989023840511190087385094),(1004,1139536062601142440),(1006,657604719426961424),(1012,604186074354943536044875022504),(1017,17614319690372888063741565640496234533),(1019,6715317451105015078933),(1021,67),(1022,1153060604975915181),(1028,900818891990278165),(1029,1035953269896061033),(1033,124807321936022),(1037,140200014823574),(1038,47834460315677),(1044,9408884439711296618665),(1045,544965795038674966),(1049,140200014921878),(1050,99515802632276),(1051,1107989974220161063),(1052,1035926878462746676),(1053,544996034964398118),(1055,40878608940755437874414784485063458950),(1056,126457259958377),(1057,572013784303329321),(1058,110510986133639),(1059,68726255427661),(1060,140204712886485),(1061,1139509673113665588),(1065,4612176960270029594628),(1069,9335043380084929626142),(1072,468429893161099341),(1077,1040432131183288470),(1078,37480611392548597034950684),(1083,57179973722149),(1084,37480611401557445557133340),(1085,16711991398),(1089,1491011),(1090,32644834507256671550906388),(1094,16711483432),(1097,454893802491289620),(1104,17613609731753707957505723451719188486),(1106,1117012568181407864),(1107,139102516601013),(1108,108314177495172),(1109,9445881522748866937005),(1110,1116993323036344440),(1111,572025878461669447),(1112,8560329705973257527465),(1114,1116972980930379896),(1116,69825297080351),(1117,140754468896988),(1118,1153060609405518005),(1124,70126220757662196286144644),(1132,118208171507848),(1139,1108020211259728038),(1143,125357748199465),(1145,68725584339004),(1149,6752080345311889571927),(1150,609136323133165828765366542398),(1155,3984965149814423986217),(1157,743160462661034004),(1159,140204712960191),(1163,77380661434362020241383646),(1164,1035927977974374454),(1165,1107989974220185750),(1166,9445881522749001294014),(1167,69827377741886),(1168,572025877991710751),(1169,779213455781740692),(1170,463904850171043881),(1171,108313439240333),(1173,131401304367238),(1174,1071984270166614182),(1176,553976842785579030),(1177,4685896367175817945110),(1178,7674561686727914750087),(1179,3210012722792375951391),(1180,69827377725500),(1181,954846142989500446),(1182,2150190453584401461496005454520324),(1183,81372987973702),(1184,69824827285535),(1185,16577372308),(1186,14462814841979846115358),(1187,3209985700644520271879),(1188,2039892),(1189,16643981396),(1190,983124),(1191,12080283700),(1192,140204713083100),(1194,1148505326489878670),(1195,140204712886453),(1196,544996034964226096),(1197,2576138398512739568423589470420996),(1199,544965795038658580),(1200,968378385771675798),(1202,1076464776828543126),(1203,12214501430),(1205,81919253839900),(1206,127005875339414),(1207,74961924036119613473325176),(1208,252231819058339855),(1209,262463237855265752723526688774),(1210,636377653753832155586510954692),(1211,109961162686516),(1213,1116974629257904180),(1215,3726512549656988655657),(1216,631424380963487400631592992888),(1217,3726494533608875991045),(1219,1148522370866495638),(1220,837764099362381959),(1221,1040442026653720711),(1222,9261373532570748764310),(1223,307042076661112988414421516332),(1224,17614339905927684190041041413173665798),(1225,17114833079),(1226,76774833289819874491842710),(1227,134152700993684),(1228,51682885427207),(1229,13489864790),(1230,983126),(1231,423386198426705951),(1232,92362802389045),(1233,69825297342526),(1234,116010759012502),(1236,69825901346878),(1237,9445872501804105965589),(1238,1044934630963486856),(1239,83021986971678),(1240,968374537145335958),(1241,122106193731488467680346156),(1242,139100503318676),(1243,100615448461398),(1245,127007486173270),(1246,68727664451613),(1247,1433767),(1248,76774685648313290404839566),(1249,9445881522749001547998),(1253,125906632220841),(1254,270246767659229220),(1256,8523538502),(1257,69827377815639),(1258,279253966913970214),(1262,31435797804513967284232230),(1263,3726494533608741871654),(1265,69827377856604),(1266,76473634987712128990462130),(1267,5704687645),(1268,1153061707843035311),(1269,140204578291884),(1270,6308495377),(1271,1153058410315186357),(1273,125357748363373),(1274,68727664713805),(1275,4464503913093844607007),(1276,134152700993700),(1278,46734613127185),(1279,12752068753),(1280,1099004215442186413),(1281,4612172464368527114300),(1283,13422952529),(1286,69825297104947),(1287,5704491028),(1288,1134992876326526996),(1289,51682751021085),(1291,77078245480485829578571935),(1293,1126004372998119578),(1294,9445881522749001547966),(1295,252231819259592726),(1296,68725785223197),(1299,4612100382582213353492),(1302,936828446616682629),(1303,9933226007),(1305,4612068855185597153309),(1306,9999974485),(1307,69825162633245),(1308,68727664844892),(1309,68727664451629),(1312,10067542025),(1313,262460819671553603842240454660),(1314,17047691390),(1315,113260906021007),(1317,270246767659229204),(1318,68725181227028),(1319,68725181423645),(1320,113260906135695),(1321,544968543952085012),(1324,563016480653590596),(1325,69827176489054),(1327,215421516141055859897210675204),(1328,495453140528439334),(1329,1099003665954807976),(1332,139654017376430),(1335,4058752127206894788649),(1336,69827377872983),(1338,69827377872990),(1340,68727664844860),(1342,105011884302430),(1343,563007134804508708),(1344,12148048029),(1345,57179973738535),(1347,138005085331604),(1349,1040435979809603759),(1351,9224227823600260079773),(1352,140200014921894),(1353,68725181653069),(1356,860284847150923920),(1358,2097215),(1359,17181368479),(1360,1040432131183132807),(1361,954842291477291049),(1363,9445881521099733713007),(1364,1108016912255041711),(1365,69825297080375),(1366,1040435979809628310),(1367,4464494902046164852741),(1368,59380607868999),(1370,999899734335545494),(1372,1099004215307944109),(1374,140200014946454),(1376,1556529),(1377,792725353370058887),(1378,109960826855465),(1380,10134208599),(1381,4464566959640202780692),(1382,59847953106111429574983815),(1383,100616455315606),(1385,1116992766971650089),(1386,1026919679208005684),(1387,140200014946463),(1390,134152566751389),(1392,1026920778719633462),(1393,125357748330601),(1394,1135032458745421929),(1395,1026937271394050132),(1396,824251100920053800),(1397,824257697989820468),(1401,4612140914978859687977),(1402,64986515114354796263473287),(1403,792713258406576209),(1404,134152566751365),(1406,1747442840008957956),(1407,8412706189046654935188),(1408,4612172464368527310884),(1409,130307430523045),(1410,1139511323186798761),(1411,2150190453584585897409895756611588),(1414,554003234286264358),(1415,15053020596840490975298),(1416,8523571262),(1417,1837526928123895874),(1418,9445872501804105965716),(1420,8389304340),(1425,68726725238869),(1426,9999917124),(1427,136354743525417),(1428,6107603012),(1429,69825095532573),(1430,69825095966752),(1432,140204712845471),(1435,105011816611870),(1439,572018181746065471),(1441,1026918033095172228),(1442,69826370789407),(1444,626471412470538318244406231119),(1445,571987942693019695),(1448,69825968529475),(1449,6494033123002691993736),(1450,12282364063),(1453,6308470801),(1454,572016533284118608),(1455,274752016621166630),(1456,16912310332),(1457,17614096554156082120650568836170743836),(1459,563007134804647972),(1460,38085074311364760144543774),(1461,8389484636),(1462,68725651243067),(1463,68725651234845),(1464,9408965508355497582782),(1465,69827176046639),(1468,140204713083116),(1469,3984965149810598518789),(1470,3099395315889445421062),(1471,1026940575633997924),(1472,58830852235300),(1473,252231818991230998),(1474,2066283061726054572070),(1476,68725651152941),(1478,4612172464368527310916),(1479,468430992672219143),(1480,68726725247027),(1481,77078356151936474907336882),(1482,9298163434072474353694),(1487,468429892825489444),(1488,8523702366),(1492,134702322122836),(1493,999908531435200647),(1494,69827176292384),(1495,14831829072),(1498,968378385771700374),(1499,69826370846779),(1501,12064648055249806393410),(1503,981902380337037398),(1505,1153061708313116831),(1506,117110270763165),(1507,69825162641439),(1508,14942434715137905098818),(1509,14610393321811133169730),(1510,1004420927826411550),(1511,563007134804607024),(1512,77078245480477032680317118),(1514,1153038058476781584),(1515,68726725247067),(1516,609136625549358428175966994566),(1517,77380661420849021262217422),(1518,990904628500660369),(1519,3800281511003225767943),(1520,42374132388109497791028127430919815206),(1521,981886983952621719),(1522,756691605192892456),(1526,68725785665568),(1528,131404995559591),(1529,1148557009711120574),(1530,59380607614993),(1532,12752101521),(1533,51682885427231),(1534,572023680378134576),(1535,51683220774929),(1536,1044935730206638215),(1538,2576128491365168211191586305327148),(1540,81372988031063),(1541,68725785665616),(1544,86321730297989),(1545,450660955346230907172350394502),(1546,140204712829085),(1548,136905171460325),(1549,1153058410180960485),(1551,17181958303),(1553,6087988553658181394524),(1554,59380540940324),(1556,20771337617170997999964174930765987844),(1558,391843957598109715),(1559,6308487185),(1560,50583373602845),(1561,67076786413621),(1563,125906229469332),(1565,999903582089371783),(1567,17114833055),(1570,9224227823600260063379),(1571,1139548160517644445),(1572,1026941673467609245),(1573,92918800089233),(1574,136901345820820),(1576,8523301078498788278405),(1577,981901280825409620),(1578,1044931881915957383),(1581,4612230984222426505236),(1582,92918800089223),(1586,17181253777),(1587,9335097462319832506541),(1588,6308945987),(1589,5571511255235857735735),(1590,120958427046042),(1592,8389304388),(1595,74357498236005667703169159),(1596,1040435979809603750),(1598,139652339318879),(1599,2576128490155799620174094440783916),(1600,563006585048571945),(1601,1040457421293019305),(1602,15089819494550180372486),(1603,69827377405981),(1604,9150548947438494974097),(1606,4612100380382988746797),(1607,16040902799),(1608,391843957598208007),(1610,68726724984861),(1611,9150611950002508628028),(1613,14295670962),(1614,688320656035441644330211852306),(1616,69826371084375),(1617,69827377856572),(1620,563007134804705316),(1622,77078245480485827631570966),(1623,51682751012893),(1624,6308864032),(1625,1044935730676441223),(1627,1116979029250982008),(1631,8412679160296561352741),(1632,2150158272886700134584118252052486),(1634,69825163092048),(1635,16616688734915021052845882554951286790),(1637,262470492037476332790507159556),(1639,3726494533608876089364),(1640,77380661434355422500454590),(1642,118211661512887),(1644,572024230133956687),(1645,8560329705974398263431),(1647,14610298740171107565634),(1650,139100503318685),(1652,17613609726801645310645872814238875652),(1654,9076870068535266394151),(1655,1071983720276615337),(1656,118210252169382),(1658,69827377684542),(1659,68726724976693),(1660,20771378196846996932004104412875571244),(1661,963883583378350217),(1663,69827377815646),(1664,60480119504941),(1665,123314492361827133067640877),(1669,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c25184cf07c9 0x45435e819b188e 0x311a1f2c5150cee 0xbec36d446f88de) (w 0x169634883990676 0x86230bcbf90a79 0x1af6295864b8dfe 0x17e2368c06d02b9)) (q (w 0x17e62558c690bb2 0x1fbe24184ff0abd 0xe7630f83eb0739 0x24321f5c4811691) (w 0xa9c1ac483d9742 0x6221accd0b1352 0x22c5fe80eb0516 0x69c4ad876905a2))) (q (q (w 0x12ac10486a50252 0x342c4d48a5b06b2 0x1e0c3cf861d018a 0x13bc2b284810ede) (w 0x12c178408b8ac6 0x22c094c4a90956 0x120437f883d0432 0x1fec2b1856509de)) (q (w 0x14f4443408b8d7a 0x254090886f026a 0x1f7c46281150336 0x133c00b86b70ffe) (w 0xdf4092848714b6 0xb643518b110956 0x13a43258ba108a2 0x1adc63485630aca)))) (q (q (q (w 0x36c28f808b002e 0x32c2045c0db0d7a 0x22e06d808b0d7a 0x22c0c4c4cf08c9) (w 0x31447d88868117 0x13bc1f58128834f 0x57c4ca42d98fde 0x135c58884df06fa)) (q (w 0x12942af84810252 0xd662558125107a 0x69c1ac84e905b1 0x20f40e08677103e) (w 0x192c26787ef0dfe 0x1af404580db0a3e 0x1a1c4b6408b81b6 0x4540cd811f012a))) (q (q (w 0x5042fe846e823f 0x1b34243881f0c8a 0x221c08f8ac50fbe 0x484462886f026a) (w 0x1adc3ff81a70a2a 0x86428f84cf002e 0x14ac06d86ff0116 0x62406d86ff0432)) (q (w 0x22c19f894e8117 0x229c4b340db802e 0x35c1a3801701b6 0x2c44602408b8116) (w 0x20440e0883081b7 0x267a08fc57503aa 0x240c41884ef06ee 0x212447c883d1022))))) (q (q (q (q (w 0x13a465885d90aea 0x22c1f2811f0ac6 0x13bc178413585d2 0x267c41e881108ba) (w 0x4d442d88490b2a 0x32c400b82e90a6a 0x15942ba856309d2 0x212c04583e5023e)) (q (w 0x294a08fc08b04aa 0x2c4a09ac1850306 0x60e2b2856309de 0x136a08fc64b023d) (w 0x7741b7898f1696 0x3e44c1895f14a6 0x2cac0c1879f0bf2 0x32c422882e91742))) (q (q (w 0x6263fd8511030b 0x2c4c3de861d1941 0x69e2af8ba10f3a 0x97c12b80a90465) (w 0xb8c04181cb01a6 0x257c3f288c303a2 0x69c2fc80f91306 0x10ec09a855f08fe)) (q (w 0x2fec18e87fb038a 0x62428882e90a6a 0x47c04583e50d6e 0x4d6267886e823f) (w 0x95400b811f129d 0x75444c411f8116 0x626045864b041e 0x4a20d3c38b0dd1)))) (q (q (q (w 0x72e6588ba11656 0x1ffc0eec727100d 0x11444b388fb0396 0x1c9c47d88268397) (w 0x27fc3f3420f903e 0x2b3c10182231a16 0x71410781410732 0x23ec0ee420f8382)) (q (w 0x72c4b3820f0ffe 0x6241f2808b002e 0x312c3ef411f823e 0x207c0a08c4a8313) (w 0x72e26788870fbe 0x55611280e902a9 0x21bc2ba81850c95 0x2fec3fd86b7103e))) (q (q (w 0x616267808b04aa 0x1cc41be827b01b5 0x1fbc46782e30766 0x754463881f0fbe) (w 0x6140e081c5099e 0x207a06dc7fb0116 0x26c3db418597f6 0x66c0cb810d02fe)) (q (w 0x144408a84cf0a06 0x1454288410d8876 0x36c5fd810d02ff 0x7b423540db8116) (w 0x1edc11083c504ae 0xb8c60481190212 0x133c24387df00fe 0x15940eec4cf110e)))))) (q (q (q (q (q (w 0x47e06d811f0116 0x46408489ff0fb9 0x10ec0e58399029a 0x5c0e081c512ce) (w 0x1f7c04886868397 0x133c0c4819b110e 0x4340e18511022a 0x47c086c1cb02fe)) (q (w 0x8f206dc08b01b6 0x47e2eb807f05c6 0x22c00b8255129d 0x21ba0bfc0db068a) (w 0x23ec094418984aa 0x1ffc27781d5119e 0x120426788c7110e 0x32c40bf808b07ca))) (q (q (w 0x15940ee85630aca 0x6220bfc17f0116 0x4341a28189899e 0x36e04580db02fe) (w 0x2f0a086c12b0661 0x754045417f8dfe 0xfa4253878a8397 0x14ac0e5821883bb)) (q (w 0x1e6c3ae40db81b6 0x8ce2678840841f 0x1f7a12ac4cf15c5 0x133c0c2811f13da) (w 0x60406d808b04aa 0x8620c2c0db0466 0x6160e581850a56 0x36a0e5c23301b5)))) (q (q (q (w 0x47c40f423384aa 0x47e0e081c50fbe 0x57411e815504b9 0x1844050807f05c6) (w 0x1aac0cd8197188e 0x47c3ff8515022a 0x15b43c38285099e 0x22c25281cb0466)) (q (w 0x47e0c280db0b7a 0x55636183910a6d 0x10041e283a50439 0x15b423a8285099e) (w 0x72c1198cef1906 0x22c06d85bd023e 0x2ff4467408b894a 0x47e1c88a1a81b7))) (q (q (w 0x61611186910855 0x1db20e5c0d90e0d 0x22c46542338e22 0x9564d18742847b) (w 0x18c211ec4d10479 0x138c28c428588ea 0x66c0ca844b05b3 0x132c472433181aa)) (q (w 0x241c4784359918e 0xdde25a89a486df 0x17c42f785c90b45 0xf961028ce88723) (w 0x2320b0c16106b9 0x1734320408d8892 0x13c05e43eb8bfe 0x5640dd81b708f6))))) (q (q (q (q (w 0x4063288100817b 0x10ae32c865f151d 0x1126327865b0ac1 0x11be438801710e5) (w 0x1f02253c64f11cd 0x314a25ac08b002e 0x1ba226bcbbf002e 0x331a26fc52f0c46)) (q (w 0x258228ac6070bfe 0x9cc17245378732 0xdc427045f984de 0x107e149841e89c3) (w 0x124417e814b01dd 0x222c00b88888c8b 0x19662e9858e8c97 0x196e2d4861b14e1))) (q (q (w 0x8a429e82c30481 0x1a7c262453d84da 0x13162808b6f0d8a 0x96c60080791191) (w 0x39a33bc4670446 0x11ba073c5490a86 0x17aa343c8730116 0x17ae17480f701fe)) (q (w 0x126a355c0f70fa9 0x132c3db46bd81ee 0x1c9e26787b68e23 0x159a3a1c4d30f6d) (w 0x130a0d2c55f034a 0x133c3e044038806 0x1db6635832a8ebb 0x2eda119c23305a9)))) (q (q (q (w 0x2eec1f842d58702 0x1dbe27c804687e3 0x1b023c1c4ed17ad 0x19e45c947878c0a) (w 0x16dc3e6478b85ea 0xf241e685bd0b8a 0x16c415f86328f37 0x171c062479d8b6e)) (q (w 0xedc2bd83bc818b 0x172c2b08b7e8f3f 0x19f45bf47bd8b7a 0x15823eac5cb0f7a) (w 0x1d722efc5df0ce2 0x134c45a85d10002 0x109c2168711177e 0x10b421981990866))) (q (q (w 0x77c0f147dd884e 0x1dd20efca3b06e2 0xcb46168125059e 0x1f2c17483451922) (w 0x17143cd814f0406 0x177c22488b5040e 0xf1c1df83cd16fe 0x1f743d981990792)) (q (w 0x1c9c26b8bbf0f82 0x10b421384330e22 0x81c34087bc829f 0x2efc1e383cd116a) (w 0x10cc38884d70f82 0x15c4269842d084e 0x1ecc1808199029e 0x109c21987270fba))))))) (q (q (q (q (q (q (w 0x178c103414f885a 0x1c445df814f0b7a 0x109c21684330332 0x1c9c3e087dd0f66) (w 0x1f540c3875c829f 0xf341e3814f0f9e 0x22d43888bbf096a 0x10b421981990e86)) (q (w 0x1c9c3e041e3884e 0x10b43888bbf0002 0x2292103c433084e 0x10b421982070e86) (w 0x1e2c3ce4207884e 0x1f342ef868517b2 0x17342e388a516fe 0x1ecc10385bd0ba2))) (q (q (w 0x6640a787cf03c6 0xf241e38433079a 0x53e1e58427085a 0xdb41ba835f0e69) (w 0x17a20ccc50709ea 0x78e2dd85b10446 0x2a42103c67f0841 0xb3e17a8abd00b6)) (q (w 0x278c66c819914f1 0x1f220ccc5ff0d3a 0x1f221b6c07700da 0x24d21dfc07100f2) (w 0x86446f406f80de 0x5c27c8914878f 0xf2e33c8a868793 0x3321e6c20d143d)))) (q (q (q (w 0x29e2210c0d508e2 0x1e3c1ea442d8c92 0x1d5417d82788867 0x104e2098bd88893) (w 0x144c2868421001d 0x5d63598174896b 0x88c36182fb09e5 0x38c074819489eb)) (q (w 0x138e271817a8a0f 0x1b222efc36b07c9 0xcaa1bac3750c0e 0x1c141db46818f52) (w 0x1c9e2808c308e23 0x1966338856d0cb1 0x1d0e13f827d061d 0x11ba3aec90f1239))) (q (q (w 0x11be43f84d1099a 0x12fc29e8a690481 0x54c0a587ce8f17 0x2ff413e8c248f1f) (w 0x28e443a427d8c06 0x1ea63388c1a8f37 0x3ba3d9c16d0329 0x2e3c5ef40ef85fe)) (q (w 0x1d76345875c8f7b 0x1f2e37f868b122d 0x130a3aec6ff0eb9 0x1a1a3eac66b0666) (w 0x1adc237887d0996 0x1f76265887288df 0x1a4c17e814b0679 0x29d431b855e8297))))) (q (q (q (q (w 0x1abe3578bda8c6f 0x12de25b84bd0df9 0xf8a25ec2c30c65 0x1452019c03308a6) (w 0x1b1436486470f7a 0xba42e28a5301e6 0x1142229c373068a 0x4ec3e044518a56)) (q (w 0x122c0374515828a 0x10042398bd080df 0x1a441fc871e88e7 0x1a441ff871e8f7b) (w 0x1f9624789e48e3f 0x1ad635a842f0c65 0x1f9e33e8a0108d5 0x16123f7c1451541))) (q (q (w 0x2ab22c2c2f50fce 0x2be40a747e78fce 0x1df42c287e701c6 0x21622c2c67d05ea) (w 0x200a3bec857002e 0x234443988eb1466 0x233451987fe8fcf 0x1194465483d917e)) (q (w 0x2444519880c88cb 0x21ca424c8db10fa 0x212e438887d0002 0x216e46d801711d1) (w 0x15ea222c4f10889 0xcdc12e84f185f6 0x177433b808510d6 0x83c164485d8446)))) (q (q (q (w 0x10a42a8420f87e6 0x42c3e04551884a 0x44c08e85031276 0x1ac4115489d833a) (w 0x4fc36848a58cc2 0xc5417c814e8da3 0x2326188867d03f6 0xb2619582c90659)) (q (w 0x239e48f82af14e9 0x1c820dec16d0379 0x19bc3a047218b8a 0x142e37f850a8cdf) (w 0x43a046c28d0119 0x9bc39d410f8cfe 0x5460a88536851b 0x83a29bc3430e7d))) (q (q (w 0x5042d2420f809a 0x78e34881e28b4b 0x120ccc5cb0331 0x1fec2f540058686) (w 0x9565c082548bd7 0x35406782b7017d 0x24042e088f68e77 0x1d062e888648e7f)) (q (w 0x209a478c5c51201 0x5cc08f48f78b8a 0x2dac15641738d66 0x53a156c4990936) (w 0x6a4326400f801e 0xa1c4e641a98476 0x234a11dc3711946 0x2e1411f464d802e)))))) (q (q (q (q (q (w 0x23e60e287de8d67 0x241e2ea83db0b1d 0xcaa19fc33f0b0d 0xc421a7c34f069a) (w 0x25c037490d822e 0x5c04588d480df 0x118e23188ae922f 0x29d2220c4410f0d)) (q (w 0x8ea22fc46108be 0x14b42b2423b868a 0xeca230c4870386 0x18145b1478785b6) (w 0x1b14360834f0516 0x21940458856869f 0xa9c15785a6915f 0x5be2a3816e8b4f))) (q (q (w 0x1e720eec1dd0959 0x1e2c67d45478802 0x1c5436184750472 0x19a417d892d1162) (w 0x13d211cc223060a 0x15d44174305843a 0x16f418288971282 0x2144788ae5122a)) (q (w 0x24440008741119a 0x242c12f43058e0a 0x41408986f910fe 0x42de8a1101e2) (w 0x13d644b80f11222 0x96c3ba82031859 0x257c04281d10086 0x16f445b88cd0b96)))) (q (q (q (w 0xba448883450002 0x1c544e58ae48d87 0x225c27a86c310fe 0x13d607889110002) (w 0x3004659828f0839 0x9d618e87c304ea 0xd420ec67711e1 0x20ca01ac5bd04ea)) (q (w 0xd409dc13b05fa 0xc14488800109ea 0x10762de841c806b 0x7b413a84670e7d) (w 0x9d62de841d03d6 0x16f413a882911e1 0x1cb4242882e84eb 0x225c01a88cd08b2))) (q (q (w 0x2444000830504ea 0x1ec4488800115ca 0x1d0424a84a5006a 0xd63cb89110002) (w 0xb0c200805d1381 0x2d65348475016a 0x2f64212800b0e95 0x190a13ac56d0f3a)) (q (w 0x133c4664305888e 0x27344b9895e8803 0x132c475441d868a 0x111e20088dd006a) (w 0x24ca233c2f51361 0x50c52044f58712 0x111e22388cc8d87 0x239a0aac22302a9))))) (q (q (q (q (w 0x70c2b346f98a56 0xa24321472d890e 0x132c43742898abe 0x1d06265884a8e7f) (w 0x1734437894f092a 0x11bc43745cd839e 0x1d8c57e446f90fe 0x1dd61e78a7e8ec7)) (q (w 0x212a3cbc73f10e5 0x13e44a7473f8e7e 0x188410485a28f87 0x17fc3c18b128413) (w 0x188634e879a8b47 0x14623cdc4570329 0x314245bc425085e 0x8b43e748e783d6))) (q (q (w 0xea40e787408f9f 0x21bc0e7887d046a 0x29f43d64741826a 0x33bc31048f18a56) (w 0x13e41be86e50c36 0x131c0a48871066e 0x88c34e88f110e6 0x11bc4408741109a)) (q (w 0x188642e886e88df 0x20a42eb81ed0ced 0xb7412b46778bae 0x1e457546e58446) (w 0x2baa372c6210dca 0x1b9631086e503d6 0x1f4c31784c10df9 0x199433482fb04f2)))) (q (q (q (w 0x1a4437283a509e6 0x1306310822308de 0x177441488e715d5 0x88c23786210982) (w 0x9e44f587188983 0xea4267884a89e7 0x21bc26081cf10fa 0x130c2d686fc8c43)) (q (w 0x16b430a80e68b5b 0x25b4332865703f2 0x1a444198cd51036 0x173443a856d08de) (w 0x18840a484c1109a 0x206c17e87ce81cf 0x39c3c7846f1066 0x39e237839b0c42))) (q (q (w 0x13f42af843f0d81 0x253c41c8000887f 0x1e5c0e7887d01ce 0xe04177835c81cf) (w 0xea439f42ef8d4a 0x4d609a81cf10fa 0xd7624085290abd 0x129434387c310fd)) (q (w 0x21c21d4c1cf10fa 0xea4267815d146a 0x1162237c135010a 0x212c24d8ad501e2) (w 0x1294343813510e2 0x133c1d481cf10fa 0x205c09ac46f0e56 0x21ba0e7c86f0a5a)))))))) (q (q (q (q (q (q (q (w 0x2fec4344135826a 0x73c09a881701ce 0x1aba073c86f0fba 0xa041194135885e) (w 0x1620e7c63f0c86 0x31f4657405988ee 0x41c3e442339046 0x6d405480931912)) (q (w 0xec41c980d301aa 0x28d418a41b58afe 0x2040da86db05ee 0x125434a86791182) (w 0x7143f1855f08fe 0x2382140c4fb0ac6 0x26bc18881fb008e 0x125434a8a351912))) (q (q (w 0x1f8c4118281088e 0x13ec2b181c50382 0xd1c42c42819006 0x1b6c17b81748753) (w 0xc440fa89ae82eb 0x5d41c98a351912 0x133c4688695033a 0x6540b686da88df)) (q (w 0x1f643b7844688ef 0x232436d89ff11c2 0x133c08b800b11a2 0x7d41c944c19336) (w 0xa02260c90d0982 0x135a2e6c1bf0a42 0x33404c848908de 0xec41c981b50e0a)))) (q (q (q (w 0x13ec05485cd0742 0x44c08388030f92 0x1a5426089af1912 0x20426788d11336) (w 0x29a0dac57f033a 0x334226848d08da 0x29e054806d01a6 0x11b617c81071899)) (q (w 0xb04069844d0145 0x1aca16dc26d05b6 0x272c073444d840a 0xe4c0fb831088df) (w 0x135e27d88dc8983 0x2a3a2e6c08b0c99 0xe4c0de461585fe 0x872310c6a705c2))) (q (q (w 0x8761118c790cee 0x53a26ec4dd14b5 0x41c0a7463f8272 0xd446e464d862a) (w 0x150c09a467791d6 0x1a1e2958bec826b 0x8ec48f843f18fd 0x2d2c15846af8d3a)) (q (w 0xe1c4b886290422 0x18a61b58b6c8423 0x166c19682a70425 0x18fa109c2e9068a) (w 0xc440f787b10a06 0xe7c4f583668a07 0x2c0c18846b384f2 0xc8a372cb7912ae))))) (q (q (q (q (w 0xbf40a74323810a 0x1c8639080008e33 0x1c141dc829100e9 0x53c05b81bf0a9e) (w 0x11ec0db4075884a 0x17740aa447b8376 0x278c29986368e57 0x2f14073463789f2)) (q (w 0xe0c1c587348e7f 0x7d60fa890c8707 0x1d0627c85011001 0x23823b7c91711c5) (w 0x1c0431945cd8b9a 0x1344266864a8f1f 0x1f0e38087a88f2f 0x22642e9856d0cb5))) (q (q (w 0x196e3cb88970f86 0x196e32d84cd1115 0x1fa2061c0030185 0x2fc43c546198c32) (w 0x174c11c821c8f17 0x34269874a843b 0x1ad433684cd0926 0x1094217861904de)) (q (w 0x16143428aa90f1e 0x16a410e84d10e02 0x174c3d487030ada 0x2c2a3400d8ce2) (w 0x158414b81fd084a 0x19c4342870f0cb2 0x57211cc5d30ada 0x9b453485b70666)))) (q (q (q (w 0xf7c01b802d0c32 0x16a42c286710d0a 0x1c0438185d30ada 0x18ca016c21d0f52) (w 0x1d2c45484250a7a 0x16142698239005a 0x16a410e84d10e02 0x174c3d487030ada)) (q (w 0x1f52016c00d0ce2 0x1e2c2db879d08f2 0x1c0410e800d005a 0x15b434285a90f52) (w 0x261a006c65b0ba6 0xb6454814f05fa 0x22c443584bf0005 0xe2ed86530cae))) (q (q (w 0x19a445884bf0185 0x1e143778339006f 0x176c34c82230d0a 0xce401b83368187) (w 0xde2ed82230d0a 0x21ac0aac15902a9 0xb0c53488b10cd2 0xc01b85db0186)) (q (w 0x176c0aa400389a6 0x176c11180030482 0x5c40140038ef6 0xe6c45540379002) (w 0x5c5b386768187 0x7644608949092a 0x53a0aac8ef1186 0x340aa421d845a)))))) (q (q (q (q (q (w 0x11041ea400d899a 0x134c006415594fe 0x1932001c003111a 0xbd433987ef086e) (w 0xe3bd800301ce 0x382006c4e30329 0x49416442398096 0x5c58c80348593)) (q (w 0xb6616c81948667 0x2e321eac5230955 0x1c08143df8bfe 0x110651d8cf8886f) (w 0x1f140e3863b1989 0x291434e8a390d82 0x71e4a484f90e36 0x19dc0e386951339))) (q (q (w 0x71e4a484950cde 0xcac19480490bd5 0x13340e3449385d2 0x12fe0a3814e838f) (w 0xc7444183710bbd 0x19dc00b899c8a7b 0x133434a8949092a 0x207c25e8baa8a8f)) (q (w 0x1d2c49084750aa2 0x1c040058a4504ea 0x174c60c87a9107e 0xc7434286710ada) (w 0x1adc26681c70006 0x71e27c82f28007 0x158c0e1863d0fbd 0x1c0460f881f0a5a)))) (q (q (q (w 0xc46181c7148a 0x13444a4899d09f2 0xe2a3869509a6 0x9d607b80ff0a79) (w 0x8ba23acc4d01cd 0x18b437a85bb0576 0x33c14880a2845f 0x4c00740a381a6)) (q (w 0x15244e1400f802a 0x2d42d940138c5a 0x145c00740158b6e 0x140440140b58a1e) (w 0xc2c24b86c88577 0x10b62ff842d1406 0x125e27c84cf10ad 0x143e00b8a4d0069))) (q (q (w 0x2d122a3c4e90da5 0x18243d145858c3a 0x3e4648870d198e 0x294c364869f01e6) (w 0xba41b98c8d0d8a 0x324429f45a986ba 0x15842fe84391722 0x172c2b6867d0b12)) (q (w 0x1c8422d80f501f6 0x126407383cf0666 0x401a85bd067e 0x218c06b88590efa) (w 0x3d627d8495111a 0x3d407dc4cb10a9 0xcfe28f885681eb 0x3ec3be40f581ea))))) (q (q (q (q (w 0x68c2cd4561982a 0x68e2af8567034a 0x174e07d84ab10b1 0x117461485c1062d) (w 0x12a42af80251526 0x13e40008c710666 0x214409984cf10ae 0x21942e985d910be)) (q (w 0x216444688630ac2 0x3d43fa886701f6 0xb9c64d885688bb 0x35c2cd80e70656) (w 0xbc2254c88d10c6 0x12a400089f50b2e 0x24c419784ad009a 0x1fd42b0886510be))) (q (q (w 0x14a4446886301ae 0x15dc15642f18a46 0x1902156c9f50d82 0x1d8427e860d1712) (w 0x165c2cf877f0ece 0xcb4153820f071e 0xbc432486a1095a 0x219422e85290a46)) (q (w 0x214406b885f0ac2 0x219c07d8859090a 0xd3a107c0f50fea 0x2da4153832d05d2) (w 0x214436286c10516 0x10c2197c85f01ae 0x16743a4434f9706 0x121424b832e8863)))) (q (q (q (w 0x1174294852305e2 0x158443280fb10b2 0x83c43380f50fea 0xbc624b8864841f) (w 0x9e40cd809b00e9 0x10e414e851903b6 0x4346468cdf0eca 0x9452f86490d42)) (q (w 0x31c419982ad01e2 0x133c42b84f90002 0x5bc0dd83a702d6 0x14a4291820f024a) (w 0x217c428845d0a42 0x218c06b856110ca 0x121440a83a1111a 0x1fd443380fb10b2))) (q (q (w 0x1df203ac85501ea 0x2cc404dc8590116 0xd6a07ac88d10c6 0x151c2fe861108b6) (w 0x2234431854303b6 0x2fcc30d809b0dfe 0x2234431850b02c6 0x2154178839b0d1a)) (q (w 0x153c20d409b909e 0x14842b181c1102a 0x5042d2877083b7 0x7040e288150fae) (w 0x215a107c68d0736 0x7c07384cf0b0e 0x158c296881510aa 0x58c43280d7041e))))))) (q (q (q (q (q (q (w 0x83e57c80e6803f 0x20cc3628ae906e6 0x7c32886650d36 0x12aa00fc16310ca) (w 0xb9c18580f90886 0x2194073883306e6 0x70407a8ad70282 0x14840ed85630aa6)) (q (w 0x26c42780d7003e 0x64a00fc0fb10b2 0x20cc0ae809f05fa 0x5045f284aa8137) (w 0x1194078809b024a 0x216442780010666 0x7c3fa888d10c6 0x6a00fc33f01f6))) (q (q (w 0x153c058401b8a9e 0x219c03a801e8137 0x117c2228734803f 0x10fc145838b033e) (w 0x247c36285630abe 0x22e427c869d13c6 0xc6c07340758a66 0x215c000885881af)) (q (w 0x44e08980e681eb 0x190a0c9c2f901cd 0x235a0cfc62516e6 0x1dba0edc9090116) (w 0xdf41d889a91316 0x2d6c3f042ad894a 0x20d415682f193fe 0xab644e85031002)))) (q (q (q (w 0x14ac4a088210aea 0xd141a380e7115e 0x5c34a84a50d6e 0x1a5400b82ac85f3) (w 0x2352156c4a50a56 0x74443685b90422 0x2aac1748a5312be 0xf14091888902fa)) (q (w 0x2002091c0f101ce 0x76c09180b905e2 0x22c29580170d6e 0x129434a85988247) (w 0x177415942f18a56 0xe644d488890ede 0xab4178812306fa 0x1294045852b002e))) (q (q (w 0xab62e288fa8247 0x2504325872b11aa 0x5c04281231042 0x48e252808b0a56) (w 0xac2143c28717f9 0x7a407342b192e2 0xbc656e80e683d3 0x39a189c31301cd)) (q (w 0xc54073431b9236 0x46e08d80e6862b 0x39a188c31101cd 0x41c073411d823a) (w 0x45e08b80e6820f 0x39a197c67301cd 0x19fc073433f8cf2 0xe2e33e80e686b7))))) (q (q (q (q (w 0x39a0f7c1ef01cd 0xbdc07342f585ea 0x7c60f880e685ef 0x39a0fbc1f701cd) (w 0xc040fe41fb83f6 0x806180820083fb 0x39a1e2c9ad01cd 0x27e4073441b93de)) (q (w 0x110e55e80e6887f 0x39a014c02901cd 0x298c07344458ffa 0x117e45e80e688bb) (w 0x39a232cba901cd 0x26d40734497976a 0x151e4cb80e68953 0x39a2b0c95701cd))) (q (q (w 0x30dc073457795fe 0x166636f80e68b2f 0x39a2cec8a701cd 0x31b4073459f906a) (w 0x170658280e68b73 0x39a162c2c501cd 0x312407345d399ca 0x11e02380e68bb7)) (q (w 0x39a0e4c1c901cd 0xa94073410b8216 0xc9619280e6854b 0x39a2efc94301cd) (w 0x2a0407343d787ae 0x48609080e68bd7 0x39a13bc30104ed 0x1e3407343e787ce)))) (q (q (q (w 0x183631380e68c13 0x202230cc7d901cd 0x59407346278602 0x18b664d80e682cb) (w 0x39a319c75301cd 0x81c0734185830a 0xf2e1e580e6840f 0x4ba087c10f01cd)) (q (w 0xb3c073412f8602 0x18ee1808848859f 0x39a180c3010fcd 0x119c073463d9192) (w 0x192648680e688cf 0x39a281c50301cd 0x6d407342818502 0x5d60ba80e6836b))) (q (q (w 0x39a260c4c101cd 0x193407341f583ea 0x11b623680e68c9b 0x39a191c32301cd) (w 0x2ae407346598dca 0xf4e1e9849c81cf 0x127646d800311a9 0x257c09381d70a79)) (q (w 0x196e2cd89d514a6 0x1fca337c56d120d 0x191c2e5825510c2 0x1ba431286230dce) (w 0xbce17988e08ce3 0x3364591835f0881 0xd7e423869d0bfe 0xe0e2a085390705)))))) (q (q (q (q (q (w 0x16e21afc5cb06bd 0xa7c1dd44418b32 0xdfc1c28768853f 0x243898733026e) (w 0x4de08881b88013 0x6e62868513001d 0x172c42c81f111c1 0x17cc2d441f18ba2)) (q (w 0xc7444185010d8a 0x208a1ddc373068a 0x238a286c821002e 0x19b229cc49d002e) (w 0x308a2a0c6b105ee 0x17fc2bb831109d2 0x3a402d814e8aef 0xbd418d8339023a))) (q (q (w 0x22d22d4c68d064a 0x16a408e88e90c8a 0x23fc02d85bf030e 0xbd40c2831b0672) (w 0x342a02dc68d064a 0x15dc47a411d8a56 0x6160898863164e 0x59446f89411111)) (q (w 0x1f8417183b303aa 0x117a0b2c8d108c2 0x1c0c2f1841b0c66 0x39401585728637) (w 0x534107814f01c6 0xcfc17a85470b82 0x237c17c81228057 0xac444857503aa)))) (q (q (q (w 0xc6c46d81651042 0x2b24644402b91a2 0x396468896b01c7 0x28a071c0e311a1) (w 0x5d42a88c530912 0x80c126837d037e 0x24ec1fc80a9159a 0x5f407181170b3e)) (q (w 0x208436c808101ca 0x236c17c80c511aa 0x28e015885711a2 0x17f427483cb0da9) (w 0x2d6c5fa855f12d6 0x28c3f08aa3090e 0xcfc38188db0ba2 0x28e265802b10ae))) (q (q (w 0xef41db84451531 0x132c01580a30afe 0xc38840a39042 0x247c53a837d066a) (w 0x14ac05186d911ba 0x132c46840a39282 0x9c52140a38146 0x17fc58083df16de)) (q (w 0xdcc1a482a081c7 0xd600b803481cb 0x9bc3f5854516a5 0x9bc006819a8247) (w 0x30e37f80c2801b 0x4b6105812d0659 0xd8c261814317c5 0x174074814e829b))))) (q (q (q (q (w 0x109a0b2c41902ba 0x2820bac111020a 0x26dc22142f98062 0xc9626788c08637) (w 0xdb2162c2c5136d 0x2c0219ac3150326 0x23ac2ff85770576 0x7c41de88e10dfe)) (q (w 0x7440f4857b03ee 0xe544ce839f0622 0x14041b982a083e3 0x230219cc99d068a) (w 0x57439687e30102 0x340cd850709d2 0x1bfc47583391006 0x7442bd8295077a))) (q (q (w 0xe844118395073e 0xc94468433983e2 0x27544af827506db 0x26741a288e50542) (w 0x14f45b6439590b2 0x27542cd812707ca 0x239442c839503ae 0x26741a288231146)) (q (w 0x1fc39687e2872b 0xd144ea820304ae 0xdf41ca82dd133a 0xe84411839f04f6) (w 0xe5427c836c872b 0x8ba19cc33903e2 0x238c05a80111376 0xa4425d8b15001a)))) (q (q (q (w 0x21641de864f0ca6 0x1bfc39c87a70d52 0xc7419c88eb03aa 0xd141d0839f06fa) (w 0x32fa117c99d03e2 0x257c0ea82918f4e 0xba446880fd0602 0xce6401899d068a)) (q (w 0xe7c0f8822f064a 0x75462d88ea83e3 0xa44186422f933a 0x8bc529837311d6) (w 0x45417483451006 0x3c44ce839f0236 0x243c475422f83e2 0x239442c8cbf0cb6))) (q (q (w 0x257c1d0882306fa 0xefc12b4291868a 0x2754101829105ba 0xce44af810503a2) (w 0x3c41cf837d068a 0xa464ce822f03e2 0xa440898a0f1005 0x7c4078822f11a2)) (q (w 0xaac15789d483e3 0x14ec411422f868a 0x13e4180872d0e4a 0xd1417488eb092a) (w 0x1dcc26788d1133a 0x2fd42fe85ff11c2 0x2382148c8c111d6 0x121c148846f179e))))))))) (q (q (q (q (q (q (q (q (w 0xb8c16e87150fc6 0x23ac0f883b3058e 0x1352148c8ed03aa 0x93c3f142af8d2a) (w 0x26bc415872d0406 0x1c943d88459024a 0xc8c26788d109f2 0x172c46088e1010a)) (q (w 0x75447582910b7a 0x756476899d0d2a 0x4bc3538a8f0e75 0x16343f186eb0cae) (w 0x17f424383b704ee 0x101430d86410c86 0xfd42d983f90812 0x1a242ea856d0826))) (q (q (w 0x20ac101820d11c6 0x7c418e815d024a 0xb1c42c899d0ba2 0x16dc2fe8406825f) (w 0x2fd434485d50ada 0x1f8c10188e303a2 0x20412286b9048e 0x1744392812f00c6)) (q (w 0x1adc42c83470602 0xb1c4ce849505d2 0xecc0ea88ed1182 0x190a097c8ed03e2) (w 0x93e2e882cb045e 0x4be470812f06d9 0x191c27c879302a9 0x15f45bd8b010ed2)))) (q (q (q (w 0x333c2ff844d0e6e 0x1744270812f03b2 0x75442c834711ca 0xa7a097c2e9133a) (w 0xc0c4754155824a 0x4be47681f1025e 0x17418a82f70fa5 0x17631e838b0ada)) (q (w 0x238402385770575 0x8340ae88e300ba 0x91c11f80630406 0xb1c0e8828f11d6) (w 0xedc1d983110dfe 0xd1c0f880f100bb 0x2164476812f0ba2 0x17213bc99d03aa))) (q (q (w 0x21642e8834703e2 0x283c468405d933a 0x174089811b1006 0x754476812f04ee) (w 0x4be0c9831480bb 0x13ec18d8a3711d9 0x1720eac32511a2 0x7040ea888b178e)) (q (w 0x13ec26a81b51046 0x322408981171006 0x267419288d10d2a 0x8cc0da84d483ab) (w 0x1b644ce88d10d2a 0x14cc27a41f19006 0x21644d7834704ef 0x44c188859703f6))))) (q (q (q (q (w 0xb14445805d03e2 0x267419281d5024a 0x574092876c83ab 0x7ec3e484d500e6) (w 0xbc417381930622 0xc941c586950226 0xc7a0f8c05d133a 0xea2148c80309f6)) (q (w 0xa4408981f10b2e 0x1f8c4ce832511a2 0x72414841f183aa 0x1f8c19288d105ea) (w 0x7c444541d583aa 0x1b6402e41d583aa 0xa6401d41f19116 0x32a01dc1f90b22))) (q (q (w 0x140451340cb8596 0x102c66f41f986e6 0x14cc45c42918aca 0xa7e2898bdc8533) (w 0xaee28f84cb0ef9 0x13e44f186350dc5 0x219434e84cb01ea 0xc431801f0576)) (q (w 0x57207ac51f10ae 0x192215dc06d028e 0x2a0c58642c583f6 0x190a0cfc61d033e) (w 0x1242cd43019582 0x113c16c404993aa 0x1c4216cc51d0066 0x3ec42c43038726)))) (q (q (q (w 0x14ac07a872081f7 0x223400f886301f6 0x7e42a851f10ae 0xc4207ac0ff07a5) (w 0xdfc49b40fb83de 0x160c1ff856e83df 0x146c24787e50986 0xa2219cc51d08aa)) (q (w 0xbfc622439593d6 0x8ae1cf822b114a 0xea61c3823b1365 0xefe3a084d7101d) (w 0xf4e46f801711d9 0x1f8216cc2d90335 0x291c0db43df863e 0x5c3f1440788f6))) (q (q (w 0x10bc28d440b8fc2 0x1744454413884a 0x200a20cc6d91326 0x13e428088d10e7e) (w 0xc6c4758117008e 0x1b6402e888b1326 0xc6e0ea88e1133a 0x75447085cb1339)) (q (w 0x7540e388e08837 0xc6e18d88ec838f 0xbce18d81d505e5 0x13a428085db1005) (w 0x71c468818903aa 0xdb20e3c2f30636 0x8ce18d86d90466 0x222c0e8838904a9)))))) (q (q (q (q (q (w 0x8cc40185d30bd6 0x106c18d87fb1046 0x71c47581d511c2 0x121c0da87e28467) (w 0x176c274855f1182 0x8cc0ea811307ae 0x210c00a88e285e7 0x222c33485e91826)) (q (w 0xc442ef801f0df6 0x18b426786d1066a 0x1f8c08d81890b3a 0x200c1408b5b11a2) (w 0x1b6434a823305e6 0x23840e388eb067e 0x5618d899d03aa 0x5463e81b51181))) (q (q (w 0xdb2119c31b0db2 0x121c0e2856709f6 0xbba119c2330fc6 0x2fd4300860306f6) (w 0x6d43bc87e305a6 0x57c1e888c11792 0x113427481950932 0x176c37d81d1068e)) (q (w 0x234444582e7003e 0x44c17883d70bd6 0x8cc40181210ba6 0x54292852f18fa) (w 0x1fec0e388eb067e 0x754470841b11ca 0x564ce831b0db2 0xc520afc25f003d)))) (q (q (q (w 0x11545bc41b5867e 0xc520e3c33f0ac2 0x17ea0eac6530cd2 0x8ce16386b70d2a) (w 0x97e023863d1185 0x1b403b814f020e 0xa063ff8501158a 0x16cc45b80110805)) (q (w 0x176c00680ed0406 0xa5449182430bd2 0x744263815903ee 0xe7c1d086f10dde) (w 0xef40ea83b30622 0x8cc34582810226 0xd1c03186b70d2a 0x5426582c7003e))) (q (q (w 0x7440ad831081db 0xd1c03180ed048e 0x18e00f85d1003e 0xa404387050c71) (w 0x221c0a484970736 0x221a076c6b70d2a 0x3b40a3805108ce 0x14600a80630996)) (q (w 0x1f8455185c311a5 0x3b6265801480c7 0x1d040768a35117d 0x6fa0acc1130236) (w 0x56e05480a70762 0x97a119c4c7117d 0x8cc27c815d028e 0x207c31b88ce8487))))) (q (q (q (q (w 0x3b40ac824284bf 0x1f7a028c01500a2 0x281c076c7ff13fa 0xa43c4808682b3) (w 0x138c0a188d90a96 0x19ac37d80b5032a 0xbc42f586090bb6 0x18640ac81130c1a)) (q (w 0x144223833f002a 0x66c30880a0810f 0x14842af84e90daa 0x51c0ae80530986) (w 0x7ec0fb8a07029e 0x17ac30483cb0cd6 0xcfc089860d05e2 0x144223808701da))) (q (q (w 0x2312029ca07002a 0x17f419c868f01b6 0x53c18986cf028e 0x45c08382f706c2) (w 0x104c2aa82c70d4e 0x15fc1db83bd01ae 0x21e24a833f1176 0x35e40f8a370ffd)) (q (w 0x64c0da40db919e 0x112c3a640ed820e 0x50c054815b005e 0x1b424a84e901b6) (w 0x3b4162814f0576 0x1442238053010e 0x160c36a402f802a 0xbdc1b283630626)))) (q (q (q (w 0x1a9c0db84b10972 0x29c054815b0762 0xb140a78147067e 0x13ec3ff415981da) (w 0xbc0ac80db02b7 0x540288447010e 0x2bd4326402f80a6 0xbd421f820f0df6)) (q (w 0xebc05582da810f 0x2ae005806d014e 0xc40acc2c104f1 0x53c01481f50c92) (w 0x1a9c1d980870156 0xcfc00a802f0c32 0x144223805301da 0xc40ac83b2805f))) (q (q (w 0x53c353802903ea 0xbc42f582bb05ee 0x54029802f0226 0x14422380ed067e) (w 0x14e2908bae805f 0x132c00a802f0465 0x111c19f8739002a 0x3a425f402f80a2)) (q (w 0xbdc358836702ba 0xe7c1d9871504a2 0x44c2f580fb03d2 0x51c07d814e80a3) (w 0x1f442b14087827a 0x3a61cf83b28157 0x57418881e904a2 0x16ac2b74087810e))))))) (q (q (q (q (q (q (w 0x1ac417b868b0a82 0x336c647806082b3 0x1bf40ac86670966 0x5da0acc6b10d16) (w 0x5620bbc54d0a86 0xbdc189824904a6 0xff41ff863082b3 0x1bf40ac86550986)) (q (w 0xbdc358836702ee 0xecc38a82d708de 0x19ac07341598d16 0x17c2f284c30716) (w 0x7a41e28257044a 0x1a541cf86f10762 0x51c03881590d16 0x21c08b8107029e))) (q (q (w 0x11602884cb008a 0x52028ca070acd 0x1ffa022c02f008a 0x97c45f405f91f2) (w 0xefc0898440810f 0xa92073c4e90e0a 0x51c62e41598226 0x51e07680fb029e)) (q (w 0x5640adc15b117d 0x62407384e90996 0x44c06d40e78d2a 0x29e17180a681b7) (w 0x36c053805f00a1 0x51c08b8113029e 0x14607380ed0996 0x1a543828575010d)))) (q (q (q (w 0x132c0c48051088e 0xbe00a802f008a 0x11626584cd1195 0x15ea00ac015005e) (w 0xbe1de83b705ee 0x4ba028c5eb0392 0x1584223405f820e 0xd2053c4e909f2)) (q (w 0xccc00a40db98e2 0x29e053855e81cf 0x13a40cd8927040d 0x148405388db0abe) (w 0xae438284870dfa 0x9e41d987870a8a 0x144382839f0226 0x19ac33285df0d6e))) (q (q (w 0x732053c38b062a 0x43c45a412f8a02 0x51e1d186d11912 0x1c1442d84cf0479) (w 0x56600a84a50afe 0x216c0908b5b1019 0x54489852b094a 0x1e7a0bbc1590fd6)) (q (w 0xc4431682f70e0a 0x1cc26a419b82ee 0xe8c45a819b02ba 0x21120dbc015094a) (w 0x173c00041c9827e 0x13520e6c7b50f82 0x73625281cd0392 0x73424a8cf5078d))))) (q (q (q (q (w 0x7d400a8193036e 0x7c1d9837d03ee 0x111c188873103d2 0x2d0c0e6862d0116) (w 0x7361888015003e 0x5425281890a05 0x1c1404584d483f7 0x73426083b7040f)) (q (w 0x7360fd8015094a 0x53a107c10f09a9 0x237a0e6c1cd0392 0xdf4405800119ea) (w 0x105c1d98b5517b2 0xe2c0ae8b43081a 0x17c09c820f088e 0x734008810f01da))) (q (q (w 0x177c1888015094a 0x192a008c1fb03aa 0x1c1400b83d30146 0xedc00a84a5099e) (w 0x5741db8141040e 0x440fa80290726 0xc0a008c015094a 0x3b6008817703ea)) (q (w 0x42c40681c50d0d 0x236c07681b70746 0x5dc0cd87eb088e 0x54008891302b2) (w 0x255431581be8023 0x18f402780a700be 0x2d0c0ae85f90716 0x5425283a3028e)))) (q (q (q (w 0x111c1d9828f03f6 0x441d083b70dfe 0x1404580405f8622 0x23d42ff801f164e) (w 0x15dc40640a7858a 0xb1447a8b27014e 0x7ec00f81d100be 0xedc37f84470622)) (q (w 0xc5202fc0110742 0x11a053c6510cca 0x2092076c8d3077e 0x16d41df8c31008e) (w 0x2082085c0ed0002 0x15dc1eb87b1082a 0x129402385cb09f2 0x31dc3da410f802a))) (q (q (w 0x116c0f480fb0456 0x42de81e715c6 0x7542ef810f11a6 0x111c31684750622) (w 0x5418a838b036a 0x40fd845a821f 0x5408780ed0216 0x6d4223862d08ea)) (q (w 0x30c2076c3150716 0x16c0c2410f89f2 0x16e47a8015006a 0x203402d84851129) (w 0x20b418a838b103a 0x16e23a801500be 0x1c0402f860b1129 0xbdc00a83110f3e)))))) (q (q (q (q (q (w 0x16e02d805f85ea 0xd4406810f1059 0x65427185da821f 0x11d431688da8273) (w 0x209202dc05b00be 0x128a02fc8050e4e 0x42c02384e90eea 0x7dc0f4845b00be)) (q (w 0x2aa023c6b703a2 0x207a02fc6b7077e 0x17c26787df185e 0x11c1cf82790f0e) (w 0xbdc00a86570cd6 0x1484188805b01da 0x54023839f0dfa 0x195c18880a70bbe))) (q (q (w 0x17e02d80ed0cd6 0x65449186a705f1 0x1bc42a984e50766 0xa5400640ab8f3e) (w 0x129405586fd073e 0xc4405385df002a 0x16c076819305ee 0x19644878bf2801b)) (q (w 0xe8400680468157 0x111c3358015073e 0x16c07686570156 0x17a023c5df0622) (w 0x195c0558447001a 0x362ef805b01da 0x5e44aa81251959 0x177c50b8193002a)))) (q (q (q (w 0xa3c17282b7014e 0xc4436d869503f6 0xecc02d80ed05ee 0x57202fc047001a) (w 0x1bec01481950362 0xf7425140ab83fe 0x53c0e484d50372 0xa3c02f80ab058a)) (q (w 0x7ec1d98a170a9e 0x129402386fd001a 0xc4405385df002a 0x64c33586570d2a) (w 0xeca006c05b01da 0x3b417b82790572 0xeca023c00d00b6 0x11e1888047051e))) (q (q (w 0x11c2bd86ef0779 0x16c07682f7001a 0x28c45f400d8622 0x253400a808b1112) (w 0xd4254800d078e 0x4ba023c447002a 0x134c40f87ff0382 0x43c4a5405b802a)) (q (w 0x30c202dc01500b6 0xf1c41888110792 0x11c006801500b6 0x62422e879e80b7) (w 0x1c14188810b06b6 0x11c35b805b0d2a 0xc5202fc015001a 0x1c1402f838b005e))))) (q (q (q (q (w 0x11c35b805b0d2a 0x282017c00d0622 0xc437d845718ca 0x166413785b9032a) (w 0x11e18880510f3e 0x53c4df869718a9 0x11c07d83e70e2a 0x11d417b846d065e)) (q (w 0xc4437d813880a3 0x5ec3cd85b880b7 0x134434b874b0852 0x14402d82c509a6) (w 0xcbc23a846d05ee 0x11c00681d50e0a 0x28c26a4051805e 0x12a409083c71112))) (q (q (w 0x11c0288703002e 0x3400a84a5005e 0x3423a8010805f 0x14ac4674047805e) (w 0x57409284ab00a3 0xbc00884d30052 0x157a014c015001a 0x1b4450384f900a2)) (q (w 0x134c4a48029029e 0x1e7c0088703088e 0xbc02382f70326 0x360068311002a) (w 0x1404364835d0989 0xa62e880008023 0x43a017c4cf1195 0x1c9c4b540478002)))) (q (q (q (w 0x11e0ce8113008e 0x146489872111bd 0x7202dc7250019 0x7661683b3058e) (w 0x8341a383a1063e 0x25ac44488210a02 0x46c023805b12f6 0x134c01e85c7002a)) (q (w 0x45c083814f059e 0x15ac22f405b801a 0x71c209874d17b6 0x111c37f85610d52) (w 0x165408d811300b6 0x222202dc01f001a 0x17e006811b0146 0xccc02f852b11f5))) (q (q (w 0x171c269805b00a2 0x1654006811b01e2 0x52028c01f002a 0x134c47a405b830e) (w 0x5404e805b0b7e 0x222202dc0510646 0xdd416780e30d8e 0x134c4bd819911be)) (q (w 0xefc22385bf0ad2 0x25ac46b802b11a6 0x8d4191814f00b6 0x45c25287fb00a2) (w 0x34083811b0226 0x25dc006402b802a 0x3c4199402b8056 0x3400a802b00a3)))))))) (q (q (q (q (q (q (q (w 0x232c42080008057 0x17e038801e80b7 0x1c600680f101cd 0x72050c2f50fdd) (w 0x2b3438282030742 0x208418f87e117aa 0x25ac2e88347008e 0x1cc0508889007a)) (q (w 0x5446a859f07f2 0x1d04015849d0d6e 0x55c08980710236 0xb8c1ef401d801a) (w 0x1d0400e801f1316 0x23542cf896b0226 0x3408d80710056 0x71c2b587aa803b))) (q (q (w 0x28c46f86ff0d52 0x222400e844708ca 0x167c01588d50142 0x25dc006811b00e2) (w 0x201a00ec00d00e2 0x7400188d50a1e 0x3c4089811b0056 0x21ea006c015001a)) (q (w 0xdf40aa40158006 0x126c0788925065a 0x221c17489a1041a 0x171c380800d04d2) (w 0x5427c871b003e 0x274c467401589a6 0x134c00a8003118a 0x35423880be802b)))) (q (q (q (w 0x1dc13682e1051a 0x1a5400a899c803b 0x5401a899c802b 0x325200ac9490d2a) (w 0x96c00f402b86e6 0x1c61a68bb6808f 0x72a050c60516b9 0x16c46040a38046)) (q (w 0x29e35487c680b7 0x2ae445808b0c95 0x14e2071c03503b5 0x16fc1ce40e78ede) (w 0x3ee32f87d481db 0x4a083c68b0269 0xd0c4bf40138d12 0x1de03b81368217))) (q (q (w 0x822087c6a90f95 0x171c06541138b8e 0x2e005801c8197 0x1d8a001c00303c5) (w 0x24425a401d8782 0x46e34485ac822f 0x12090c5cb1951 0x1fec004400583ae)) (q (w 0x4be16e801e8013 0x7a09ac2df003d 0xb5c00f413783d6 0x51e171801e8273) (w 0x7a0aac5d7003d 0x177400f41598bc2 0x5e6124801e82ef 0x7a03fc07f003d))))) (q (q (q (q (w 0x21400f40838106 0x1e603c801e810b 0x7a0bdc21b003d 0x89400f4185843e) (w 0x626111801e830f 0x7a0c9c1ed003d 0x1f400f419983e6 0x66e110801e80fb)) (q (w 0x7a0d8c259003d 0x97400f41b584ae 0x6de11a8230803f 0x17a20dcc23503f9) (w 0x8d42f341c5846a 0x162414b81b8838f 0x52c0a741b98b1e 0x4dc23541cb80f2))) (q (q (w 0x1bca0e6c04718f2 0x199408d41d58d26 0x46e66a881b1066 0x198433180590299) (w 0x1dc40df81bb0ca2 0x50c345854d02de 0x6641ed806a80b3 0x5360c48a9080d7)) (q (w 0x3420edc14701a9 0x23f2027c0d5009e 0xcdc19e837d0cd2 0x1a440c484ab024a) (w 0xb0c67840d1910e 0x6242b680210b66 0x7a609b81b483c7 0x54e0cd8153066d)))) (q (q (q (w 0x2d415c83ef1629 0x7ae50e891d0772 0x20ea077c17101dd 0x20cc1018665154e) (w 0x5c61cd868d1036 0x7b60a2819b1035 0x7320f9c54b0161 0x4e4100827905f6)) (q (w 0x62400f8047025e 0x6240e541cd82ee 0xcf4278801e8397 0x5ec13c41f5866e) (w 0x16041d282fb066e 0x5b44c4814e82f7 0x6ee0dd81bf02d6 0x5960b282ff0d65))) (q (q (w 0xb2c1f582ab13b9 0x2e049800a83ef 0x53c097807903d1 0x19a433582fd09e6) (w 0x5340f681890cae 0x9c012895e8127 0x9e3b08944804b 0x7a62ff81df19ee)) (q (w 0x257c525836b0009 0x7f61b582ea83f7 0x1f4c2d9817708e5 0x9cc31786650cd2) (w 0x5340f6818904da 0x24e1cd86890126 0x54a0fac1f5008d 0xd144e641ff8736)))))) (q (q (q (q (q (w 0x25409a829a8403 0x64c2c542078326 0x53a104c6750c26 0x33202fc05f00f2) (w 0x7c14a842114a2 0x1e603f813502be 0x33644480011115 0xb62107c27f0bed)) (q (w 0xf3c019849f01e2 0xfb42d0403389f2 0x25c056800e8437 0x24aa027c04f01a6) (w 0x4bc01c40ad827e 0x33c201cc6ff077a 0x1e441cd8631057e 0x6c209fc8870a16))) (q (q (w 0xe446641b18406 0x53c02f871c843f 0x7fc09d82218292 0x3452788870ffe) (w 0x4bc09c839483ff 0x162111c3b3058e 0x24457b42258742 0x4f42cd814f034a)) (q (w 0x1fc15d815d024a 0x207c39687df028e 0x1ffc27c8725044a 0x87c00681ff149e) (w 0x20041df8452834b 0x22fa0ffc8dd113e 0x17406641a5834a 0x6960d282ae8457)))) (q (q (q (w 0x3a118c4810a61 0x81a04dc16f0136 0x66c05c416f8c26 0x5041d6815d066e) (w 0x8ce0ac806a840f 0x1dba103c085040d 0xafc00f42358b8a 0x243c15a86f50272)) (q (w 0x69211ec6ff0d52 0x8ae11582438996 0x92636c85c5013a 0x5740e4806b0c7d) (w 0x121419988f701e2 0x132c07388e30002 0x2140ac8249111e 0x41154249834a))) (q (q (w 0x8ae36c824903ce 0x3a60af819301d1 0x1d740838411001d 0x2c62124c6ff0d52) (w 0x332128cb67060e 0x187c10d42539232 0x181442986470a7e 0x31c447986c90d8a)) (q (w 0x51c1d9421b89f2 0x19dc392806a84af 0x4ec0f6823d029e 0x90c115868d010a) (w 0x19da12cc1a502b2 0x96447087951326 0x966121822b0002 0x57c0ab812f02f5))))) (q (q (q (q (w 0x1f34035c19900d6 0x8d4042813b03da 0x9642de85c503ce 0x79e121822b034a) (w 0x8ae0a3808302bd 0x3a20f3c1e70019 0x20e0ac81470106 0x10ac1e184ed0511)) (q (w 0x190c30386050696 0xe7c4f582791042 0x4e4230848717ea 0x3a43f082c7025e) (w 0x56444f80850106 0x23542e2803911ba 0x7fa074c1e7034a 0x90c46880e90ad6))) (q (q (w 0x3a60f388d51112 0x234423082071041 0x69412b87e10486 0x53a0ffc39b03ce) (w 0x4ec0f6823d00d6 0x3a43468159010a 0xdc43ad406b834a 0xd14529895f03fa)) (q (w 0x13f40d181e881d3 0x43400e85a30656 0x33dc3c1876b0eca 0x29642ff81df004a) (w 0xe446888dd01da 0x227c46b86d90996 0x15a41a286c705d2 0x6942e2806b11a6)))) (q (q (q (w 0x222200ec1e711aa 0x3b60f3801d03fe 0x58c0b885211591 0x17fc01541718dfe) (w 0x132c468817111ba 0x7444480ed1002 0x1ac46988d5034a 0x7d200ec00d03ce)) (q (w 0x1c7c0c481490396 0x33c2035c1550ada 0x74443839b0312 0x4bc4f584b681db) (w 0x16cc2d881850766 0x2d428d41718d12 0x43c4a880a70a86 0x43e37f80130cea))) (q (q (w 0x6c20d2c143074d 0xe7c4ea812f0326 0x95c503419386fa 0x5540c986890446) (w 0x94421641b1868a 0xd140d881cb9186 0x69440f41b189f2 0x1f7c37682790e5a)) (q (w 0xecc12b83b7025e 0xd140c981710c5e 0x6c42de8ae30ada 0x87c35b84f9107a) (w 0x3b41748345003a 0x30c27940ed8996 0x27a4253865d0cd2 0x1bfc1cd8189029a))))))) (q (q (q (w 0x7401a867703e2 0x14b45ff40c381da 0x95c03c839e829b 0x1e60ce814d0fb6) (w 0x27ac13c8615029d 0x4bc09c819907f2 0x1a2400f80470b6e 0x19bc0a741718ada)) (q (w 0x9e4547810105fe 0xecc097817913d6 0x20640b88187030a 0x21436c8079166e) (w 0x1e43fb8b1880f3 0x221c27c85bd15c2 0x74049888b019a 0x24fa03cc0c301da))) (q (w 0x9407880f7062e 0x324406d833306ba 0x13e4157808500ba 0x30c03c834505d2) (w 0x742ca86d901da 0xf3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,71939609689777462985670839),(2,2150150837085366486082543937691666),(3,88859811269310238687559699),(4,2150148362716445149295238034014212),(5,95118360191109),(6,52),(7,14631420108),(8,4612077867882879762461),(9,9445881522747994726607),(10,249),(11,16979255381),(13,77078245480468785201930390),(14,1148544363044741160),(15,1044931881714384936),(16,76775866388575340004229286),(18,544973491754409989),(19,38085074311363110877102110),(20,66526292647977),(21,68726724927517),(22,9408726791184349970564),(23,16644743288),(25,76170148956037128762925141),(26,8322211925),(27,1139528367697264668),(28,17114832936),(29,604183958513249633632395526277),(31,31434137561511938664620039),(32,5963285945831437142467741565132836),(33,544983387359059975),(34,1761400),(35,1044926384022028328),(36,4464391319804625461255),(39,65894131807251809006846087),(40,9999933525),(41,14967087184),(44,77077507471090400080683165),(45,1117019165788012629),(46,117656200593463),(47,9799016488),(49,68916593786108188606234665),(52,81073589989720068),(53,9076838541687533264936),(55,7564070381167729320071),(56,69826370838587),(58,4686036002955468488735),(59,882795697455374469),(60,9408794307239032037416),(62,110510113595432),(63,9731907624),(65,1148543812550926376),(66,13490004008),(67,1144030867007717501),(69,139102516093015),(70,1207024624592855044),(71,15053011587991498956848),(73,1148544912935280680),(77,77076548127786034296701073),(78,66527366406229),(79,110511455912069),(80,4686036001857164935245),(81,3099219652964123844614),(83,1153061709319930061),(85,1139528365683712054),(86,1076447732250574991),(88,8191286718314182787217),(90,139103053660317),(92,86321663098964),(93,927845989125062799),(94,7010546461766302433417),(98,572013783833567273),(99,980480549788283978516755890204),(101,56630217924649),(102,7896161326732369788982),(104,69822845352383154221400104),(107,900806797362716764),(109,5839167556),(111,3837174991453258162181),(112,25691666153878105062809606),(113,68177841971287),(114,37783396389383304949039133),(115,1139537163924963430),(116,20771641868174865869614831122021253124),(117,3837174995301750185989),(119,7748474770410060284051),(122,55531041890309),(125,8191322751510859112615),(131,1153061707776221399),(133,454896551404675113),(134,14647106643980540108804),(135,9408979015306558759124),(137,56631425884201),(139,66801010639403517983391877),(141,77077544396111991228784790),(142,572014334193623078),(143,137451504328858),(144,563016480653541412),(145,74959784096699728287170576),(148,32040297778966558713430092),(150,2066283061725517570055),(151,11879686184),(154,97318390079528),(155,95118829854760),(156,11879702568),(157,17114259603),(159,9408979014755863298102),(163,11879456808),(165,118209782268051),(166,50583373602833),(167,9798992004),(168,118209782366367),(169,968378385771323432),(170,128108608659496),(172,128108474212392),(173,116561655595101),(175,1044931881580167208),(176,36874525164759746403885085),(177,140204712902839),(178,2843660829413162221507063874830249572642652292),(183,9335083920729994043432),(184,347126566557038651030017828150956065357864),(185,120409074098333),(186,112710479159430),(187,128108608430120),(189,1148518521837371432),(191,1148557009174118559),(192,14295679030),(193,15053020597388971343901),(195,127004801294376),(196,127005875298344),(204,125905155432488),(205,100616522227752),(207,572014334193565743),(209,4464526440987586109471),(211,572017632124198943),(212,302088200883787141713769283634),(218,792724804889280552),(219,1035923583015108649),(220,604184865318429929678664278057),(221,67102393526066486445260932),(222,8191210155471250104462),(226,1117020815994978345),(227,1117020816129196073),(228,110511590113415),(229,68916150978670480509567029),(230,69823878703366585937469480),(231,272378849014286535341637959696),(234,118209782366374),(237,936828446482432040),(238,40878466961410816243257554380098256918),(240,3726494533608875917317),(241,628947897455209186966665355304),(242,10773348923201055662084),(244,2555893127110192564334207309299742),(245,77380661434359817459441812),(246,140200014569512),(247,3209999211993493839903),(249,7933032301282249064593),(251,37782769240618845543456809),(252,562980743303897108),(253,170161290184056315065168550072900196139026),(254,562982392772861972),(256,544968543952085028),(260,9335097462319832473640),(263,57179973853229),(264,4685936896273862246447),(265,164714279949929981244350774278580162674692),(266,10846928735012546469894),(267,10847144907794660253702),(268,17047396478),(269,309516445693134734963498958852),(270,1040432130444902532),(272,7932924196748377767976),(273,77078097654257984966623272),(274,9408875423717089599645),(277,1044945625475588136),(279,544996581498593327),(280,5301862431),(281,76170776149812295070949416),(282,1139537163924217961),(284,25692293347692855668432917),(285,4686036011199792324653),(288,8781695141205171814550),(292,9408979014756802945181),(293,544969643463712806),(294,4685896367175817945126),(295,4464472384048028049449),(297,8486466160787098378294),(298,314468205776462247725266927647),(299,12751872040),(306,1117003218305491064),(309,37480611392548597035008028),(312,626473226191728011716364329117),(314,2535563669436711720926666868187157),(315,571987942692872214),(316,12483674284),(318,572023680042573869),(322,131407076188334),(323,4686017986905208365093),(324,631424986975923679897051594800),(326,95117487751301),(328,980486293956985735660716687377),(329,232759024621528827622867386372),(332,8523309087),(335,959379431109066897),(336,4612100382582213353508),(337,6161829570946303131689),(340,32040223973969267557703684),(342,6752080354657738408023),(343,117661972889721),(344,272365549059270748956002738214),(345,70126220505415531538874423),(356,727954383812882076747837014022),(358,105015642783903),(362,69826370822199),(374,391847256200241171),(384,104460987465808),(386,713086711925701518488179556380),(396,6752183940747769995358),(399,6174253073),(400,17114259632),(402,14363041878),(408,623985859362232294356269760648),(409,5839167508),(411,104465886920854),(416,8560329682331609587799),(423,31435023072789718611910678),(425,9335097462319832662180),(426,8523538454),(427,262474118076930293647676858374),(428,876630),(430,6174728271),(431,314474553374939049915341881397),(439,68912756696696125531791401),(443,118211661455526),(449,314468810017930061362114166815),(454,12282282143),(456,544994385696464934),(457,12819202207),(465,1116980128896811128),(467,9408839379524156366998),(468,1000293939749591038855433609269),(474,1040432130780553366),(477,37783396366866407129153565),(484,1143983580826493013),(486,3800281511003427250198),(489,1144053407936053374),(490,6107619350),(492,707149813825388624),(497,954875284611965060),(498,2150098843603716459575852614696964),(504,262470492332633250670230126598),(505,1468229558850871302),(506,9408884439714182586569),(507,8117351106189076889745),(512,16913178748),(515,7010514936568910889104),(517,1139528367697166352),(519,60480119504959),(522,10134151199),(524,140204712837206),(526,2454434025279486026121456887504902),(527,232759024621416237632183123972),(529,15053020595190753755202),(533,1112493574115811485),(536,4612149928225629724711),(537,1787975236655292420),(538,17181278367),(539,400217923933899419159358254057230923112452),(541,14295482398),(542,563017031013433421),(548,1107986125325435030),(550,31434137593042084462665764),(552,69824827482144),(560,5838725137),(561,69827377619015),(564,9408884439714383716527),(565,12819292332),(571,7010478906671977603212),(574,5192928275054083547759193950183465),(578,5838921759),(585,212951378718400715111855800341),(592,69827377815614),(606,139654017433791),(612,9408965503957450809503),(620,3800484173536549052457),(621,572016533283668015),(622,572014334193680454),(623,8523472958),(624,4611938249146934599721),(627,1139531116677685405),(642,120956816334981),(644,418872699906048006),(646,1139528367697281054),(648,14295466012),(650,954863736451006548),(659,50033483579423),(666,3468379729814993911815),(667,571987392802971689),(671,3689691126247949647876),(700,9408956492908697215096),(703,17181171857),(706,69825901027359),(707,562996686424023069),(713,21103644531929143198848045331077283846),(717,544969643463712790),(721,15053106172381310361666),(722,127005875232913),(723,468430990793498671),(727,1116979577060253718),(742,1139536064412590180),(748,51682885427219),(762,68727664713788),(768,32946955232168386186657838),(773,1116979577060253751),(775,13429788191944442740780),(779,1040435979809374353),(784,8191151593282797183118),(787,900805693085753365),(788,68725651234869),(795,69827377668127),(796,17181368465),(797,623996741022769880327166271538),(805,1139528367697477686),(823,9003051565391755378821),(824,1416262034386604003983869871148015184788234271),(827,138552828133500),(832,2555846071786624006220452909531158),(833,1787996129121304626),(851,12483698833),(853,14647097636781151133702),(855,21104030033899525450825997396321165365),(860,4464575966839121977352),(861,5704884256),(862,50583239565331),(865,118208171507721),(869,9408965508355497320620),(870,8523079697),(875,69827377422367),(877,12752208017),(892,69827377684527),(899,3099179116718851145732),(900,8191210140077953040531),(901,1769950938648330244),(902,1787965337157812228),(905,1823994134176776196),(907,1842008532686258180),(908,100617327526020),(913,3350797),(916,3252501),(918,6174269457),(920,11812569247),(922,262470492037476332793191841836),(923,562982392772861988),(925,62871743390167550533894278),(926,3350811),(929,252230719479586836),(930,120956950651027),(931,3318049),(935,6530615807243505156132),(938,1107986125593870486),(940,3252519),(943,3350823),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(951,1139537163924217958),(955,11327819770381442509541805058016730126481459658758),(963,12752117905),(970,563007134804647989),(972,3252551),(976,38085074311364760010285086),(978,224307217989731),(982,855784545655447639),(983,1130507972356915350),(985,842260552029995148),(987,109960961769604),(988,495453137709432877),(989,1643868844672458756),(990,8560329705973458854023),(991,1116978477548609589),(996,963850593599782998),(1021,67),(1033,124807321936022),(1037,140200014823574),(1045,544965795038674966),(1049,140200014921878),(1051,1107989974220161063),(1056,126457259958377),(1069,1139547059529613432),(1078,37480611392548597034950684),(1083,57179973722149),(1084,37480611401557445557133340),(1090,32644834507256671550906388),(1097,454893802491289620),(1104,17613609731753707957505723451719188486),(1110,1116993323036344440),(1114,1116972980930379896),(1115,138553297895631),(1116,69825297080351),(1132,118208171507848),(1149,6752080345311889571927),(1170,463904850171043881),(1173,131401304367238),(1179,3210012722792375951391),(1180,69827377725500),(1181,954846142989500446),(1182,2150190453584401461496005454520324),(1187,3209985700644520271879),(1190,983124),(1196,544996034964226096),(1199,544965795038658580),(1202,1076464776828543126),(1206,127005875339414),(1207,74961924036119613473325176),(1209,262463237855265752723526688774),(1210,636377653753832155586510954692),(1216,631424380963487400631592992888),(1219,1148522370866495638),(1222,9261373532570748764310),(1223,307042076661112988414421516332),(1224,17614339905927684190041041413173665798),(1225,17114833079),(1228,51682885427207),(1231,423386198426705951),(1234,116010759012502),(1236,69825901346878),(1237,9445872501804105965589),(1239,83021986971678),(1243,100615448461398),(1246,68727664451613),(1254,270246767659229220),(1256,8523538502),(1258,279253966913970214),(1262,31435797804513967284232230),(1263,3726494533608741871654),(1265,69827377856604),(1267,5704687645),(1269,140204578291884),(1273,125357748363373),(1275,4464503913093844607007),(1283,13422952529),(1286,69825297104947),(1289,51682751021085),(1296,68725785223197),(1299,4612100382582213353492),(1302,936828446616682629),(1303,9933226007),(1307,69825162633245),(1308,68727664844892),(1309,68727664451629),(1315,113260906021007),(1320,113260906135695),(1321,544968543952085012),(1325,69827176489054),(1328,495453140528439334),(1335,4058752127206894788649),(1336,69827377872983),(1342,105011884302430),(1343,563007134804508708),(1349,1040435979809603759),(1358,2097215),(1359,17181368479),(1361,954842291477291049),(1365,69825297080375),(1367,4464494902046164852741),(1368,59380607868999),(1370,999899734335545494),(1376,1556529),(1377,792725353370058887),(1378,109960826855465),(1380,10134208599),(1381,4464566959640202780692),(1385,1116992766971650089),(1393,125357748330601),(1395,1026937271394050132),(1401,4612140914978859687977),(1408,4612172464368527310884),(1411,2150190453584585897409895756611588),(1415,15053020596840490975298),(1416,8523571262),(1417,1837526928123895874),(1420,8389304340),(1426,9999917124),(1427,136354743525417),(1428,6107603012),(1430,69825095966752),(1432,140204712845471),(1435,105011816611870),(1439,572018181746065471),(1442,69826370789407),(1448,69825968529475),(1453,6308470801),(1455,274752016621166630),(1456,16912310332),(1460,38085074311364760144543774),(1461,8389484636),(1464,9408965508355497582782),(1469,3984965149810598518789),(1470,3099395315889445421062),(1482,9298163434072474353694),(1487,468429892825489444),(1488,8523702366),(1494,69827176292384),(1508,14942434715137905098818),(1509,14610393321811133169730),(1510,1004420927826411550),(1511,563007134804607024),(1518,990904628500660369),(1520,42374132388109497791028127430919815206),(1529,1148557009711120574),(1530,59380607614993),(1541,68725785665616),(1544,86321730297989),(1556,20771337617170997999964174930765987844),(1558,391843957598109715),(1559,6308487185),(1561,67076786413621),(1565,999903582089371783),(1567,17114833055),(1587,9335097462319832506541),(1592,8389304388),(1598,139652339318879),(1599,2576128490155799620174094440783916),(1600,563006585048571945),(1602,15089819494550180372486),(1603,69827377405981),(1604,9150548947438494974097),(1606,4612100380382988746797),(1611,9150611950002508628028),(1614,688320656035441644330211852306),(1623,51682751012893),(1627,1116979029250982008),(1632,2150158272886700134584118252052486),(1637,262470492037476332790507159556),(1639,3726494533608876089364),(1640,77380661434355422500454590),(1647,14610298740171107565634),(1654,9076870068535266394151),(1656,118210252169382),(1658,69827377684542),(1663,69827377815646),(1664,60480119504941),(1665,123314492361827133067640877),(1669,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x30e04a813501a9 0x22fa03cc0790019 0x40603c80ed8996 0xe6c0c48cf10125) (w 0x7940638bce826b 0x294c0fe87510506 0x176420f871312be 0x3a2063c3bb068a)) (q (w 0x166c081834f03d2 0x1ca43ac810d000e 0x15641114007868a 0x3a429a80c681d3) (w 0xd1436c80070522 0x118424383bb05d2 0x61c0b888d2800f 0x57407880b903c2))) (q (q (w 0xe8400380191276 0x1a242ca84611042 0xba41a2889f11ae 0x4d444483bb1002) (w 0x22fc042801d02ee 0x4cc5be400780f2 0x2e7c53f8c2d1056 0x80c2ff895f1602)) (q (w 0x8ac00f88d303a2 0x1c3f081470106 0x5dc09a8889068a 0x1e445f8085003a) (w 0x20ac05c8a2e800f 0x592041c203030e 0x101413c814f0172 0x4e40cc83f90812)))) (q (q (q (w 0x7c02385b7025e 0x1c573856d0106 0x200445f8177010a 0x222408088d10776) (w 0x1a2401c88dd026a 0x1e0068079003a 0x9b41d589650d95 0x2dc414280fa803f)) (q (w 0x7e00f8337130e 0x4941f4898d0ded 0x24941e6847d06fa 0x132c09f40398d16) (w 0x209412487f080f3 0x149c1f840839662 0x279c04181a10462 0x186c21c8a6f0096))) (q (q (w 0xdf42a48bf3001e 0xf3426c80390722 0x1fec345820d124a 0x1bfc08383490ba2) (w 0x231201cc0170832 0x1e401c80838996 0x5e00380170832 0x204c60886570371)) (q (w 0x1f7c01981491066 0x13e42c3872d0ffe 0x221c46681cb0736 0x174400b8695038e) (w 0x1cea019c0070692 0x132c01940398916 0x161c02c87f88067 0x7a03cc8971032))))) (q (q (q (q (w 0x1e40a488330cca 0x1b645e686d9166e 0xcc0038349002e 0x1a9c190401f8996) (w 0x1d3a019c83305f6 0xdc407b8321160e 0x74439b82a10936 0x26dc00c83db00ee)) (q (w 0x1cb402d87e30066 0x200c27c87fb0d2a 0x174464088e10b0e 0x6600380290692) (w 0x1f8c16984870511 0x50441980330cca 0xe6c34680070ba2 0x13e400c882300b7))) (q (q (w 0x5c00f82530cee 0x66003802906b2 0xa400c808311c5 0x74c4af4019800e) (w 0x158c5878735190a 0x6ac11886bb0a4e 0xe441bf83850342 0x1fec1068925079a)) (q (w 0x7e1748349025a 0x1de00c80070106 0x1664178059101d 0x2c645b483070899) (w 0x16427c84e117c2 0xba436c8bcd13ce 0xdf410683910d16 0x132c1a485d1124a)))) (q (q (q (w 0x1dc00c8007002e 0x201c265822480b3 0x16448088270b0e 0x1c1a4801700ee) (w 0x12c2d38b6880b3 0x2c6407f80090436 0xba42708c810052 0x1af400f83cd124a)) (q (w 0x23941a485d109f2 0x6402c867711c6 0x5c00386d90052 0x6615e81b6802f) (w 0x58c00fc4cb110d 0x20cc32b80a68097 0x15242a1800f0dfe 0x12e00f81490096))) (q (q (w 0x1660a4839b0235 0x4ec40d8c110439 0x30bc65787ed101e 0x12c02c8521172a) (w 0x7c0a480170db2 0x281c14687b68097 0x25b4265822d14a2 0x13e42af813b1036)) (q (w 0x14842a4854d0292 0x5c00f804b00b2 0x2b2c05a89aa803f 0x43c37f88c30026) (w 0x5c26580070ffe 0x132c4664013803e 0x2da2009c9e70026 0x168c614404b841e)))))) (q (q (q (q (q (w 0x68c38b84810906 0x2abc17487fb025a 0xd2427c86bd16d6 0xdac35085f480b3) (w 0x24165803e80ef 0xf944ea882b004e 0x1af402c80770013 0x4c27084f916d6)) (q (w 0x17443fd84a50db2 0x7c55782e90692 0xe141584013800e 0xd24102822f0596) (w 0x4c20c401f85d2 0xa2201fc0070052 0x28b44f582c708fe 0x2fc048800b0642))) (q (q (w 0x11a41fa87bd136e 0x23043f185d50066 0xe6c02d88230e5a 0x161c40184f90d12) (w 0x17443ca88e10ada 0x2e00380290692 0x16455784e10011 0x2c445807705d2)) (q (w 0xfc33b84f90d7a 0x239445180170db2 0xd242e880290026 0x2ca2004c00d000e) (w 0xa2c4c7860f0f76 0x2e4ac86410902 0x3b2009c1250135 0x113420e40178012)))) (q (q (q (w 0x237201fc34705d2 0x16600488891326 0x11843f084150065 0x24444801711a2) (w 0x140420f830a80b7 0x1afc03280670a42 0x2fd412281bf0512 0x1f8455180bb090e)) (q (w 0x234400383490ba2 0x206c10182e7002e 0x50441986650036 0x2441083ad0d1a) (w 0x16441982fb0db6 0x16c41083ad0282 0x5fa00dc0091112 0x186c1d08cd100a6))) (q (q (w 0x2fd432188210bfa 0x1f84551848708c2 0x2446880070ba2 0x2002029c6ff002e) (w 0x257c20e80f103d6 0x176446a80050d12 0x7c0f783cd06fa 0x235c09889f70a5a)) (q (w 0x6c1748947113e 0x2446880070692 0x15fa02cc6ff002e 0x14c02c88210dfe) (w 0x294a029c00911ba 0x12c09580670e0e 0x174449283cd0d72 0x12e1a482e9128e))))) (q (q (q (q (w 0x20ac11f80a303f5 0x17542d98203185a 0x12c46a86890ada 0xba44a388d70db2) (w 0x190c30d88bf049e 0x234400383490ba2 0x42025c009002e 0x93c025801186e6)) (q (w 0x2a8c031848708c2 0x6c02985d10fc2 0x2444f801711a2 0x1afc558404b800e) (w 0x2c4c10083f30346 0x1d943b580050f32 0xf541e6899f0bb2 0x4c4296801f03de))) (q (q (w 0xd2427089470ba2 0x1c1c0fd401f85d2 0x1661a482e9128e 0x8fc02dc1d700d1) (w 0xf3410686b90256 0x18e1a482e9128e 0x175409581dd0bb1 0x75c46980590ada)) (q (w 0xba41a488d703b2 0x1e8417683e480cb 0x80439b823f01d6 0xba41a484e112be) (w 0x30b4034824480cf 0x19c0eb8065040a 0x1b6403188d50d12 0x251c2e8889f11ae)))) (q (q (q (w 0x2344003834905d2 0x18e00488bf002e 0x4ac39b81d700b1 0x138449283cd004e) (w 0xcc202cc2e90692 0x166c092809b012e 0x257c10080f116d2 0x16446a868900ca)) (q (w 0x20403182c70596 0x1adc36c8801117e 0x304174834909c2 0x7c41083a10096) (w 0x5c468801b00a6 0x2400388d7113e 0x181434f8cca8097 0xd74362802301e6))) (q (q (w 0x14040fc802b01ca 0x235c029804b06e6 0x6c1748947113e 0x2446880070692) (w 0x62003c00d002e 0x6fc26487af00ae 0xba427040098282 0x660d98194802f)) (q (w 0x1f40ac819902bd 0x12e26380068037 0x59a029c119029d 0x2940d781ad01ba) (w 0xddc261405986fa 0x18e34983fd0336 0x19a426184790b75 0x5240c481d5134a))))))) (q (q (q (q (q (q (w 0xe4a032c3fb0d1e 0x3ba033c0b10186 0x9e4248813d020a 0x14140598095029e) (w 0x51c02780d301aa 0x2334273881e809f 0x159c2b284f90a66 0x15fa03cc04b119e)) (q (w 0x14cc40f84e70e0a 0x20e02588cf0d2a 0x51c12b805901a5 0x2334273881f0532) (w 0x1cf4041856309f2 0x1e45038b1300fe 0x2cb4463800f091a 0x1660be804b119e))) (q (q (w 0x221c1be82030495 0x2dc03181bf00c2 0x2364088814f07fa 0x207c0a1874500be) (w 0x159427485210a66 0x18602588cf0ace 0x14cc40f814300cd 0x1fc02588cf0a42)) (q (w 0x158c274804e80c7 0x11fc503807f00c6 0x13e02c842f00c2 0x62c0c7835102d1) (w 0x1cf40a380d50112 0x1f7c23f8b1300fe 0xc7c2b386bd146e 0x13c3ff815b0c4e)))) (q (q (q (w 0x22fc46388cf165a 0x54a027c04b0ff6 0x25c0ed40598732 0x18623f8a0700fe) (w 0x187410b40638aca 0xde41338b5f05aa 0x221c1a28a53041e 0x3c40ba803d00b2)) (q (w 0x13e43a2805f11b2 0x1d640be856709d2 0x207c5e487791796 0x233c21c88c70a66) (w 0x18c030889b0096 0x1cc202cc04f117e 0x1fc0a380d50132 0x14cc23f8a07103e))) (q (q (w 0x1ffc0ad8a130ace 0x13c02c88bf119e 0x4440a7404f8096 0x257c4368a5280b3) (w 0xcec17e822080c3 0x162031c69302a6 0x5ac02f4059820a 0x103a033c8d9032e)) (q (w 0x1ba203cc4df0c46 0x184041c387045e 0x2c440248cc08113 0xd1431b838900c2) (w 0x19c40b788c28133 0x14cc14c81c30fbe 0x2c44043881f119a 0x18c1be839908d6))))) (q (q (q (q (w 0x233c46387fb0292 0x262031c04f0096 0x3c4033881f00f2 0x13dc555808300c2) (w 0x13a42ae855909f2 0x12c46788c702fa 0xdf4370830080cf 0x127c012870a80f3)) (q (w 0x12464e84930e5e 0x1af417483450ff6 0x156c2998079004b 0x19c02588cf094a) (w 0x16446c40798ff6 0x264069881f0152 0x120c240807f028e 0x233c463817d140e))) (q (q (w 0x20c2af847f0096 0x221c03380791556 0x12c3fd88cf00c6 0x2aac044404f809e) (w 0x22fa02cc55909f2 0x279c3ff404f809e 0xeca027c04f00c7 0x13c45f4067825e)) (q (w 0x21040358ae2809f 0x1ae02788870d26 0x93203cc04b119d 0x2d141c4861b19da) (w 0x5b420340838a66 0x51c09c802104f2 0x15b410487310726 0x13e454e80248113)))) (q (q (q (w 0x50c04488cd0e0a 0x1a3c2b68083103e 0x129434a884115c6 0x1e41a285bd0096) (w 0xd4a041c06b009e 0x257c46683cf03a2 0x13ec07e8587093e 0x210457187ff0ada)) (q (w 0x1ac04183450b7a 0x6da027c8bf009e 0xe5c1d880951586 0x19a44098755067a) (w 0x145c5928bdc80d7 0x19d40dc83cf07c6 0x52431c8c1100d6 0x281c321406b8d26))) (q (q (w 0x18740358083958a 0x13c0e38887118a 0x1ae46680790d2a 0x221c043ca9f010d) (w 0x1a5403586b70e0a 0x1c4135406b8096 0x3dc0388b068113 0x298449e8ccf0612)) (q (w 0x18740ec827d01ea 0x1ac46788c51186 0xd6402783490ff6 0x1ae031804b094a) (w 0x10616881d30081 0x744312826b0611 0xdf414d8a0d0dd2 0x9ec30982e1012a)))))) (q (q (q (q (q (w 0x1b343ef896d0c2e 0x5f41a485330532 0x64436140718d6e 0x80c2038271048a) (w 0xcdc562826d0cca 0xe642d2896d02a2 0xd240a48071103e 0x21c4664071809e)) (q (w 0x1a5444380710e0a 0x1ac25283590096 0x80c120407180f2 0xb4c04189dd0c36) (w 0x14cc12a40878182 0x169430b881f06fa 0x7640a480870fbe 0x1c40e288871186))) (q (q (w 0xd243fd869500f2 0x1f7a038c06b009e 0x221c18f80d70b4a 0x1c446787ff02b6) (w 0x6a2035c04b00d6 0x1a941c08bad124a 0x13e4174806100b2 0x16629b84f709d6)) (q (w 0x2f74007854b037d 0x139c1fb80af0286 0x3c0f980b4801f 0x188c04c400f8286) (w 0x6a2038cb450532 0x1b7430e86230c02 0x2b143ef808317ea 0xe0403080f1001e)))) (q (q (q (w 0x233427582e906fa 0x13dc038881f09f2 0x231c02588cf0a6e 0x162043c7fb02fa) (w 0x1c424940599596 0x16427b8537010e 0x231c02588cf094a 0x1661a487fb02fa)) (q (w 0x1c60d1848300e1 0x20e5038b3f0105 0x28e45e48d0b0d05 0x9d43b286050d3a) (w 0x24e411d89e30752 0x3c4041800f119a 0xba41be83810936 0x14dc02c8071103e))) (q (q (w 0x5f4463804b119e 0x8dc047400f8ff6 0x137c38b895f093e 0x1244ea84931622) (w 0x5f42528071001e 0x233c02c86bd0a6e 0x1fec55788c70096 0x18c027806b0692)) (q (w 0xc2c43c830c801f 0x9e417d833a80b3 0x1a4c0f14063859a 0x4bc235406b82aa) (w 0xdc43b24071877a 0x1f4119408386d6 0xef4097843480fb 0x6ea047c705010f))))) (q (q (q (q (w 0x1ecc13c406780ce 0x2f2458980a0812b 0x6c38c40998a4a 0x841cb81391516) (w 0x6240bb856d0f7a 0xbc42d401b8d22 0x216a010c0451222 0x114017c911099e)) (q (w 0x133c4f388da8137 0x19e04f80668143 0xe8c088807d192d 0xe8427c852100ce) (w 0x203435b80870e0a 0x232c26788db0142 0x11447484ab0042 0x19e02288e90b5e))) (q (q (w 0x244a03ec7bf1299 0xaa463840a186aa 0x148c27c8a2701fe 0x181436440a58a52) (w 0x24141a18af3014a 0x29627c804511d2 0x57419b8c3b196d 0x148405288950282)) (q (w 0x1f405083a10956 0x29602288e9129a 0x23a2053c5210e11 0x12aa050c0450142) (w 0xba4267863b014e 0xe8409d889515a6 0x11447486b70142 0x1ec03983a3029e)))) (q (q (q (w 0x12ac474407b814a 0x20b402288e90a5a 0x29627c894c8143 0x84465807b0141) (w 0x1440ae406780ce 0x11447484cf11b6 0x19c4658085024a 0x1a7405286c480a3)) (q (w 0x1ee48988cb0136 0x14fc0b584391301 0x27c0e480db116a 0x289c31d80f101fe) (w 0x2bcc1d084cf11b6 0xd0c0958133105a 0x11447482e90262 0x26e09280a50d6e))) (q (q (w 0x53c01e80e10935 0x236c052807d013e 0x48a03ec125099e 0x15c1138449029a) (w 0x203404f814f00e6 0x133c46d807d13ce 0x225409d881b0d1a 0x23a401780a50136)) (q (w 0x1440338125008a 0x9aa028c07b1196 0x1c41db4057841e 0x2b40de40678e0a) (w 0x11da038c3a70dfa 0xe9c02a80c9196e 0xe841d986db0c42 0x2034215807080ab)))))))) (q (q (q (q (q (q (q (w 0x4bc1b989eb04f2 0xecc48881470272 0x2da2038c3a1187e 0xdc448289250196) (w 0x244c296882d00e2 0x148402288e90a56 0x24aa039c48700a2 0x291c2d985b707f2)) (q (w 0x1a242ea856d07ea 0x23d45938bce80f7 0x6fc092868080fb 0x1f403988ff00f6) (w 0x24143f582d3090e 0xba41b883a11196 0x14b441680710686 0x114474852b1226))) (q (q (w 0x25ba039c0510a42 0x240a08337013e 0x15403988950276 0x1c40178373101a) (w 0x14b4489882d0742 0x11447485210a56 0x1aaa004c8cb00a2 0x1d944a68b191332)) (q (w 0x1c1454f88950df2 0x23a448288b31226 0xdac35b8009008a 0xbe028802106e2) (w 0x232c2678c0b11b5 0x1c624380210012 0x1bc0678cb70031 0x1542bc80970916)))) (q (q (q (w 0xbc03887eb0102 0x1440108373101a 0x29f41db40199196 0x24489802f8e0a) (w 0x182a004c0210d6e 0x15602288e90032 0x114474814d0fd5 0xe428c404589f2)) (q (w 0x5142828091116e 0x1a9c2248173115a 0x994022878705c2 0xe6c19084cf129a) (w 0x15444a813b0d1a 0x1adc1b9880d0012 0x14400c882d0042 0x42402940099196))) (q (q (w 0xc244b9830c8033 0x2600a80088043 0xd5408e83271351 0x263c16584da802b) (w 0x11613f87b88073 0x2402028c09919fd 0xe439a40538ede 0x1d0c143830e8073)) (q (w 0x2282022c0450012 0x187402240558112 0x222c0258898808b 0x17b42f8836e80df) (w 0x1ce2f78a7080e3 0x1ee5b483570651 0x28a03ec0ab112d 0xe0439b832b0092))))) (q (q (q (q (w 0x206004834505d2 0x22fa048c533034d 0x2a007c009001e 0x224165819f0906) (w 0x22fa005c61d0b92 0x239201ac8c1006a 0x1c1e9408981c6 0x18740228054812f)) (q (w 0x15603c88c0808b 0x14600485c500a1 0x296a03cc35f0011 0x10f451d8b510706) (w 0x2430e85c50942 0x82c03440998d3a 0x4dc0a74069848e 0x4bc00181b507fe))) (q (q (w 0x25b433484bd00be 0x1940ea8cf10296 0x12c0c481490996 0x28c18540038012) (w 0x131c02e404b8612 0x1fc0a3815e80cb 0x19404588cc80ff 0x1d6421b409b8012)) (q (w 0x4cc02540a18e52 0x28e1748009068a 0xc2401185350525 0x241a282e90616) (w 0xe3c27e8628814b 0xa9c052852d19be 0x1e04051859b1056 0xc2c5b080230142)))) (q (q (q (w 0xba41a287fb0612 0x20aa011c0090776 0xd1409889371322 0x5ac05e40a18012) (w 0x14b429a80a0814f 0x28600482e9068a 0x57412b80a700bd 0x1ffc40f81150742)) (q (w 0x4cc03d829d119e 0xd140508681024a 0xdac1b883bb05d2 0x194004808b0046) (w 0x231c04d8595092a 0x24c4434023899e 0x19c44c4065894a 0x22c011869500ca))) (q (q (w 0xa032c4cf0012 0x1bc09a88ed00d6 0xe004802300ca 0x14ac36c8695005d) (w 0xe1c20e40238012 0x1fec03f82b303a2 0x2e841a282e90a6a 0x1002017c0090a56)) (q (w 0x2404580030046 0xe26784c71182 0xaba032c0871045 0xb22033c0090006) (w 0x3fc385815d0eae 0xccc02186bd01e2 0x1fec46f88ed0792 0x16541748345000e)))))) (q (q (q (q (q (w 0x19c04280090006 0x1ae35b80228087 0x1b5c38280650086 0x10c00386950d6e) (w 0x102a032c0090006 0x3c402c802f16b6 0x12ac1c3812502ba 0xba41a2852b0566)) (q (w 0x19c04281770086 0x19404480030cee 0x61c023402f8012 0x414186814f03a2) (w 0xd140ae809f01e2 0x24042817705d2 0xc404a405980ce 0xecc0238139025e))) (q (q (w 0x166c415837d0406 0x1640928157135e 0x19c0bb80850012 0x19433b850d005e) (w 0x8ac20540318006 0x13ec186831f03a2 0x5dc174834501fa 0x19433b80670012)) (q (w 0xbe001802f11a2 0x164018812504ed 0x19433b802f006e 0x241a280030086) (w 0xc6265804e805f 0xbe0048003005e 0x21400dc01b0399 0xc0038899119e)))) (q (q (q (w 0x342021c02f0012 0x11e021852b005e 0x2400180070035 0x8e4255401b810a) (w 0x14ac3fd80750666 0x22244e888910cee 0xc023801b0c96 0x1352021c043005e)) (q (w 0x1a54021888b0036 0xc401780090006 0x2314001c0090006 0x9e40b680bc8037) (w 0x49409c812f02ba 0xbe34083b304ae 0xa9c2568431004d 0xbc051859b1056))) (q (q (w 0xd1424a881f0742 0x1ffc08a88c705d2 0xeec2428009119e 0x21da00dc0090036) (w 0xdc405289cd0aae 0xeec420801b191a 0xba41a284950006 0x2404588cd0012)) (q (w 0x6e44384cf00ba 0x1ffa017c1170a09 0x1f7c0a3802f1442 0x50440f852d08c2) (w 0x7b409d814f00be 0x17941f0803a805f 0x195c097813702be 0xbc419817b1026))))) (q (q (q (q (w 0xe6c00c805f029e 0x2434a81ed0276 0x233400d88cf0006 0x15426780090116) (w 0x22c01184cf0012 0x2404588cd0012 0x14ac1564019899e 0x133c00c88c08037)) (q (w 0x237c04e89028033 0x240018019003a 0x52017c06b0047 0x14c03e852b0b8a) (w 0xc0048023005e 0xbc00d8052802b 0x2400180150046 0x1d40478822802b))) (q (q (w 0x239446887fb0d2a 0x7400a88ed0d6e 0x6e00480030032 0x18dc4118705153d) (w 0x6415780088047 0x102c2438d00805f 0xdf409282570426 0x3dc07f849302ba)) (q (w 0x23443fd806101e2 0xd14174821111ca 0x187416a802f010a 0x23b4471801b0cee) (w 0x6400a8003003a 0x5446889e70012 0x7447685850032 0x6400a800311c6)))) (q (q (q (w 0x19dc00182350012 0xbe00480190036 0x51c32184870815 0xe6430e83b3058e) (w 0x19dc471801d11da 0xc00d802f00fa 0x6e0048019002a 0x13410a875f1625)) (q (w 0x342c04881cf0d46 0x18746178a5b09ba 0x6c4118c7d0532 0x239400e88ed0ff6) (w 0x6400a800311c6 0x238c2e28009005e 0xe0018009002a 0x131c02740158996))) (q (q (w 0xe0048003002a 0x164c352836902c1 0x4b4195803f024e 0xd243fd82e90712) (w 0x2c1a00ac0090006 0x3fc07b8c851a06 0x2643fd8caf008a 0x187404880030692)) (q (w 0x1a8c68584dd009a 0x66004853314b6 0x174426384cb001d 0x1dda007c0090006) (w 0x14100895f0042 0x106447640058bb2 0x14ac55580048037 0x2241a487fb128e))))))) (q (q (q (q (q (q (w 0x14dc1748009001e 0x125419280058006 0x22c00d401d801e 0x3c03e801d0802) (w 0x3c192401b8012 0xd2404081fc803b 0x4a010c0090006 0xc1a48681053e)) (q (w 0x12a009c2e90012 0xc1a4859b0092 0x1aba017c2e90012 0xc9c1ea84af08c6) (w 0x1d940fd870d01be 0x14ac03980210bb2 0x1fec29b8c8719ea 0xd241748947002e))) (q (q (w 0x7a010c0090006 0x7e00480030ff6 0x233c56283a10025 0x3c407584cf0ffe) (w 0x1a04086812b03f6 0x5c17487fb0106 0x24001843b0692 0x125400e801f0042)) (q (w 0x18a427e81a88027 0xf5401385290d42 0x28c01780a5079a 0xba400b87fb0026) (w 0x8400480030692 0x4e24a801d003e 0x9142438c2d00b5 0xb2c1278205089a)))) (q (q (q (w 0xc1a482e9128e 0x1fec00840278012 0x7a417685088023 0x7644498a7f0242) (w 0x7c01380110026 0xc1a482e9128e 0x125400e80210012 0x4c26788c68027)) (q (w 0x802009c1810036 0x164c1f28b13041e 0x2c4403080d9190a 0x5414c89d50b36) (w 0xba43fd812d0712 0x14dc4688aaf11ca 0x4c066800711da 0x240018349001e))) (q (q (w 0x121c034823e802b 0x21b4135805704fe 0x4c06680030692 0xf6200dc009001e) (w 0x53c594816b1626 0x19bc3b5803d079e 0x7440e985930b1e 0x15b42ea801b139a)) (q (w 0x18407380f101ee 0x23943fd8aab018a 0x23b429b88d1155e 0xc1a480cd000e) (w 0x19d400a850d0012 0x3c33b80371182 0x3dc00d401f8026 0x234455788e500c2))))) (q (q (q (q (w 0x33400388ed0a6e 0x24001800f0026 0x9427b81a8804f 0x98c1c086a50016) (w 0x239417487fb004e 0xc06688d1155e 0x7c292852f002a 0x1c47686770b9a)) (q (w 0x2e00780090026 0x1d1c58983050d75 0x1b843b4876b18fe 0x273424981d30702) (w 0x14bc292800b14a6 0x234447287fb003e 0x33400388ed0a6e 0x173400a80030692))) (q (q (w 0x24009800f0cee 0x4c4f388d08017 0x2e005801f801e 0x3dc24983810035) (w 0x7c005810b1126 0x234455788e5002a 0x33400388ed0a6e 0xc1a4800f0026)) (q (w 0x1e94619400b8012 0x1e43b4876b00a2 0x2c00b869d00ee 0x239446888ed0a6e) (w 0x1c00183490ff6 0x240078013019a 0x237c01080048017 0x1c001800b0052)))) (q (q (q (w 0x240078013019a 0x2a42d281b6800b 0xe640018ab5037e 0x2342005c38d0282) (w 0x319a009c00f003a 0xecc40983b50baa 0x18741cc814101ce 0x1b34321850d1182)) (q (w 0xc04b848705a6 0x4c24a80050012 0x322200ac00f11d6 0x1a544db87c9020a) (w 0x141200bc00f0012 0x5c00dc3db12ea 0x15b433a85d50f7a 0x6614c8018802f))) (q (q (w 0x50400585210631 0x5c02980190a1a 0x54205863909aa 0x2404b88e50d2a) (w 0x4c24a8037000a 0xe32005c00f11d6 0x1b344ee850d0406 0xc1a4809705a6)) (q (w 0x560028009001e 0x1a9c4ee82fb106d 0xdf434883b3058e 0x14cc00c825501ce) (w 0x241a480970ff6 0x7640028495001e 0x5b408f40178006 0x14341cc86db0d5a)))))) (q (q (q (q (q (w 0x173400a840b002e 0x1400480370016 0x4c24a88eb11ca 0x2e00989e7001e) (w 0x1c468802311d9 0x140048695003a 0x2e007800b0d6e 0xe6c0058ac90c2d)) (q (w 0x22c2004013800a 0x57200ac0090016 0x10ec0a0838d0546 0x143ef8ac508c2) (w 0x2400183490016 0x6e200bc4cf022a 0x3044409806d005a 0x71c564800302ba))) (q (q (w 0x45400286950b2a 0x2c26780030cf6 0x4c46240198012 0x1c141cd84cf0032) (w 0x2c04586950c72 0x10ea009c0050012 0x4c29680330282 0x1434a86390e0a)) (q (w 0x5c004800b0116 0x20c27e84328027 0x29fc090888516f6 0x27cc0ec8af303ee) (w 0x420084cf1186 0xd2400580710116 0x144400980030012 0x5a4046818c8027)))) (q (q (q (w 0x1cf4391855b0a5a 0x1a341cd82890252 0x1a7c16581130846 0x181410c869b0c8e) (w 0x18a418f80f901e6 0x26f40088b6106ba 0x14040fc802b190e 0x143fd801506e6)) (q (w 0x4c04580030692 0x1452008c0090016 0x1a5405c8c890036 0x18e42b687bd0cea) (w 0x14ac47d80e70baa 0x446e800711be 0x3c00880050016 0x98402040138012))) (q (q (w 0x11440c180390ebe 0x28dc27f84ef0382 0x22e42058013006e 0x235c18e87fb08c2) (w 0x237c29588fb11ba 0x40018349000e 0x2400780110016 0xeca009c571000a)) (q (w 0x5041cc806318ce 0xd0411480130a1a 0x39c2b686910baa 0x1c46f852b11f6) (w 0x400888dd000a 0x4e00780090016 0x3e00780110069 0x1eb41018ac113bd))))) (q (q (w 0xc1a4800711be 0x3c00988d3000a 0x24008800b0002 0xe6412a8820802b) (w 0x234c0ec801506fa 0x1fec295800f0026 0x1c46f8003000a 0x24008800b0002)) (q (w 0x1f843668820801f 0x1a543828639153e 0x2c000800711be 0x1adc00280090022) (w 0xc00485d1001e 0x1a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h36 h41 h44 h48 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3950,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),Z1813,(R u56 Z2765 56)⟩,⟨⟨(R u76 Z185 76),Z4049,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1080 21),(R u56 (R u48 Z2019 48) 56),Z2998⟩,⟨⟨(R Z480 u12 12),Z4152,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1288,(R u48 Z2345 48),(R u96 Z3297 96)⟩,⟨Z683,Z1566,(R (R Z2567 u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3970,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,(R u37 Z1879 37),(R u56 Z2813 56)⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u108 Z2147 108),(R u57 Z3112 57)⟩,⟨Z504,Z1347,Z2382,Z3375⟩,⟨Z730,(R u96 Z1589 96),(R (R Z2615 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1012 u148 148),(R u37 Z1910 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z353,(R Z4104 u36 36),Z353,Z353⟩,(R u85 Z1169 85),Z2214,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z544 76),Z1393,Z2402,Z3470⟩,⟨(R u48 Z781 48),(R u37 (R u1 Z1666 1) 37),Z2649,Z3822⟩⟩,⟨⟨⟨Z139,Z4029,Z139,Z139⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4125,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R u96 Z1222 96),(R u101 Z2304 101),Z3231⟩,⟨Z621,(R u85 Z1488 85),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3517⟩,⟨Z903,Z1758,Z2689,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u108 Z1849 108),Z2770⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,(R u21 Z1084 21),Z2044,(R u121 Z3036 121)⟩,⟨⟨(R u76 Z489 76),Z4158,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1310 u58 58) u154 154),Z2354,Z3318⟩,⟨(R Z692 u142 142),Z1572,Z2588,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u101 Z1891 101),Z2824⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,(R u21 Z1141 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z525,(R (R Z1363 u59 59) u155 155),(R u48 Z2387 48),Z3415⟩,⟨Z741,Z1596,Z2630,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨Z382,(R Z4109 u36 36),Z382,Z382⟩,Z1188,(R u108 Z2257 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z548 76),Z1409,Z2425,Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2656,Z3866⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4034,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1053 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z644 u5 5),Z1506,(R u57 Z2490 57),Z3524⟩,⟨Z920,Z1765,(R Z2699 u120 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u108 Z1858 108),Z2796⟩,⟨⟨Z284,Z4059,Z284,Z284⟩,(R u85 Z1105 85),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z496 76),Z4165,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1335 u92 92) u94 94),Z2372,Z3323⟩,⟨Z704,(R u96 Z1580 96),Z2592,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R u101 Z1896 101),(R Z2855 u120 120)⟩,⟨⟨Z335,Z4094,Z335,Z335⟩,(R Z1154 u151 151),(R u108 Z2197 108),(R u121 Z3144 121)⟩,⟨Z531,(R (R Z1367 u59 59) u155 155),(R u48 Z2391 48),Z3425⟩,⟨Z763,(R u96 Z1641 96),Z2641,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨(R Z403 u80 80),Z4114,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u56 Z1195 56),(R u108 (R u76 Z2265 76) 108),(R Z3207 u94 94)⟩,⟨Z557,(R u21 Z1455 21),(R Z2429 u112 112),Z3495⟩,⟨Z883,Z1729,(R u56 Z2665 56),Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4039,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u121 Z2974 121)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u57 Z1251 57),Z2335,Z3247⟩,⟨Z650,Z1518,Z2541,Z3598⟩,⟨Z924,(R Z1787 u36 36),(R u37 (R u21 Z2719 21) 37),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3965,Z35,Z35⟩,Z962,Z1867,(R Z2803 u120 120)⟩,⟨⟨Z289,Z4064,Z289,Z289⟩,(R u85 Z1112 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R Z3100 u92 92)⟩,⟨(R u76 Z500 76),(R Z1339 u94 94),(R Z2376 u112 112),Z3328⟩,⟨(R (R Z721 u80 80) u94 94),(R u96 Z1585 96),Z2606,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,Z1905,(R u56 Z2863 56)⟩,⟨⟨Z346,Z4100,Z346,Z346⟩,(R u85 Z1159 85),(R u108 Z2202 108),Z3166⟩,⟨(R u76 Z539 76),(R Z1389 u92 92),Z2398,Z3443⟩,⟨(R Z772 u80 80),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2645,Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u92 92),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u37 Z2278 37),Z3211⟩,⟨(R u108 (R u76 Z600 76) 108),(R u21 Z1462 21),(R u48 Z2439 48),Z3501⟩,⟨Z898,Z1752,Z2681,Z3901⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4044,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1998 101),(R u121 Z2979 121)⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R u121 Z1271 121),(R u48 Z2341 48),Z3261⟩,⟨(R Z669 u69 69),(R Z1524 u32 32),Z2560,Z3603⟩,⟨Z928,Z1801,(R u101 (R u85 Z2745 85) 101),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,Z1814,(R u56 Z2766 56)⟩,⟨⟨Z186,Z4051,Z186,Z186⟩,(R u21 Z1081 21),(R u56 (R u48 Z2025 48) 56),(R u121 Z3026 121)⟩,⟨⟨(R Z481 u12 12),Z4153,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1294,Z2346,(R u96 Z3303 96)⟩,⟨Z684,Z1569,Z2574,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u37 (R Z1888 u5 5) 37),(R u56 Z2814 56)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1132 21),Z2168,(R u57 Z3117 57)⟩,⟨Z510,Z1353,(R u48 Z2383 48),Z3380⟩,⟨Z731,Z1591,(R (R Z2616 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1013 u148 148),(R u37 Z1911 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R Z374 u136 136),(R Z4106 u36 36),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1170 85),Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z545 76),Z1396,Z2420,Z3471⟩,⟨(R u48 Z786 48),(R u37 (R u1 Z1672 1) 37),Z2651,Z3823⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1225 96),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z640 u5 5),(R u85 Z1490 85),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3519⟩,⟨Z904,Z1760,Z2693,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u108 Z1852 108),Z2771⟩,⟨⟨Z264,Z4055,Z264,Z264⟩,(R u21 Z1085 21),Z2050,(R u121 Z3037 121)⟩,⟨⟨Z491,Z4159,Z491,Z491⟩,(R (R Z1311 u58 58) u154 154),Z2361,Z3319⟩,⟨(R Z693 u142 142),Z1573,Z2589,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u101 Z1892 101),Z2832⟩,⟨⟨Z332,Z4089,Z332,Z332⟩,(R u21 Z1142 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z528,(R (R Z1364 u59 59) u155 155),(R u48 Z2388 48),Z3417⟩,⟨Z743,Z1597,Z2632,Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z385,(R Z4111 u36 36),Z385,Z385⟩,(R u56 Z1189 56),(R u108 (R u76 Z2258 76) 108),Z3198⟩,⟨Z554,Z1447,Z2426,Z3489⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u56 Z2658 56),Z3868⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4036,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1242 57),(R u48 Z2330 48),Z3239⟩,⟨Z645,Z1507,Z2511,Z3525⟩,⟨Z921,Z1782,Z2700,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R u108 Z1859 108),Z2797⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,(R u85 Z1106 85),Z2112,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z497 76),Z4166,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1336 u92 92) u94 94),Z2373,Z3325⟩,⟨Z715,(R u96 Z1582 96),Z2593,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),(R u101 Z1898 101),(R Z2856 u120 120)⟩,⟨⟨Z336,Z4097,Z336,Z336⟩,(R u85 Z1156 85),(R u108 Z2198 108),(R u121 Z3150 121)⟩,⟨Z532,Z1381,(R u48 Z2392 48),Z3427⟩,⟨Z765,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2642,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨(R Z404 u80 80),Z4116,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u56 Z1201 56),(R u108 (R u76 Z2269 76) 108),(R Z3208 u94 94)⟩,⟨Z558,(R u21 Z1456 21),(R Z2430 u112 112),Z3496⟩,⟨Z894,Z1732,Z2675,Z3897⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4040,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨⟨Z465,Z4143,Z465,Z465⟩,Z1256,Z2336,Z3258⟩,⟨Z654,Z1519,Z2547,Z3599⟩,⟨Z925,(R Z1788 u36 36),(R u37 (R u21 Z2720 21) 37),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,(R u37 Z1873 37),Z2806⟩,⟨⟨Z290,(R Z4079 u36 36),Z290,Z290⟩,(R Z1128 u94 94),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3105⟩,⟨(R u76 Z501 76),(R (R Z1340 u92 92) u94 94),(R Z2377 u112 112),Z3351⟩,⟨(R (R Z723 u80 80) u94 94),(R u96 Z1586 96),Z2607,Z3649⟩⟩,⟨⟨⟨Z87,(R Z3993 u36 36),Z87,Z87⟩,Z994,(R u37 Z1906 37),(R u56 Z2871 56)⟩,⟨⟨(R Z348 u69 69),Z4101,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1166 85),(R u108 Z2203 108),Z3167⟩,⟨(R u76 Z541 76),(R Z1390 u92 92),Z2399,Z3445⟩,⟨(R Z773 u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2646,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),Z1958,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1216 96),(R u37 Z2284 37),Z3225⟩,⟨(R u108 (R u76 Z606 76) 108),(R u21 Z1467 21),(R u48 Z2444 48),Z3503⟩,⟨Z899,Z1754,Z2682,Z3902⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4045,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1076,(R u101 Z1999 101),(R u121 Z2980 121)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,(R u121 Z1274 121),(R u48 Z2342 48),Z3262⟩,⟨(R Z670 u69 69),(R Z1526 u32 32),(R (R Z2562 u58 58) u178 178),Z3604⟩,⟨Z929,Z1808,(R u101 (R u85 Z2746 85) 101),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z941,(R u108 Z1846 108),(R u56 Z2767 56)⟩,⟨⟨(R u76 Z187 76),Z4052,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1082 21),(R u48 Z2026 48),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z486 76),Z4156,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1296,Z2348,(R (R Z3311 u112 112) u120 120)⟩,⟨Z687,Z1570,Z2580,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3973,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u101 Z1889 101),(R u56 Z2815 56)⟩,⟨⟨Z300,Z4084,Z300,Z300⟩,(R u21 Z1133 21),Z2170,(R u57 Z3118 57)⟩,⟨Z512,Z1355,(R u48 Z2385 48),Z3384⟩,⟨Z734,Z1592,(R (R Z2618 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1014 u148 148),(R u37 Z1912 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R Z376 u136 136),(R Z4107 u36 36),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1171 85),(R u108 Z2252 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z546 76),Z1398,Z2421,Z3472⟩,⟨(R u48 Z792 48),(R u37 (R u1 Z1678 1) 37),(R u56 Z2652 56),Z3824⟩⟩,⟨⟨⟨Z147,Z4032,Z147,Z147⟩,(R u21 Z1049 21),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1231 u120 120),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z642 u5 5),(R u85 Z1493 85),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3521⟩,⟨Z906,Z1761,(R Z2694 u120 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u108 Z1853 108),Z2773⟩,⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),(R (R Z2058 u112 112) u120 120),(R u121 Z3038 121)⟩,⟨⟨Z492,Z4160,Z492,Z492⟩,(R (R Z1312 u58 58) u154 154),Z2362,Z3321⟩,⟨(R Z695 u142 142),(R Z1574 u32 32),Z2590,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1894 101),Z2849⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,(R u21 Z1143 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z529,(R (R Z1365 u59 59) u155 155),(R u48 Z2389 48),Z3420⟩,⟨(R Z748 u143 143),Z1598,Z2639,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,(R u101 Z1935 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z400 u80 80),(R Z4112 u36 36),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u56 Z1192 56),(R u108 (R u76 Z2259 76) 108),Z3205⟩,⟨Z555,(R u21 Z1449 21),Z2427,Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u56 Z2660 56),Z3870⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4037,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u48 Z2332 48),Z3245⟩,⟨Z647,Z1510,(R u121 Z2516 121),Z3545⟩,⟨Z922,Z1784,(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u108 Z1861 108),Z2798⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u85 Z1108 85),Z2117,Z3052⟩,⟨⟨(R u76 Z498 76),Z4167,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R Z1337 u92 92) u94 94),Z2374,Z3326⟩,⟨(R (R Z718 u80 80) u94 94),(R u96 Z1583 96),Z2594,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u101 Z1901 101),(R u56 Z2860 56)⟩,⟨⟨Z343,Z4098,Z343,Z343⟩,(R u85 Z1157 85),(R u108 Z2200 108),Z3155⟩,⟨(R Z533 u12 12),Z1384,Z2394,Z3428⟩,⟨Z767,(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2643,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4022 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1031,(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨⟨(R Z405 u80 80),Z4117,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1203 u32 32),(R (R u108 Z2270 108) u112 112),(R Z3209 u94 94)⟩,⟨Z564,(R u21 Z1458 21),(R Z2432 u112 112),Z3498⟩,⟨Z896,(R Z1734 u36 36),Z2676,Z3898⟩⟩,⟨⟨⟨Z177,Z4042,Z177,Z177⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z2977 121)⟩,⟨⟨Z466,Z4145,Z466,Z466⟩,(R u121 Z1265 121),Z2339,Z3259⟩,⟨Z660,Z1520,Z2551,Z3601⟩,⟨Z926,Z1797,(R u101 (R u85 Z2736 85) 101),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u37 Z1875 37),(R u56 Z2811 56)⟩,⟨⟨Z291,(R Z4080 u36 36),Z291,Z291⟩,Z1129,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z502,Z1341,(R Z2378 u112 112),Z3352⟩,⟨Z724,(R u96 Z1587 96),Z2610,Z3651⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R Z1010 u148 148),(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨(R Z349 u69 69),Z4102,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u108 Z2204 108),Z3168⟩,⟨(R u76 Z542 76),(R Z1391 u92 92),Z2400,Z3449⟩,⟨(R Z774 u80 80),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2647,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1219 96),(R u37 Z2290 37),Z3226⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1470 u157 157),(R u48 Z2450 48),Z3505⟩,⟨Z900,Z1755,Z2683,Z3905⟩⟩,⟨⟨⟨Z183,Z4047,Z183,Z183⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z2981 121)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R u121 Z1277 121),(R u48 Z2343 48),Z3263⟩,⟨Z671,Z1553,(R (R Z2563 u58 58) u178 178),Z3606⟩,⟨(R Z930 u81 81),Z1809,Z2753,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,Z1848,(R u56 Z2768 56)⟩,⟨⟨Z190,(R Z4053 u36 36),Z190,Z190⟩,(R u21 Z1083 21),(R u56 (R u48 Z2031 48) 56),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z488 76),Z4157,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1305,Z2349,Z3317⟩,⟨Z688,Z1571,Z2586,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3974,(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,(R u101 Z1890 101),Z2823⟩,⟨⟨(R Z326 u5 5),Z4087,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),Z2188,Z3129⟩,⟨Z524,Z1358,(R u48 Z2386 48),Z3412⟩,⟨Z736,Z1595,(R (R Z2619 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1015 u148 148),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨(R Z377 u136 136),(R Z4108 u36 36),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1182,(R u108 (R u76 Z2253 76) 108),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u76 Z547 76),Z1403,Z2424,Z3473⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 (R u65 Z1692 65) 101),(R u56 Z2654 56),Z3854⟩⟩,⟨⟨⟨Z153,Z4033,Z153,Z153⟩,(R u21 Z1050 21),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z643 u5 5),(R Z1496 u94 94),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3522⟩,⟨Z908,Z1763,(R Z2698 u120 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1854,Z2778⟩,⟨⟨(R Z272 u5 5),Z4058,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z495,Z4161,Z495,Z495⟩,(R (R Z1314 u58 58) u154 154),Z2365,Z3322⟩,⟨(R Z697 u142 142),(R Z1577 u32 32),Z2591,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R u101 Z1895 101),Z2850⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z530,(R (R Z1366 u59 59) u155 155),(R u48 Z2390 48),Z3424⟩,⟨(R Z749 u143 143),Z1605,Z2640,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,(R u101 Z1936 101),(R u121 Z2930 121)⟩,⟨⟨(R Z401 u80 80),(R Z4113 u36 36),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1194,(R u108 (R u76 Z2264 76) 108),(R Z3206 u94 94)⟩,⟨Z556,(R u21 Z1452 21),Z2428,Z3493⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,Z2662,Z3872⟩⟩,⟨⟨⟨Z174,(R Z4038 u36 36),Z174,Z174⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u121 Z2973 121)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u57 Z1248 57),(R u48 Z2333 48),Z3246⟩,⟨Z648,Z1517,(R Z2537 u81 81),Z3560⟩,⟨Z923,Z1785,(R u37 (R u21 Z2716 21) 37),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3964,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z959,(R u108 Z1864 108),(R Z2802 u120 120)⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,(R u85 Z1109 85),Z2135,(R u108 Z3095 108)⟩,⟨(R u76 Z499 76),(R Z1338 u92 92),Z2375,Z3327⟩,⟨(R (R Z720 u80 80) u94 94),(R u96 Z1584 96),Z2604,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u101 (R Z1904 u69 69) 101),(R u56 Z2862 56)⟩,⟨⟨Z344,Z4099,Z344,Z344⟩,(R u85 Z1158 85),(R u108 Z2201 108),Z3158⟩,⟨(R Z534 u12 12),(R Z1388 u92 92),Z2395,Z3430⟩,⟨(R Z771 u80 80),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2644,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1036 u92 92),(R u101 Z1940 101),(R u121 Z2934 121)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,(R u96 Z1213 96),Z2276,(R Z3210 u94 94)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u21 Z1461 21),(R u48 Z2437 48),Z3500⟩,⟨Z897,(R Z1735 u36 36),Z2677,Z3900⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u121 Z2978 121)⟩,⟨⟨Z469,Z4146,Z469,Z469⟩,(R u121 Z1268 121),(R u48 Z2340 48),Z3260⟩,⟨(R Z666 u69 69),(R Z1521 u32 32),Z2553,Z3602⟩,⟨Z927,Z1799,(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3969 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1876 37),(R u56 Z2812 56)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z503,Z1344,(R Z2381 u112 112),Z3359⟩,⟨Z727,(R u96 Z1588 96),Z2613,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3997,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u148 148),(R u37 Z1908 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z352 u69 69),(R Z4103 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u108 Z2205 108),Z3178⟩,⟨(R u76 Z543 76),(R Z1392 u92 92),Z2401,Z3469⟩,⟨(R Z775 u80 80),Z1659,(R u56 Z2648 56),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,(R (R Z2299 u41 41) u173 173),Z3227⟩,⟨Z618,(R u85 Z1487 85),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3506⟩,⟨Z901,Z1757,Z2687,(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4048,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1078 21),Z2011,(R u121 Z2982 121)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,(R u121 Z1280 121),(R u48 Z2344 48),(R u96 Z3294 96)⟩,⟨Z677,Z1565,(R (R Z2565 u58 58) u178 178),Z3608⟩,⟨(R Z932 u81 81),Z1811,(R u56 Z2764 56),(R Z3949 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
