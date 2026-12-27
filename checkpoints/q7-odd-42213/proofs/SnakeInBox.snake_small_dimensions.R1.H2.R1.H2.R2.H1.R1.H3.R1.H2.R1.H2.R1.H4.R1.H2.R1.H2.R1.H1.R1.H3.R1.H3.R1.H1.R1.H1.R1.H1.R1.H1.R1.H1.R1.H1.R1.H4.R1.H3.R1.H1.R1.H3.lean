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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 139103053766869) (lf 116557896908816)) (node (lf 112711552966797) (lf 34088619008022) (lf 60480119693382) (lf 15436636262)) (node (lf 14429642887) (lf 2097328) (lf 2007267) (lf 14429642887)) (node (lf 55528894275589) (lf 7449862223) (lf 17249018081) (lf 55528894275589))) (node (node (lf 10000343173) (lf 7449600047) (lf 53332690001999) (lf 126454307012636)) (node (lf 792713258540826760) (lf 4094124059) (lf 66527500754985) (lf 126458065109076)) (node (lf 102815008792731) (lf 56630687883271) (lf 17114783975) (lf 102815008792731)) (node (lf 1368103) (lf 712789) (lf 3326231) (lf 1368103))) (node (node (lf 11208302727) (lf 26941055115281) (lf 9371954918371161129118) (lf 1638435)) (node (lf 46732801122309) (lf 1564735) (lf 1925347) (lf 136354475212896)) (node (lf 121506572230805) (lf 647245) (lf 8389492828) (lf 121506572230805)) (node (lf 127005875364007) (lf 1761493) (lf 3178801) (lf 127005875364007))) (node (node (lf 9731907717) (lf 12282388627) (lf 1876069) (lf 136351522422836)) (node (lf 117110136348821) (lf 12819226783) (lf 7449927727) (lf 117110136348821)) (node (lf 855771350710796430) (lf 6241755205) (lf 69826371108926) (lf 855771350710796430)) (node (lf 1044931881915957384) (lf 1810525) (lf 3260747) (lf 1044931881915957384)))) (node (node (node (lf 1597573) (lf 11611185293) (lf 139103053717709) (lf 136349106503696)) (node (lf 87420906365063) (lf 855784546461073558) (lf 131407143297191) (lf 14362935382)) (node (lf 118209782210711) (lf 1613893) (lf 2023603) (lf 118209782210711)) (node (lf 95119098552453) (lf 16040714439) (lf 3195139) (lf 95119098552453))) (node (node (lf 13221601413) (lf 11879702671) (lf 53332689936415) (lf 92369580261406)) (node (lf 936845489248239752) (lf 12550824091) (lf 128108608659657) (lf 138552693194836)) (node (lf 120409073901723) (lf 127007083520135) (lf 16577781943) (lf 120409073901723)) (node (lf 56628540153895) (lf 712723) (lf 3178789) (lf 56628540153895))) (node (node (lf 11208417415) (lf 11879702697) (lf 53332689952801) (lf 13423149096)) (node (lf 14295408787) (lf 34638307647519) (lf 7315693645) (lf 139653278580836)) (node (lf 120956816359564) (lf 1794253) (lf 141304224653533) (lf 120956816359564)) (node (lf 1035927981531652230) (lf 1843413) (lf 3244351) (lf 1035927981531652230))) (node (node (lf 11342585993) (lf 32989107363876) (lf 57181383196708) (lf 13423263798)) (node (lf 47832446984211) (lf 140200551866551) (lf 140203773452495) (lf 47832446984211)) (node (lf 53328528793629) (lf 14027432077) (lf 141304358756543) (lf 53328528793629)) (node (lf 10994736881380318609442) (lf 68725718605853) (lf 3277149) (lf 10994736881380318609442)))) (node (node (node (lf 106662426886276) (lf 1433647) (lf 9298167940976811344076) (lf 92369446043676)) (node (lf 113810124972175) (lf 1107989974220062870) (lf 9076843046387410583718) (lf 1638507)) (node (lf 1237129) (lf 1459221259950268420) (lf 1126035163149254834) (lf 1237129)) (node (lf 125905424130181) (lf 16040714383) (lf 3293443) (lf 125905424130181))) (node (node (lf 1105927) (lf 16040452263) (lf 122610245099679) (lf 13423067166)) (node (lf 10403094675) (lf 68723570860085) (lf 136904835670185) (lf 126458199326806)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 1153058410315284712) (lf 981886983952621714)) (node (lf 88858040197222780681601030) (lf 1098999269653250196) (lf 3227943) (lf 88858040197222780681601030))) (node (node (lf 1122313) (lf 97318390276241) (lf 53332622835744) (lf 138549740404776)) (node (lf 10537312389) (lf 11732412989545260630046) (lf 110016824868412175078228012) (lf 16912449643)) (node (lf 52231030448159) (lf 1925327) (lf 1153060609606910172) (lf 52231030448159)) (node (lf 3837174991453258285064) (lf 2040033) (lf 3178821) (lf 3837174991453258285064))) (node (node (lf 7379454313395251101828) (lf 99517749035156) (lf 9003074085041039229124) (lf 126456051843126)) (node (lf 10256777031044682629126) (lf 140200551833759) (lf 7449976913) (lf 10256777031044682629126)) (node (lf 303139) (lf 15906611405) (lf 9445881521099197104318) (lf 303139)) (node (lf 1925295) (lf 68725987057741) (lf 3252619) (lf 1925295)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 1826911) (lf 116558702215196)) (node (lf 113811198828687) (lf 66524279136297) (lf 7047274597) (lf 17047289982)) (node (lf 32437673631771) (lf 7822338331541218279556) (lf 16980549813) (lf 32437673631771)) (node (lf 125906229436549) (lf 53331750395921) (lf 3178773) (lf 125906229436549))) (node (node (lf 2617434119) (lf 1450033) (lf 140202699579551) (lf 126454441230366)) (node (lf 29139004465171) (lf 68723570810909) (lf 893035) (lf 138552827412566)) (node (lf 51131384602653) (lf 14027399367) (lf 17114816699) (lf 51131384602653)) (node (lf 127005338443943) (lf 14967038151) (lf 3244331) (lf 127005338443943))) (node (node (lf 9731907719) (lf 12282405043) (lf 17248821469) (lf 116560312827956)) (node (lf 14295408773) (lf 17114325179) (lf 1135037413930401964) (lf 139654889193596)) (node (lf 3468267126628559273998) (lf 1679437) (lf 69826438225983) (lf 3468267126628559273998)) (node (lf 128104447385737) (lf 14967087323) (lf 3342663) (lf 128104447385737))) (node (node (lf 95118293082253) (lf 134152566636692) (lf 9003074083391570215076) (lf 1638595)) (node (lf 10671546503) (lf 17181425840) (lf 60480119504944) (lf 10671546503)) (node (lf 29139809902597) (lf 6376005711) (lf 17249067257) (lf 29139809902597)) (node (lf 4094042157) (lf 68725718556701) (lf 86871082516496) (lf 4094042157))))) (node (node (node (node (lf 155655) (lf 11879686309) (lf 121510733455517) (lf 117657408552976)) (node (lf 918828891648401540) (lf 30790016876566) (lf 60480119693350) (lf 16644595832)) (node (lf 14429905047) (lf 1614019) (lf 2007219) (lf 14429905047)) (node (lf 88255274378863047984037892) (lf 14966989007) (lf 1157564759124410592) (lf 88255274378863047984037892))) (node (node (lf 11074084997) (lf 4058562945784431820814) (lf 69825498701911) (lf 136349911810076)) (node (lf 936828446616682632) (lf 34088887476250) (lf 8121032805) (lf 14227955796)) (node (lf 120407194837147) (lf 1468220762757849094) (lf 17114783959) (lf 120407194837147)) (node (lf 30239724216359) (lf 745557) (lf 3326235) (lf 30239724216359))) (node (node (lf 13355786375) (lf 3288703017) (lf 1843297) (lf 14227767331)) (node (lf 10182981046450943836164) (lf 34638576148511) (lf 2056427) (lf 138553498501216)) (node (lf 121506572181645) (lf 1486246157188972620) (lf 8389492796) (lf 121506572181645)) (node (lf 127005875298439) (lf 1843415) (lf 3277117) (lf 127005875298439))) (node (node (lf 11342520453) (lf 12550824083) (lf 59930162274341) (lf 138550545711156)) (node (lf 7822230220957683957892) (lf 17114325167) (lf 8523735119) (lf 7822230220957683957892)) (node (lf 999886538786652302) (lf 7315497029) (lf 141304358985967) (lf 999886538786652302)) (node (lf 1044931881915941000) (lf 53332555817045) (lf 3293515) (lf 1044931881915941000)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 121510330736797) (lf 138548129792016)) (node (lf 96216999387271) (lf 1107989974220161190) (lf 9076870068535266394310) (lf 15034024032)) (node (lf 118209782145159) (lf 55531042086981) (lf 2056419) (lf 118209782145159)) (node (lf 125905692598437) (lf 13893165199) (lf 3227907) (lf 125905692598437))) (node (node (lf 11074183301) (lf 16040468655) (lf 69825498701855) (lf 98966650126366)) (node (lf 1543675923) (lf 16845856923) (lf 128108608659625) (lf 139652204838996)) (node (lf 981871590655615122) (lf 127008023109831) (lf 16577650871) (lf 981871590655615122)) (node (lf 56627600613383) (lf 1744981) (lf 3227941) (lf 56627600613383))) (node (node (lf 13355901063) (lf 97318524493969) (lf 53332555735073) (lf 116559507521576)) (node (lf 99516339626131) (lf 69823216672815) (lf 7315693613) (lf 138553901154406)) (node (lf 1302559) (lf 1925325) (lf 9445872513900345131228) (lf 1302559)) (node (lf 1384489) (lf 1745097) (lf 3277119) (lf 1384489))) (node (node (lf 13490069641) (lf 32989107363860) (lf 486445941139210276) (lf 116560447045686)) (node (lf 30238650327047) (lf 140200551866527) (lf 140203773452463) (lf 30238650327047)) (node (lf 53328528793617) (lf 14832738501) (lf 9445881521099734106334) (lf 53328528793617)) (node (lf 1433773) (lf 53332555767885) (lf 3318163) (lf 1433773)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 8265136760400524181660) (lf 98966515908636)) (node (lf 113811198713999) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 1925320)) (node (lf 1220745) (lf 125907571875973) (lf 16712114357) (lf 1220745)) (node (lf 99517413499013) (lf 1712209) (lf 3326211) (lf 99517413499013))) (node (node (lf 1543577607) (lf 12819226767) (lf 140202699612319) (lf 116558836432926)) (node (lf 10403111059) (lf 68723570860061) (lf 1117020816129425608) (lf 14362173526)) (node (lf 1286173) (lf 8486430125394151096454) (lf 17114833147) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 3326247) (lf 88859811084653856798556166))) (node (node (lf 22541129293831) (lf 11879686289) (lf 53332488618016) (lf 139649252048936)) (node (lf 12147990677) (lf 11732696719070832476190) (lf 139104127590605) (lf 17046683755)) (node (lf 52228882915351) (lf 1794243) (lf 1139548161054703836) (lf 52228882915351)) (node (lf 3837174995301750325256) (lf 2040009) (lf 3227973) (lf 3837174995301750325256))) (node (node (lf 1155085) (lf 134152566751396) (lf 9003074085041039229092) (lf 136351656640566)) (node (lf 10671546515) (lf 9371806279240076607646) (lf 7449747505) (lf 10671546515)) (node (lf 319523) (lf 14832738445) (lf 9445881518900173848766) (lf 319523)) (node (lf 128655344124076) (lf 53332555702301) (lf 3187075) (lf 128655344124076)))) (node (node (node (lf 2483200005) (lf 3154436111) (lf 53332690034775) (lf 117658213859356)) (node (lf 927837190414786694) (lf 66524279119913) (lf 66527500755045) (lf 117661971955796)) (node (lf 10404369013426366930962) (lf 8412634141899923931268) (lf 16443547861) (lf 10404369013426366930962)) (node (lf 810742502202318980) (lf 6510223377) (lf 3227925) (lf 810742502202318980))) (node (node (lf 4764917767) (lf 26941189333009) (lf 140202699514015) (lf 136350046027806)) (node (lf 46732801122323) (lf 68723570745373) (lf 909419) (lf 139652339056726)) (node (lf 51131384569877) (lf 128106595147913) (lf 16846119099) (lf 51131384569877)) (node (lf 100616656707719) (lf 16577716439) (lf 3260715) (lf 100616656707719))) (node (node (lf 11342520455) (lf 12550840499) (lf 17248821457) (lf 117659824472116)) (node (lf 14295670933) (lf 12819292335) (lf 1957999) (lf 14295670933)) (node (lf 122606218076311) (lf 5436448837) (lf 8523726942) (lf 122606218076311)) (node (lf 792726454291169416) (lf 14832853147) (lf 3162443) (lf 792726454291169416))) (node (node (lf 112710479126669) (lf 1499191) (lf 9003074085041038983332) (lf 14228676692)) (node (lf 12282224791) (lf 2097342) (lf 59380607877168) (lf 12282224791)) (node (lf 55528894308389) (lf 7449747535) (lf 17249067233) (lf 55528894308389)) (node (lf 7315267629) (lf 68725718491165) (lf 92368640737296) (lf 7315267629))))) (node (node (node (node (lf 1161947396767268868) (lf 11879686285) (lf 139103053766813) (lf 125353990062096)) (node (lf 918828892453707908) (lf 279253966913847318) (lf 57181517430822) (lf 17047249022)) (node (lf 118209782145171) (lf 1630403) (lf 2056439) (lf 118209782145171)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 3162371) (lf 88255274414894044026257412))) (node (node (lf 10000375941) (lf 11879702695) (lf 53332690001951) (lf 138548935098396)) (node (lf 936845489248256140) (lf 12819325083) (lf 7047258153) (lf 15772319828)) (node (lf 102814874558611) (lf 1468229558850871302) (lf 17114783927) (lf 102814874558611)) (node (lf 56628003282983) (lf 696339) (lf 3244321) (lf 56628003282983))) (node (node (lf 11208351879) (lf 3288670225) (lf 53332690051153) (lf 14362001443)) (node (lf 10537312403) (lf 69823216705591) (lf 1941613) (lf 126459138850916)) (node (lf 86321998758028) (lf 1695949) (lf 8389361724) (lf 86321998758028)) (node (lf 819750800968704134) (lf 1761481) (lf 3309885) (lf 819750800968704134))) (node (node (lf 13490004101) (lf 1482805) (lf 59380608049220) (lf 139650057355316)) (node (lf 1237015) (lf 17114325151) (lf 8523735087) (lf 1237015)) (node (lf 999903581552459926) (lf 7315628109) (lf 141304358887647) (lf 999903581552459926)) (node (lf 385069) (lf 68725987057755) (lf 3342667) (lf 385069)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 139103053717661) (lf 139647641436176)) (node (lf 113809185431687) (lf 1107989974220161174) (lf 9076870068535266394278) (lf 15302459492)) (node (lf 7896026205551422750854) (lf 46734412128261) (lf 2056371) (lf 7896026205551422750854)) (node (lf 99517145063557) (lf 16040845519) (lf 3252619) (lf 99517145063557))) (node (node (lf 13221798021) (lf 12819226791) (lf 69825364418591) (lf 100066161770526)) (node (lf 1812127763) (lf 1126004372998078618) (lf 128108608430249) (lf 123159664394326)) (node (lf 981886983952629915) (lf 118211393151111) (lf 2039929) (lf 981886983952629915)) (node (lf 56628540203047) (lf 6241820693) (lf 3309861) (lf 56628540203047))) (node (node (lf 13356032135) (lf 11879702673) (lf 53332622934096) (lf 117659019165736)) (node (lf 117108525670547) (lf 69823216672799) (lf 8389501005) (lf 139653412798566)) (node (lf 34636831121431) (lf 1695939) (lf 1153060609606975724) (lf 34636831121431)) (node (lf 26940786663461) (lf 2040021) (lf 3309887) (lf 26940786663461))) (node (node (lf 110512261177481) (lf 30789882642452) (lf 130307497681061) (lf 117659958689846)) (node (lf 47832447049751) (lf 105015642808479) (lf 1076488969238724782) (lf 47832447049751)) (node (lf 53328528777233) (lf 15906480325) (lf 9445881521099734106302) (lf 53328528777233)) (node (lf 1532077) (lf 68725987057749) (lf 3309933) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 9298167940976811344028) (lf 100066027552796)) (node (lf 96217938911367) (lf 31339772813353) (lf 9076870067985174806694) (lf 16644636792)) (node (lf 10067542152) (lf 125908377247941) (lf 16980549861) (lf 10067542152)) (node (lf 125906229502117) (lf 6510223439) (lf 3350935) (lf 125906229502117))) (node (node (lf 2617319431) (lf 16040583343) (lf 140202699579599) (lf 117658348077086)) (node (lf 801725406134829203) (lf 33538661785629) (lf 1117020816129196200) (lf 15772336214)) (node (lf 33537319477269) (lf 13490512069) (lf 16980599003) (lf 33537319477269)) (node (lf 88859811120685952352403462) (lf 6376054807) (lf 3162411) (lf 88859811120685952352403462))) (node (node (lf 22541129293829) (lf 11879653521) (lf 17248821471) (lf 100067638165556)) (node (lf 14295474325) (lf 12819325111) (lf 139104127590573) (lf 138555109113976)) (node (lf 52231030431767) (lf 1925339) (lf 1153060609204256988) (lf 52231030431767)) (node (lf 3837174995301750308872) (lf 1117015867253227720) (lf 3211591) (lf 3837174995301750308872))) (node (node (lf 86321394720901) (lf 134152566751380) (lf 8707908163813707907236) (lf 138550679928886)) (node (lf 12282159251) (lf 17248542897) (lf 60480388137040) (lf 12282159251)) (node (lf 1351717) (lf 15906480269) (lf 9408965512754617893054) (lf 1351717)) (node (lf 1417261) (lf 68725987057693) (lf 3219847) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 69825498701915) (lf 123155772080156)) (node (lf 927837191354310790) (lf 1531963) (lf 8121032807) (lf 123159530176596)) (node (lf 10404369013426501148690) (lf 1630279) (lf 16443547829) (lf 10404369013426501148690)) (node (lf 1026915284316102788) (lf 114912858284177) (lf 3211543) (lf 1026915284316102788))) (node (node (lf 4765048839) (lf 3288719401) (lf 9371954918371161194702) (lf 138549069316126)) (node (lf 29139004465157) (lf 11658900734477227884572) (lf 1941739) (lf 125359358771296)) (node (lf 3394345040695296950284) (lf 15638077641) (lf 2072701) (lf 3394345040695296950284)) (node (lf 127005875314855) (lf 16577650887) (lf 3309867) (lf 127005875314855))) (node (node (lf 13490004103) (lf 12148170899) (lf 15504023779) (lf 125356405981236)) (node (lf 99516339626117) (lf 12819292319) (lf 8523735143) (lf 99516339626117)) (node (lf 105014032031887) (lf 6241787981) (lf 8523726910) (lf 105014032031887)) (node (lf 1044931881915957412) (lf 14967070875) (lf 3195211) (lf 1044931881915957412))) (node (node (lf 112711552868493) (lf 34638307581975) (lf 1892455) (lf 14362894422)) (node (lf 14429708439) (lf 17181425840) (lf 2023669) (lf 14429708439)) (node (lf 55528088969221) (lf 6375989319) (lf 17249050873) (lf 55528088969221)) (node (lf 4094009381) (lf 105180088500219139439820828) (lf 13087408144) (lf 4094009381))))) (node (node (node (node (lf 1106053) (lf 15906250925) (lf 139103322218701) (lf 126453501706256)) (node (lf 1171471) (lf 100617327796375) (lf 495453140528185382) (lf 14228717652)) (node (lf 100615985488007) (lf 1859779) (lf 2023651) (lf 100615985488007)) (node (lf 99517413531813) (lf 14966972615) (lf 3187075) (lf 99517413531813))) (node (node (lf 11074117765) (lf 12819243183) (lf 69825498701903) (lf 139648446742556)) (node (lf 936845489248256136) (lf 16845889723) (lf 8121032745) (lf 136353669906516)) (node (lf 102815008776339) (lf 127007486189767) (lf 16577781975) (lf 102815008776339)) (node (lf 30239321546759) (lf 745559) (lf 3293473) (lf 30239321546759))) (node (node (lf 13355835527) (lf 11215841098488869093392) (lf 53332690051105) (lf 13087604776)) (node (lf 12147925139) (lf 69823216705567) (lf 8389501029) (lf 136354743648356)) (node (lf 120956816408724) (lf 1679555) (lf 68726725247036) (lf 120956816408724)) (node (lf 1035923583082487942) (lf 2040023) (lf 3211583) (lf 1035923583082487942))) (node (node (lf 110512261111941) (lf 33538661720085) (lf 59380608049188) (lf 13087719478)) (node (lf 30238650327059) (lf 105015911309471) (lf 69826438291503) (lf 30238650327059)) (node (lf 999903581552427150) (lf 14832771277) (lf 141304358887615) (lf 999903581552427150)) (node (lf 483375) (lf 53332555816989) (lf 3178845) (lf 483375)))) (node (node (node (lf 1597587) (lf 1062946280693858444) (lf 139103053652125) (lf 86871887822876)) (node (lf 96217938927759) (lf 1107986125593821334) (lf 8781695141208057757862) (lf 15436677222)) (node (lf 1237141) (lf 1459212463857246212) (lf 1859763) (lf 1237141)) (node (lf 125906229469349) (lf 14966972559) (lf 3260675) (lf 125906229469349))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 140202699612375) (lf 13087522846)) (node (lf 10134659219) (lf 33539064504349) (lf 128108474212521) (lf 125358687682646)) (node (lf 981886983818403986) (lf 127008023044231) (lf 17249018089) (lf 981886983818403986)) (node (lf 56628540137479) (lf 50583239688212) (lf 3211559) (lf 56628540137479))) (node (node (lf 7305658333200028598407) (lf 11879686313) (lf 53332622934048) (lf 125355600674856)) (node (lf 117110136283283) (lf 69823216607263) (lf 8389500973) (lf 16644923512)) (node (lf 52229017165847) (lf 1794255) (lf 1153060609606975708) (lf 52229017165847)) (node (lf 3837174995301750325284) (lf 1843401) (lf 3350935) (lf 3837174995301750325284))) (node (node (lf 13490266249) (lf 270246767524872212) (lf 130307497435301) (lf 125356540198966)) (node (lf 47832446984199) (lf 140200551833775) (lf 1144045712696787118) (lf 47832446984199)) (node (lf 1297054836638056464) (lf 13758931085) (lf 9445881521099733975230) (lf 1297054836638056464)) (node (lf 1532079) (lf 53332555767837) (lf 3285391) (lf 1532079)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 9298167940976408625308) (lf 13423050780)) (node (lf 113810124955783) (lf 66524279136309) (lf 1908841) (lf 16913072252)) (node (lf 1269787) (lf 125908377182341) (lf 16980549845) (lf 1269787)) (node (lf 125905692565637) (lf 6510223437) (lf 3178761) (lf 125905692565637))) (node (node (lf 4764803079) (lf 16040452239) (lf 122609976598687) (lf 125354929586206)) (node (lf 1220629) (lf 68723570810925) (lf 1117020815994978472) (lf 136353804124246)) (node (lf 51129505521685) (lf 110514274869385) (lf 16980598971) (lf 51129505521685)) (node (lf 100617059377319) (lf 51682885550102) (lf 3195179) (lf 100617059377319))) (node (node (lf 1188959098322862084) (lf 797232803100295312) (lf 15101305041) (lf 13423247412)) (node (lf 12147925125) (lf 12819325087) (lf 1067481769849749676) (lf 139654620758136)) (node (lf 3468267126628559306766) (lf 1053962173398220994) (lf 2089087) (lf 3468267126628559306766)) (node (lf 97318121808009) (lf 6376104027) (lf 3227975) (lf 97318121808009))) (node (node (lf 95117487743109) (lf 1098977826827436180) (lf 9003056068993060733092) (lf 139650191573046)) (node (lf 14429642899) (lf 1556656) (lf 60480388137008) (lf 14429642899)) (node (lf 29140078370853) (lf 5436465223) (lf 17249067261) (lf 29140078370853)) (node (lf 3288703013) (lf 68725718556749) (lf 85771570872336) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 4228243471) (lf 53332690034719) (lf 125354795368476)) (node (lf 1187857) (lf 4228358203) (lf 7047274537) (lf 125358553464916)) (node (lf 87421711769747) (lf 56630687948871) (lf 16443416757) (lf 87421711769747)) (node (lf 1026919682631049348) (lf 1008921229322191048) (lf 3277079) (lf 1026919682631049348))) (node (node (lf 9597689991) (lf 3288719377) (lf 8265145767599913156766) (lf 139648580960286)) (node (lf 46732801187861) (lf 11658900734476825231388) (lf 1958123) (lf 15033262176)) (node (lf 3394471143134332092428) (lf 8560226109437932765320) (lf 68726792364093) (lf 3394471143134332092428)) (node (lf 127004935774343) (lf 1108007568553853078) (lf 3326251) (lf 127004935774343))) (node (node (lf 110512261111943) (lf 12550856883) (lf 1053968771944571074) (lf 126455917625396)) (node (lf 117108525670533) (lf 17114325175) (lf 7449927759) (lf 117108525670533)) (node (lf 105014031999119) (lf 7315529805) (lf 8523595838) (lf 105014031999119)) (node (lf 1044928033423917192) (lf 1126021967399051418) (lf 3244363) (lf 1044928033423917192))) (node (node (lf 95118293049477) (lf 34088619008038) (lf 61029808136231) (lf 15033983072)) (node (lf 12282159239) (lf 17181425840) (lf 2056437) (lf 12282159239)) (node (lf 29140078338053) (lf 7449731143) (lf 17249050849) (lf 29140078338053)) (node (lf 7315234853) (lf 105181121517887267174711324) (lf 13422952464) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2614485090521 0x9c6138850304f1 0x9c2148c2590519 0x37606e86db831a) (w 0x51236ec2cd0abd 0xb8c0f946df8412 0xdbc04146e185b2 0x155427f85508dc7)) (q (w 0x155621586dc8aa3 0x11d623a850108f5 0x11ee16581a304fd 0x16a42dc818303d2) (w 0x16142c585870b1a 0x143c24645a9800a 0x3b414046e58a12 0x3cc07c80108dcf))) (q (q (w 0x1bae27e82748dd3 0x1bb616b82e103e5 0x1bbe1e683d30d0d 0x1bc634a83cb0d4d) (w 0xf4434546f38dde 0xf3c34a43d187a6 0x19621e8c3d10d82 0x153a37ac6570796)) (q (w 0x1b6237bc5330aee 0x5822bcc5790afa 0x146437b46f985ca 0x1a2c1e5869c8df7) (w 0xf3c1e486868dfb 0x1ab2380c6fd0dff 0x1a22381c68b078a 0x1c1e1e18705879e)))) (q (q (q (w 0x15dc36b47038e06 0xa322bcc5790daa 0x9b236ac52505e2 0x14ac1464709852e) (w 0x1c36299854c8e17 0x1c3e33483cb0cd5 0x184e30980db0c31 0x9fa388c24f03e5)) (q (w 0x154a10dc21f0436 0x1524238421f86ea 0x1a1c06d86568a93 0x195406d866a8e27) (w 0x198406d86a68e2b 0x16f42f585e28e2f 0x9d238cc1e90686 0x33e067871b84ba))) (q (q (w 0xa3238ec18704e1 0xb9417f471f8582 0x7a42ca85be85ff 0x1c86292828c8b7f) (w 0xb74391c1bb0511 0x1c9e16f82fa8e4b 0x1962394c53703e5 0x184e30980d301aa)) (q (w 0x1682395c25904e9 0x80c0f945a18b2a 0x1a0e34180108e5b 0x1cbe1e283d30d6d) (w 0x1cbc34a83c70d11 0xba617481f28e63 0x15822dec5bd03d1 0x6fc0f0473389ba))))) (q (q (q (q (w 0x61c0f14735895a 0x18bc0084737849e 0x3f408080f70c5f 0x19f437486348e73) (w 0x1ba431947398e72 0x14ac14746e98cf6 0x96428c82748e77 0x3fc07a80108e7b)) (q (w 0xcac19386888e7f 0x1d0e1fa85448e83 0xbda3a2c0a70c05 0x10f23a3c22d044a) (w 0x59c0b0838707ba 0x1d2e299856a8e93 0x16e43a6c5f10b15 0x82c26c474f800a))) (q (q (w 0x177a3a8c47108ee 0x1d361a180050e9a 0xf7e091840507bd 0x164a3a9c4d308e5) (w 0x97c28845938b2a 0x1c6e065871a8b2b 0x73a3aac2c10abd 0x1d66252875782f6)) (q (w 0x14423adc25f03e5 0x14e40f9475d8a6a 0x1d861cd84508ebf 0x12298c5130a61) (w 0x5922c5c58d0b16 0x131c346458d8242 0x7043ad828c8ec7 0x1d9612c82728eb7)))) (q (q (q (w 0xbda3b3c1b903e5 0x1d3c0f4476984aa 0x16e62dc81e88e9f 0x1dae32481bd0cd1) (w 0x17fa2efc5df0685 0x1d40a4476d8736 0x1dc626a84728edf 0x16162c385850009)) (q (w 0xeda2c3c3ef089d 0x130c3af477381ca 0x1d7e21985748987 0x15b23bac25f0559) (w 0xc5c23b47778a66 0x1dee08f81468ef3 0x1df632684230ca5 0x1dfe35483a10d71))) (q (q (w 0x4523c0c0610145 0x2fc135478381ca 0x113a3c3c2b90f0b 0x131c2a0478982d2) (w 0xaac15485108f17 0x133c15b85428553 0x1e361d086868a23 0x4523c7c3d3079a)) (q (w 0x8bc04d479180a2 0x1e561f685448f27 0x1cc23cbc3a10cb5 0x156a3ccc52d0742) (w 0x1e64377479b89ca 0x1e66117809c8ddf 0x153417d84d50dc1 0x80c139479d8a66)))))) (q (q (q (q (q (w 0x1e7e103854d0a1a 0x156a3d0c08f014d 0xb6c0f947a389ba 0x13ac0f947a585aa) (w 0xc0410182708f4f 0x96c0ce82728f53 0x13414747ab83da 0x5d413847ad8096)) (q (w 0x1ec61c484ee8f5f 0x12323d9c4dd09ed 0x10b436e47b588ba 0x1ede2638542885b) (w 0x1ee626d831d0929 0x12523ddc0d304e1 0x94c37647bd8096 0x9d23dfc2fb0602))) (q (q (w 0x81c18047c18a1a 0x1f160e0828a8f87 0xab23e3c2d503e5 0xb7c14547c98242) (w 0x8c13847cb8a4a 0x10b431d40218042 0x19ac1d0866c8c77 0x1f3e250868e8f9b)) (q (w 0x1ac23e8c0a500e1 0xe8435d47d38742 0xe8438047d58d56 0x1f6622187070faf) (w 0x1242396c2270e59 0x96c39647db8086 0x9e6180827504f2 0x1cfe081867d0e7d)))) (q (q (q (w 0x2123eec22704ad 0x164c00247df86ea 0x1f8610384788b27 0x1a223f1c2c105f5) (w 0x70c14747e58742 0x1fa612286008fcf 0x9da174c2ef05d1 0x15b213bc51d0332)) (q (w 0x8b414747eb89b6 0x1f123f6c2590522 0x136c2ba47c58a52 0xa2411781668fdf) (w 0x149414847f185da 0x8e417b47f385be 0x10402280a08feb 0x1fe612285fe8fef))) (q (q (w 0x19523fdc2dd0511 0x19ca330c6610532 0x1986330829b052a 0x1b5612c80fb0da9) (w 0x9e428684bd0a99 0x15ca13cc2fb04ea 0x6722b8c5710a0a 0x1b8a2b9c0270412)) (q (w 0x1143cc46e38052 0x1e4e02287928f33 0xcca276c4bf09d9 0xc1c22f4333860a) (w 0xcc61828330860f 0xc6a18cc3030631 0x12fc277431b8606 0x135e25e84d688bf))))) (q (q (q (q (w 0x1ec225ec4bd09b1 0x34c13a44d9897e 0x134625c84d089df 0x6c2375c5090dd5) (w 0x5cc0da41b182e6 0x5ce0b981b2836b 0x6120c1c1710305 0x41c392418582e2)) (q (w 0x6ce02f8734820f 0x1dc2392c5150ea5 0x146c3bc47358a2a 0x1d6e294875a8ea7) (w 0x1e723b8c3f50f11 0x5c42d447798a2a 0x16462c8800482e3 0x122c4c5890009))) (q (q (w 0x16d40f440058b1e 0x16a62db81e88b1f 0xd0a0f4c5bb03d1 0x17741a145b58bb6) (w 0x16ee2f083428b6f 0xd0a2edc5e30685 0x17cc2c743438bca 0x16d62f985b48b1f)) (q (w 0x16a22c4c5f50b11 0x17d42db45a98bea 0x166e2f8859a8b6f 0x16c22d5c5f10b55) (w 0x17c42e945b18be2 0x175e2f885d68ba7 0x7a2002c5ef0009 0x17bc2dd41e98bde)))) (q (q (q (w 0x169e2f585a68b77 0x176a2c8c5eb0b21 0x173c2d145db8bd6 0x16ce2e785b28b47) (w 0x421a6c34d0021 0xc1400843038606 0xd1e1a38010860b 0x421a9c3530021)) (q (w 0x19e400845cf8c8e 0x178633d80108bbb 0x422f1c6850021 0x199c00845e58cfa) (w 0x17be34080108bd7 0x422f8c67f0021 0x3c1ab40118bfa 0x260048356801f))) (q (q (w 0x1e7a006c00d06ad 0x1d6c14443578a32 0x17d62bb87788be7 0x11aa2fec17b04d9) (w 0x5ec134464782f6 0x3fc07a83028ccf 0x19ee29484908cf3 0xa5c373467d837a)) (q (w 0x1a0614b826a8cff 0x1a32342c2e90e41 0x128c34f475b8946 0x93412987c68ef3) (w 0xec23cec30105f6 0x1fdc147479f8612 0x2a23d8c52b0216 0x8cc05047c78726))))))) (q (q (q (q (q (q (w 0xac1394233844e 0x1eae3d5825b0057 0xbec1ab822703e6 0xc3a3fec2790602) (w 0x15cc0a447ff8ba2 0xe8c3a6480184e2 0x5d4234474d874a 0x11a61d780b704e2)) (q (w 0x200e1b8820b09ad 0x14242a6854f04e6 0x81c39448058a0a 0x1d3a394c5510a9e) (w 0x15ba0d2c1a50356 0x14643fe474f8a66 0x5d40d081ce8ffb 0x96c3d58274900f))) (q (q (w 0x94c12681f28f57 0x13740d484829013 0x203620e855e9017 0x203e1ca83970685) (w 0x13da20fc41f089d 0xf7a408c4b90976 0x18221efc5350862 0x1342218c6cf1012)) (q (w 0xa32268c5db0bda 0x14ac12c810905ba 0x129c25286c68bdb 0x204e20e844e8d9f) (w 0x148c3a7481587c6 0x19dc172862c902f 0xb7416f863e9033 0xf8c20f48199032)))) (q (q (q (w 0x15341b884d6883f 0x207604880a49037 0x205a40fc5590899 0x205e2bb843905ca) (w 0x672409c3e71025 0x6a424248218406 0xb3421585609047 0x209e1b8854e904b)) (q (w 0x1d3a414c1a70505 0xe5c229482b8aee 0xb1e163855e905b 0x1b42417c4c708c9) (w 0x119a418c4b90a86 0x7a42e54833898e 0xc6a41ac29f05a6 0x15d218dc36f0052))) (q (q (w 0x85c2ae48378a46 0x15dc3864217842a 0x20ee00e846a9073 0xa1610a82130509) (w 0x150210ac21504fd 0xec242483d8972 0x10e431e483f8072 0x21061ad830e8c7b)) (q (w 0x20ea31ec63d0db1 0x14643b2417d82fa 0xd841b2846a8db3 0x11ae25d855a86cb) (w 0x156a41dc51f0d51 0x210e213845106f6 0xc0a422c4b908cd 0x6c0e84847805a))))) (q (q (q (q (w 0x20ee28c883a9093 0x1502425c52b0521 0x342f2484d86be 0x1ad635a800f0012) (w 0x113a2b8c2e50ae1 0x10742ed484f8856 0x10742ef4851884e 0x10e43184853884e)) (q (w 0x131c27d48558d32 0x21661c4857490af 0xefa1ccc39908a5 0x180242dc0e5063a) (w 0x217635286330f7e 0x124424582310389 0xc1e260830690bf 0x13b2015c02b04e9))) (q (q (w 0x1ec0a444c1846a 0x218e01e832290c3 0x1202432c1af0505 0x1142433c37b06ee) (w 0x2cc09844298852 0x105c1a4841490d3 0x105e1e58648882b 0x212435c0db04e9)) (q (w 0x81401283730286 0x1b820a1c0a3014e 0x9e23d4c57b0f52 0x21b62bf82798a32) (w 0x1f6a3f3c5290fcd 0x128c32747db8082 0x21be1f6844e8c9f 0x1dda393c5770e4d)))) (q (q (q (w 0xe6c27d48718aee 0x16142e8831090e7 0x5b41cd84528623 0x21de24e87b290eb) (w 0xf1432583a10c99 0x94c17b48798796 0x21e643c864890f7 0x21f606880610229)) (q (w 0x71404782250141 0x21fe20686f6844b 0xbe2440c4e30ab5 0x202417b42f9840e) (w 0x22160ba84669107 0x1cb2443c49908cd 0x222618082fb054a 0x9c413a825d108d))) (q (q (w 0x5ac3b048478762 0x223621287889117 0x148427483270915 0x223e0c78270864f) (w 0xec2444c88904e1 0x10342a94891862e 0x145438648938a2e 0x1a408a489589aa)) (q (w 0x22662898274912f 0x15ba1b6c36d09ad 0x782260c56b0982 0x1bb417b456b80b6) (w 0x227615c826a9137 0x9e244fc05b0229 0xa5c44e48a181b6 0x12f610684bc913b)))))) (q (q (q (q (q (w 0x21fa451c2550601 0x80c39a487f8a2e 0x229e1668738914b 0x77a454c0d3028d) (w 0xb7c14448ab837e 0x22be06d873c915b 0xab2458c2090335 0x3c2f04127824e)) (q (w 0x22ce352800d0012 0x22d606380d70bc1 0x22de06280d10bc1 0x22e60c7825b04e5) (w 0xa2a388c2490e21 0x14a42ca48bb8a52 0xb1416587188b2b 0xb6016819a917b))) (q (q (w 0x164a33ec45d0cf9 0x4ba45fc0bb0182 0x1d0a0b1c163054a 0x1ac1ea42a58572) (w 0x12ac33e4743822a 0x3bc41481828cfb 0x16f42dc85910b56 0x230e0ff85469183)) (q (w 0xe4611b839109d9 0x230e15b88c304d1 0x21aa13bc0d704ed 0xf1432048c58a3e) (w 0x2326215855e918f 0xe8432148cb8582 0x1ed60e087b48c87 0x1e22466c3ef0f11)))) (q (q (q (w 0x135c2a647898856 0xf842264407880e 0x23460b68760919f 0x156a469c4230f45) (w 0xf2c32148d58846 0x190632088c70c8a 0x227a321c51d1171 0x97c145464581fe)) (q (w 0x231e12a81e09173 0x235e1ba820d09ad 0x236608a806f07a9 0x1e82416c3eb1059) (w 0x108c227424b8496 0xffe1ae83fe8f43 0x1f223dac5290f69 0xb7c43848db84be))) (q (q (w 0x1ee42ad48dd8a4a 0xa2c072850f076e 0x1ee621185290512 0x12f246fc2df0e41) (w 0x15dc44a437586ea 0x225606d88b4897b 0x202a24dc49b0905 0x13f4402480b893e)) (q (w 0x134625c84d0900b 0x20ba423c51f108d 0x141c249482f8946 0xfdc426448f891e) (w 0x124e0bd870887ef 0xd0a36cc1870db1 0x19221f1c3e307d6 0x235c0a447cf8f9e))))) (q (q (q (q (w 0x60413648b58aa2 0xc4632083108303 0x38a46bc29f04fd 0xa0a470c00b000e) (w 0x7dc0c248e381d2 0xdd61ba802e830b 0x1aea36dc0db0db5 0x18fa472c42b084a)) (q (w 0x239647286350846 0x17722a3c3f50a8d 0x9d412e83cb0ad6 0x239e12480db0a3e) (w 0xbdc08682350f79 0x764259889b022a 0x7c4124874711ce 0xf341e083cb0db6))) (q (q (w 0x143c284872b111e 0x61c28f827504ba 0x7ca0ecc0db04e2 0x96c1e581d90d26) (w 0x36c138818704ea 0x5b430741d98a3e 0x5ac2fb41f18bf2 0x1e9a0f8c1f102d2)) (q (w 0x12fe2908495097e 0xa0413f803901e1 0x17662ec83248bef 0x113a2fcc5010761) (w 0x69236dc45106ba 0x19042c241a58c82 0x1632080048b0b 0x1d322c4c6410b11)))) (q (q (q (w 0x19042c9474d8c82 0x162e320858a8b27 0x16f22c8c6410b21 0x19042df45bd8c82) (w 0x16e632085b88b7f 0x16a22c7c6410b1d 0x19040f445a98c82 0x1c66320871883d3)) (q (w 0x22f23d3c6411069 0x190445f47bd8c82 0x190632088c0906b 0xffe1ff85bb0bd1) (w 0x16f2220c3d90881 0x1b9414745e98b22 0x6f4255848c917b 0x5ec32648bf88ba))) (q (q (w 0x20d41a148c18d5e 0xa3c0db81f291cf 0x23a6282850d0a6e 0x6c22cbc5850b2d) (w 0xd0a0d8c5b90b62 0x13f42a548eb8b26 0xff22a5c5330eee 0x2821fec5b50bce)) (q (w 0x179e030880900ee 0x138c2ad837909e9 0x108420d85de91db 0x108617485748837) (w 0x22fa477c1a10919 0x108c2af48f18a52 0x23d60bd883291e7 0xc9247bc29704fd)))))))) (q (q (q (q (q (q (q (w 0x1a4a2efc5df0bae 0xe8435248f98796 0x40c14746a591f2 0x1a4e1e2869291f3) (w 0xa0247dc1a904fd 0x1a4c35a48fd852e 0x5b41f784528d27 0x24062a9858291ff)) (q (w 0x240e14c81a903a5 0xd2c1a883550d25 0xd4608182888697 0x21ca1a5c6a50695) (w 0xac41344355898e 0x17662c985d88d27 0xa4e149831d0ee5 0xb6239802d08e1))) (q (q (w 0x452352c0d10229 0x424144477381fa 0x15e2cb8056920b 0x16e22cbc3210909) (w 0x142413945ab8b56 0x138438c490789fa 0x131c0bd88869213 0x241616e89049217)) (q (w 0x132626584c90e31 0xa2a023c0470665 0x69c2c5490d8342 0xac42a1490f8b72) (w 0x13d2489c7191223 0x16ba48ac4f903f6 0xd7427a45af8b52 0x5ca1aec4cd0a82)))) (q (q (q (w 0xd7438c45af8b5e 0xcec19b847486bb 0xcee3aa82f6866f 0x51a48bc2df05ed) (w 0xe6248cc44d07c2 0x88427c439987e2 0x2476077858a9237 0x167a2cbc1af0b2d)) (q (w 0x24862fb891f800a 0xefa491c20109f5 0xa5c14149258086 0xdc01e81d2924f) (w 0xde427c4929864a 0xdfc2ad43818702 0x171e2e382d29257 0x6160e8818503a5))) (q (q (w 0x7a615e81e90b85 0x34c40045c383f2 0x24be069873c925b 0x13d2498c57f0601) (w 0x12421bfc37706fe 0x1d5417d49338386 0x14143aa828c926b 0xd2c3d2828c926f)) (q (w 0x212600a88488f4b 0x5600a801b03a9 0xbea11dc23b0b71 0xb142af493985ba) (w 0x5ec0bb81709277 0x24f6044804e82e3 0x8ea49fc29f0abd 0x15c0e8423b8482))))) (q (q (q (q (w 0x162c2dc823b0426 0x1c220e8c1a5039e 0x13ea109c0c102f2 0x9c458423b86c6) (w 0x203c11d83428483 0x149416f882a8477 0x149416f874e9057 0x68402881d29163)) (q (w 0x5dc15a826e9283 0x251607d87429287 0x5ba4a3c51508ed 0x22c432a4949848a) (w 0x15dc17d48b18cca 0x19942bb88b09297 0x253607482809163 0x1ea61a587a905f5))) (q (q (w 0x7ca370c34b0dc1 0xd2c37641f38696 0x17ce1a585f28ddb 0x17d23a8c34b0ea1) (w 0xd2c39645f58696 0xba61a582e88e5b 0x1a123dfc34b0f7d 0xd2c00446858696)) (q (w 0x1ff61a587fc8013 0x1ca23cec34b0f39 0xd2c40447298696 0x361a5800c9013) (w 0x220a007c34b001d 0xd2c44448838696 0x1c461a587109113 0x108244dc34b1135)))) (q (q (q (w 0xd2c2f344218696 0x1d9e1a587668bcf 0x1b421a5c34b11d1 0x15ec3d448e9907a) (w 0x253e11c81ce8f53 0x119a4a8c51d09dd 0x74a3d7c4c70f5e 0x22c433140338066)) (q (w 0x22c637082fa8cc7 0x5ba4a9c301049e 0x5be2d285b9047e 0x8fe376871105ed) (w 0x173a2d2c57712a5 0x78a2e7c009001e 0x101a4aac89b0316 0x1c4439486430a6e))) (q (q (w 0x1464498824906ae 0xbec16a8710880f 0x58c0b349578602 0xba0b1c0f9012e) (w 0x1ec26b495980ea 0x256e0a4855300f2 0x17c2391c0ff0e45 0x7ca2f8c0c501a2)) (q (w 0x5240a380790242 0xbb417381f292bb 0x14340c7895a85cf 0xbb628c827504e2) (w 0x7ca2e7c00d0b9d 0xfbc313495b85aa 0x253410c817292bf 0x143410f496191c6)))))) (q (q (q (q (q (w 0x9d417681870106 0x37428c82710292 0x8fe090823e843f 0x95404142ed828e) (w 0xbb40a282f706e6 0x101a176c23f0dda 0x6dc0f944078afe 0x258e37687fb055a)) (q (w 0x190c257871103c5 0x3e408a4965831e 0x93c376496780b6 0x256a4b4c2fb0602) (w 0x136445f495b85b6 0x13da45fc5290cfa 0xb043fa496b89ca 0x1364246496d89f2))) (q (q (w 0x25c61ba847492df 0x1e2a3f7c4190fdd 0x62c39a497387f2 0x3cc07c86828e6b) (w 0x37438e82ec92eb 0x32c08f80b48e3b 0x13540f940cb84ba 0x72625681c892ef)) (q (w 0xbea455c4ad1155 0x1d8c2a049798dda 0x25ee10b896a8ec7 0x7ca02fc05f1155) (w 0x61c0f948ab8422 0x25f613a827104b6 0x138627081ad0905 0x1d42232c4f108c9)))) (q (q (q (w 0xf6420947518632 0x241e0c7890687b3 0x15d24bfc4db091d 0x11d21c8c1670722) (w 0x260625781910626 0xdd60c8831306ea 0x1e9a182c7ad0609 0x260e14187ad8432)) (q (w 0x1772175c2eb0b19 0x23aa2c6c0f501fe 0x17a2475c321063e 0xc744bf41af835e) (w 0x16ae2d581828bd3 0x7a24bfc3310929 0x261e14f898583fa 0x5c24c4c2950bf9))) (q (q (w 0x89c394417182f2 0x12f4370422785f6 0x9fa2b7c56f1317 0x22c24c6c1a9052a) (w 0x1efc306498f897a 0x15b41c6874e9323 0x1f0c26b474f8a66 0xbec1ab86ec8f87)) (q (w 0x206c39449319262 0x202412682530a6e 0x8c4144481b85fa 0xbec10386e09327) (w 0xc024cac3010e1a 0x1943524227844e 0x265e02e811480cb 0x21e24ccc0490921))))) (q (q (q (q (w 0x129c327499b8536 0x192625386488c9f 0x7824cec25f1175 0x1694332499f8e22) (w 0x25be4b784909343 0x17724d1c6d912b5 0x26960078009001a 0x22f24d3c49d0d89)) (q (w 0x236c0f948bd8a52 0xb4101847291b7 0x17a60d085e8805b 0x17ca4d4c4ed0eed) (w 0x14dc4bb49ab85ce 0x135417388da92ef 0x5c413448db8aa6 0x153c4bb8550935b))) (q (q (w 0x26a63a789a892ef 0x24223dac4eb0f69 0x5dc134490989be 0x1dbe068876e935f) (w 0x25fa1eec3dd0261 0x26604c8095046e 0x9da11bc0d5116d 0x1284481427784b2)) (q (w 0x10862928420916f 0x222a1bac06706e9 0x14544bb49038856 0x58e005816292ef) (w 0x13224bfc5771329 0x12ec48444c98972 0x26611780989213 0x2582117c50d126d)))) (q (q (q (w 0x145446d40038006 0x5c614a817091b7 0xdb238dc5190e35 0x154c1d8846f0416) (w 0x146420682750a1a 0x58a070c0e104e2 0x3143bd4163869e 0x8ee408823a86db)) (q (w 0x1baa237c4a30f5d 0x1f0c2a647af81a6 0x138c26e85d88f87 0x2046413870c8bb3) (w 0x74c0e7801700ad 0x4a609482ac802f 0x1eaa091c12302c9 0x2fc32b48278a32))) (q (q (w 0x143c14649378c2e 0x128c4d345078a0e 0x22fe11a88be92c3 0x6d24cac49d0d1d) (w 0x10242e741b5806a 0xb7c3a745cf8802 0xbf41268728934f 0x26c628b86f68e53)) (q (w 0x203a4d9c6330c7e 0x156a4dac44d074e 0x5224dbc3b70bb2 0x59a06fc07501be) (w 0x7dc27d49b98122 0x6443a949bb83fe 0x1b94149475388ba 0x156c16084db091e))))))) (q (q (q (q (q (q (w 0xa4e29484230abe 0x16f2247c8bf11e1 0x22ea372c2af056a 0x136c16084950a1e) (w 0xedc2ad855f063a 0x17a42ad48bf8a52 0x336066877a8bd3 0x3bc141803d076d)) (q (w 0xe2400683308ef7 0x1d9c18a8491091a 0x141429b85350762 0x14d6255845d0a2e) (w 0xc54006800f0605 0x6f41494303862e 0x5ec0bb8640862b 0xd141a4843e8c83))) (q (q (w 0x16142cc80c2887f 0xc5625683148b0b 0x28a2ccc3a90b09 0xea40b847678112) (w 0x3bc41449bd8e12 0xa024dec9bd1053 0x26f4162893f076a 0x1e7e05b879e876b)) (q (w 0x16424dec95b0be5 0x59a4dfc0b9017a 0x26fc372445588aa 0x35420688b4937f) (w 0x269e29289a69383 0x23ac4e1c0bd0301 0x271e16485ae938b 0x191a4e4c0ed076d)))) (q (q (q (w 0x20a44df479f8f3e 0x22d24e5c47b0e12 0x170c00a49cd816e 0x24fc1d485c38b0a) (w 0x20a4211847b1396 0xea416289ac9397 0x26b6235855f1052 0x73a4e7c3cb0d19)) (q (w 0x18a20dac1d5036a 0x27460b482fd05ca 0xe6c314881d0bf5 0x113c22984250726) (w 0x135c103820d13a2 0x18441b883e10b9e 0x145c43f870d0dee 0x5b44e086108b9f))) (q (q (w 0x145c39485fb0ec2 0x1df4329855f0582 0x18a2329c3b30b9e 0x5b40b485fb0f7e) (w 0xf84206844f0c22 0xecc2e7877d0ca6 0x266c3cf85fc8b9f 0x21ac33245fb8a2e)) (q (w 0x1b24262850d0bf6 0x145c37b85510a9e 0x145c29987c28a9f 0x18343df863e8aa3) (w 0x1544313839b02d2 0x21022a8c44f089a 0x5f41ad841b0ba6 0x5ec2fe8647108a))))) (q (q (q (q (w 0xbfc21286370c56 0x1c3426284d7040e 0x26420bec64f0742 0xecc0be88e50736) (w 0x124c09a866682fb 0x18dc315860f0ba7 0x81c17c82ff1032 0x2062103c70d09ae)) (q (w 0x5b4306881b0ba6 0x81c36486270cca 0x5f6212817d08a6 0x5f44cd82990cc5) (w 0x145c29e85510832 0x153c204840d07c2 0x5f63fe864f0b9e 0x5f60be84231269))) (q (q (w 0x1a62103c3cb0cd1 0x4dc13542f98796 0x135e1e5863085ff 0x5f617c898f02f9) (w 0x2f405c803500ad 0x90c4a181d5039e 0x11ac409871902ee 0x129c16388430db6)) (q (w 0x185a01ac4230ec2 0x3ec3fd40b98796 0xed413389ca8a9f 0x108c253846b135a) (w 0xf2c39485fe84cf 0xf842af82c10a2e 0x5f4211844f0ec2 0x24e420681f0876b)))) (q (q (q (w 0x154628b82270f3a 0x99c2a883a10e1d 0x173e1d0853d082e 0x173c1d088a10de9) (w 0x9e20bec3b502fa 0xa642a886610e2a 0xed40be899b10f2 0xec20bec52d0742)) (q (w 0x5f43eb43b581b6 0xec41e5831a82fb 0x103428b80d50292 0x8be11788928637) (w 0x1a3c42387db0151 0x202c28788090ae6 0x21ac41382710dd6 0x17fc32b873d0cd2))) (q (q (w 0xf2c28b84b70e26 0x17f22a8c52d0742 0xbe42a886670276 0x273c2bb839307c2) (w 0x113c20b817d0736 0x4d42fe413b88a2 0x97c44141358cce 0x173e29482dd051a)) (q (w 0x20242a9820b1135 0x21ac41382710a1a 0xf2c2ff86570c62 0x36c37a45d38a2e) (w 0x4d40b4816d0ba6 0xf841d084170276 0x15cc05245d3889a 0x24441382711012)))))) (q (q (q (q (q (w 0x17fc32b8631134a 0x100420483cb0e26 0xe842bb82f90aa2 0x5f409a85d30726) (w 0x4ec0b4816d082e 0x4d643d85f28123 0xb7407d87a30d8a 0x23ca200c5770d92)) (q (w 0x209c44184098582 0x100433782670cba 0x181431b85770d92 0x4ec0b681690122) (w 0x105c0be83a10a7a 0x4ee2bb82f88123 0x16408a44018846 0x5f420080908aa3))) (q (q (w 0x24418d80b88123 0xea43bd85928123 0xe5c1f9844c8ba7 0x137c18f84808be7) (w 0x137e23586d2863f 0xd4404829d05a1 0x157c3cd82c105ee 0x14f42ff865704ce)) (q (w 0xd6228839b0742 0xd406d8551108d 0xedc07283cb0bfe 0x1e8c2ad84f31252) (w 0x16ec2db85cb0baa 0xe542bb84df05f2 0x11441f083e70736 0xffa01ac401089e)))) (q (q (q (w 0x11ac42183ff874e 0x14f422784510276 0x5f420b80350742 0x1b6a01ac17d0802) (w 0xd60be80350802 0xd42ddc3cb0c91 0x21ac12d8882806b 0x61409c82fe8b97)) (q (w 0x401e8037089a 0x17cc49485df09e6 0xde28b85ca8003 0x195c13385cf0cd1) (w 0x41db80e5006e 0x16dc16085ad0baa 0x22042af855b0bb6 0x137c1d0853d074e))) (q (q (w 0x5b42ff85f30aee 0x1e8c34781690c62 0x105c230813b0796 0x100401a817d0122) (w 0x16344de400182fa 0x3540a480df00f2 0x3ec262822e806b 0x240c1cd863109f6)) (q (w 0x19a401a87f90bfe 0x384347865704ce 0x14f430b87a3081a 0xbe420b83cb0742) (w 0x108c0be85770002 0x16ec0be857705f2 0x197c45786708003 0x44cd86f4806b))))) (q (q (q (q (w 0x22bc38740378742 0x21e414c83a1006e 0x5a431f40018002 0xde4b485a50c4e) (w 0x18fc1f389c51391 0x1b2426f86270d9a 0x1b6c1d489691362 0xc6c01b844f07c2)) (q (w 0xf9c2ef40918002 0x272426f862706ee 0x2444d989b108fa 0xf8436d83a10ef6) (w 0xdc2288969089e 0x7644d080010636 0x4dc34040918002 0xf9c40740df8272))) (q (q (w 0x24209bc451089e 0x13444bd40918276 0x1c24340817f0dca 0x176c2e980bd1386) (w 0x210c2358813026e 0x5f605c81398db6 0x7220bfc46b1369 0x29c0f181db0112)) (q (w 0x5d412a806d0496 0x270c38486050d1a 0xe4c0bf85d3017a 0x5b426b80df089a) (w 0x5f405c86dd04f6 0x244000831b0a7a 0x40ec83a10dea 0x255c2d286768123)))) (q (q (q (w 0x119205ec0010276 0x17444e1855b061e 0x114423588130b6a 0xc5431040df8db6) (w 0x1e8c06f861702fb 0x37e421870f139e 0x18c418a87a30c71 0x1e8c3b4860682ff)) (q (w 0x3ec16e87fb037a 0x5fe0b4816d02fe 0x5fc30b87a302f9 0x41d080df0e1e) (w 0x37e04880bd0636 0x1e8c01a83150cad 0x24405e80df0caa 0x161201ac00103b2))) (q (q (w 0x225c2ff40918036 0x18c407d8896817b 0x37e1e586690bfe 0x4360df80b30219) (w 0xe6c09d88a30bfd 0x4ea0bec6dd0796 0x18c432b89690272 0x11440ec817d0a7a)) (q (w 0xcea09cc3cb0002 0x16942ff869904aa 0x409c816d0796 0x1a441ca83fe8273) (w 0x114422786db0796 0xda09dc3a10a7a 0x1b7417c857710fe 0x8fc03f85dc806f))))))))) (q (q (q (q (q (q (q (q (w 0x259c0a48147019a 0x135c05c80d50796 0x33620680b880ff 0x4e409d803700fe) (w 0x22442c640378002 0x62c4ad4139822a 0x17740dd872303b6 0x95409c80d90192)) (q (w 0x145c1cd85ff00d2 0xf841e586690796 0xd40008451089e 0x1da40084035806e) (w 0xb7408380d90192 0x5b438784d701be 0x1632008c3a102d2 0x52433485ff00ea))) (q (q (w 0x2e406a83cb017a 0x44066807f02d6 0x460008037006a 0x12ac034825512a9) (w 0xe840ec86f4806b 0x4600882970002 0x1ee201bc1d90cad 0x1a3c3b5855f0582)) (q (w 0x19a42d286990f46 0x4400083cb0396 0xde1e580368023 0x15c203fc0e91239) (w 0x169400040bd8aee 0x4421182f9019b 0x37e1e589948023 0x18c209cc3cb0eb5)))) (q (q (q (w 0x1d842ff413b8dba 0x4e41e5813b006a 0x37c10380110002 0x4ee066801105f2) (w 0x33409d842305f1 0x37e06f8010819b 0x18c209cc1390021 0x5a40b685ff006a)) (q (w 0x255408681e0806b 0x20c0348255022a 0x5240a3889309a6 0x185c20680d50a6a) (w 0x1d4c39a83cb006a 0xecc06f813908ba 0x33400884970002 0x267c16a899c806b))) (q (q (w 0x1c8c174848e819b 0xe2439a83cb0662 0x4e4478867d08ba 0x4424b803501be) (w 0xf2434583b30002 0x4643b86988003 0x1dd2000c3cb0001 0x2ac2c2403585aa)) (q (w 0x4362c785c081bf 0x4e61e680010d29 0x104209dc38909d9 0xd9c22b817d87b6) (w 0x5fe0548149028a 0x61634883c50d65 0x72625d84a10905 0xa8a0ecc1a3121d))))) (q (q (q (q (w 0x129427b41198232 0xfc04d422f898e 0x4440b28161071e 0x141428487c88137) (w 0x92e3cb8658847f 0x22ca133c3a10bc1 0x1c0a16ac6b50742 0x138c2b042ff8742)) (q (w 0xb74385430f884e 0xc6e29b8126862b 0x1d3219dc2b7135d 0xe8433543778032) (w 0x2ec060892087ff 0x10361e285dc8803 0x546226815108a5 0xa02208c3cb0bc1))) (q (q (w 0x4341234417914e 0x91e162855c821b 0x115e24188630901 0x1502232c3e50a81) (w 0x13342a0448f87da 0x115e2eb8456894b 0x13ce17d872d0601 0x103435a83a10821)) (q (w 0x26941a98347069a 0xd361a3834d06a6 0x1c621a9c2030fc1 0xfa415982bb12f6) (w 0x6f425b42b387f6 0xed215dc4950916 0x1243e543b58a3e 0x1eda024c2590fe6)))) (q (q (q (w 0x131c2a088ed0566 0x31c06b85e48567 0x18402c85e487d3 0x16c03185e487f7) (w 0xbe617c86aa881b 0xa0a208c5190f81 0xe1405044fb8352 0x266442f45178152)) (q (w 0x100c28b80088a6b 0x117433d45178816 0x4a629d81288ae3 0x14ee05780b30289) (w 0x7621edc3db0261 0x260c140458f8562 0x16ee2c182fa8b6f 0x16e22e0c3f51119))) (q (q (w 0x7dc443445788ae 0x5120fbc4cb10ee 0x98c05a45cb8242 0x42429583be8ba3) (w 0x177e41f88648ba7 0x15be2bb85230add 0x1d9a143c287077d 0x41414745fb80b2)) (q (w 0x1132082c52b04c2 0xb42278c55b09e2 0x157c2ad8221127e 0x15d2168c5db0b9a) (w 0x117a1dcc3b9077a 0xdbc18c43bd846a 0x34c30b40298052 0xae42a2436f8cae)))))) (q (q (q (q (q (w 0x3fc07a85e088bf 0xcc41c388588b9b 0x14a41948932870f 0x14a419789328bb7) (w 0x181e07f87e68c0b 0x196c35c87870c35 0x1e1c30b460f8d36 0x1a52308c6870d2e)) (q (w 0xe8435b46298c92 0x97c396462b8d4e 0x191e2bf89308c7f 0x10f61a283490879) (w 0x259c37480cb0bc1 0x3760a580d301ba 0xd322a8c0f90aa1 0x14740cc827504ba))) (q (q (w 0x15dc4d3464984e2 0x33e28f80ce8c9f 0xc522f3c1ed0bcd 0xb5c18d41098212) (w 0xc5614a847a85af 0xaea18dc0fb0b9d 0x128c15942bb8a52 0x11ee14a86408567)) (q (w 0x272168c46b05a1 0x173e05480a30452 0xd32320c2e91171 0x7fc13440098012) (w 0x1a7a329c2b70a86 0x256c14546558742 0x85610a81ce8517 0x11da32cc16d0bfd)))) (q (q (q (w 0x9c232dc4a90626 0x4350465d81ae 0xdf4495465f8742 0xd861b084a486fb) (w 0xde61bd83790ab5 0x1142252c2970ca5 0x194e1cd816b084a 0x192a330c24d05ed)) (q (w 0x121a328c6510002 0x48a243c2190442 0x127c3d941238866 0x3d413088de8867) (w 0xcc402587488cc7 0x13641c48099046a 0xcc64a484f88133 0x1c221c4c3cb0d2d))) (q (q (w 0x136614b8269137e 0x96406b80c70609 0xe841e286b8860b 0x1cea332c3890d52) (w 0x3f43c8466f84b2 0x199633286968ce3 0xd0c3de85a10bed 0x3321a1c3a3074a)) (q (w 0x5ac22940cd837a 0x1fbc27c416b8736 0xf1412545a1889a 0x92e32b86f50756) (w 0x203a2dac5b50ffd 0x51232bc4c708ca 0x130c2ca467b86e6 0x12242ba459583e6))))) (q (q (q (q (w 0x21342264489877e 0x216c242467d87e2 0xe942fb46b58506 0xa8e16282a28d6f) (w 0x6600c801f03a9 0x432362c20d0fbd 0x43627a84f903f6 0x2332023c38b008d)) (q (w 0x17920fdc63511ca 0x22403b8743018e 0x1bb405380a902be 0xdda0afc7bf05ea) (w 0x17940ea83af0062 0xa6425380b702ea 0x9d4015827305ae 0x1da412d82390c9a))) (q (q (w 0x1ac0af888305ee 0x14642f983950d12 0xe4c1d5852d0d66 0x113c0b68603089a) (w 0x1ef216bc6ad07de 0x157c2ad82b506f6 0xebc1d1835b0d02 0xdde1f7844d017e)) (q (w 0x22436281431201 0x14141fd85e50bf6 0xa4406380d709fa 0x1b5416e80fb128a) (w 0x129c00c42918f7e 0xe54326874d0532 0x224053823904aa 0xebc2f2835b0062)))) (q (q (q (w 0x1acc05b80c701ae 0x1aba1bdc06b0726 0x1ce4138819908de 0xeac296837b0e86) (w 0x19941ea86350d5a 0x18d4148866d05ae 0x5b40b483930c06 0xeac296844f089a)) (q (w 0xa46356861b07de 0x4a216bc2990c99 0x1ce2094c88304b6 0xdee3a182710326) (w 0x1adc018830d123d 0xebc2f283a50686 0xdec05b80c701ae 0x1cdc3268299061e))) (q (q (w 0xb9437686bb03ea 0x1acc33681290582 0x1ab4296806b0296 0x1992186c3cb0d36) (w 0x1da4357882708de 0x35c00386491106 0x64c376437b8e5e 0xa421bdc65d06f6)) (q (w 0xb521c5c1670832 0x1f41ce833d061a 0xbd4376815f0142 0xfbc044838b05ba) (w 0x34c063861b0bca 0x1ab41bd87390e86 0x1a6c397852d079e 0x1efc0a5806b0796))))))) (q (q (q (q (q (q (w 0xe7c1c1816282bf 0x16405380a106d2 0x31c44c40a18112 0xda4042416384ba) (w 0x7ac1268233014e 0x8560d18214849b 0x9c216ac6430495 0x1aa2186c6ed032a)) (q (w 0x432a433d87de 0xdee13187c886d3 0xd321c1c0f30699 0x21ba1c5c275018e) (w 0x19f43de45058846 0x88a2fdc4a50abe 0x86c27381ad042e 0xac42a241ad8596))) (q (q (w 0x118c0188310842f 0xd341d28363003e 0x3443848541075e 0x118e1f680b7018a) (w 0x23f41418219035d 0x259c1c141af852e 0x9c40c6838391b2 0x1b8426182ac89cf)) (q (w 0x200c138464383e6 0x259232ac8390df6 0x9841a646b780de 0x5941c781608d8b) (w 0x33625680cc871f 0x1aaa364c0f50699 0xe8430c46cd8742 0x10ac27846d38c36)))) (q (q (q (w 0x23aa278c3ed0a82 0x7fc13746d58752 0x19720ffc2b70a86 0xfd430c41938326) (w 0x197c358426f87da 0xda61b486ae8a87 0x19e41a682610e41 0x19e61d086ac8cbf)) (q (w 0x51236dc1c30699 0x5f40a246f587b6 0x1c2e00180c282fb 0x1002386c5111225) (w 0x1006140827f0072 0x1a72387c1010699 0xadc2c747158cf2 0x1a341f6878a8b1f))) (q (q (w 0x2ec060858e8e53 0x1cd644c824a8e5f 0x15b424a822d0389 0x81404241c589d2) (w 0x22042c0a70146 0x1d2a004c00f001a 0x1232006c4e9086a 0x22007c4910132)) (q (w 0x209204cc405081e 0x53c47e40a389ba 0x53e226845302a2 0x92a116c2851235) (w 0x10ec4dc402b8056 0xde41d18718850b 0x113433e8201059e 0xfb42a0855f0a8a))))) (q (q (q (q (w 0x92a167c42b058e 0x1ef4168427984f2 0x109c22642d18abe 0x34c125440586f2) (w 0x97612e824a81a7 0x13a636880010d45 0xbd439981b30a85 0x1802368c3b30582)) (q (w 0x1b44399c76911a2 0x3742738619112a 0x10b4319896901bb 0x194420387150846) (w 0x14f414b82990496 0x19461d0852d0766 0x108c29683a101b9 0x3761d9857f0e2a))) (q (q (w 0x261402f81ad0d41 0x24ec340870902ea 0x1c8c470866b0266 0x186202fc0b70496) (w 0x13a402f82370e66 0x1c5421183a10a7a 0x176202fc3b30002 0x156c33583a90ef6)) (q (w 0x39407d8013076e 0xecc29688d90706 0x102402f43838846 0x1c541d080dd0706) (w 0x17e1d980010afe 0x1f3406687a30d41 0x1bc02f8633085a 0x15fc38a84230742)))) (q (q (q (w 0xff202fc3b30002 0x1504476836507ae 0x1de4263855f0566 0x1a8c0ba81950d3e) (w 0x37610d8222819b 0x92a0c3c1870495 0x9cc125421b89de 0x9ce13a824a8447)) (q (w 0x92a06dc0db0495 0x994071427184e2 0x31e063824a81c7 0x92a06bc0d70495) (w 0x146412542758a26 0xe0e28f824a86cb 0x92a1ebc51d0495 0x964125418d831a))) (q (q (w 0x96e12d824a84b3 0x92a0c7c18f0495 0x6641254195832a 0x66e132819a8333) (w 0x92a0cfc265033d 0x1d9412543fd8a62 0x13be3f9824a8813 0x92a010c0210495)) (q (w 0x1eac125435786ae 0x1466402824a8a27 0x92a234c4690495 0x212c125451d9076) (w 0x14c639e824a8a3f 0x92a2adc72b0495 0x1bec125457f8bda 0x17b6400824a8bb3)))))) (q (q (q (q (q (w 0x92a368c8470495 0x222412546fb911e 0x1c8e457824a8e2b 0x92a395c8950495) (w 0x1b6412547339152 0x1cde3f6824a8db3 0x92a13bc2770495 0x1ea4125473b925e)) (q (w 0x1d26496824a8e7b 0x92a237c46f0495 0x32c125474b92a2 0x101e203824a8197) (w 0x92a3a9c86d0495 0x1bac125421f843e 0x1c7638e824a8dd7 0x92a3b0c7bb0495))) (q (q (w 0x99401640e181c2 0x1d964be824a805b 0x92a3b3c7af0495 0x209c125471b8e36) (w 0x1dae13289368ed3 0x92a3bac9a30495 0x241c125477d918a 0xed61da824a8f23)) (q (w 0x92a208c4110495 0x99412040cf819e 0x126024824a8483 0x183a323c6470495) (w 0x1924125426584ca 0x1926337824a8c1f 0x92a32ec65d0495 0x139c1254305860a)))) (q (q (q (w 0xa46148824a89cf 0x92a1f4c3e90495 0x4a4125415f82be 0xc36186824a8253) (w 0x92a0c9c1930495 0x58c125438b8716 0x19be35b824a82c7 0x92a32ac6550495)) (q (w 0x1bbc35340cd819a 0x39c0bc858e8497 0x23f413f86810e12 0x196e22e865a8d6f) (w 0x117a3cbc78b0d5d 0x1c5439943f987f2 0xb0c16485bc8f37 0x142c8859f01e2))) (q (q (w 0x3c60688958800b 0x100e201840b0011 0x128c326818f0d5d 0x1c1c356418f894e) (w 0x18cc1d086348b3f 0x1ea63e9824a8f3f 0x1eae263888504e1 0x17a614185e9076d)) (q (w 0x1dd4355842d0cd5 0x180412a82f70b4a 0x14623bac69b0ca6 0x15f425883fd0f22) (w 0x101e203869c87fb 0x2bc058834b12c5 0x1b64083802b069a 0x2be1b282590ab6))))) (q (q (q (q (w 0x1694355865100bd 0x18cc057866b12d2 0xff435384070eea 0x4c4db405f8d36) (w 0x2be2f080e50ef6 0x184c38d85510e86 0x1a6c1d484430c32 0x1d0c12e80ae8163)) (q (w 0xea422182730aa2 0xe7404240af8d36 0x59c094843d1166 0x24f40d0827f0582) (w 0x1cac37483290112 0x2c409980af01ae 0x110c319855700d6 0x19443d186a106ca))) (q (q (w 0x154a042c69b0d4e 0x184c26283e10822 0xe6c4688873089a 0x129c04286010fd2) (w 0x192c1b2857d0d4e 0x1f72042c3c500be 0x1efc18082fb06ae 0x18cc1e2805f010a)) (q (w 0xb0437785ba810b 0x21422185570abe 0x191c34e84230e02 0x1a6a042c42d0c66) (w 0x12042c085078a 0xe94141827f0bbe 0x7b437a8148815f 0x69c07582828163)))) (q (q (q (w 0xefc07e886881d7 0x2cc1a641078552 0x4a619f81150096 0xcfe06880c5068d) (w 0xd1e1d783630685 0x167a1a5c0270105 0x1cfc277435787da 0xff61e58688873b)) (q (w 0xfea13bc2770e7d 0x1ae2203c27304ba 0xc0435785771066 0x5d43968195031e) (w 0xb6439886e104e2 0x180c0358688831f 0x14ec1f0811502d6 0xa9430d80b10292))) (q (q (w 0x15dc2bd86b90d5a 0x1b8439682090602 0x63c172863505b2 0x12c61fe869a887b) (w 0x151413f87090e5e 0x193439882970d66 0x39c2c7854489df 0x13bc0bc827f11fa)) (q (w 0xa5c31a86b30c9a 0x5ac30144ef8e62 0x9fc0d081db00d2 0x13bc1278731052e) (w 0xb9431a86e10582 0x13bc1ab84b089df 0x71221ec43d031e 0x1ac404c800b0e82)))))))) (q (q (q (q (q (q (q (w 0x81447d88b50162 0x193418084fd0a02 0x15dc4bf84bd0a66 0x1ab421e86b90b4a) (w 0x1b84160827b0e0a 0x1cc40c7829705ca 0x71625e88c08017 0x2fc13287090b4a)) (q (w 0x186c39882970d36 0x63c00583fd040b 0x227435c400b8dc2 0x9b20c7c7310b4a) (w 0x1a0415c86b9038a 0x35414b861b031e 0x2dc39886e101b6 0x262c35c418f8016))) (q (q (w 0x1acc32688c10d6e 0x1c2417286350582 0x10340ed41c5852e 0x9fc0d081c5049e) (w 0x81438480c502ea 0x2dc37082c1052e 0x716398818f0016 0x114c1c9839b0e89)) (q (w 0x93c20681db008a 0x54c09e4045830e 0x202405480730502 0xe4c1cd860307f6) (w 0x193414c84530b0e 0x186c1f78169008a 0x71406983e9018e 0x63c34d87070d5a)))) (q (q (q (w 0x1b84160800b016e 0xb9431a82d90e62 0x874110827e8017 0xbb431a4045852e) (w 0xd5c132816b08c6 0x1cc414b86b90756 0x1abc4c083cb0d36 0x1ae443984c5098e)) (q (w 0x215c35741538d12 0x180c1cd815305aa 0x95412787110d5a 0xbec17b857b0472) (w 0x1aec2d286b90016 0x63e29683d482a7 0x5ac0d088c70c05 0xdd40728739124e))) (q (q (w 0xd5c356846311b2 0xa5c34d870704ca 0x1abc037866f0796 0x54c24b84a30d12) (w 0x1cc429685a50d72 0x1f242e741538d76 0x158c28182411012 0xbec01684750c06)) (q (w 0x13dc27c84c50736 0xca419c833509b6 0x117429a8327091a 0x6a435885210952) (w 0x45407289270342 0x1cc4253800b04f6 0xcda016c2390c9a 0x12a422e8491098a))))) (q (q (q (q (w 0x1ac40ba88730a42 0x22dc0ea86030342 0xb4028806b03a6 0xa6413284a708c6) (w 0x1c1c356853d0c9a 0x1a2411c87310756 0x2c17b81530d76 0x11427c402d8d76)) (q (w 0x12c20e2c4a7047a 0x129c47a86af005a 0xb639881530c9a 0x2c016894b0d71) (w 0x96c25f402d8d76 0xf5c22e804b04e6 0x11bc357404b8c1e 0x6a408a86b10096))) (q (q (w 0x7540e780510342 0x8e40ba82030d72 0xbec17b82710aee 0xa6400580b70097) (w 0x193435d802d094e 0x12a102c73102a6 0x193425382990016 0xd843a6404b8e62)) (q (w 0x8e435c83810032 0xebc17d82f70aee 0x1c1c14886ad07de 0x36c30d80310d36) (w 0x81402580d307d2 0x129c14c800b0d66 0x193439886bb005a 0x974139400b82a6)))) (q (q (q (w 0xe743c486ba8033 0x1c1c356869b07de 0x213c005402d87fa 0x18d40b4802d0cda) (w 0x186c1f783d502be 0x14b43a180d301ae 0xff438386ad0d36 0x57c1ea402d8e62)) (q (w 0x1ab434d852d03f6 0x186c2ab87310e0e 0x6642aa87388097 0x2c02580d304e2) (w 0x1ab401682770cda 0x105a016c3fd0e0e 0xf5402e811501ca 0x97413881990bca))) (q (q (w 0xf5c29680d30436 0x2c39883fd0e0e 0x186c1f788748097 0x1bec16b41538d5a) (w 0x1a6c0a980d30096 0x180c39883fd0e0e 0x1d2c0a9404b805a 0xff4383869b04b2)) (q (w 0x19b2016c02d0c06 0xba016c02d0096 0xbe0cb8479041a 0x12e22883990835) (w 0xb1a0a9c63b0dad 0x102c43041978856 0xf601e81b0840b 0x6c602c81010229)))))) (q (q (q (q (q (w 0x13e2106c1990cb9 0xe447e42218fea 0xdac0be403984fe 0x16ea0bec4150052) (w 0x3040c042418dda 0x6360c6827084cb 0xc1a13bc2c30dcd 0x1d741df846d065e)) (q (w 0xb5620a83710826 0x189216bc4c30b41 0x52216cc26f067a 0x21d4300417d82fa) (w 0xe3c3c9816085db 0x18041d08602860f 0xd141a78412866f 0x1c9c005866c867b))) (q (q (w 0x35c23743458aae 0x19b4393839d0d72 0x1abc39885570016 0x128c398436b805a) (w 0x1e2a1bac02d0d5e 0xb4357835786ae 0xdae1b586ba8703 0x186a1c7c02d0f2d)) (q (w 0xb41f083f50e92 0xe3c1c0869b006e 0x155c0fd84b08703 0x1b7433641fb86d6) (w 0x18d40fd861b0e76 0x7ee1c086b906d6 0x1a241cd815f0c05 0x1c743a483e1089a)))) (q (q (q (w 0xe3e0fd802d01a6 0x894405800f0d61 0x15cc336850f096e 0x101c13886eb10f2) (w 0x1c8c3be83cb0aa2 0x1a6c30180db006e 0xe3c30d829111a2 0x110c2ab852d03f6)) (q (w 0xb41c086b906ca 0x1a22007c36b0e62 0x155c00788e502be 0xfbc25841fb86d6) (w 0x180c1cd816d08a6 0xafc15141fb83f6 0x91443984c90996 0x21440af85c50c06))) (q (q (w 0x11a408b830b0d12 0xa6410a83e1028a 0x21e43a4857302ea 0x1c743b0869b0cda) (w 0x186c070873b01a6 0x107421388e503f6 0x1acc1c086b9001e 0x155c01686af06ea)) (q (w 0x3e2cf873106d6 0x9ca016c1e310f1 0xdc441c411786ca 0x9ca0afc3650bb2) (w 0x1a2a0f1c5010a1e 0x183c34641fb878a 0xd34063822588de 0x21e43fc805900c2))))) (q (q (q (q (w 0x9c2148c00f078a 0xa440ea81750226 0x129c43c829900a2 0x160c3ce405190f2) (w 0x147c16f802100e2 0x14b422186690206 0x192433441138a7a 0xf1408981010082)) (q (w 0x146381800f00a2 0x18043f483550d3d 0xa461e2800e8227 0xdbc0b482d110a9) (w 0xe8c2a088670402 0x1134227854507ee 0x1a1c29e88e90832 0xa4400787cf0d1e))) (q (q (w 0x1c0c06980db04de 0x21541bc83428547 0xd7c100836f02d2 0x113c14c85410972) (w 0xafe2a28419089a 0x19a408081c30c91 0xb4606380d70bba 0x178c08182df0a3d)) (q (w 0xc2e06380d70bd6 0xa8c38982bf05a1 0x9bc1488879001e 0xa8e38180d301b6) (w 0x4042958305077d 0x15fc278862e857f 0x31c06b85eb0616 0xb4415f866885a3)))) (q (q (q (w 0xd0a15fc703001e 0x1a3a168c4f1080a 0xefc18e832f1046 0xd3408086990a46) (w 0xd8c25c800f05a2 0x15042a28201075e 0xafc25387030532 0x9bc06380d7016e)) (q (w 0x80638180d301b6 0x22405082f502cd 0xa8c1008712857f 0x1a1a100c29110f2) (w 0x40411242a38782 0x13c434c4225822a 0x40c08a43058c62 0xa4410082248617))) (q (q (w 0x17fa028c00f00a2 0x1db4100c61711fe 0x249403842258e06 0x3f43b984370042) (w 0x15cc04c814507b6 0x1c6c3b087670e92 0x3c3b4822501a6 0x20a112c0510cca)) (q (w 0xf842a9814909a6 0x10c1df8419089a 0x1db41a68101022a 0x1d9c2088199032a) (w 0xd94069871b0ec2 0x14433282250402 0x10e381876d001e 0xb5429380110d1d))))))) (q (q (q (q (q (q (w 0x88c2a68101098a 0x31c12d82a7069a 0x110411c880901ae 0xbec1808279067a) (w 0xd9422182270f7e 0x1e2430b40118756 0x80634c81998c62 0x97408b42258e06)) (q (w 0xd9c1ec4227818e 0x3f404482bf0286 0xeac22183e1044a 0x8341a681b100b2) (w 0x19940218011044e 0x50e007870300a2 0xaa4111846d0aa5 0x5841dd825b0556))) (q (q (w 0x22415f82f51012 0xd3408083650142 0x185a0b0c227041a 0x584112822387de) (w 0x1c0c22180110286 0x10c00780510cca 0x15cc3d8838a8023 0xae12c84090056)) (q (w 0x284179808b0499 0x7ca045c00700b2 0x197401381438466 0x22c1a680210326) (w 0x1da440482f70056 0x1c0c221800f0022 0x1994021822706ca 0x50c17b401180a2)))) (q (q (q (w 0x20240108193004e 0x1d840d8825b069a 0x10c00880d30436 0x19941138365001e) (w 0x1064467401180a2 0x3c00882a28057 0xd944bf800f078a 0x1c3a008c0510cca)) (q (w 0x14e415681150166 0xbdc38881d704b6 0x1d840c681870dc2 0x6341a6404381a6) (w 0x113a028c0f70202 0x1b8417b408b83e2 0x9c40c381d70167 0x4aa028c051022a))) (q (q (w 0x13b20a1c439085e 0x15d41df832d065e 0x96c29c82ad0286 0x148c17b87110492) (w 0x76c02683be8287 0x1b842b482f5030e 0x40402d81430a46 0x14406b80c7069a)) (q (w 0x114a021c04312a6 0x10c007404d8eda 0x196430b40438022 0x50e182868680a3) (w 0x160c16c80d30f35 0x87a0b0c3e10886 0x40444f41d781a6 0x406113818d069a))))) (q (q (q (q (w 0x75c10dc2230d0d 0xdc0b083e1078a 0x34c10041618a5a 0x28612a80a083af) (w 0x75c05080510099 0x40406b80d3069a 0x5842218227078a 0x160c4b48142809b)) (q (w 0xdc02686650a5a 0x4402183c50886 0x1a52008c703001e 0x44021c3c5078e) (w 0x96c396400f801e 0x1d2c008c30105f6 0x31c00c404d8ec2 0xfb42ec86648033))) (q (q (w 0xe84007405187c2 0x146028844c8143 0xf840a486e30769 0x106402886a7089a) (w 0x8ac2c1839b0aea 0x1b0417b86610862 0x54a028c0d303e6 0x7cc02882e305c2)) (q (w 0x1bac286825b032a 0x3843a58761009a 0x3c35387170ce6 0x198443a860880a3) (w 0x14f422185830dc2 0xfd43d0410187ea 0x18ac1e581388293 0xecc22187bf0b06)))) (q (q (q (w 0x23443114139801e 0x108c1d9862b01c2 0x4e4304800f0dae 0x96c2c184f282a7) (w 0x54c22182710efa 0x45402e83d482c3 0x1b044ba868302c2 0x265a0ebc00f0766)) (q (w 0x99c1ea820181f2 0x23cc380421f8766 0x97410f83ab05f2 0xbdc1608193001e) (w 0x208410f877d1136 0x139a10fc271001e 0x88e00783b3006e 0x8962c1800107a9))) (q (q (w 0xecc10f830d05f6 0xd3210fc223001e 0x1aaa10fc21f0402 0xb041d0869d11e6) (w 0x641eb882105ee 0x9c4007821f019e 0x2143e640198446 0xf2c2c183a10faa)) (q (w 0x89417d800f0766 0x1bb408a82fb01f6 0xecc00c81930042 0x64c1204019801e) (w 0x33e00c86c102a6 0x32c311816d0a09 0x1a9c06781d712ea 0x54c0b086090cca)))))) (q (q (q (q (q (w 0x6436b86c10272 0x1b3c2334019801e 0x143413940cb90f2 0x11bc34f40cf89fe) (w 0x1df40a9c3a10273 0x9cc1eb81170cca 0x441384161801e 0x131c01b80ca83af)) (q (w 0xf6c3a440cb8d8e 0x5d4065421f828a 0x40431140cb84e2 0x32c0ca81f300a2) (w 0x1b0435381d70af2 0x155c12d82590dde 0x14605082710e7a 0x14439a877d0d4d))) (q (q (w 0x170431b40518142 0x65423786bd0c3e 0x4061d086fc8197 0xb6404541d7801e) (w 0x18c2045c53d0d3a 0x22c1e585ff1116 0x7cc33081d70742 0x3c39e80cb0dc2)) (q (w 0x9c4028816104b6 0x32c37085750832 0x1cf406786eb001e 0xd2a045c05104e2) (w 0xbdc0a286df1012 0x13cc2b4843f07ba 0x1b8410480b083af 0x3c1d981d70aea)))) (q (q (q (w 0x9c439e80cf0dd6 0x1440b0825d04b6 0x19544c588708163 0xb9405880ca83af) (w 0x199439e800f0dc2 0x1440b0850303ae 0x22a065c6eb04e2 0x140c0eb86650162)) (q (w 0x22e375805102c2 0x1b441e583e10ec5 0xd3410683a10272 0x3c09786f901f2) (w 0x140c0eb866504ba 0x8a406786eb0ebe 0x1cf4111820304ae 0x96c13888830a5a))) (q (q (w 0x22c17b805102c2 0x56c08a40b18196 0x6742b98021028a 0x100c18183b08043) (w 0x8341a6820107aa 0x10ec10180b10042 0x22c11182f70ebe 0x3c1d980cb0aea)) (q (w 0x9c439e80cf0dd6 0x58412e85030a5a 0x8ac17b402180a2 0x1440b0825b03e6) (w 0x80c17b408b8042 0xc02045c2710116 0x84045872d0ace 0x9c4028816104b6))))) (q (q (q (q (w 0x19ac04286868043 0xbe4379800f0002 0x3c1d085310042 0x5a40a440518cca) (w 0x3c1e986310c2e 0x22c1d086f08117 0xbe2045c3d1001e 0x84007808b0742)) (q (w 0x144c279408b80a2 0x9c40a98383006e 0x14f4045852d0b06 0xde007802100a2) (w 0xdc1eb801104e5 0x14f4045852d0b06 0x46010827100a2 0x15cc1b988a30105))) (q (q (w 0x7b43998145004e 0x9c402684f30e2a 0x1d1c297856a806f 0x6343b28711069a) (w 0x96c0b18275006e 0x15cc10f404d8e6a 0x19ec399405184e2 0x14bc3a883490262)) (q (w 0x14410683d3079a 0x1cd40b1825b009a 0x840f1858304ea 0xf52026c011006e) (w 0x38417c866b010a 0x1342be83a10a62 0x3c1d98011006e 0x10b431940118042)))) (q (q (q (w 0xecc1d087d50f9a 0x1b243d2404d801e 0xf2402682590c8a 0x1bac028c187031a) (w 0x20e00882710042 0x17b402682590e95 0xdc01084590792 0x4aa01bc0110106)) (q (w 0x95c15685cf069e 0xbdc3a3845b03e6 0x64c4ad828b05f6 0x3fc08880f5069a) (w 0xd3c04e408384b2 0x2d422d80a5025a 0x1041a684f300e2 0xa3c01181ed0406))) (q (q (w 0x20c08a87a50e6e 0x9642ad83d70ae6 0x1bac1e483cf009a 0x441388021019e) (w 0x1bac0088051006e 0x49a008c02104e2 0x226c1a6871104ba 0x61c0c689670dda)) (q (w 0x8e0088271019e 0x5741e7845b0fa1 0xd3407980b5022a 0xe8406687d4806f) (w 0xb0401b82010d2a 0x20840ce82f70602 0x45c332877d0766 0x1cd400c8443001e)))))))))) (q (q (q (q (w 0xf5c2b980110042 0xde011827104e6 0x1f5435182b30d3d 0x1b1a020c3b30742) (w 0x1b4c02086a712e6 0x64c4bc84590bda 0x199400c83d7006e 0x45c39a877d04e6)) (q (w 0x44010800f0766 0x1eac34f40378046 0x3c3a986650742 0x13cc2c080230c52) (w 0x8e138803704b6 0x7cc07c809508a9 0x8340ca830d069a 0xdc12d84f304ba))) (q (q (w 0x8a01bc01104e2 0x8e1e48037079e 0x8c008878f0031 0x1a1a008c00f0042) (w 0xf2400783a1079e 0x861e586948033 0xe8430985c10d39 0x8e400b402381b6)) (q (w 0x21d400bc8e305ee 0xfd40d4829905ca 0x184c34e866b0c66 0x36c01180a10e2e) (w 0xc424f8019001e 0x31c1a6804907a6 0x146201bc01101ae 0xcf41ec84c10bea)))) (q (w 0x15dc2ec853302be 0x36c06980370cca 0x21e4008801908fa 0xe84469869c806f) (w 0x4406d80370d9a 0x1bc019001e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(1,88859811269310238687559699),(2,2150148362716445149295238034014212),(4,14631420108),(5,117656200593463),(6,77380661434359820211380431),(7,704564),(8,1212468),(10,3837174995301750185989),(11,3853915342518191599322118825836550),(12,1843252),(16,16644743288),(17,8264812450091672961055),(20,116561655931021),(21,122610378350672),(22,1044931881580167208),(23,604183958513249633632395526277),(25,31434137561511938664620039),(26,137451504328858),(27,110512193724468),(28,4464391319804625461255),(30,262464748901864310168371920935),(33,1761400),(34,544996581498593327),(35,126457260597391),(37,980486293957030775506220613649),(43,81073589989720068),(47,76472454251962476251480116),(50,110511455912069),(63,1787976884513071108),(66,76472380415405897877479476),(72,3099219652963989602310),(76,139103053660317),(77,7010546461766302433417),(80,696372),(81,572013784034893855),(87,17614380569790558223808309568603471876),(89,17114202284),(92,14295466012),(94,1148557009174118559),(105,10537312308),(109,14295408692),(110,33247747687899261212942374),(111,3099179117818564100100),(113,7822122130718134927413),(117,252231818454228999),(120,7231862353554427674757),(128,15033172055),(130,118209782268051),(131,609140252142331827925217231003),(132,118209782366367),(134,272378849014286535341637959696),(137,564564736295798281063147143209),(140,279256166205480989),(145,9408825870374541697174),(148,574467049787510316650567106692),(154,1040435979809374353),(155,15053020599040117833757),(157,131407076188334),(161,9371900862527221768289),(167,36573585126067982062493727),(168,436899746759041055),(175,140204712763444),(181,53332488216593),(183,980480549788283978516755890204),(184,2576128480483544409433133333757958),(185,10847144907794660253702),(190,623989487468050393273698779276),(191,623985859362232294356269760648),(192,454894352246931461),(193,10773348923201055662084),(194,876630),(199,1008923978503880825),(203,69825498406943),(204,7379409283995375771740),(205,774711505958502453),(207,1026915284114505781),(210,262474420308376188456381071364),(214,572013781283430447),(215,20106723626698019201288332026663026692),(216,118207433285767),(217,1040442026653720711),(218,5963285945831437142467741565132836),(226,4464472384048028049449),(228,544994385696464934),(232,144297005627654919562082713571980572934148),(236,262460819782225059435908317188),(244,37480611392548597035008028),(248,711654512695975969),(249,12483674284),(251,572023680042573869),(253,15034146912),(255,562980743304028180),(258,959379431109066897),(259,14295679030),(265,4464494902046164852741),(266,3837174999150443700260),(267,68725651234869),(269,954873082635100253),(272,104460987465808),(278,31435023072789718611910678),(279,563010433339228201),(283,86321663098964),(285,123314270960358154520010800),(287,1112493574115811485),(291,69826370822199),(293,14228062292),(300,12282388532),(306,454910295367131141),(311,954848891298914397),(315,391845606932799519),(322,9408771827179013193873),(323,74357129229051205103542439),(324,104465886920854),(329,70126220757660545743331415),(338,68725986730013),(349,614090199095238393812951285943),(355,69825297080351),(359,4686036002956273950751),(360,172884213733446484913073925237296786235436),(363,42374132308876501307479270950840172592),(364,1135023664799686749),(371,105015642783903),(372,140200551833772),(373,9408839379524156366998),(374,7822068058931679887389),(383,786517),(387,7010514936568910889104),(389,118209782120584),(391,69825498570814),(392,3689691126247949647876),(394,571987392802971689),(396,954875284611965060),(397,127005875232913),(399,57181517570127),(403,9408884439714182586569),(408,713086711925701518488179556380),(409,1035941177416278150),(411,117661972430864),(413,562980743304028201),(415,112710479159430),(417,21103644581454905868199473503585796126),(418,140204712837206),(419,1416245700832809237442638719992983372360302612),(422,9798992004),(424,118210252169382),(425,9003042556542897758381),(427,963839046512722005),(430,2535573579305473134575740244049964),(432,8389238853),(436,1139536064412590180),(438,120956950651027),(443,2576165633193382517390897192542237),(445,9224227823598984994963),(446,8523472967),(447,59380607868999),(451,631424986976031819071848169606),(452,16913178748),(456,631424986976103888759909769366),(476,9408965508355027689662),(478,139654017433791),(494,1004404982089474194),(495,1139531116677685405),(497,15053020599040051159118),(508,68725181423645),(510,14363041878),(511,116560447070262),(512,212951378718400715111855800341),(525,14610298741271156154444),(527,436899197338517535),(528,9408965508355497320620),(532,436893149621911583),(537,572016533216559145),(555,2231327531125883973864471765827628),(559,68725651185693),(561,388758209434621058569401196597),(562,68726725288027),(565,8523702366),(570,1062977070777794724),(573,17614035657403322253988199937570127876),(579,468430990793498671),(580,5172633493308279950223074225610902),(583,68726725288021),(585,4464566959640202780692),(589,544996034964398118),(594,563016477566214189),(607,77077544414117043620905126),(609,140204578291884),(616,37480722248671019093557292),(619,14295482398),(620,299613528070662378378202685446),(623,17046528094),(624,57181517307951),(628,558512881428783188),(630,131407076245678),(632,572025878663045151),(637,463901551636062230),(643,124807321936022),(648,8389042221),(651,547233879157993619320214716549),(654,134698496589876),(673,1139537163924217958),(675,563009333559263261),(676,636377653753832155586510954692),(677,77380661434355422500454590),(679,12282282143),(682,69825498374175),(695,9408979025751919280343),(696,8560329707622524969126),(706,3099179116718851145732),(707,436900846605959197),(708,216055242866692),(709,218254266122244),(710,109963444936836),(712,222652312633348),(713,224851335888900),(714,77078024051996351167578284),(715,468430991934283783),(716,3210111786588733227012),(717,3252501),(719,14362083414),(720,5172633493306766785719396249239600),(721,3350811),(723,3318049),(724,1769972931565568044),(725,262473513614020486333089488900),(727,262474118076930293647676858374),(728,3252519),(729,3350823),(730,32039855012066195602448388),(731,311992928684890625758929862678),(732,1783483730447679532),(734,1819512527466643500),(735,1842030525603495980),(737,11327819770381442509541805058016730126481459658758),(739,14462814841979846115358),(741,842260552029995148),(742,954863736451006548),(744,842257802781163667),(745,999917328065290399),(747,3252551),(749,8560329705973458854023),(750,109960961769604),(754,963850593599782998),(755,95117487751301),(756,574473998380395573307746213910),(759,1035908187637710950),(760,1008892638194090080),(761,53332622811165),(762,17114833125),(763,84023517582451372598738962),(764,1022438075987951764),(765,21104030033899525561524482834963030069),(766,454894352247103508),(770,8560329705974398378119),(771,127005875388551),(776,9298113886232248778805),(777,81919253839900),(789,136353804877944),(798,9298163434072474353694),(799,860288146155643045),(800,9408947465916823994534),(801,1148515773192700058),(807,140204712779959),(809,53332152672273),(811,15053106172381310492753),(813,9003051565391755378821),(815,9408726791184349970564),(816,12752117905),(817,17114259603),(818,2064508),(819,454896551471783977),(823,125907571646516),(824,118208171507721),(828,123159664394325),(830,68725987065933),(831,4464503913093844607007),(832,544968543952085012),(834,1148518522240204950),(841,562982392772861988),(850,86321730224261),(858,609133602643964089854526414886),(866,100617327526020),(870,139652204838999),(873,117661972529180),(874,32040334654438657617354756),(877,1040432130444902532),(880,17114325164),(882,14905446626656480772125),(883,391847256200241183),(884,954846142989500446),(886,12819202207),(887,249),(891,140204713083100),(895,1843284),(896,786516),(897,786518),(898,15101247574),(899,1843286),(900,544965795038658580),(901,400217923933899419159358254057230923112452),(902,309517654729589774191440601134),(905,109961162686516),(908,32039854985043497118449708),(911,1107986125593690175),(912,1148522370866495638),(914,9335097462319832735908),(915,17114833079),(916,1026930674592653397),(917,81922609545268),(924,83021986971678),(927,100615448461398),(929,74961665921338909268279441),(934,3911092592480805240836),(935,9445881522749001294014),(938,12818833502),(939,31435797804513967284232230),(940,3726494533608741871654),(941,125357748330601),(949,900805693085753365),(950,109960827248721),(951,120956816334981),(952,563003286043746333),(953,118208171507848),(955,9445881522749001547966),(956,1026937271394050132),(957,423386197487181831),(959,138552828133500),(960,936828446616682629),(961,9933226007),(962,382838957433856029),(963,562996686424023069),(964,572010485164269597),(965,8389435484),(966,14228717655),(970,68725986992188),(972,113260906135695),(974,17181368465),(975,117661972545566),(977,8523669598),(978,1107986125593870486),(979,38085074311364760144543774),(980,1035945576267448422),(982,38085074311364760010285086),(986,9408884439714383716527),(988,69822476669742844266422359),(990,314468809833471633321831620652),(991,17181171857),(993,9445872513900345065676),(994,1040435979809603759),(995,792713258406576209),(997,140200014921894),(998,117661972742198),(1002,139652339761278),(1003,786519),(1004,225),(1009,2097215),(1010,14362935381),(1012,954842291477291049),(1013,9445881521099733713007),(1016,999899734335545494),(1018,1556529),(1019,792725353370058887),(1020,109960826855465),(1027,6161955671735869505577),(1028,12483698833),(1030,69825498669118),(1031,1837526928593731665),(1032,9445881522749270032589),(1034,572010485097603104),(1035,140204712845471),(1036,105011816611870),(1039,4685972947613352853567),(1042,572017632325591071),(1044,391843957598134279),(1045,140204712902839),(1046,53332018831392),(1047,68727597736004),(1048,16912310332),(1049,68726456885284),(1050,1842018980395655174),(1051,9408965508355497582782),(1054,8389484636),(1057,69825498570784),(1060,3837174991453258162181),(1064,14942434715138039472204),(1065,14610393321811267543116),(1066,1004420927826411550),(1067,563007134804607024),(1070,1153038058476781584),(1072,990904628500660369),(1080,1148557009711120574),(1081,486445940870610961),(1082,53332488200209),(1084,1376296),(1086,86321730297989),(1089,12752208017),(1093,53332622434321),(1101,11812569247),(1106,9335097462319832506541),(1109,12483657775),(1110,140200014823574),(1112,17181958316),(1114,9445872501804105965716),(1115,4464575966839121977352),(1117,1040435979809603750),(1118,8781695141205171814550),(1119,69822218338743175975985174),(1121,563000534714720301),(1124,69825498431519),(1125,105011884072991),(1126,436900846605951005),(1128,53332622417937),(1129,69825901371479),(1130,69826371133527),(1131,274752016621166630),(1133,626473226191728011716364329117),(1134,140204713033911),(1135,140200014921878),(1137,391843957598109715),(1138,1144031963700273247),(1139,262470492295739762521602695174),(1141,262474421489161483201370275844),(1143,9076870068535266394151),(1145,69825498636350),(1147,544969643463712806),(1148,1108003718115508390),(1150,544969643463712790),(1153,69825498177553),(1154,118209782268063),(1156,4095641104608263618604),(1157,563006585048571945),(1158,1107989974220161063),(1160,68726724976693),(1162,60480119504941),(1163,17114259632),(1164,5792971274857785049168),(1169,468418345805676589),(1171,544965795038674966),(1178,17180909662),(1180,17181368479),(1181,69825297080375),(1182,59847953106111429574983815),(1184,6161829570946303131689),(1185,2066274051777483743252),(1187,9335097462319832662180),(1190,391847256200241171),(1191,6530615807243505156132),(1197,12819292332),(1198,8117351106189076889745),(1199,9371648620262064889941),(1200,126459139006569),(1205,572016533283668015),(1206,60480119504959),(1207,76775866388575340004229286),(1208,623991905946860888497117528197),(1211,1153060608197492910),(1212,17181278367),(1218,37480611392548597034950684),(1219,37480611401557445557133340),(1220,454893802491289620),(1221,140204712960191),(1222,463904850171043881),(1225,1076464776828543126),(1226,126457259958377),(1236,77380661434359820144066734),(1237,1040432130780553366),(1244,8191286718314182787217),(1245,57179973722149),(1246,127005875339414),(1247,32038784961280736659415046),(1251,17614339905927684190041041413173665798),(1252,423386198426705951),(1254,9445872501804105965589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c16c878b0cc9 0x19bc050869d00be 0x36c06983b3006e 0x6600c800f0022) (w 0xe8400c87130021 0x16c43c4019801e 0x10612c8606806f 0x160c0d082e5002d)) (q (w 0x21d4300885d127a 0x129c14c80230c66 0x10433580310c26 0x1a84395832900ba) (w 0x64125853d001e 0x28406d869d04de 0x3e008810f01a6 0x21e40d9825505d9))) (q (q (w 0x184c069826f001e 0x1a7400c86a10e56 0x3e00880db0142 0x14cc0af85f50f85) (w 0x147404286ab0aee 0x19ac1e7800f0cca 0x1cac00c86a10082 0x1c4c00880db0142)) (q (w 0x3e37780110142 0x179c05483850139 0x4603081eb04a6 0x21e200bc2b90a8d) (w 0x3b4141401983be 0x10614f855c8047 0x2042024c01b01bd 0x43e6404d8a66)))) (q (q (q (w 0xe8427440518cda 0x1762a187a880b7 0xa1a02fc499063d 0x148400640718a12) (w 0x20e14a8666801b 0x15ba030c06101e1 0x1c00840858a66 0x4637782ba800f)) (q (w 0x1222045c0750a2d 0x128c41940958a42 0x2c60bc847a8143 0x21e205ac46301a5) (w 0x94443c40c7849e 0x3360c488788197 0x21e2067c24910f1 0x12ac43c40d384aa))) (q (q (w 0x36e257887881af 0x21e206fc4ad10f1 0x1b443c406980d2 0x1be037887880db) (w 0x21e2031c06310f1 0x6e443c40e1836e 0x3ce0df887881e3 0x21e207ac1bd10f1)) (q (w 0x64443c40f98316 0x19e0338878822f 0x21e2093c1bb10f1 0x76c43c412b83ba) (w 0x4be0f08878825b 0x66a098c1cb038d 0x72c25b41398396 0x54e0e584b48293))))) (q (q (q (q (w 0x11dc238820b0271 0x56e4ad82f68273 0xd320aec51b08f1 0x256a0afc063020a) (w 0x58600c88bb019a 0x2520b1c52b11f1 0x25645688df0a1a 0x13fc2858047020d)) (q (w 0x48c1c8816702ca 0x11e07e85230872 0x41e08b831312e1 0x2a20b2c0f50f95) (w 0xfc052418781a6 0x17e40ae403f8152 0x3943aa8288814b 0x57633480f5117e))) (q (q (w 0x25bc246823506a1 0x4b20c4c0f508ba 0x42c144418b819a 0x25dc45a410b824e) (w 0x1d3c17e80990456 0x4942e8418d8eee 0x14343f5849a824b 0x149445688df0342)) (q (w 0x49c456419185be 0x10dc4dc40ff81fe 0x7cc12f81608327 0x6406380cf033e) (w 0x58606f80f5025e 0x4ba0afc0f502bd 0x656144828f0c7e 0x97c14480e103e5)))) (q (q (q (w 0x190a0cdc68505d2 0x1d5a094c12904c6 0x67611e822f043a 0x62a003c077000d) (w 0x16541a680c700c6 0x3d4281850f04c2 0x1c2203bc16501fe 0x171a00ec01f003a)) (q (w 0x1444488801f8b52 0xac4058418b898e 0x9aa0cfc70904d6 0x37c1c341b38562) (w 0x143428784bf091a 0x3d40f581ef09d6 0x148403b816501fe 0x1494320407785be))) (q (q (w 0x6560ca801882cb 0x9aa080c1010d59 0x2fc13641b78536 0x42a0dcc17b0536) (w 0xd0419141bb85be 0x69418885d5090a 0x5e41d783a50b12 0x6dc15a82af04da)) (q (w 0x6de25080bf0536 0x11ca0dec29704d1 0x6fe28a84d501f2 0xde01b80630699) (w 0x5f2031c1f91245 0xc2401483af016e 0x234004402987da 0xfe01f80a700f6)))))) (q (q (q (q (q (w 0x15dc18080c71161 0x13b41188350811b 0x19a432788dd05be 0x4ae0d0812a82fb) (w 0x1a920e3c08d0d2d 0x72e081834d006e 0x19a430b81bb0cc6 0xb5a0ddc00f07f2)) (q (w 0xbdc11c80c7019e 0x76e172804683af 0xd340a880750f8d 0x45407280f711fa) (w 0x17fc06980690362 0x2d40ed863102d6 0xfe4345861707da 0xf0c0e3800f0376))) (q (q (w 0x186416c845e816b 0x2d434341518d52 0x6c600587cc816b 0x1c1a05ac0b5031d) (w 0x10a205ac0b50f1a 0xa1400441bb872a 0x49c11b41238246 0x3ec17881150512)) (q (w 0x12742a1412780de 0x33c118812e83bb 0x14cc4c589a90ada 0xf1405a41df8aee) (w 0x155c1d081b103c3 0x78e1d087068363 0x2ce01680f90165 0xf407c81651155)))) (q (q (q (w 0x120c24084750342 0xd842a08909098a 0xac415b83090746 0xfb413d8795075e) (w 0x59606982f6807b 0x1dfc08380b70079 0x198c07f81df069a 0x19e40d8852500de)) (q (w 0x7841d086b10d66 0xd5a01ec0b501b6 0x1c9c3bf41df8742 0xe8401e86af03be) (w 0x66a01ec1e10362 0x41c016810f018e 0x198c07f85ef022e 0x12744b081dd00de))) (q (q (w 0x6c405a803d092e 0xb201ec1e303c2 0x3a083c0d300da 0x1b4059403d807a) (w 0x1682036c0db01a6 0xa7411f890907ca 0x18cc27c84cf099a 0x21cc37084c303e6)) (q (w 0x31c06786530736 0x1b405986010472 0x23435480db00de 0xf405a86a1093a) (w 0x2cc2fa81508167 0xf434e81e10d36 0x194c09386328167 0x59430081e10d36))))) (q (q (q (q (w 0xb7c01e869d016a 0x5461e780b4824f 0x1c240d982b70b55 0x2ca0d8c2970d02) (w 0x53c0c540b382a2 0x16d432b828107e2 0x11942df85b900fe 0x131c288801d1222)) (q (w 0x1a6c354805f105e 0x1a8c2ab83c5011a 0x1a7c14b84e10d3a 0x1a8405a849d0166) (w 0x49c335405f807a 0x1b52093c03d00be 0x3942f983b7074e 0x15dc41581910832))) (q (q (w 0x1aa426380168323 0x1a8c1e2869b0322 0xd3400981270c32 0x17c335866301fe) (w 0x2cc34f86a1016a 0x3c0a8803d0d3a 0x40c0af8194802f 0x35c22e860501ea)) (q (w 0xb7c07a8350807b 0xee202fc0170cd2 0x3c417b80c70986 0x2ce290848d0916) (w 0x13421780990825 0x3428a80850dee 0x3f417540858aee 0x31c07c812a816b)))) (q (q (q (w 0x3c616086e104fe 0x14840eb81650ed9 0x1ca414b80d701e2 0x2d431840f987da) (w 0x17fc2b281f302d6 0xbdc0b282fb018e 0xa5c07880b309d6 0x3e424b875b08ba)) (q (w 0x71c29e83ed0c22 0x1a2c02f8297002e 0xdec1a6405f878a 0x45c19484c303e6) (w 0x6424880c7019e 0x2ce22e8521025e 0x17c00b80770f99 0x2d41d0800a816b))) (q (q (w 0x17e0f1855700be 0x2d603c80cb0151 0x1a1a02fc05f001d 0x3c602f80cb878a) (w 0xb7c07a835100ed 0x60c0b7885681f3 0x1a040d985ad03fa 0xea42cc85910e12)) (q (w 0x6c2093c2a5052e 0x23f4061822d0316 0x166c2d8807f0006 0x111c0eb4003852e) (w 0x30c3bd81268187 0xa5c2ab80030096 0xe329839b054a 0x60407980b30d3d))))))) (q (q (q (q (q (q (w 0x1ba408a80b7046e 0x18cc17280030026 0x1a8c290847d0ca6 0x19ac1528619052e) (w 0x1bc00b80df01f2 0x20ca001c05f0d0e 0x1b4083869f02ea 0x5c06f80030c02)) (q (w 0x1e0a001c05f0d0e 0x6840798927046e 0xd3411b81288097 0xca419c833503e6) (w 0x124406380cf022e 0x1174025812f0032 0x37c03780030ef2 0x1a6c15286190d0e))) (q (q (w 0x1aa407c866b01e2 0x1a7400b8521011a 0x3c02f86ff00be 0xbbc4c984208007) (w 0x4ec038404b83d6 0x12c1448721106e 0x17e1e2817c8097 0xb0443884db0905)) (q (w 0x129c29181a9131a 0x1a3a036c3a1068a 0x17c0368071878a 0x17e00183a1068a) (w 0x141c43e85030271 0x17fc014810311be 0xfb43c3816b0c2e 0x19a434b872905be)))) (q (q (q (w 0xa6c02f852d02a6 0x1852014c3c50006 0x19d43168787008e 0x237c286804a808f) (w 0x155c40c80470206 0xa6c02f855710aa 0xa61e280290006 0x237c12f8809122d)) (q (w 0x245c0d2894e808f 0x151413682b70176 0xc4c03081750d26 0x180c023873f0026) (w 0x186c1f6816b0fca 0x129c48586af0f0e 0x12e00183a10536 0x180c122839b0b41))) (q (q (w 0x3ec46f80470a1a 0xb7c2928003094e 0xfb4025863500db 0x17c01487cd0efe) (w 0x1ac2014c3a1030a 0xa61d0802900e2 0x1c6441a81770e11 0x20b420f844f07c6)) (q (w 0xb240a681550376 0x263427d81c90586 0x12e14d80eb0352 0x1c6014800300e2) (w 0x148c2ab88550d69 0xf1414d84a70352 0x23603880290006 0x1e1c31083c503b5))))) (q (q (q (q (w 0x1c404686cb0c72 0x1c6001829b00be 0xcec3848179015d 0x1e9a046c1a90536) (w 0x143ca803b090e 0xcec1d0808d0182 0xe9402584fb131a 0x1ac4359829b094e)) (q (w 0xe8401480710efe 0xbfc02f80030aae 0xf14334402983c6 0x132025c82b0077) (w 0x242bb88df0a06 0x40c0258435085e 0xb7c04a404b8076 0x21f436d404d8206))) (q (q (w 0x182c3128663115a 0x106431e888b119a 0x155c02586c3009a 0x12e01d81030052) (w 0x1e643b685e70bb9 0x22b44de83c50386 0x40c1f6844d0cc6 0x17c41ee814480bf)) (q (w 0x26f40e1825f0102 0x187433188ad11be 0x10e4217800900be 0x1e1c0268419086a) (w 0xa401d81030096 0x273201dc0030536 0x1a3400684930132 0xc30b80850aee)))) (q (q (q (w 0xec006c029078a 0x20b40bc83108097 0x6e438483af074a 0x3ac05f83ef02d2) (w 0xf1434b404d8536 0xc026804b00bf 0x21431b404b8076 0xa400681b9102e)) (q (w 0x1e9a006c03b0006 0x3402f404d80c6 0xe5c3a6400d8096 0x84c075814f072a) (w 0x12e14d83ed107a 0xca02fc2b10f29 0x249c00f8005047a 0x17c002c1d904fe))) (q (q (w 0xfb441e83a50096 0xecc2ab800d0676 0xec109829b094e 0xb2406e400d8006) (w 0xa6c0d18045047a 0xf0c00681fa803f 0xce1d08345001b 0x130c11c83930b41)) (q (w 0x1d400389170f02 0xc9c2ed873f013a 0x180c25480470f6a 0x1b431a816b0d12) (w 0x186c1f6852105be 0x77c357845d0f0e 0xe8414d84a70d5a 0xcec002403b8006)))))) (q (q (q (q (q (w 0x19b402f804b0426 0xcc3bf83a50076 0x1ab435980290aae 0xa6c25383a1001a) (w 0x1600781e30006 0x32a006c0e50245 0x85426c4029800a 0x1c9c35440338532)) (q (w 0x23aa01dc0050cd6 0xedc00983a90cfa 0x1a8c07285cd074e 0x15c440380608097) (w 0x1c3202fc4a90626 0x1860ce84c706fe 0x1a7c02f823902b5 0x1dc433e861900c2))) (q (q (w 0xedc00386a1063a 0x3942e6804b074e 0x1804212814b0d46 0xec0c780470ca6) (w 0x1a7425386530c02 0xa434d80030536 0x9aa003c0050cd6 0x14c02a83f50b32)) (q (w 0x21cc0e985a10a7e 0x129c30087e90736 0x1a6c001829b0d3a 0x143445681a10052) (w 0xbc429280fb11be 0x97c44180050c66 0xbc407d803b11be 0x1433580070c66)))) (q (q (q (w 0x152c01580bc800f 0x18cc26284db05ca 0xe6c329887309f2 0x1a7425386010fd2) (w 0xa4002869b0006 0x63430c402b8aee 0x148438484d9016e 0xb041d486a10162)) (q (w 0x19fc00f827709f6 0x1c41486a301da 0x1434d80030536 0x1efa01dc5770052) (w 0xac01d86330aee 0x1a02015c0050d52 0x13407480550b0a 0x129c4c684fb116e))) (q (q (w 0x67a01dc29b1052 0x238c49381cf0092 0x1174254848d0342 0x155c01d86a10a42) (w 0x1a1c0e288290d46 0xa6c25384f909b6 0x14014869b0006 0x44c1cd8653054a)) (q (w 0xac25386010fd2 0xa434d869d000e 0xdfa01dc003000a 0x6f4192814f0a7e) (w 0x16fc05885d7101e 0x13ec4e483a90b72 0x109400f8277074e 0xcec41484a701da))))) (q (q (q (q (w 0x16140cf401f8536 0x15a025c29b1052 0xea4025404d82f2 0x762025c6a302f2) (w 0x73c00a87ad129a 0xcec38481bd0d26 0x15c0e940538536 0x5e402581a311c6)) (q (w 0x129c351855700a6 0x1a6c001829b1052 0x5fa029c0050052 0x23f4072812300f6) (w 0x1c240de80b70f4e 0x14c11c823d0096 0x155c30c868700d6 0x27c14d833b0a7a))) (q (q (w 0x7c31982e50076 0x1a6c34e80070056 0x1400186a30052 0x1434e802b054a) (w 0xe00286ff001e 0x19c06d81170059 0x1e1e08002800b 0x46a014c0d90699)) (q (w 0x21c0ac8157015a 0x257c355402b8582 0x12e07a89048077 0x14e295832d077d) (w 0x143c1df838d0929 0x149c08180f502c6 0x2d437640558656 0x314092405f9372)))) (q (q (q (w 0x1e41a681f301ee 0x29c054876f0126 0x18c201fc0d3007e 0xfb4215869707be) (w 0x1c34c845308a2 0xf7c2c187be80c3 0x110c296842b0c62 0x29a033c0070d32)) (q (w 0x65c06981650056 0xfb434b83df0c62 0x1a42d18067089e 0xe7c030876d101e) (w 0x205434884430012 0xae09980070d32 0x19a416081a111ed 0x25c0298167009e))) (q (q (w 0x1dcc068834d065a 0x18c407e836d006e 0x11441f084190856 0x13e003869908a6) (w 0x10ac31880fd00bd 0x1a400386990832 0x113c1f0803e80a7 0xe4c3b6806900a6)) (q (w 0xae015834f009e 0x4f409f82a10239 0x168c06980a900e6 0x17fc1c9880f00d2) (w 0x21d422983a50f12 0xac30b821b0ed6 0x1a1c3488699102a 0xb74085402b800e)))))))) (q (q (q (q (q (q (q (w 0x1a403d8186807f 0x1144027c3930eda 0x91c26e817280a7 0x18c15e81e711ae) (w 0xfc33482970d02 0x1dcc05b833f0062 0xf841f6836d006e 0x214c2d8813308a6)) (q (w 0x10ac31888510b8a 0x1c34c83590d22 0xac3438053009e 0x2a403e889a809f) (w 0x1db4318806901a6 0x161c229842b0726 0x1a1c34c86170436 0xae003802b009e))) (q (q (w 0x1a02027c0d10699 0x174a029c709130a 0x9840e5405f8666 0x186295810b051a) (w 0xda027c0c5009d 0x19e3b98147023e 0x1ae18784e312d9 0x11616580450ac1)) (q (w 0xe4473406d80a6 0x13c41668053101a 0x23243184071852e 0x40c03082c105ba) (w 0x1c2030c0070d32 0x2dc033863100d6 0xfac49d804500a6 0xf84225844707da)))) (q (q (q (w 0x1c34c86910266 0xb042ac822080cf 0xebc00e858880d7 0xe42fb84010b3a) (w 0x1ac00ec3a5052e 0x1a641d984490856 0x1dca035c067000e 0x29c3188089009e)) (q (w 0xe5403480d300e2 0x1a44099876d072e 0x11341c980070d32 0x19c035893b008a) (w 0x1c34c80610cd2 0x24ec03640458056 0x1a1a027c44707da 0x20640b24045808a))) (q (q (w 0x189c0b4816d0c1a 0x26e402f4061800e 0x12c16e803f0bfe 0x185c318816d01fa) (w 0x18420c842b0cd2 0xd4201fc02b008a 0x1e8c31080f50eaa 0x98438f404b87de)) (q (w 0x2a401280e30abe 0x14ac08180690616 0x11341c981f101a6 0x7cc06382f6804b) (w 0x4241a8825f01c2 0x19a4025802505ba 0xac0228061007e 0x18341608164804b))))) (q (q (q (q (w 0xec0b4816d003a 0xee00383b30c4e 0x43201fc0450435 0x1564348861702da) (w 0x10ac00e82cb058a 0x9401d803f0892 0xfe1d9802b008a 0xfc26f83770c2d)) (q (w 0x114012803b000e 0x1d6a012c6870056 0x19a42958995007a 0x1c34c402b804a) (w 0x136c477827e8077 0xc1a01ec825059a 0x33c4b781f30242 0x6fc44d86ed01a6))) (q (q (w 0x1f8c00e403f88ba 0xfc34b858307da 0x117401e863101fa 0x14b44ca875b0a4e) (w 0x125c22180070766 0xac012803b052e 0xc240ba8946807b 0x1e1c1d787090d2e)) (q (w 0x185c22e83ef017e 0xa5c24b89950eb6 0x1a1c012802b007a 0x1e43fb8130804b) (w 0x1e9414782db05ea 0x9b2015c50f0a0e 0x1c944308175016e 0x145409c8319081e)))) (q (q (q (w 0x40c3ce887d0056 0x1db427c402b8a56 0x1374015803d8ff2 0x54c14d86690d1e) (w 0x1a5c01d852d004a 0xfe49c81428057 0xac29e85830cd2 0xae00384430a5a)) (q (w 0x9a405d80410349 0x7dc13284830bfa 0x1a3c34684dd02f6 0x9414d802b0d32) (w 0xae00383b3030a 0x6dc26e81ab0905 0x118430b821b0d1e 0xecc0c2802b0d32))) (q (q (w 0x1a32020c007004a 0xac02086170372 0x5dc0da402b804a 0x7a413440418486) (w 0x83c2b0817509ca 0x135412980790582 0x17fc4de813503ea 0xa6c21581971206)) (q (w 0x19c2022c53d0266 0xc1c46d81d30282 0x1fe40f5850d0342 0xc6c4de81090512) (w 0x40c022863105ba 0x1a5a022c0250536 0x19a40228583007e 0x61422180070a5a)))))) (q (q (q (q (q (w 0xfe01d802b0766 0x1d5c26d81a11179 0x11604f8245007a 0xc6c09a88cb0c61) (w 0x1a3408180450bfe 0xec01f81490cd2 0xac012829b0a5a 0x66418d85fe807f)) (q (w 0x185c10d866910ea 0x1c015803f0d32 0x210c01c874c8057 0x84c029804f058a) (w 0xa6c18a83eb07da 0x2421b8166807f 0x257404780fd10c2 0x64c04c400987be))) (q (q (w 0x1c2004c0fd0012 0x116412819709c6 0xfb416283ad00a5 0x1a440038699062a) (w 0x114200404b8266 0xfc1f583150096 0x1a4400386990766 0x11201fc29b0266)) (q (w 0xb42022c14f072e 0x14c0ff848f06c6 0x12e14d8315075e 0xf63b6881f0079) (w 0x13e2a084cd05a1 0xf40048697094a 0xb04162804b016e 0xfc02286310766)))) (q (q (q (w 0x1a440038699062a 0x8ea004c29b0266 0x164c38483af039a 0x9fc200880d061e) (w 0xecc02280090072 0xfc1d283150266 0x84c34880070d32 0x26012802b0536)) (q (w 0x21441a3835b09e9 0xebc00e84270ab2 0x1e141bb87890dca 0x86c3b583151286) (w 0x2434886990c2e 0xa6c00383b30056 0x261c1364009804a 0x97c146402b84d6))) (q (q (w 0x62201ec2e703e6 0x256a01fc0d70a56 0x115a022c301018e 0xadc2dc404b89c2) (w 0x31c4bc405f8562 0x19e2c180618602 0x1b12035c5cb03e5 0xb6c06787c5000a)) (q (w 0x37c22e85db12de 0x18aa002c52901ea 0x7a2010c0430042 0x11417d404380c6) (w 0x160c49a40458b06 0xa6064802880db 0x1c613489bf04d9 0x25aa010c6ef0041))))) (q (q (q (q (w 0x9a2039c4d1047a 0x1b2a03ac26b0122 0x1cc38c40798a86 0x19b4003867680e7) (w 0x12ec46a86be80f7 0x1e9c2d7827e80fb 0x14602886748103 0x8434081fd0e11)) (q (w 0xa0401c8048810b 0x8414b82c50d26 0x2363ec869c810f 0x2601080090d0d) (w 0x1aca047c78d0d11 0xc3ea405b80b6 0xee01d86888123 0xf840ba84c50149))) (q (q (w 0x24e10b86931222 0x15a04ac47f06b9 0xd3202bc1d5034e 0x44096832f019a) (w 0x143c1de8037018e 0x58c1a88105137a 0x3d408183c500aa 0x1c0a003c021000e)) (q (w 0x12413540118fae 0xf04005404984d2 0x1a4069802c80ab 0x154000869680d3) (w 0x16c438540978042 0x3bc02440998b36 0x1662024c021052e 0x9ac134801b0ef6)))) (q (q (q (w 0x85a04ec021052e 0x109420d82d307e2 0x23f44938219013a 0x6c04c85c90092) (w 0xa5c134826b1062 0x6e0088021054a 0x3b437389c7124d 0x26a024c021052e)) (q (w 0x1dec0244099823e 0x840088297084a 0x59404c80368093 0x18c406a82e5022a) (w 0x20410886990c2e 0x1242db80e501de 0xadc00882a5052e 0x84000801b0562))) (q (q (w 0x25c23e83ab00aa 0x19a200dc3cb0d22 0x19da024c3b300ee 0x110c2968049008a) (w 0x8400080110036 0xfc00340458796 0x11403d80f90d76 0x1b2003c0210036)) (q (w 0x108c2ab84430a5a 0xb2c26c401b8042 0x1dec03488f302ea 0x44211846b052e) (w 0x6c003403f8042 0x1a2401080010022 0x18d2003c3cb0782 0x110c0c7404580c2))))))) (q (q (q (q (q (q (w 0x12601080070022 0x15601080070121 0x44030c53d0035 0x15542c1804500aa) (w 0x154001852d0a7a 0x4401080070886 0xfc4688336808b 0x39408a80b70056)) (q (w 0x108c47985e90596 0x1bc06f8055052e 0x16c00380490022 0x62015c021008a) (w 0x9b41a6817501e6 0x45403280b7018a 0x8403780df052e 0x9c035403f8092))) (q (q (w 0xbdc00c80cf018e 0x23f449382c10342 0xfc072810f0e72 0x12406f806f0042) (w 0x66003879f0056 0x21d40ba8107066d 0xa5c05f83ef04da 0x124008802101be)) (q (w 0x9e003802b0d36 0x9c36985550031 0x66003801100aa 0x64013c3c50049) (w 0x6601080070022 0x1bc002c00502c1 0x1c00186770d32 0x572015c0190042)))) (q (q (q (w 0x4401584230032 0x1c00180048057 0xffc002c06f0042 0xae00c80070056) (w 0xac336800507a9 0x1c00884430a5a 0x1c01380190042 0x1a3c002c0210022)) (q (w 0x4621289c8800f 0x4540f981210135 0x59407280cf018e 0x1d200cc5b705ee) (w 0xb9400c80278752 0x1a4414b83ab0c62 0x185c4ca859701aa 0x6601080050d32))) (q (q (w 0x8c1d382c90129 0x6413b86e70022 0x265418f8691052e 0x840038005054a) (w 0x9a422289ba800f 0x1c46182b7013a 0xeac00282a5132a 0x434b8021052e)) (q (w 0xf2408040078042 0xf2c00580070023 0x22c3b740078cd2 0x2c3b886168017) (w 0x109432985ff01a6 0xd3401b80fb0c62 0xba005c0ff0cc6 0x33401684b3062e))))) (q (q (q (q (w 0x66c2838503018e 0xdc1a6800b11be 0x3fc33182df0052 0x1a6400280210a5a) (w 0x1a5c00383c90202 0xec1e580210002 0x42003c3cb0042 0x8400080070036)) (q (w 0x23c003c3cb0d12 0x1c00b86cc8017 0x18400cc021000a 0x6c1e781008037) (w 0x234c046401b8016 0x6400d80790742 0x6600380050042 0x40416780670c69))) (q (q (w 0x1acc34d852d0e0e 0x5c00c86bb0a7a 0x6e0108005000e 0x13c431a85831271) (w 0xcdc1cd89148047 0xb040728165035e 0x2ec0608401022a 0x1acc34d8053016e)) (q (w 0x1bc14b81ad0b3e 0x6c26e82470016 0x1400b86bb0d62 0x2e01080070032) (w 0xddc04284270095 0x1374123800b017e 0x1acc34d80170d76 0x642cf80050d62)))) (q (q (q (w 0x1aec0518021000e 0x167c00286b1002e 0x77401080070032 0x1c00d877f000a) (w 0xe6c19b400b8042 0xbdc11c80d309f2 0x5c35d82dd09ba 0x2c028859f0d62)) (q (w 0x1c00c80050036 0x23943d1400b8042 0x1ac400b86bb0016 0x1c00c859f000a) (w 0x64358849d0042 0xf14002c0050042 0x1c1e08024800f 0x1c0a003c021000a))) (q (q (w 0x1600380050766 0x39c0b882af0231 0xb3407582810066 0x1e01080050536) (w 0x22005c42b0f45 0xf041d98703078a 0x260108005094e 0x6f438480710b85)) (q (w 0x1aea00bc3a90162 0x24ec00b4019868a 0x16c14d88290846 0x1418a80210012) (w 0x241d583fd002f 0xe2400080188037 0x8400480510036 0xff200cc0090022)))))) (q (q (q (q (q (w 0x21c0d9401b8012 0x9601080050536 0xa6c2db82050019 0x17ea006c021000a) (w 0x9f41d383b706fa 0x16e40cf858b1092 0x108c03e80250752 0xcec18a82a511e6)) (q (w 0x1414d88290886 0x7c00240258042 0xb94006401f8042 0xf2c30b86990ff2) (w 0x3a40cf80b7002a 0xcec02f85b700fe 0x8400284d70536 0xeac00d801f004a))) (q (q (w 0x1414d8829004e 0x361d5801b0042 0x74c1cd88e30099 0x8f40e281a3042a) (w 0x84002829b1052 0x7e0bd80a0802b 0x6c00a82a50019 0x341e58690801b)) (q (w 0x81c00c80090022 0x203c03181bc801b 0x2ac41a817103b2 0x9fc47e880d00a6) (w 0x3ac1668007032e 0x1a6c10986b30202 0x1f3400186bb062a 0x1414d8009001a)))) (q (q (q (w 0x15c0e740078042 0x7a402181f90736 0x1f34002829b130a 0x460108009001a) (w 0xe8c08f880f1231 0x196c2df8031069a 0x9a40ba817702e2 0x17405b80bb0022)) (q (w 0x40449d87a300a6 0xc5434d82130d66 0xa6c3e680030d76 0x1c3cf8021000a) (w 0x1dfc36986890a2a 0x4200ac00d0012 0x1acc08080530176 0x1aec18a869b0426))) (q (q (w 0x2400687cd0006 0x1d3200cc021000a 0xb1401c801d07d6 0x84c359829b0032) (w 0x1c00287cd0d36 0x1dfc1b48015084e 0x8400680030d76 0x20b200cc0090202)) (q (w 0x1ef42d3880f0662 0xb142ac85bd0b7e 0x1a04134840102ee 0x54213841d0032) (w 0xc5434d86b30202 0xa6c3e680030d76 0x1dfc1b48007000a 0x56010800d0012))))) (q (q (q (q (w 0xd0c1ad855909e9 0xad41d7801d068e 0x1e1405f83ef084e 0x1f34002829b06ee) (w 0x1aec34d86b30202 0x24010800d0006 0x5600380150033 0x2ec20082c50021)) (q (w 0x6400a80831312 0x84c3598101000e 0xc35d83150d36 0xa6c004800d0f9a) (w 0x13a003c021000a 0x1aec003833b07da 0x1414d86b30d36 0x3408087cd0006))) (q (q (w 0x5a003c0210012 0x1c1d086ab004a 0x343e680030202 0x1c1c003c0210012) (w 0x1a1c1e780068023 0x1e00680110742 0x59c044831b0261 0x3ec16e80050fe2)) (q (w 0x6c34d400d8a9e 0x12a445240118012 0x17417b85071356 0x1a2426e82dd01f6) (w 0x91448184f90f3e 0x40400280910736 0x441d580070042 0x1d0a00ac0090d72)))) (q (q (q (w 0x14b439f85e5018a 0x1dba00bc0090042 0x5c00cc3130a92 0x117428a84a90bb6) (w 0x3420c87a2802f 0x5c03c800b0f3e 0x5419b879d07aa 0x40401080910a5a)) (q (w 0x441d586d3000e 0x153a006c0090d72 0x240c3ab879f0342 0x1414d8091048a) (w 0x1c01080090202 0x1d5c12f890c802b 0x14a417b82391012 0x2c2af805d0582))) (q (q (w 0x8414d80910856 0x1400383ab0012 0x14dc09080348017 0x2c3cf82dd1106) (w 0x341b48015066e 0x1ae400380210da6 0x2408080110756 0x131421980788017)) (q (w 0x8e41a98479137a 0xb7407d82f70a0e 0x1454184879f02ea 0xda41d7878904da) (w 0x2c0dc80bf07de 0x1ae404880070202 0xa6c00480110756 0x2e3838021000a))))))))) (q (q (q (q (q (w 0xc34d80230d75 0x8429681010036 0x24005853d000e 0x1652005c0090e0a) (w 0xb7c48b866104a6 0x41c4400d800e 0x452008c0210016 0x135c07d854f1282)) (q (w 0x1c2ff87f90ca6 0x84002829b0016 0x4e200ac3cb01aa 0x21f428380590cbe) (w 0x74200bc005022a 0xc841d4809302ea 0xedc009831712e2 0x5c072858d0222))) (q (q (w 0x1c296847d02a6 0xa6c348851b01aa 0x41e58697000a 0x32009c0210016) (w 0xf2c009868f08ba 0x1e742c182df0a36 0x8400580010a5a 0x3ec26b400d800e)) (q (w 0x160c0068425008e 0x14b434b879d0676 0x4002829b000e 0x2408080210016) (w 0x2408080150796 0xf2c00f868c801b 0x8400580010712 0xf2405c800d000a)))) (q (q (q (w 0x415280108003 0x61e480090202 0x8dc3a180190b99 0x11742ed85150a5a) (w 0x1e8c02e84a90f3a 0xc355808d0846 0x2c1d086a90fb2 0x840048001000e)) (q (w 0x16cc0f28040801b 0x5a4421813700e6 0x1b4c3c483f307ce 0x194c1638337001a) (w 0x108c3d186a304f6 0xa6c00186ab011a 0x400583a1000a 0x118400380210012))) (q (q (w 0xf445282f6801b 0x343cf80fb05ba 0x14a425482930382 0x108c3d1805d08ba) (w 0x1c00186ab011a 0x2c1d080010d52 0x23a006c0090042 0x1d62008c0090002)) (q (w 0x1743dc81a10fea 0x1aac04684230f46 0x1c002829b0006 0x1aa4008800d0d3e) (w 0x24000800b0742 0x23421187550042 0x2c1d080030d56 0x18ca004c0210002))))) (q (w 0x1e7449c86011206 0x1aac29684430b06 0x400583a10006 0x2429e80070042) (w 0x129c00583a10e02 0x780050042 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h41 h44 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),Z2361,Z3907⟩,⟨Z293,(R (R (R Z1364 u25 25) u59 59) u155 155),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4090⟩,⟨(R u76 Z547 76),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u121 Z2932 121),(R u76 Z547 76)⟩,⟨Z903,(R u37 Z1972 37),(R u96 Z3309 96),Z903⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),Z2387,Z3954⟩,⟨(R Z400 u80 80),(R u21 Z1455 21),Z2656,Z4117⟩,⟨Z647,Z1785,(R u121 Z3036 121),Z647⟩,⟨Z936,(R u57 (R u41 Z2067 41) 57),Z3430,Z936⟩⟩,⟨⟨(R u65 Z117 65),Z1194,Z2432,(R Z3993 u36 36)⟩,⟨Z479,Z1553,(R u101 (R u85 Z2745 85) 101),Z4138⟩,⟨Z704,(R u37 Z1873 37),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z704⟩,⟨Z980,(R u108 (R u76 Z2253 76) 108),Z3545,Z980⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1277 121),Z2541,Z4047⟩,⟨Z504,(R u96 Z1587 96),(R u56 Z2813 56),Z504⟩,⟨(R Z771 u80 80),(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z771 u80 80)⟩,⟨(R Z1040 u92 92),Z2329,Z3666,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1108 85),Z2372,Z3915⟩,⟨Z331,(R Z1388 u92 92),Z2639,(R Z4104 u36 36)⟩,⟨Z557,Z1712,(R u121 Z2938 121),Z557⟩,⟨Z921,(R u101 Z1996 101),Z3319,Z921⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),Z2391,Z3963⟩,⟨(R Z405 u80 80),(R u85 Z1490 85),Z2676,Z4122⟩,⟨Z660,Z1801,(R u121 Z3040 121),Z660⟩,⟨Z945,(R u57 (R u41 Z2080 41) 57),Z3488,Z945⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1213 96),Z2444,(R Z4022 u36 36)⟩,⟨(R u76 Z489 76),Z1570,(R u56 Z2765 56),Z4147⟩,⟨(R (R Z723 u80 80) u94 94),(R u101 Z1891 101),Z3198,(R (R Z723 u80 80) u94 94)⟩,⟨(R Z988 u81 81),(R u108 (R u76 Z2262 76) 108),Z3609,(R Z988 u81 81)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1310 u25 25) u58 58) u154 154),(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z4053 u36 36)⟩,⟨Z528,Z1592,Z2849,Z528⟩,⟨Z781,(R u101 Z1935 101),Z3247,Z781⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2339,Z3746,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1129,Z2376,Z3943⟩,⟨Z335,(R Z1392 u92 92),Z2644,(R Z4108 u36 36)⟩,⟨(R u108 (R u76 Z600 76) 108),(R (R Z1735 u33 33) u36 36),(R u121 (R Z2945 u105 105) 121),(R u108 (R u76 Z600 76) 108)⟩,⟨Z925,(R u101 Z2000 101),Z3325,Z925⟩⟩,⟨⟨Z88,(R u85 Z1168 85),Z2421,(R Z3969 u36 36)⟩,⟨(R u65 Z437 65),Z1507,Z2693,Z4126⟩,⟨(R Z670 u69 69),Z1813,(R Z3100 u92 92),(R Z670 u69 69)⟩,⟨Z957,(R Z2168 u105 105),Z3501,Z957⟩⟩,⟨⟨Z141,Z1220,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032⟩,⟨(R u76 Z496 76),(R Z1574 u32 32),Z2778,Z4158⟩,⟨Z734,(R u101 Z1896 101),(R Z3208 u94 94),Z734⟩,⟨(R Z1013 u148 148),(R u108 (R u76 Z2268 76) 108),Z3632,(R Z1013 u148 148)⟩⟩,⟨⟨Z190,(R (R Z1335 u92 92) u94 94),Z2588,Z4058⟩,⟨(R Z534 u12 12),Z1598,(R u56 Z2862 56),(R Z534 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z3261,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),Z2343,Z3854,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1140 21),Z2382,Z3950⟩,⟨Z346,Z1403,(R u56 Z2648 56),(R Z4113 u36 36)⟩,⟨Z621,Z1760,(R u121 Z2979 121),Z621⟩,⟨Z929,Z2026,Z3412,Z929⟩⟩,⟨⟨(R u1 Z102 1),Z1182,Z2427,Z3974⟩,⟨Z465,Z1519,(R u37 (R u21 Z2710 21) 37),Z4131⟩,⟨Z687,(R u108 Z1849 108),(R u121 Z3144 121),Z687⟩,⟨Z969,(R u108 Z2201 108),Z3521,Z969⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1265 121),(R u108 Z2473 108),Z4039⟩,⟨(R u76 Z500 76),(R u96 Z1583 96),(R Z2803 u120 120),Z4167⟩,⟨(R Z749 u143 143),Z1905,Z3231,(R Z749 u143 143)⟩,⟨Z1031,(R u101 Z2304 101),Z3651,Z1031⟩⟩,⟨⟨Z287,(R (R Z1340 u92 92) u94 94),Z2592,(R Z4080 u36 36)⟩,⟨(R u76 Z543 76),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u76 Z543 76)⟩,⟨Z897,(R u37 Z1960 37),(R u96 Z3297 96),Z897⟩,⟨(R u21 Z1078 21),Z2348,Z3897,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1103 85),Z2362,Z3908⟩,⟨(R Z296 u69 69),(R (R (R Z1365 u25 25) u59 59) u155 155),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4098⟩,⟨(R u76 Z548 76),(R u101 (R u65 Z1692 65) 101),(R u121 Z2934 121),(R u76 Z548 76)⟩,⟨Z906,(R u101 Z1986 101),(R Z3311 u120 120),Z906⟩⟩,⟨⟨(R u65 Z64 65),(R Z1154 u151 151),Z2388,Z3958⟩,⟨(R Z401 u80 80),(R (R (R Z1470 u25 25) u61 61) u157 157),(R u56 Z2658 56),Z4118⟩,⟨Z648,(R (R Z1787 u33 33) u36 36),(R u121 Z3037 121),Z648⟩,⟨Z941,(R u57 (R u41 Z2070 41) 57),Z3449,Z941⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1195 56),Z2435,Z3995⟩,⟨(R Z481 u12 12),Z1565,(R u101 (R u85 Z2746 85) 101),Z4139⟩,⟨Z715,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z715⟩,⟨Z982,(R u108 (R u76 Z2256 76) 108),Z3602,Z982⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1280 121),Z2560,Z4048⟩,⟨Z510,(R u96 Z1588 96),(R u56 Z2814 56),Z510⟩,⟨(R Z772 u80 80),(R u37 Z1911 37),Z3239,(R Z772 u80 80)⟩,⟨(R Z1041 u92 92),Z2330,Z3668,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),Z2373,Z3916⟩,⟨Z332,(R Z1389 u92 92),Z2641,(R Z4105 u36 36)⟩,⟨Z558,Z1729,(R u121 Z2939 121),Z558⟩,⟨Z922,(R u101 Z1997 101),Z3321,Z922⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),Z2392,Z3964⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),Z2677,Z4123⟩,⟨(R Z666 u69 69),Z1808,(R u121 Z3041 121),(R Z666 u69 69)⟩,⟨Z946,Z2117,Z3491,Z946⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2450,Z4023⟩,⟨Z491,Z1571,(R u56 Z2766 56),Z4152⟩,⟨Z724,(R u101 Z1892 101),Z3205,Z724⟩,⟨Z989,(R u108 (R u76 Z2264 76) 108),Z3610,Z989⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1311 u25 25) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z4054⟩,⟨Z529,Z1595,Z2850,Z529⟩,⟨Z786,(R u101 Z1936 101),Z3258,Z786⟩,⟨(R u85 Z1060 85),Z2340,Z3756,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),Z2377,Z3944⟩,⟨Z336,Z1393,Z2645,(R Z4109 u36 36)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1754,(R u121 Z2976 121),(R u108 (R u76 Z606 76) 108)⟩,⟨Z926,Z2011,Z3327,Z926⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1169 85),Z2424,Z3970⟩,⟨(R u65 Z443 65),Z1510,(R Z2694 u120 120),Z4127⟩,⟨Z671,Z1814,(R u121 Z3132 121),Z671⟩,⟨Z959,Z2170,Z3506,Z959⟩⟩,⟨⟨Z147,(R u96 Z1222 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4033⟩,⟨(R u76 Z497 76),(R Z1577 u32 32),Z2796,Z4160⟩,⟨Z737,(R u101 Z1898 101),(R Z3209 u94 94),Z737⟩,⟨(R Z1014 u148 148),(R u108 (R u76 Z2269 76) 108),Z3635,(R Z1014 u148 148)⟩⟩,⟨⟨Z247,(R (R Z1336 u92 92) u94 94),Z2589,Z4062⟩,⟨(R u76 Z539 76),Z1605,(R u56 Z2869 56),(R u76 Z539 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),Z3262,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2344,Z3866,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1141 21),Z2383,Z3951⟩,⟨(R Z349 u69 69),Z1409,Z2649,Z4114⟩,⟨(R Z643 u5 5),Z1761,(R u121 Z2980 121),(R Z643 u5 5)⟩,⟨(R Z930 u81 81),(R u56 Z2031 56),Z3415,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),Z1188,Z2428,Z3978⟩,⟨Z469,Z1520,(R u37 (R u21 Z2716 21) 37),Z4132⟩,⟨Z690,Z1854,(R u121 Z3150 121),Z690⟩,⟨Z970,(R u108 Z2202 108),Z3522,Z970⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1268 121),(R u108 Z2478 108),Z4040⟩,⟨(R u76 Z501 76),(R u96 Z1584 96),Z2806,(R u76 Z501 76)⟩,⟨Z763,(R u37 Z1906 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z763⟩,⟨(R Z1036 u92 92),(R u101 Z2311 101),Z3661,(R Z1036 u92 92)⟩⟩,⟨⟨Z288,Z1341,Z2593,Z4082⟩,⟨(R u76 Z544 76),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u76 Z544 76)⟩,⟨Z898,(R u37 Z1961 37),(R u96 Z3300 96),Z898⟩,⟨(R u21 Z1080 21),Z2349,Z3900,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1105 85),Z2365,Z3910⟩,⟨(R Z298 u69 69),(R (R Z1366 u59 59) u155 155),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4102⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z554⟩,⟨Z908,(R u101 Z1988 101),Z3317,Z908⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),Z2389,Z3959⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),(R u56 Z2660 56),Z4119⟩,⟨Z650,(R (R Z1788 u33 33) u36 36),(R u121 Z3038 121),Z650⟩,⟨Z943,(R u57 (R u41 Z2074 41) 57),Z3471,Z943⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1201 56),Z2437,Z3997⟩,⟨(R u76 Z486 76),Z1566,Z2753,Z4141⟩,⟨(R (R Z718 u80 80) u94 94),(R u101 Z1889 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z983 u81 81),(R u108 (R u76 Z2258 76) 108),Z3603,(R Z983 u81 81)⟩⟩,⟨⟨(R u76 Z182 76),Z1288,(R (R (R Z2562 u49 49) u58 58) u178 178),Z4049⟩,⟨Z512,(R u96 Z1589 96),(R u56 Z2815 56),Z512⟩,⟨(R Z773 u80 80),(R u37 Z1913 37),Z3245,(R Z773 u80 80)⟩,⟨(R u21 Z1044 21),Z2332,Z3670,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1112 85),Z2374,Z3917⟩,⟨Z333,(R Z1390 u92 92),Z2642,(R Z4106 u36 36)⟩,⟨Z564,Z1730,(R u121 Z2941 121),Z564⟩,⟨Z923,(R u101 Z1998 101),Z3322,Z923⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),Z2401,Z3965⟩,⟨(R u1 Z417 1),(R Z1496 u94 94),Z2683,Z4124⟩,⟨(R Z668 u69 69),Z1809,Z3052,(R Z668 u69 69)⟩,⟨Z954,(R u41 Z2124 41),Z3495,Z954⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1216 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4024⟩,⟨Z492,Z1572,(R u56 Z2767 56),Z4153⟩,⟨Z730,(R u101 Z1894 101),(R Z3206 u94 94),Z730⟩,⟨Z990,(R u108 (R u76 Z2265 76) 108),Z3611,Z990⟩⟩,⟨⟨Z186,(R (R (R Z1312 u25 25) u58 58) u154 154),Z2574,Z4055⟩,⟨Z531,Z1596,(R Z2855 u120 120),Z531⟩,⟨Z792,(R u101 Z1937 101),Z3259,Z792⟩,⟨(R u85 Z1062 85),Z2341,Z3816,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),Z2378,Z3945⟩,⟨Z343,Z1396,Z2646,(R Z4111 u36 36)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1755,(R u121 Z2977 121),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z927,(R u56 Z2019 56),Z3328,Z927⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),Z2425,Z3971⟩,⟨(R Z455 u105 105),Z1517,(R Z2698 u120 120),Z4128⟩,⟨Z683,(R u108 Z1846 108),(R u121 Z3137 121),Z683⟩,⟨Z962,(R u41 Z2183 41),Z3517,Z962⟩⟩,⟨⟨Z153,(R u96 Z1225 96),(R u108 Z2467 108),Z4034⟩,⟨(R u76 Z498 76),(R u96 Z1580 96),Z2797,Z4165⟩,⟨Z743,(R u101 Z1901 101),(R Z3210 u94 94),Z743⟩,⟨(R Z1015 u148 148),(R u108 Z2270 108),Z3644,(R Z1015 u148 148)⟩⟩,⟨⟨Z284,(R (R Z1337 u92 92) u94 94),Z2590,Z4063⟩,⟨(R u76 Z541 76),(R u96 Z1641 96),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u76 Z541 76)⟩,⟨Z883,(R u101 Z1941 101),Z3263,Z883⟩,⟨Z1076,Z2345,Z3868,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1142 21),Z2385,Z3952⟩,⟨(R Z352 u69 69),Z1447,(R u56 Z2652 56),Z4115⟩,⟨(R Z644 u5 5),Z1765,(R u121 Z2981 121),(R Z644 u5 5)⟩,⟨(R Z932 u81 81),Z2044,Z3424,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1189 56),Z2429,Z3979⟩,⟨Z476,(R Z1524 u32 32),(R u101 (R u85 Z2736 85) 101),Z4133⟩,⟨(R Z693 u142 142),(R u108 Z1861 108),Z3158,(R Z693 u142 142)⟩,⟨Z971,(R u108 Z2204 108),Z3524,Z971⟩⟩,⟨⟨(R u76 Z176 76),(R u121 Z1271 121),(R u121 Z2516 121),Z4042⟩,⟨Z502,(R u96 Z1585 96),(R u56 Z2811 56),Z502⟩,⟨Z764,(R u37 Z1907 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z764⟩,⟨(R Z1037 u92 92),(R u101 Z2317 101),Z3663,(R Z1037 u92 92)⟩⟩,⟨⟨Z289,Z1358,Z2594,Z4084⟩,⟨(R u76 Z545 76),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z2930 121),(R u76 Z545 76)⟩,⟨Z899,(R u37 Z1969 37),(R u96 Z3303 96),Z899⟩,⟨(R u21 Z1081 21),Z2351,Z3905,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1106 85),Z2369,Z3911⟩,⟨Z300,Z1381,(R (R Z2619 u59 59) u179 179),(R Z4103 u36 36)⟩,⟨Z555,(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),Z555⟩,⟨Z920,(R u101 Z1995 101),Z3318,Z920⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2390,Z3960⟩,⟨(R Z404 u80 80),(R u85 Z1488 85),(R u56 Z2665 56),Z4121⟩,⟨Z656,Z1797,(R u121 Z3039 121),Z656⟩,⟨Z944,(R u57 (R u41 Z2076 41) 57),Z3473,Z944⟩⟩,⟨⟨(R u65 Z127 65),(R Z1203 u32 32),Z2439,Z4021⟩,⟨(R u76 Z488 76),Z1569,(R u56 Z2764 56),Z4145⟩,⟨(R (R Z720 u80 80) u94 94),(R u101 Z1890 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z720 u80 80) u94 94)⟩,⟨(R Z985 u81 81),(R u108 (R u76 Z2259 76) 108),Z3608,(R Z985 u81 81)⟩⟩,⟨⟨Z183,Z1305,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4052⟩,⟨Z524,Z1591,Z2824,Z524⟩,⟨(R Z775 u80 80),(R u101 Z1933 101),Z3246,(R Z775 u80 80)⟩,⟨(R u21 Z1050 21),Z2333,Z3742,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1128 u94 94),Z2375,Z3940⟩,⟨Z334,(R Z1391 u92 92),Z2643,(R Z4107 u36 36)⟩,⟨(R u108 (R u76 Z595 76) 108),(R (R Z1734 u33 33) u36 36),(R u121 Z2943 121),(R u108 (R u76 Z595 76) 108)⟩,⟨Z924,(R u101 Z1999 101),Z3323,Z924⟩⟩,⟨⟨Z87,(R u85 Z1167 85),Z2420,Z3968⟩,⟨(R u65 Z434 65),Z1506,Z2689,Z4125⟩,⟨(R Z669 u69 69),Z1811,(R u108 Z3095 108),(R Z669 u69 69)⟩,⟨Z956,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,Z956⟩⟩,⟨⟨Z139,(R u96 Z1219 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4026⟩,⟨Z495,Z1573,(R u56 Z2768 56),Z4157⟩,⟨Z731,(R u101 Z1895 101),(R Z3207 u94 94),Z731⟩,⟨(R Z1011 u148 148),(R u108 (R u76 Z2267 76) 108),Z3613,(R Z1011 u148 148)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z1314 u58 58) u154 154),Z2586,Z4057⟩,⟨Z532,Z1597,(R Z2856 u120 120),Z532⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1938 101),Z3260,(R (R Z798 u12 12) u32 32)⟩,⟨(R u85 Z1066 85),Z2342,Z3823,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),Z2381,(R Z3949 u36 36)⟩,⟨Z344,Z1398,Z2647,(R Z4112 u36 36)⟩,⟨Z618,Z1758,(R u121 Z2978 121),Z618⟩,⟨Z928,(R u56 Z2025 56),Z3351,Z928⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),Z2426,Z3973⟩,⟨Z459,Z1518,(R Z2699 u120 120),Z4130⟩,⟨Z684,Z1848,(R u121 Z3138 121),Z684⟩,⟨Z967,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519,Z967⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1231 u120 120),(R u108 Z2472 108),(R Z4038 u36 36)⟩,⟨(R u76 Z499 76),(R u96 Z1582 96),(R Z2802 u120 120),Z4166⟩,⟨(R Z748 u143 143),(R u101 (R Z1904 u69 69) 101),Z3211,(R Z748 u143 143)⟩,⟨Z1027,(R u37 Z2278 37),Z3645,Z1027⟩⟩,⟨⟨Z285,(R Z1338 u92 92),Z2591,Z4064⟩,⟨(R u76 Z542 76),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u76 Z542 76)⟩,⟨Z894,(R u37 Z1959 37),(R u96 Z3294 96),Z894⟩,⟨(R u21 Z1077 21),Z2346,Z3896,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1143 21),Z2386,Z3953⟩,⟨Z353,(R u21 Z1449 21),(R u56 Z2654 56),Z4116⟩,⟨Z645,Z1782,(R u121 Z2982 121),Z645⟩,⟨(R Z934 u81 81),(R Z2058 u120 120),Z3427,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z115 65),(R u56 Z1192 56),Z2430,Z3980⟩,⟨Z478,(R Z1526 u32 32),(R u101 (R u85 Z2742 85) 101),Z4135⟩,⟨(R Z697 u142 142),Z1867,Z3178,(R Z697 u142 142)⟩,⟨Z972,(R Z2222 u105 105),Z3525,Z972⟩⟩,⟨⟨Z177,(R u121 Z1274 121),(R Z2537 u81 81),Z4043⟩,⟨Z503,(R u96 Z1586 96),(R u56 Z2812 56),Z503⟩,⟨Z767,(R u37 Z1908 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z767⟩,⟨(R Z1039 u92 92),(R Z2325 u105 105),Z3665,(R Z1039 u92 92)⟩⟩,⟨⟨Z290,(R (R (R Z1363 u25 25) u59 59) u155 155),Z2613,Z4086⟩,⟨(R u76 Z546 76),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u121 Z2931 121),(R u76 Z546 76)⟩,⟨Z900,(R u37 Z1970 37),(R u96 Z3306 96),Z900⟩,⟨(R u21 Z1083 21),Z2354,(R Z3906 u36 36),(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
