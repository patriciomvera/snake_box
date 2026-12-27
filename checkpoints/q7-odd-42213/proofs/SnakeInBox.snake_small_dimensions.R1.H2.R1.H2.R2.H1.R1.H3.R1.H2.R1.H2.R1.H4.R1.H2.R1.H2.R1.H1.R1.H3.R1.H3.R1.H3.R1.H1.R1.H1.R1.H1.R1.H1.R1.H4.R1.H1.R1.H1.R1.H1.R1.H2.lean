import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561118134336) (lf 57349) (lf 57349)) (lf 11745419407) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 11342651529) (lf 16644882534) (lf 11342651529) (lf 11342651529)) (lf 483379) (lf 1859683) (lf 3547567)) (node (lf 118207768879239) (lf 680003) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 55528894275589) (lf 14832738445) (lf 17181909236) (lf 1376419))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 97318390276241) (lf 139103322218715) (lf 3473689)) (node (lf 7674638256168252833928) (lf 3557138461) (lf 61029808365639) (lf 3424597)) (node (lf 84122774184073) (lf 15369543813) (lf 62129856716849) (lf 98965710602256)) (node (lf 56628540137479) (lf 16040714383) (lf 1153060609606975724) (lf 2031779))) (node (node (node (lf 2617319431) (lf 123159530176596) (lf 2617319431) (lf 2617319431)) (lf 12148170899) (lf 69825364451415) (lf 3211559)) (node (lf 29138736029701) (lf 11732696719620923932718) (lf 909419) (lf 3490145)) (node (lf 12819112087) (lf 127008023044231) (lf 1007699) (lf 105563317338136)) (node (lf 96768366002340) (lf 15101206673) (lf 1153061709118423230) (lf 2031784))) (node (node (node (lf 1188963496369373188) (lf 138552827412566) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1499191) (lf 17114587351) (lf 3359031)) (node (lf 954846693886673028) (lf 17114325167) (lf 132507057823917) (lf 3342703)) (node (lf 10625612834976674545680) (lf 1695939) (lf 1126034062429536434) (lf 1376284)) (node (lf 11879686285) (lf 186922681647172) (lf 141304224686273) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 126456722931776) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 122060220809414) (lf 3449251)) (node (node (lf 112161729912964) (lf 2031723) (lf 112161729912964) (lf 112161729912964)) (lf 4362559541) (lf 59930430971973) (lf 3227975)) (node (lf 118209782145171) (lf 1728707) (lf 132507192058031) (lf 3506557)) (node (lf 95119098552453) (lf 6376005711) (lf 8389615675) (lf 12886237248))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 106114751733905) (lf 139103322218701) (lf 3277083)) (node (lf 10403111059) (lf 11658630516849915559964) (lf 13208337187768711561254) (lf 3359063)) (node (lf 87971199107220) (lf 1630279) (lf 13577312605488510795824) (lf 123154966773776)) (node (lf 96218610196615) (lf 53331750395921) (lf 1153060609204256988) (lf 12080971828))) (node (node (node (lf 9597689991) (lf 15772319828) (lf 9597689991) (lf 9597689991)) (lf 6863008549520194945170) (lf 15101321435) (lf 3195179)) (node (lf 46731190509573) (lf 106115691372719) (lf 1958123) (lf 3391845)) (node (lf 999903581216882830) (lf 13960265924) (lf 679987) (lf 117657945423896)) (node (lf 385069) (lf 5839167571) (lf 141304359002353) (lf 105565196386356))) (node (node (node (lf 92919001325703) (lf 15033262176) (lf 92919001325703) (lf 92919001325703)) (lf 1396149973036711958) (lf 53332689952801) (lf 3506487)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 139104127590605) (lf 3457393)) (node (lf 12953329809) (lf 1679437) (lf 16712114357) (lf 548892)) (node (lf 15906218125) (lf 121510330671253) (lf 141303956119745) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 16644571200) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 999917328870719638) (lf 3178761)) (node (node (lf 11745222791) (lf 17046683755) (lf 11745222791) (lf 11745222791)) (lf 8389091381) (lf 13134550210374361710628) (lf 3244363)) (node (lf 118209782145159) (lf 55531042021381) (lf 140203773452463) (lf 3408255)) (node (lf 125905424130181) (lf 5302181903) (lf 16980599003) (lf 14362632278))) (node (node (node (lf 10000375941) (lf 16107724912) (lf 10000375941) (lf 10000375941)) (lf 1466419) (lf 1135030266232520908) (lf 3440925)) (node (lf 15944596496403) (lf 35738356244535) (lf 130857387704518) (lf 3490135)) (node (lf 1270064576834265106) (lf 12027736546106338197510) (lf 141303419347121) (lf 16644177936)) (node (lf 127004935774343) (lf 16174948559) (lf 1720444884831944766) (lf 1597608))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (lf 3557072917) (lf 140202833862863) (lf 3326251)) (node (lf 99516071190675) (lf 140200686117039) (lf 68727060930661) (lf 3539301)) (node (lf 53328528777241) (lf 13960265864) (lf 2007251) (lf 10201423896)) (node (lf 1532077) (lf 5839151123) (lf 141304358969569) (lf 117659824472116))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 105015642841255) (lf 1585320401457250336) (lf 3277119)) (node (lf 47832446984211) (lf 140750441922736) (lf 1957999) (lf 3359091)) (node (lf 303139) (lf 5167947789) (lf 16443547861) (lf 15033171996)) (node (lf 7449485359) (lf 1098995421161226388) (lf 9482770504547611443392) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 16846135515) (lf 3178773)) (node (node (lf 114910844690577) (lf 139654083887216) (lf 114910844690577) (lf 114910844690577)) (lf 8389140533) (lf 1099004218327990436) (lf 3211601)) (node (lf 1261025489527685140) (lf 15369609413) (lf 9372022478413690945710) (lf 3539327)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 16846119099) (lf 1335403))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 3959873587) (lf 69825498701915) (lf 3178789)) (node (lf 46732801122323) (lf 69823350956079) (lf 1071983720075411622) (lf 3375457)) (node (lf 119859250946194) (lf 15503909063) (lf 1085498367919390896) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 16174948557) (lf 141304358887615) (lf 15302197348))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 134152566751380) (lf 14967070935) (lf 3391797)) (node (lf 117108257235077) (lf 17114325179) (lf 68726792429645) (lf 3457383)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 2056371) (lf 138548666662936)) (node (lf 401453) (lf 14698602707) (lf 141304224751857) (lf 12080472116))) (node (node (node (lf 11342520453) (lf 16644866148) (lf 11342520453) (lf 11342520453)) (lf 100617260679318) (lf 1013431976714698912) (lf 3408193)) (node (lf 10268893319) (lf 140750441808032) (lf 69826572574767) (lf 3449251)) (node (lf 1368227) (lf 15906513101) (lf 17181909236) (lf 16107044892)) (node (lf 11879702695) (lf 52232641470535) (lf 3195139) (lf 138550679928886))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 16040452263) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 6198790635083801870468) (lf 138553901154406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8254906427) (lf 6913040483) (lf 3178821)) (node (lf 118209782161559) (lf 811075) (lf 110621361574202983892762670) (lf 3416479)) (node (lf 10773132750418740527108) (lf 15906480269) (lf 2056315) (lf 12080021539))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 132503030833321) (lf 139103053766869) (lf 3490073)) (node (lf 1543675923) (lf 8389042221) (lf 61029808136231) (lf 3473749)) (node (lf 88520954912905) (lf 125908377247941) (lf 62129454063665) (lf 105562780467216)) (node (lf 10846928735012479320070) (lf 1712209) (lf 1153060609606975708) (lf 16912449571))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (lf 12550856883) (lf 69825364418639) (lf 3227943)) (node (lf 46730922074117) (lf 106115691405495) (lf 876643) (lf 3514795)) (node (lf 14966841505) (lf 8486466157489704943750) (lf 1007667) (lf 10201096216)) (node (lf 92919873962120) (lf 16174948497) (lf 1153061708313116862) (lf 16912810108))) (node (node (node (lf 84122371432583) (lf 139652339056726) (lf 84122371432583) (lf 84122371432583)) (lf 34638307680295) (lf 17114587343) (lf 3408183)) (node (lf 954862087049461892) (lf 1581121) (lf 139104396091597) (lf 3375473)) (node (lf 10805780625) (lf 1794255) (lf 16980582645) (lf 12080021532)) (node (lf 15906250925) (lf 186922681647124) (lf 141304224555201) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 12885778496) (lf 1204357) (lf 1204357)) (lf 62126769446959) (lf 122060220809366) (lf 3514795)) (node (node (lf 9731956871) (lf 2031851) (lf 9731956871) (lf 9731956871)) (lf 4362559517) (lf 57731139018789) (lf 3342663)) (node (lf 12282159239) (lf 1859779) (lf 140203907735759) (lf 3539325)) (node (lf 125905692598437) (lf 7449747535) (lf 8523833435) (lf 1335363))) (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 132504104607913) (lf 139103053717709) (lf 3293467)) (node (lf 12013723795) (lf 11658900736126495326236) (lf 13208364209916567142438) (lf 3408215)) (node (lf 84122707067016) (lf 56630687948871) (lf 13577312605488242360368) (lf 126453501706256)) (node (lf 127005338443943) (lf 62128917192721) (lf 2089087) (lf 12215189558))) (node (node (node (lf 10134560903) (lf 131955623329876) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 123710025162959) (lf 3244331)) (node (lf 46732801187861) (lf 12953575607) (lf 1925347) (lf 3424613)) (node (lf 1318945) (lf 114362498449544) (lf 1666398938913718322) (lf 123155503644696)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 141304359002337) (lf 12080144436))) (node (node (node (lf 10268778631) (lf 15772418144) (lf 10268778631) (lf 10268778631)) (lf 1396146124410372118) (lf 193520556818512) (lf 3522871)) (node (lf 30238247673863) (lf 141300197744817) (lf 139104127590573) (lf 3482023)) (node (lf 15100813457) (lf 5436448837) (lf 16980549861) (lf 1597468)) (node (lf 1433647) (lf 1098999269653364932) (lf 141303419248833) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 11215908654132681342992) (lf 6376087579) (lf 3211529)) (node (node (lf 927837190414786694) (lf 17047576702) (lf 927837190414786694) (lf 927837190414786694)) (lf 8389091357) (lf 1099008066820260036) (lf 3260747)) (node (lf 1253401) (lf 11953868503918561476612) (lf 9372026984762366017742) (lf 3441023)) (node (lf 125906229502117) (lf 7449862223) (lf 16980598971) (lf 15033720928))) (node (node (node (lf 11074117765) (lf 2031683) (lf 11074117765) (lf 11074117765)) (lf 3691421747) (lf 1135030266232471756) (lf 3522845)) (node (lf 29138736029715) (lf 69823350956091) (lf 130857387704486) (lf 3539287)) (node (lf 12550627475) (lf 14430101703) (lf 132507057660081) (lf 138548129792016)) (node (lf 127005875364007) (lf 14027448465) (lf 1720444884026638398) (lf 14228455508))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 1387137825643986964) (lf 15101321423) (lf 3178801)) (node (lf 117108257235091) (lf 17114341567) (lf 62129722662989) (lf 3359079)) (node (lf 35736342732817) (lf 13960249480) (lf 2007219) (lf 15771828248)) (node (lf 1433763) (lf 14430150867) (lf 141304358969537) (lf 123157382692916))) (node (node (node (lf 9731907717) (lf 126459138850916) (lf 9731907717) (lf 9731907717)) (lf 100617327796375) (lf 1585320401457250336) (lf 3309887)) (node (lf 47832446984199) (lf 140750441922720) (lf 69826572574823) (lf 3391859)) (node (lf 319523) (lf 7315496973) (lf 16443547829) (lf 15301640220)) (node (lf 4228243495) (lf 9003002017000365523092) (lf 9482761497348356702400) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783057) (lf 14832853147) (lf 3375385)) (node (node (lf 7674566190327676371080) (lf 16913465468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362444829) (lf 9003074083391570215076) (lf 3342673)) (node (lf 1261021641035644936) (lf 13758931077) (lf 1974385) (lf 9663905808)) (node (lf 1368103) (lf 14966972615) (lf 2072701) (lf 1925283))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691405331) (lf 53332690001999) (lf 3195173)) (node (lf 15944596496389) (lf 69823216705591) (lf 62129454243941) (lf 3408225)) (node (lf 2214830101) (lf 14430036103) (lf 1153054011731607728) (lf 11275534360)) (node (lf 8486322024707295297670) (lf 14027432081) (lf 141304358756543) (lf 15436415078))) (node (node (node (lf 13745036271623) (lf 15772336214) (lf 13745036271623) (lf 13745036271623)) (lf 1098977826827436180) (lf 17114587355) (lf 3424565)) (node (lf 117110136316053) (lf 12819292335) (lf 68726792429613) (lf 3506535)) (node (lf 53328528744465) (lf 1695949) (lf 1859795) (lf 139648178307096)) (node (lf 368677) (lf 14430134419) (lf 141304224751841) (lf 15772057652))) (node (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 104465886920854) (lf 1153045214564941984) (lf 3440961)) (node (lf 12282175639) (lf 1597507) (lf 69826438291535) (lf 3187075)) (node (lf 1466531) (lf 14832738501) (lf 17181909236) (lf 2031644)) (node (lf 12819243183) (lf 52232641372183) (lf 3227907) (lf 139650191573046))))) (node (node (node (node (node (lf 155655) (lf 123158187999296) (lf 155655) (lf 155655)) (lf 16040583343) (lf 118211661586583) (lf 3350935)) (node (node (lf 9887797121270329483268) (lf 139653412798566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254873627) (lf 15504023779) (lf 3227973)) (node (lf 12282159251) (lf 1614019) (lf 140203907735783) (lf 3441021)) (node (lf 10773348923200854310916) (lf 1695823) (lf 8523849851) (lf 12080930868))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 106114751766673) (lf 123709890928845) (lf 3522841)) (node (lf 10134659219) (lf 8389042205) (lf 13208364209916567371846) (lf 3490133)) (node (lf 720660063086346376) (lf 125908377182341) (lf 13577312605488510992464) (lf 13087408144)) (node (lf 10847144907794593103878) (lf 62128917192783) (lf 1153060609606910172) (lf 16912769148))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 12282388627) (lf 12913288357382577635406) (lf 3309863)) (node (lf 46732801155093) (lf 12953575611) (lf 1007723) (lf 3539297)) (node (lf 999887088542466190) (lf 13356277897) (lf 811091) (lf 13087473688)) (node (lf 96768366002312) (lf 8855446076609906966672) (lf 1148555359906676926) (lf 17047027838))) (node (node (node (lf 92918464454791) (lf 125359358771296) (lf 92918464454791) (lf 92918464454791)) (lf 34638307581975) (lf 9371954918371161194702) (lf 3424567)) (node (lf 1237015) (lf 4362592305) (lf 139104396091565) (lf 3408241)) (node (lf 12953329817) (lf 1794243) (lf 16712114405) (lf 12214255644)) (node (lf 11611185293) (lf 1531270608053633044) (lf 141303956250849) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 15772155968) (lf 1335429) (lf 1335429)) (lf 62125695688721) (lf 118211594469526) (lf 3547567)) (node (node (lf 11745239183) (lf 16912449643) (lf 11745239183) (lf 11745239183)) (lf 8389140539) (lf 13134568226422340206660) (lf 3162443)) (node (lf 14429642887) (lf 1613893) (lf 140203907735727) (lf 3359103)) (node (lf 99517145063557) (lf 6375989319) (lf 8523833403) (lf 1597603))) (node (node (node (lf 11074084997) (lf 1597547) (lf 11074084997) (lf 11074084997)) (lf 132503030800529) (lf 1008927827197329612) (lf 3375389)) (node (lf 7748434236364146507923) (lf 11658900732827557789724) (lf 13208364209366475784230) (lf 3424599)) (node (lf 87971199107208) (lf 56630687883271) (lf 13577312604388730732592) (lf 9664552976)) (node (lf 100616656707719) (lf 12396644407632502292496) (lf 1720444884832075870) (lf 12886278208))) (node (node (node (lf 11208302727) (lf 16644735060) (lf 11208302727) (lf 11208302727)) (lf 3557187621) (lf 140202833862871) (lf 3260715)) (node (lf 46732801122309) (lf 140200686117047) (lf 2056427) (lf 3457381)) (node (lf 18143888220177) (lf 114362498449544) (lf 2056437) (lf 125354526933016)) (node (lf 1433773) (lf 5704933395) (lf 141304359002305) (lf 13087703092))) (node (node (node (lf 11342520455) (lf 16644833376) (lf 11342520455) (lf 11342520455)) (lf 1396149973036613654) (lf 1585320401457250336) (lf 3178813)) (node (lf 47830433718279) (lf 141300197630113) (lf 8855504637150434525356) (lf 3506545)) (node (lf 15101075617) (lf 5436448781) (lf 16980549845) (lf 14227767324)) (node (lf 3288719399) (lf 990909030104334484) (lf 9482770506747171700960) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 139650862661696) (lf 1597575) (lf 1597575)) (lf 11216124826914795126800) (lf 8255135771) (lf 3244301)) (node (node (lf 44531361882121) (lf 16644964464) (lf 44531361882121) (lf 44531361882121)) (lf 4362510381) (lf 1099008066820260004) (lf 3293515)) (node (lf 18143619768341) (lf 11953940561512599404548) (lf 8855513644349823500462) (lf 3473791)) (node (lf 125906229436549) (lf 14027448519) (lf 17114816731) (lf 15302156388))) (node (node (node (lf 11074183301) (lf 2031811) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 1826911) (lf 3211553)) (node (lf 46730922074131) (lf 35738356211759) (lf 127008761233574) (lf 3211615)) (node (lf 14698111123) (lf 15503843527) (lf 1153054011731837136) (lf 139647641436176)) (node (lf 127005875298439) (lf 132506252353743) (lf 14093884496544365527102) (lf 14362673238))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 99517749035156) (lf 17114603743) (lf 3326257)) (node (lf 117110136283283) (lf 12819325111) (lf 62129722662957) (lf 3408231)) (node (lf 53328528777233) (lf 745549) (lf 2056419) (lf 131951596797976)) (node (lf 1053944579064430754) (lf 14698586323) (lf 141304358904001) (lf 125356405981236))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 104465887019174) (lf 193520556703776) (lf 3350935)) (node (lf 10268893331) (lf 1153027620231053472) (lf 62129856897071) (lf 3506547)) (node (lf 811043) (lf 14027432133) (lf 16443416757) (lf 15435874332)) (node (lf 7449468967) (lf 1098999269653250196) (lf 3162371) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 132504104607919) (lf 9224371956933029675162) (lf 3408153)) (node (node (lf 7674638256168252850316) (lf 17047683198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389140525) (lf 1099008066820014244) (lf 3375445)) (node (lf 1261025489527685128) (lf 15369674949) (lf 62129856946257) (lf 10939924496)) (node (lf 30239724199943) (lf 16040714439) (lf 208915598884972) (lf 16107462768))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 12282405043) (lf 69825498701911) (lf 3227941)) (node (lf 29139004497941) (lf 69823216672815) (lf 1925227) (lf 3440993)) (node (lf 10477894764999764770828) (lf 15503777927) (lf 1153054011597390000) (lf 98966247473176)) (node (lf 97318121808009) (lf 132506252353741) (lf 1153061709118554334) (lf 1376363))) (node (node (node (lf 13745036271621) (lf 131955757547606) (lf 13745036271621) (lf 13745036271621)) (lf 1098977826827436180) (lf 140202699579599) (lf 3506485)) (node (lf 117110136283269) (lf 140200551833775) (lf 139104396091621) (lf 3539303)) (node (lf 53330676293657) (lf 1679555) (lf 1859763) (lf 286748)) (node (lf 892973) (lf 14698569875) (lf 141304224751809) (lf 131953475846196))) (node (node (node (lf 10268844169) (lf 139653278580836) (lf 10268844169) (lf 10268844169)) (lf 855784546461073558) (lf 1153045214564843680) (lf 3506497)) (node (lf 14429659287) (lf 565315) (lf 69826438291503) (lf 3219847)) (node (lf 1859747) (lf 15906480325) (lf 2040052) (lf 16912449564)) (node (lf 16040468655) (lf 1540282755446358086) (lf 3252619) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125357211287616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452239) (lf 122609976533143) (lf 3416479)) (node (node (lf 112161729937549) (lf 16108052592) (lf 112161729937549) (lf 112161729937549)) (lf 1126004372998078618) (lf 8634112179769926238370) (lf 3211591)) (node (lf 14429642899) (lf 1630403) (lf 132507192058063) (lf 3473789)) (node (lf 99517413531813) (lf 5436465223) (lf 8389615707) (lf 12215148598))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 132504104607917) (lf 139103322218709) (lf 3244315)) (node (lf 10403094675) (lf 8388976669) (lf 13208364209916567371814) (lf 3539285)) (node (lf 720660063086346376) (lf 8412670172895966150788) (lf 13577312605488510992432) (lf 117657408552976)) (node (lf 100617059377319) (lf 62128917192781) (lf 1139548161054703836) (lf 17046986878))) (node (node (node (lf 4765048839) (lf 14227955796) (lf 4765048839) (lf 4765048839)) (lf 12550824083) (lf 123710025195735) (lf 3162411)) (node (lf 29139004465157) (lf 140200686117051) (lf 1941739) (lf 3375461)) (node (lf 999903581619536014) (lf 14027382921) (lf 811059) (lf 116558433779736)) (node (lf 96768365985928) (lf 1728595) (lf 141304359002361) (lf 100067638165556))) (node (node (node (lf 9731907719) (lf 126458870415456) (lf 9731907719) (lf 9731907719)) (lf 1396149973036711974) (lf 1843297) (lf 3473719)) (node (lf 30238247673875) (lf 4362592289) (lf 132507057627309) (lf 3441009)) (node (lf 15100813465) (lf 1053962173398220994) (lf 16712114389) (lf 12885426204)) (node (lf 15906218149) (lf 186922681532436) (lf 141303956250817) (lf 12214362166)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 62126769446957) (lf 122060220711062) (lf 3383707)) (node (node (lf 13892722831) (lf 16913358972) (lf 13892722831) (lf 13892722831)) (lf 3959857181) (lf 13134568226422340206628) (lf 3195211)) (node (lf 14429905047) (lf 55531042086981) (lf 140203773452495) (lf 3383707)) (node (lf 125906229469349) (lf 7449731143) (lf 17114833147) (lf 14228414548))) (node (node (node (lf 13221568645) (lf 16107044931) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497320592) (lf 1135030266232520916) (lf 3391773)) (node (lf 1220629) (lf 1564735) (lf 131407143297191) (lf 3473751)) (node (lf 87971199090824) (lf 12027664488512300269574) (lf 141303419363537) (lf 15771762704)) (node (lf 127005875314855) (lf 15101206735) (lf 1720444884832075838) (lf 1376323))) (node (node (node (lf 13355786375) (lf 138552693194836) (lf 13355786375) (lf 13355786375)) (lf 3557187605) (lf 15101321431) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 12953575599) (lf 1941613) (lf 3506533)) (node (lf 35736342732825) (lf 13289160840) (lf 2007267) (lf 126454038577176)) (node (lf 1417379) (lf 6107619411) (lf 141304358969585) (lf 116560312827956))) (node (node (node (lf 84122371432581) (lf 138553498501216) (lf 84122371432581) (lf 84122371432581)) (lf 11437260579116744491030) (lf 193520556818464) (lf 3277117)) (node (lf 47832447000599) (lf 106115624206496) (lf 9298240007368015970476) (lf 3539313)) (node (lf 123708011454609) (lf 7315497029) (lf 16980549813) (lf 14362001436)) (node (lf 4228259887) (lf 1098999269653364884) (lf 9482770506746634698944) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 106114751783081) (lf 14967087323) (lf 3522833)) (node (node (lf 82209907429036952849072136) (lf 138554572243056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362510365) (lf 1062975421309026468) (lf 3342667)) (node (lf 10330320810210796666888) (lf 14295867589) (lf 9372026984762365821102) (lf 3506559)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 17114816699) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 3557187603) (lf 53332690034775) (lf 3293473)) (node (lf 46731190509587) (lf 69823350956087) (lf 130857387475110) (lf 3318163)) (node (lf 14698373275) (lf 13893165191) (lf 1153054011731837104) (lf 10200776728)) (node (lf 6715398561535624495238) (lf 15101206733) (lf 141304358887647) (lf 15033761888))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 134152566751396) (lf 140202699612375) (lf 3375413)) (node (lf 99516071190661) (lf 140200551866551) (lf 68727060930637) (lf 3424615)) (node (lf 53330676293661) (lf 745551) (lf 2056403) (lf 16644243480)) (node (lf 3288703013) (lf 14295916691) (lf 141304358772929) (lf 126455917625396))) (node (node (node (lf 10268778629) (lf 15772450916) (lf 10268778629) (lf 10268778629)) (lf 104465887019158) (lf 1153045214564942032) (lf 3375425)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 69826572574799) (lf 3252619)) (node (lf 1351843) (lf 14832771277) (lf 17181909236) (lf 876572)) (node (lf 7449600047) (lf 1761367) (lf 3187075) (lf 16644489270)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 106114751766697) (lf 123709890978005) (lf 3424537)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389140509) (lf 1892455) (lf 3391829)) (node (lf 1261025489527668744) (lf 14295801989) (lf 62129856913489) (lf 11275468816)) (node (lf 56628540203047) (lf 16040845519) (lf 9445872513900345131228) (lf 2031651))) (node (node (node (lf 1543577607) (lf 117661971955796) (lf 1543577607) (lf 1543577607)) (lf 12550840499) (lf 69825498701903) (lf 3326245)) (node (lf 46731190542357) (lf 11732417495893935570990) (lf 893035) (lf 3473761)) (node (lf 10805797015) (lf 127008023109831) (lf 1007715) (lf 100065759117336)) (node (lf 792726454291169416) (lf 16175079633) (lf 1153061709118554302) (lf 16107503728))) (node (node (node (lf 1188959098322862084) (lf 16644751446) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 134152566636692) (lf 14967038159) (lf 3522869)) (node (lf 810731505810817156) (lf 17114325175) (lf 132507057823949) (lf 3285391)) (node (lf 53330676293649) (lf 1794253) (lf 1728691) (lf 1335324)) (node (lf 11879686309) (lf 1744981) (lf 141304224686305) (lf 16644472884))) (node (node (node (lf 11342585993) (lf 15772467302) (lf 11342585993) (lf 11342585993)) (lf 516155) (lf 1153045214430625952) (lf 3522881)) (node (lf 100615582834823) (lf 581699) (lf 69826438094895) (lf 3375485)) (node (lf 1351717) (lf 15906611405) (lf 2097401) (lf 17046683676)) (node (lf 12819226791) (lf 1540282755446358038) (lf 3260675) (lf 13087801408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2286195843b07f9 0x1af2451c2970ef5 0x11bc35ec61f0df2 0x97a453c119114b) (w 0x9da12ac2550aa6 0x16142d8425f847a 0x22ae1e483fe9153 0x22b62ce854107c1)) (q (w 0x22be16382d103a9 0x1b22458c5410b61 0x22ce37286c98e06 0x16962d4854d0b49) (w 0x1aa22d4c45d0811 0x1c3c33048b58e1e 0x9a445cc61b116f 0x31445dc2330232))) (q (q (w 0x22fe3818700917b 0x11bc460c59d0d76 0x1272462c4d91187 0x61224bc4970a9e) (w 0x1c2fa85f70c72 0x24e1038092893b 0x462463c55d0965 0x13cc2d748c981de)) (q (w 0x155e2ab85bc9197 0x9a2466c8b50c35 0x23462d888cf8a86 0x182430587130cd2) (w 0xffa469c6ad0d62 0x15441f648d58a92 0x8cc13443ed87ea 0x167e2c7859e87eb)))) (q (q (q (w 0xf241f148d78ada 0x236e07e840a91b3 0x1bfc46ec70f0e19 0x3d407c801a91bf) (w 0x112c199840e91c3 0x239618f83f091c7 0x22fc37248e781ba 0x167a474c5250b3a)) (q (w 0x226a2cfc5630b8e 0x2012475c5690ade 0x204a476c5dd0bb6 0x23b6476886f0bd2) (w 0x752477c1670259 0x4b2167c2c5059e 0x120c25248f182ca 0x18be381862e91e7))) (q (q (w 0x23d62c785cd0b45 0x16062ed85630b01 0x1aa447bc70f0d39 0x21b40b6881091f3) (w 0x183c378854a91f7 0x23f638186788de3 0x23fe2e985c71025 0x23fc44f85dd1029)) (q (w 0x240e37e868e9203 0x23d2482c58f0b45 0x1c3c35c49078ade 0x11cc485c70d1213) (w 0x243e2b38576921b 0x196a488c5c70afd 0x17942bf49138df2 0x182c3608472922b))))) (q (q (q (q (w 0x23c440249178cfa 0x204248cc12d02ce 0x240444d889d0b9a 0x1b6437586ae9237) (w 0xb4c16587fa8d5f 0x247e2bf87f6923b 0x1a7a490c2df04ed 0x249635d89238e06)) (q (w 0x11d2484c9090d51 0x249e34f86070d76 0x12d2494c90907f9 0xce425a492b835e) (w 0x24be36186c0925b 0xa1409849318cfa 0x24843f24285882a 0xce42064415902a))) (q (q (w 0x24d62c285ac9267 0x94a49bc6f90d41 0x24e6352860b0cba 0xfaa49dc5410b59) (w 0x61c0e3493d862e 0x16142d7493f843e 0x182c33e82e89283 0x25162c785a09287)) (q (w 0x1b0623a89430d81 0x11844a1c33b081d 0x252615b85b0928f 0x19dc174494b8b0a) (w 0x253e386860f129b 0x19da4a8c8f10ecd 0x87c0ea4953916e 0x255e18b83ec92ab)))) (q (q (q (w 0x11fa4acc22b05f1 0x8cc129495b877e 0x257e38786e292bb 0x25862b485630fc1) (w 0x36c42649638afa 0x15642d049658fbe 0x254c17449678aa6 0x158c2b6884c92a7)) (q (w 0x193c35b869492d3 0x7524b5c1cb06b2 0x1f7a4b6c4c90a1a 0x9e24b7c56f0ac6) (w 0x15a43d44971835a 0x354120825892e7 0x25de11582f092eb 0x15fa4bcc33b0035))) (q (q (w 0xabc13b497b8bba 0x72c302865092fb 0x25fe45883fc8ca3 0x26060c388af05e1) (w 0x7524c1c24504ed 0x118446d49858b26 0x261e27985b291b7 0xd424c4c23d04b1)) (q (w 0x19624c5c34f06ea 0x20d400d46598e06 0x1b0c32e48358f42 0x24e41f2498d8d4a) (w 0x1b3437586a29273 0x264624883e5131f 0x9ea4c9c33b0819 0xb5c0ea4995834e)))))) (q (q (q (q (q (w 0x253e4a785b285af 0x134427984bb11d1 0x249c1f349978b0a 0x1a9636186a49333) (w 0x9da4cdc5c70af1 0xc1c4bc499d8596 0x267e2af840c92f3 0x26860bb81790385)) (q (w 0x103a4d1c4471285 0x1c3c36949a5889e 0x269e2c585b08da7 0x10724d4c55f04f1) (w 0x10a423b49ab8b22 0x193e32781ca935b 0x16bc4afc95f0e19 0x26c60d881c4935f))) (q (q (w 0x14f24d9c39d0a31 0xffa4dac4e50446 0x207447049b79162 0x1e1a470c0fd0f22) (w 0x26e60bc817b04f2 0x9aa4ddc22b0389 0x1c124dec60f0cc2 0x10642b049bf8df2)) (q (w 0x27062b3857c8833 0x1ed2093c07d024d 0x27163f689c3835e 0x99a238c15508e1) (w 0x174c42849c7856e 0xa943b649c99002 0x27360d787b29397 0x1cda4e7c31d0931)))) (q (q (q (w 0x16642b049d1852e 0x1c4c358897e93a7 0x199433486090c16 0x25fe15b843d04ce) (w 0x1c4c4eac6f90d59 0x150c2a4894907fa 0x16f24bfc43d12fe 0x1be433249d78b1e)) (q (w 0x17ea4ecc7130ccb 0x1c32589db8dee 0x12640f384ee93bb 0x79c0e349df8926) (w 0x1a424f0c4ef03c6 0x276e1ac800713b6 0x1a42460c8c108d5 0x8f412d49e38dee))) (q (q (w 0x279e21e83fc93cb 0xba2038c071038d 0x8cc13349e9856e 0x27b648585b093d7) (w 0x2b2301c6050c05 0x90c2b046058482 0x27c6497846a93df 0x1d024f9c8b50dfd)) (q (w 0x27de2f389f58532 0x1d642b489f50e79 0x27cc2ce49f58ac6 0x1d6c21e858507fa) (w 0x1d5426889f50ba6 0x1d6439e874d13ee 0xf242b185690aca 0x167428e85ac8eab))))) (q (q (q (q (w 0x1ae437f871308d6 0x1aa4356860f0c12 0x27ce21e858507fa 0x19a44fac6c30d61) (w 0x1d243aa857c93ef 0xca44e087470672 0x27e612181d48eab 0x1c4c23782e71151)) (q (w 0x1ab430786090d72 0xb9e1e483fd0d52 0xf8a4fdc3390e91 0x1a7439b89fd8196) (w 0x10f41fe86a90c1e 0x27043a383c90652 0x28062b4857893ff 0x27ec3aa89ff0e7a))) (q (q (w 0x11842de49fb8eb6 0x1d242bc89ff8a9a 0x1d542bc4a038792 0x182c33489ea940b) (w 0x281e15783fd0d62 0x1cfc50389ff0e91 0x280c0cd8329035e 0x15a439e89c10e8e)) (q (w 0x15342de85bf086a 0x12bc3aa89fb140a 0x24a423747558e76 0x27ee492846e9253) (w 0x27fe3f884d10fe9 0x27aa501c3c907f9 0x281637f860f0cc2 0x11ba503c0c511b1)))) (q (q (q (w 0x27343f54a099212 0x282e2cb81d4939b 0x100c506c9f704d5 0x283e21e80ef0466) (w 0x11ca312c60d0c49 0xce43f64a118756 0x28561f183c91427 0x15e250bc0bf0ec5)) (q (w 0x24dc3824a198aca 0xc342ce83e71437 0x287624a8499099e 0x216250fc54107c5) (w 0x17f432581cb0672 0xaf407580070bf6 0x9c50a8a0504d6 0x94c151829102e2))) (q (q (w 0xbf42a483c9079a 0x196c35083e707c6 0x1c1430786090cc2 0x1a32dc0c50dfe) (w 0x124a2fdc5fd0bf6 0x23e44f345fd8aca 0x14d2502c3c907c6 0x19443704a218746)) (q (w 0x289605783e69447 0x19aa513c23d04ad 0x179c3ee466b8c1a 0x28a63ea87c909a2) (w 0x2572515c2af0b5d 0x183432f495d818a 0x1824382859c8c1b 0x28542f386a113fe))))))) (q (q (q (q (q (q (w 0x196c2ce46098fca 0x27740e5465b89a2 0x2776267859c8d43 0x28563d682990f51) (w 0x72a516c7c50ba6 0x286c1f1464b8c96 0x15042ce4a2f8b3a 0x28c634e86ff07c6)) (q (w 0x28ce3e281af0ff5 0xd6251ac53f0919 0x1bac37446918d22 0x14b451bc6bf0dd3) (w 0x173c44b4a3988ea 0x176444c4a3b8b8e 0x96244cca3b113e 0x3141294a3b806a))) (q (q (w 0xadc4a989c6947b 0x285e0628a1692a7 0x271c4a4c5431291 0x28fe30786610e1a) (w 0x1252520c67b05d1 0x5443b34a4389d6 0x150c2d84a4582ba 0x2926491861c948f)) (q (w 0x17d62fb85f5000d 0x1df2525c1af0f85 0x2fc3be4a4d82a2 0x183c30d8a4d0232) (w 0x1fe407784010d52 0x1d5452583c90652 0x1002525c33910c2 0x293607788c9119a)))) (q (q (q (w 0x8241774a4f8792 0x294e0a8846e94a3 0x8cc52aca0d0801 0xb342df4a5781de) (w 0x3145028a2c94b3 0x10f41734a2d8ad2 0x296e072840285cf 0x6bc1948a2d12e5)) (q (w 0x196a4b9c1af0f6a 0x179c431885d0b0a 0x215414c88030ba6 0x15942b4819b0fa2) (w 0x174c3fd465b92e6 0xa6452b8a050fca 0x1f8a516c3c9018a 0x13444bf87dd0b9e))) (q (q (w 0x9ac2a1859d1452 0x183c30586ff0cd2 0x3bc20086a90d62 0xf2451687c70faa) (w 0x15a42b289730cb6 0x1d92305c19b0652 0x1334505465b853e 0xf8c5248118899b)) (q (w 0x282e52483e292e7 0x292c2bf860b0af9 0xf82305c7550672 0x5a41774a2d861a) (w 0xf8c05f87669497 0x1004354860f0d3a 0xf2419487e501de 0x183c354840094af))))) (q (q (q (q (w 0x297e0d787ac94bb 0xce44018a570ea9 0x177452f860b0bba 0x184402f4a578c16) (w 0x1be430f45f78bee 0x297e0d787608c3f 0x297c3b2897f0efd 0x171c52b819b0652)) (q (w 0x28244f3497f8c16 0x293c5198a5f887a 0xca41e4897f017e 0x182c2e38a5702ba) (w 0xce44e1897f8eaa 0xba429084749387 0x1a7c30386790d76 0x271c2a183e30b5e))) (q (q (w 0x66c4e187ed056e 0x171c4318a5702ba 0x176419c897f10ba 0x19843aa80bf0c16) (w 0x271c4e246078e1a 0x295c0cd86070a92 0xce44bf85c710c6 0x1a32303c6610c16)) (q (w 0xe9c1d583590bee 0xfc011843f0872 0x47c1f3846f08ea 0x186c34e86b90232) (w 0x57405f86070c1e 0x216440d875514ae 0x25fc42e85c710c6 0x1dbc30585d90672)))) (q (q (q (w 0x279a2fbc33912fe 0x23f434f46078792 0x158c2fb85788c1f 0xce441f45f78c16) (w 0x1a7e466811c8c17 0x15f2466c3a306a5 0x148423948fd8ac6 0x270e2b4857c92ff)) (q (w 0x10024e2c3250931 0xa644e449c78a92 0xb7c2e24a0f941e 0x293e2a982769467) (w 0x273252bc0c1023d 0x1d540cd8329141e 0x213c2bf89c30f9e 0x17dc30588fd0bee))) (q (q (w 0x182e14b877c8bef 0x1d56201890908e5 0x15824e6c2a50ec1 0x1712507c3d7048a) (w 0x27042fb4a6185b2 0x24c649884748bef 0x1f0a531c0cb1409 0x6bc532c57d0ac6)) (q (w 0xf2449389fc94cf 0x1a744fe877c924f 0x29ae3548a698e1e 0x29ac5014a6d8c0e) (w 0x1982501c3c90652 0x66c157826714d2 0x280a330c7f90466 0xf2433085c5086a)))))) (q (q (q (q (q (w 0x29b444f466190c2 0xce443083c90cc2 0x15342b18567109e 0xca44b18a670afa) (w 0x52c0944661895e 0x1dfc5028a5f015e 0x66c52a80e5054a 0x280e1e482330652)) (q (w 0x17dc50182a50edd 0x159c4e54a038cc2 0x29a6053814494cf 0xce43308a0314cd) (w 0x1c0c35586069407 0x167407e87010fda 0x59405789ff0252 0xca43f286090bce))) (q (q (w 0x16142b387eb0aca 0x18241738a128c13 0xca450187eb0ff6 0x18262b386610bee) (w 0x200a380c0af07c5 0x1d9c0658339140a 0xca414c8801082a 0x293c16585670aa6)) (q (w 0x16724ffc26101f6 0x27fc3044a0389a2 0x288a2fbc6610bee 0x7dc2a5850102ea) (w 0x1474148824f0716 0x16b445484bf03ba 0x1c4c37a859d08d6 0x1be436186ff0d72)))) (q (q (q (w 0x1aa435686b10e1e 0x16141e48607140a 0x93e1e9840a82eb 0x15f20bac43d02e9) (w 0x240c35a45f78bee 0x200a222c44506b2 0x165c53046098532 0x1aa6040812e8b2f)) (q (w 0x1ab60af81570e35 0x198235ac0e50801 0xa943b3470f8532 0x10024ffc6611207) (w 0x27fa4fbc26f13ee 0x17de2fb85d30e1e 0x280a387c9c11001 0xa7c3b149ff8e12))) (q (q (w 0x288e2fb86611427 0x179c3f189f30fb9 0xf2451187c90ba6 0x198419487d10f9e) (w 0x270c4e083390bee 0x257c29345f78afe 0xb9c3e446618b5a 0x113c23c49f382ea)) (q (w 0x12641be84949447 0x298614c8814949f 0x21c42ed889f0bd2 0x1f8a533c57f0bee) (w 0x1f4a533ca671386 0x20142be85690532 0x171c2e885d310de 0x299e2fb857f14ce))))) (q (q (q (q (w 0x1b2c1298547091d 0x1c1434086f90cbe 0xde429b465f8e16 0x26bc2934a6d8a76) (w 0x10042a284a4935f 0x15640ef825694df 0x16b2538c1e30b42 0x257c2954a7389e6)) (q (w 0x29de37c871294eb 0x1b2a53cc5e50af1 0x28ec51349bf937e 0x111c2044a3b847a) (w 0xf6c2064a7b87b2 0x42441a4a7d8212 0x22ac47c83e294ff 0x2a0622a85c091f3))) (q (q (w 0x1052505ca0b022d 0x15413c441581ca 0xd441a4a8380a6 0x8f412c8a27014a) (w 0x2a1e1ce8516950b 0x2a2627d84fd12d5 0x12ca545c5450951 0x1be43734a8d890a)) (q (w 0x6e2373c6d70a4e 0x26a413b8a8f83fe 0x1b9c2534a918abe 0x9dc5418a8e8dcf) (w 0x2a3e081840d04f2 0x120c27984d10dcd 0x22ce45985268dcf 0x151c36186db0951)))) (q (q (q (w 0x14fc25246b18d62 0x100435889f69527 0x27de1db847e8d63 0x1be43654a958852) (w 0x2a5e4c7848c8d97 0x1c3253bca770dad 0x89c167470d91ee 0x1b6247bc2f305f2)) (q (w 0x113c23e46d98dd6 0x2a3c08189b89533 0x1b3637586cc951f 0x1bae096802b0251) (w 0xb3a54dc5650af9 0x2a7617982f9044a 0x100254fc1b304e9 0xc341a54a8b9516))) (q (q (w 0x2a8e16682749543 0x2112552c4dd0b41 0x12d2553c84b09e6 0x36c1f84aa9809e) (w 0x2ab601784989557 0x95a50dca1b0b39 0x1254557c54f0aba 0x153c2ae825a9563)) (q (w 0x14ee1df853a9567 0x103a301c603000d 0xabc1794ab5889a 0x29662a68a58956f) (w 0xb5a55cc08b013d 0x80c13a42d785ba 0x97c0ff82789577 0x2af62c981d5047a)))))))) (q (q (q (q (q (q (q (w 0xd4255fc483094d 0xabc13d4ac1867a 0x1a0433f4ac38336 0x2b1615782748cff) (w 0xbda563c2cd04bd 0x38217bc16d059e 0x9d2564c0110012 0x29dc2d94acb80a2)) (q (w 0x1b5e37c86d6959b 0x124a37cc42707dd 0x16fa567c4df0632 0xf2447c4ad18ab2) (w 0x2b4e165827a91f3 0x1dd256ac65b0ff1 0x1a1256bc883053e 0x1a1618a835913c6))) (q (q (w 0x24824f1c4d109ae 0x2b6e11e8ad981f6 0x170256ec22705f1 0x2b7e26681d505b2) (w 0x922049c3a10125 0x132428c424982f6 0x144e26485128743 0x14521a1c3070685)) (q (w 0xc2c24345158992 0xc9e1828326890f 0x6ea0dbc179036d 0x5e40dc41bb82f2) (w 0x145e26485168373 0x13ba276c4c709d9 0x5dc0cb44ef898e 0x6660bb8198832f)))) (q (q (q (w 0x289a28cc4c91365 0x15a44f249b38ad2 0x2a1e2648a8693cb 0x6920d1c1730345) (w 0xbf418a417382e6 0xc5617f832e834b 0x60a197c2ff0661 0xbf4189418382e2)) (q (w 0xcc626085028627 0x612280c4c10a01 0x4344a3418582e2 0x251e03689b08a07) (w 0x290a4d8c571139d 0x15c44e249cf8ad6 0x290e2ba8aaa938b 0x1052263c4c713c1))) (q (q (w 0x5a454e441581de 0x1b9e25d86e693c3 0x2a224f1c4bf13c5 0x5dc4c04a898982) (w 0x2a3e1308a8e9303 0x1a0b8c1710939 0x17e4003449d8c02 0x1e2ff80068bf3)) (q (w 0x72a2ffc6470395 0x19340e546018c92 0x191e34683588397 0xd62324c68f06b1) (w 0x1a541ac464d8d26 0xd6634b83588d1b 0x152a347c6f30a95 0x1c0c347454b8dea))))) (q (q (q (q (w 0x188e36186228d1f 0x185a319c6810c65 0x1bec2ff46178d02 0x191e37d86468bff) (w 0x17e231dc6fd0c75 0x1bf430045f98dfa 0x192637e86488c03 0x190a31ec6f70c79)) (q (w 0x1bdc34446438dee 0x1e36f80068d03 0x19320e5c6df0395 0x1adc315464d8dbe) (w 0x18de35b86368c57 0x1a3224ec6b70939 0x19d431f46898d6e 0x195633a86548c7f))) (q (q (w 0x6a1b0c3610035 0xc1400d43098612 0x19d6416801a860b 0x6a17dc2fb0035) (w 0xc2c00d4307860e 0xd761ae801a8617 0x6a1b2c3650035 0x209400d468d8f62)) (q (w 0x1a5640c801a8d27 0x6a34bc7ff0035 0x20f400d46b79072 0x1b7e418801a8d87) (w 0x6a379c81d0035 0x20a400d46f58fd2 0x1bee3a2801a8def 0x6a37ec8210035)))) (q (q (q (w 0x1c9400d47038f9a 0x6e3b5801a8e4b 0xd9a00cc01906cd 0x3c1b347458f1a) (w 0x5600a8366801f 0x121a1b3c79b0e89 0x1e6433a448782fa 0xbee3c582fa8ceb)) (q (w 0x28ea185c17d0615 0x1e0434647458ad2 0x1a4e3ca86928d1b 0x1a5a34ac78f0d29) (w 0x1e9435b46978f12 0x1b0e3d386c28d6f 0x1bca36fc79d0dbd 0x1e1c37a46f38f22))) (q (q (w 0x1bde3cb86f68deb 0x1bf237dc7390df5 0x1e1438146fd8f26 0x1c7638e87248e07) (w 0x29c200dc75f0035 0xbf44f147258ade 0xf5c18f83088ebf 0x15b421383ef07da)) (q (w 0xa5c14c877c8ed7 0x1e2e18e83528f0f 0x6441a478d877e 0x1e3e445800f002a) (w 0x1e5638c866b04d1 0x1e660e181df0331 0x9623cdc1b1128e 0x90412d47b18ab2)))))) (q (q (q (q (q (w 0xb5c13b47cd831e 0x1f7427987d68fd3 0x1ec62a687b08fff 0x11da40cc2991425) (w 0x15b448243b5876a 0x234c455481d884e 0x20960d784b29043 0xc4a414c03504ad)) (q (w 0x14fc2ce43138d06 0x20b636488bf091e 0x20c61e683cb13b5 0xf9a41cc0bf1331) (w 0x5fc248483d9492 0xf84057854504aa 0x266649186c907ce 0x16942d181e31309))) (q (q (w 0x276e2c785c0930b 0x86e112821b03a9 0xbba112c0e70bf5 0x10e44d349e3855e) (w 0xe941d38358934f 0x29c626985249477 0x1a8254ec03701c1 0x41c0564aab8472)) (q (w 0x242c23740ad87b6 0x2b8e21c89a715c3 0x39c572c23b04d1 0x2ba6087899c95cf) (w 0x11ba575c7f7047a 0x22c41f14aed8872 0x1aec35c892311ba 0x13c42954aef88de)))) (q (q (q (w 0x2bce2c985a295e3 0xab615681cb0cdd 0x118457ac2d313b5 0x11842044af78b9a) (w 0x2bee19b834a95f3 0x16a257ec37f0b45 0x108c3c74aff8666 0x163c4a285a306fe)) (q (w 0x24f6215893c9603 0x102405380dd12f1 0x108c22b841d07de 0x15bc57f893d0f1e) (w 0x2c0e2c783d30f42 0x2c1622f84590f1d 0x2c424e4b078816 0x120c27984a49613))) (q (q (w 0x5400c86969617 0x150c1334b0d801e 0x3c00a86c284cf 0x17344ed4b0f9126) (w 0x2c4e1d384749623 0x2bd2112c0eb0449 0x4344a14b158b9a 0x19ac46e88d0962f)) (q (w 0x1232468c6c50d72 0xc0c411883709a2 0x19b41544b1985fa 0x19b6268882c8553) (w 0x9fc16081cb0ce1 0x2c6e262859c8583 0x239a4c9c10d1325 0x43441a48e78aea))))) (q (q (q (q (w 0x44453f4b1d820e 0x7bc0f885ae94ff 0xc0417e83e0963f 0x7bc0f885b285fb) (w 0x2c8e2e689449643 0x7bc0f68267163d 0x2c962e489d684cf 0x123a593c2df13b5)) (q (w 0x42435b4b298986 0x7b41364b2b8222 0x12fc58d41ef83de 0x7c40f68abe9637) (w 0xf9c187883083e3 0x1292596c2fd07c6 0x26221c9c38d0726 0x11842e04b2f8ade))) (q (q (w 0x227a598c58f05be 0x120c2464b3388c2 0x2cde2b78a26966b 0x16b259cc3d307dd) (w 0x213a59dc4c50982 0xce42584b3d8aea 0x16b25a0c505167f 0x2d0e21f84730716)) (q (w 0xc12594c4bf1651 0x15bc59e4b458072 0x2d160bb8b44967b 0x2c325a3c435081d) (w 0xca45a34b0d901a 0x2d262c685ae968f 0x2d2e1f8837b0861 0x2d362b784e51289)))) (q (q (q (w 0x2412515c4f11455 0xc1a5a7c56f0b92 0x1b842804b518032 0x1a8614e86a08a03) (w 0x2d325a9c5050965 0x543794b558b92 0x216e42d8019001e 0x288627884cf1441)) (q (w 0x2d5e19d81110819 0x103a5acc36d0279 0x9a25adcb1d160a 0x252645b88dd1292) (w 0x170a5aec6250239 0x26fc2464b5f85a6 0x26fe26c836b0b3a 0x1e3a5b0c33906a1))) (q (q (w 0x10c25b1c3b10772 0x164c2d04b6586c6 0x1226244859c96cf 0x11ba570cae11151) (w 0x81456f43898712 0x2da65a689db13ae 0x2dae0ea84e50b41 0x12ca5b6c0151689)) (q (w 0x19ac36e4b6f8aaa 0x10fc21c868896e3 0x47445c826c96e7 0x10fc21c869096eb) (w 0x2de605f8aee96ef 0x2c3e4498019161d 0x2dee22c845f1619 0x25125bec10f1241))))))) (q (q (q (q (q (q (w 0xea423a4b7f8b8e 0x89c10e81d49703 0x5ec0bb8256844f 0x2d365a688ae9707) (w 0x2e16208855b0969 0x2d46199833b16a1 0x221c00c80150dbd 0x2e2606a8306970f)) (q (w 0xd4a5c5c3d311cd 0x161c2ce4b8d8636 0xccc22f8408971f 0x262c193834e9723) (w 0x2e5636284749727 0x6da4a4c2b71291 0x6de25a84b10406 0x121a520c61f1481))) (q (q (w 0xbc1a444878996 0xc9c1a44b9786a2 0xadc4a4894c9733 0x2e6e06a83f0929b) (w 0x98420289b91521 0x26e649283e2880b 0x20a412c4a9188de 0x2e7610285149053)) (q (w 0x2dfa5cfc9db13ae 0x12c1a54b7f95fa 0x2e8e2788abe9743 0x2e9619d8111081d) (w 0x16b25d3c3db0611 0x2df2485c46f1216 0xb842df4b7d847a 0xb6c54f4ba98a1a)))) (q (q (q (w 0x2eae2e78576953f 0xf8a5d6c3990a2d 0x7c41744baf817e 0xe4e1c984729763) (w 0xf8218ac0470629 0x12342a086cf0d4a 0x1b3e1b584d9137e 0x248c26c830f1159)) (q (w 0xe2423a48ad917e 0x8940d0826a8713 0x2ece327864b093a 0xe2e1c583870949) (w 0xa404e43938726 0x115c2044029813e 0xc4406183e6813b 0x12c453384b2976b))) (q (q (w 0xd7c2174bb78b56 0x544461442f8866 0x2ee62f3857e8867 0x11f25ddc15708dd) (w 0x23a25dec453075e 0x1c425dfc4f30b0a 0x1614330468f8d1e 0x17442bd466189e6)) (q (w 0xc41c080889783 0xc604d809f03c2 0x26ba1c0c39b0685 0x1a324d7c4d10b0a) (w 0x4a409680d100d6 0x2f1619c8a7c9787 0x2f1e03b80d7025d 0x3e43464bc39786))))) (q (q (q (q (w 0x1ea45e38bc301ea 0x2f2621383ec9787 0x15ea554c04d1551 0x22d41ff4bcb8ba6) (w 0x102a5e6c46f0d72 0x1bc0974bcf8206 0x2f4e2ee857a97a3 0x15ea5eac8b51155)) (q (w 0x15fa5ebc5630bb2 0xeac2964bd98b9e 0x2f76035830897b7 0x2f7e10883ab1471) (w 0x58c5f0c0f90259 0x28dc23a406380c6 0x2b7445782f297c7 0x2f9e2a08bcc97cb))) (q (q (w 0xd325f4cab30931 0x1a0c0d24beb8746 0x64c24a41a58bea 0x17dc259419389c2) (w 0x81455d44e18962 0x2aee1e9840c8d07 0x2b2e11e8acb04bd 0x2a8a5f6c39f0a29)) (q (w 0x2b460d9851115a2 0x16b24f6c9ed08dd 0x78c1784bef89ee 0x1abe35784a897e3) (w 0xd225f9c35b0859 0x257c2924bf58672 0x2fde2798a7312bf 0xbba5fcc3d307d5)))) (q (q (q (w 0x170210dc1690436 0xc741f54bfb8ba6 0x22d43698a6e97fb 0x2f565ea861a94df) (w 0x123a5ffca770b5d 0x2f32600c4830976 0x2aaa601c437079e 0x9b41348ae7033e)) (q (w 0x301607784009557 0x301e1f5803707dd 0x20f408c4c098ace 0x302e05f8151107b) (w 0x462606c15108e9 0x57408c4c0f817a 0x304e05f83e69823 0x305621e82b711a5))) (q (q (w 0x170a5ddc43d1775 0x81c0a3450d8a1a 0xefc23b42078b86 0x30660b58478982f) (w 0x143c60dc3350961 0x307e28285bc983b 0x1f32610c31d07e1 0x79c0cb47cd8ae6)) (q (w 0x3096040812a9847 0x309e28584630b85 0x25125cccb971731 0x26c2614c4eb0ad6) (w 0x15b437c4c2b890a 0x1b4630686d08df3 0x1032616c16505e5 0x49a1cdc40b0736)))))) (q (q (q (q (q (w 0x1ec092412782c6 0x171c4ed4c2f82c6 0x2d2e5a583ee9863 0x2eaa619c3391315) (w 0x17a42bf4c358aca 0x30e614c87ca986f 0x8cc2a54c3b9386 0xc0e2c283030602)) (q (w 0x102a2a5c42507d9 0xf4c61ec40900a6 0xa642e987fc987f 0x137424a4c419076) (w 0x3116028840c9887 0x158c41b85691871 0x16f45ce85c09873 0x311e21e894a973b))) (q (q (w 0x24f2610c5711841 0x31261e9893d8ada 0xbba625c15b1421 0xe8c2354c4d859e) (w 0x314622f8b16989f 0x492629c44f162d 0xc641a54c5581f2 0x268c00a4c57876e)) (q (w 0x13745b349a391c6 0xcec62b89a296cf 0x13ba4d1c06b0202 0xf5c61041e983d2) (w 0x26ae22389aa98af 0x170a552c56b1549 0xd422e1c3970732 0xce425b4c598102)))) (q (q (q (w 0x317615b826898b7 0x34c17d4c5f8466 0x1a941818c4098c3 0x205c2b482fd0f96) (w 0x15fc3f389c10afa 0xc0c47e88368607 0x1f9e1ed89328607 0x3182620c90d0b65)) (q (w 0xe6429b4c6181b2 0x17245b44c638a7a 0xc0e181883296d3 0xccc1d8831d0691) (w 0x319e1cb834a98cb 0x2fe2634c1b10385 0x11642054bf9863a 0x50c0964c6b87b2))) (q (q (w 0x31be1ec840a98db 0x124a638c55b0925 0x15442ad84991846 0x31d60698c5698e7) (w 0x3fc63bc06b0259 0x31ee54d883298f3 0x20ec41b82e70ff9 0x2c644c782fc98fb)) (q (w 0x174c543498f91fa 0x138449587fd0d06 0x1ebc2a785531872 0x12ec2be857f104e) (w 0xc0c28d8823131e 0x30e44e088169873 0x31f263dc83318f6 0x15fc5eb85e70b9e))))) (q (q (q (q (w 0x31f617f89c1102e 0x179c2e789f31075 0x2f5c2bf89c3106e 0x27ce4e0881705fe) (w 0x31ec4178c7d1065 0x154c0408a8e98f7 0x24cc63083f10256 0xf4c181810316ae)) (q (w 0x15f2547cc7b1036 0x40c13b8c618aa6 0x50c5d24c7f8606 0x15f4419414398f2) (w 0x1aec62783529903 0xbf40dc89230102 0x103421a8a830bee 0x9c408185510816))) (q (q (w 0x20cc63f81ff0606 0x205c6408c7b1036 0x6e463082788373 0x206c41983030206) (w 0x23ba0dcca8f18f6 0x1ebc07d82718102 0x6e60dc881f0606 0xbf6213856d07d5)) (q (w 0x4a2541c1af04f1 0xdc0954a8f82ce 0xd146364c4f805e 0xf6c53e82770816) (w 0x25121a2c103048a 0x27044194bf197e2 0x31fc0a182fa98db 0xc0c0818c4f068a)))) (q (q (q (w 0x174423b41438372 0xff458584351076 0xdd436388b50da6 0x208c1938b1906f6) (w 0x31b40dc830105fe 0x313c45a86b4868b 0x2a6c58c83450d8e 0xbfc2c08915105e)) (q (w 0x50c40d81b90602 0x263c63e882e8373 0x50c40d8c6d102e 0x207a0dcc1b9103e) (w 0x206c1a2c9f30bca 0x2a6c0dc857f0286 0x30dc61d87fc8373 0x6e44178c39103e))) (q (q (w 0x2a6c2be8563106e 0x2a1a0dccc6d102e 0x24ac259827503f6 0x174404081af038a) (w 0x146c61c881f0f5e 0x153c2bf8c6d102e 0xc0c54d857d0aa6 0x7ec1a2882e83f7)) (q (w 0x24ca0fdc8270afe 0x209c0fd881b0206 0x7ee181857d0aa2 0x207c0a18c7d1035) (w 0x7ec25d882f0bca 0x6e42bf8a9b1046 0x34412d41439066 0x4b20dcc573031e))))))))) (q (q (q (q (q (q (q (q (w 0x7940cb41fb8102 0x11de0998286868b 0x9aa35ac0c51191 0x6434a481f91aa) (w 0x208e4248015001e 0x209e06880d70d29 0x103c2058341174d 0x20de0fe8516905f)) (q (w 0x20ee0c7823f04ad 0xd0a4aac21712a9 0xd241a9839d009e 0xaec15e896a931f) (w 0x2c662c288c293e7 0x242a5d3c4851255 0x3343014c398b0a 0x6437d4c3b8172))) (q (q (w 0x31b63a9800f002a 0x18161eb80d50c09 0x26aa534c0a514d1 0x524d5c42107b2) (w 0x9a263dc3af076e 0x22d445b80ef11aa 0x221c0078b8698fb 0x31fe07d827a970f)) (q (w 0x320601a802b037d 0x2725fcc57117f1 0xe1c197409d87b2 0x32160d782749907) (w 0x71a643c11112e1 0xac0e14c898102 0x270c3cf4c8b831a 0x6ce0d98a8c991b)))) (q (q (q (w 0x96a49dc93b07fd 0x13b42d04a8d8abe 0x28341ff4c8f8852 0x32461e98c20941b) (w 0x2cfa558c18f1561 0x2b342534c93890a 0x32564ec85ae959b 0x29ca64bc43514e5)) (q (w 0x16b264cc585087a 0x280264dc585087a 0x1bac4174c9d8ba6 0x131a375c16701fa) (w 0x327e24a849906fa 0x20ea626c1651899 0x159c5e5483b8ae6 0x1e0c152875c9943))) (q (q (w 0x8a40e2475d991a 0x323604081248f07 0x1d743d188fd0f3d 0x1e7e2ed890e8ebb) (w 0x2eda3d1c56d0af9 0x173c28285790a9e 0x1f9e07b87e6921f 0x1d0a53bca7714e5)) (q (w 0xe0c0f441438286 0xe0e2b38b3883d3 0x209a3a1c5cd1851 0x15c45fe482781b6) (w 0x2d9e2b58b66976f 0x2dfa585c4bb1615 0x15cc5584b7f8b1e 0x26062e689809563))))) (q (q (q (q (w 0x20723cdc0090f35 0x15b4580481d8b96 0x2f962ea8be49603 0x20e25a6c5d51699) (w 0x15bc5b5483982a2 0x2d961ad8b6496d7 0x6e25bcc15116f1 0x171c5bf41b98482)) (q (w 0x1e6e036879a96ff 0x2e4a568c2dd15a1 0x1cc25fec34f006e 0x20d2614c7c100fe) (w 0x2cda651c7c100da 0x2ec5844ca5830e 0x645b640bb8eba 0x2db60c082529613))) (q (q (w 0x275a0d2c75d0349 0x121c2b04ca78b96 0x22dc45a881e9953 0x94c3688490903f) (w 0x32ae16f85c08da3 0x2eb25eacbd50231 0x13942d24cad83fa 0x32be07483fe8b4b)) (q (w 0x32c6008800901c5 0xfbc5c4c0dd1711 0x4e609c81489967 0x1a820d2c1a507c1) (w 0x248c1f183e1004a 0x7d419846a18eba 0x17d430c80ce996b 0x35c5e840cf8eba)))) (q (q (q (w 0x3dc06881288c33 0x2f4628885c481ef 0x22aa65bc5531505 0x33a484c46b1212) (w 0x33e07780f101e6 0x7b60f681f50a55 0x2a025f7c54117dd 0x6bc5514cb985a6)) (q (w 0x24364868a729977 0x32f60288055081d 0x32fe025804f081d 0x2c2278107105d) (w 0x29d42d9400b802e 0xdbc26a896a905f 0xdbe3ae8491091e 0x16b253ac33914f5))) (q (q (w 0xcba220c58b0882 0x156c1f94a7b8d16 0x1d745444cc18a9e 0x17d63ae85f49513) (w 0x17e2003c75d000d 0x1d7441845f98eba 0x180e3ae86029063 0x12722fdc75d0bf5)) (q (w 0x1d74327449d8eba 0x19463ae86508c9f 0x17fa325c75d0c95 0x1d7430045ff8eba) (w 0x72e3ae81ca8c03 0x25aa596c75d1659 0x1d74156496b8eba 0xb063ae82c0855b)))))) (q (q (q (q (q (w 0x2eca112c75d0449 0x1d745554bb38eba 0x27ce3ae89f29557 0x212a3aec75d1875) (w 0x5ca61dc84f0bb2 0x15f2322c49d0c8a 0x12144124cb7996e 0x330e1d08538904b)) (q (w 0x33160f381df0a71 0x120c27984bb1599 0x17c2fa8610959b 0x192c32181a2998f) (w 0x332622185b28347 0x2f52665c43d0b65 0x5437e4bd581de 0x33364358019001e))) (q (q (w 0xe1c667c60306b1 0x9418780a3008a 0xf841fe88ab08d6 0x248c4ea892f07c6) (w 0xf2438887130e2e 0x32544f54cd1887a 0x32560cf84fd057a 0x334e1ed81090815)) (q (w 0x70229ec4dd0a79 0x1db266ac1c5005a 0x1a4266bc0c5017a 0x27e266cc43b086e) (w 0x9ec13b89f9834e 0x9ec4fc87e899b7 0x27e616b85c48fd3 0x337618f80d907d9)))) (q (q (q (w 0x337e11980ef04d1 0xcbe3488681065d 0x338609680a5025d 0x26ba671c5851195) (w 0x189408d49af89e6 0x1bb64f886ec99cb 0x207a4f8c3291615 0x3bc2014ce781de)) (q (w 0x29ee3018a7a99d3 0x296e13e832914b5 0x33ae13585491809 0x33a676c0f107fd) (w 0xc1a067c3e1004a 0x2532677c037014e 0x253621e815d01de 0x109c2b683d3180d))) (q (q (w 0x33ce4d4840a99e3 0x33d60ed81dd091d 0x25aa67bc1590759 0xa543284cf983ee) (w 0x2db45d94cfb8512 0x26be25d89ae99fb 0xd4267fc55304e9 0x3cc5454d0180fa)) (q (w 0x18f43254a8b865a 0x1546224d038306 0x34162278408988b 0x341e67181f312d5) (w 0x1cbc36989f11a01 0x16741d183ab0dfe 0x21dc26884bb11d2 0x16143a9857d0aca))))) (q (q (q (q (w 0x21fc27985dd111e 0x13242f4886b09c2 0x224c2f388870996 0x129a397c57f0ba6) (w 0xa8c14883cb1a0e 0xe9451786d311ba 0x23a406286ff074e 0x12ec24187db0b3a)) (q (w 0x15f443b856909a2 0x1cbc4e088491536 0x223c2c2882b097a 0x138443f84f30bba) (w 0x132c26485e910d6 0x174c44985e7110e 0x1e542d944bd8afe 0x3bc15b8c1511aa))) (q (q (w 0xa6440644c9887a 0x1f6c47e888f097a 0x16ec20544bd9386 0x132e2a8855304ee) (w 0x232a2ddc43d08d5 0x1b8c38a852705ca 0x13cc26886d30db2 0x134c4b5472f8b0a)) (q (w 0x23543ca475389aa 0x10f4674479591a6 0x10fc27d85ac8fb7 0x20362b68b3889f7) (w 0xff2415c2b31691 0x180a424c38717de 0x29ca435c0e901da 0x10467548778b0a)))) (q (q (q (w 0x1902021c0ef0086 0x193a300c1730c02 0x232a159c2b90566 0x14fc25346419526) (w 0x2a2a43fc4f314e6 0x7dc25348878342 0xc345f5488f83e6 0x234e0b28c8c9127)) (q (w 0x276a25ec4bd1115 0xcb4200488b8b96 0xf8246ac86b0c06 0x2fc3b049f1861e) (w 0x2ce6165825e9517 0x2cbc59b803501c1 0x2fae15b85ae966f 0x19ba5f7c9210fc5))) (q (q (w 0xbe20e5c2ab0396 0x2b0c4c34ce98bc6 0x12f455e4ac390fe 0x6d60da84b4957b) (w 0xb0c164817903a9 0x33ae25e827704f2 0x130e26284c30de1 0x13161c3838f0a49)) (q (w 0x16c41c7858b06b1 0x22c02b4d018b66 0xb343c482d69a0f 0x137424b4d09897a) (w 0xce01983449a17 0x1bc21a2c2cd1621 0xb342e0424d849a 0x2b960788ae49a1b))))))) (q (q (q (q (q (q (w 0x22ba687c4850925 0x12f40ea48af897a 0xb3e25e82ce83ab 0x277a4c0c4bd1301) (w 0x12f447b49df897a 0xb5e25e82d691ef 0xbda4f0c4bd13c1 0x12f456f42f7897a)) (q (w 0x3e25e800e95bf 0x524c2c4bd1309 0x12f400c4015897a 0x2da625e8b688033) (w 0x89a5b5c4bd16d5 0x12f45f24227897a 0x2d3625e8b4c97cb 0x268a5a8c4bd16a1))) (q (q (w 0x12f410d49a3897a 0x255625e89548437 0x313263dc4bd18f5 0x12f45844c4d897a) (w 0x336e25e8cda9613 0x1fa24fcc4bd13f1 0x98c37844bd897a 0x5940b6874a84c7)) (q (w 0x3446085827a8fd3 0x2c3a154c5ff0551 0x60a587c3b7075e 0x9d2689c66d03b6) (w 0x175c1794d1585be 0x32c39b4d1785a6 0x346e0cd8abe9a33 0x94633682511a25)))) (q (q (q (w 0xbda689c0cb0ecd 0xbde2f5822b15ba 0x2b760c7857317d1 0x285e50b8d190e79) (w 0xbcc17c821f115d 0x3ec16f84bc97d3 0x24842ac85c09a33 0x255268ec0fb05be)) (q (w 0x95412c8981047e 0x25da4c0c56f1706 0x17345f44b4d969a 0x2e0c2e68b4c9a3f) (w 0x24fc2764b4d8ade 0x2fa41bf8123169a 0x241c4c08b831646 0xbc2091c5cd0ade))) (q (q (w 0x2e0c3a18955115e 0x17342b781231076 0x31340c581c68247 0x20ec2c98c8e89db) (w 0x85c3928955130a 0x241e2b78ce912b2 0xbe417982c312a9 0x260603f834e92b3)) (q (w 0x14324c2cba915bd 0xb840ea450d85c2 0x8fc4b685c49647 0x4fc143496d8ab2) (w 0x12f625e81d50486 0x2ea614482950c9d 0x12425f4c081069d 0x6a40e14c8f8906))))) (q (q (q (q (w 0x81e170820699d3 0xf8a690c0c50e99 0xb845e84d23942e 0x17142cb8b2297a3) (w 0x81e1038ade8b2f 0x2bc256fc1630e35 0x335425b83a30412 0x712578c1af069a)) (q (w 0xd8c09c422d845a 0x63c51341398a2a 0x61c6754d258ae6 0xb540ea4d2784aa) (w 0x2044a84d2985b6 0x85c10f84bc9a57 0x1c8a25ec2cd05e2 0x138c2d04d2d8756))) (q (q (w 0x289a271c56f0b1e 0x24402b4d2f830e 0x5400d40578352 0x2842048c00f0032) (w 0xde41a64a1182be 0xad44f54d31898e 0x5c2198c331196a 0x75265ac027052a)) (q (w 0xc446674d338586 0x34de11e8a829a6b 0x34e6541855d1255 0x241a69dc16d0fdd) (w 0x263c29d49078bc6 0x6b4688453b8456 0x34f614381d4931f 0x34fe2f1816d12b1)))) (q (q (q (w 0x9540c380fb19d5 0x25540e34ceb847a 0x31526a0c18f1076 0x87c1674c5580d2) (w 0x34ca616cc2d05f2 0x42c37e42c98592 0x248c4f84d33820a 0x350e07d8c2493e3)) (q (w 0x20965d38a871049 0x7026a2c4f90a4d 0xbc26a3ccd50332 0x76c0c24d498bc2) (w 0x2a3e07d8a8e9a97 0x5dc3c289e50f41 0x1f4c2b489889a9b 0x20d26a7ca8f10da))) (q (q (w 0x12ca6a8c10b020a 0x2fc3ab4d53950e 0x285c4e18d558ef6 0x353e057843d1a9e) (w 0x14aa6abc5d10afd 0x2b6c6aa4a37946e 0x2bc4c44adb913a 0x2b6e56d85691ab3)) (q (w 0x9142e280930271 0x30bc2e781af0ab2 0x31fc13b899503a2 0x34644c780fb1a3a) (w 0x1f7c3f18a1705be 0x353421a8d4f15b6 0xa343504093815e 0x2f3427e86bb0146)))))) (q (q (q (q (q (w 0xcb41e48c3908de 0x350c6aa40a385ce 0x1cf209cc9c3015e 0x3945e6815d01f6) (w 0x574354873c83a3 0x2bc3eb80a30296 0xca40e88d390f96 0x2a1a051c3c905ce)) (q (w 0x2a0c463827b040a 0x2a3a0e8c1af1a72 0x258a173ca17015e 0x1f7c17387d30146) (w 0x2fba049c0930272 0x285c2be855301f6 0x24e0498adb0fbe 0x2bc4088ceb1aa9))) (q (q (w 0x28c2b482588147 0xaa2051c23d015e 0x167413f81f703ba 0x4e62c288a9126a) (w 0x7de2be85531339 0x1f7c3e48a1701f6 0x2eea049c0930146 0x962051c3c91372)) (q (w 0x1dec11e829f11d6 0x3444b8883485cf 0x1a8611e80fb01ae 0x23ac11e88291aa1) (w 0x265469e4935853e 0x61c0538d29157a 0x24d44148a2701c2 0x1a843d0823d07be)))) (q (q (q (w 0x1dec14f889b11d6 0x2e8c2e242e785ce 0x23e434e84350da6 0x20a443c854d07c6) (w 0x66c0d788811a4a 0x29407082df04ea 0x8f41e483df01ca 0xb9e4e182e68d43)) (q (w 0x29400480ff01c1 0x2a411e8d2681ff 0x6b40ea8835050e 0x6341648275034e) (w 0x262412a854d030e 0x21e249ac7a1047a 0xbdc69288951406 0x10f4384886d11f6))) (q (q (w 0x16141f188f90d4a 0x1a8459b889d1136 0x29407f883501ae 0x24d43d083df01ca) (w 0x204459c83c91022 0x3fe04982e71386 0x2582173c4351955 0x1f7a350c7df1032)) (q (w 0x3fc35089358afa 0xbc451585368d43 0x28a426887dd0456 0x1a7451788dd099e) (w 0x25843ea83e30b0a 0x15ea29bc7c90aca 0x14dc2be49718bce 0x23e229bc7df0792))))) (q (q (q (q (w 0x2fec13b843501ca 0x15ec166854d0aa6 0x1f2429b87e30ba6 0x24c07f87df0d42) (w 0x3fe69288788127 0x1dea116c07f0459 0x3e441a4537853e 0x1aa46aa46a181ea)) (q (w 0x4e24dcca2f015e 0x22fc38b894b0276 0x22ac5e686ab13ea 0x4e61e4843d11f2) (w 0xbdc44a84d11371 0x21b429b881111f6 0x1e841e480e50272 0x4ee04987f70b0a))) (q (q (w 0x3552284c5090965 0x134451780af184a 0x1e840b682f7112a 0x22a411589e285ef) (w 0x1a7426888dd112a 0x32340578701145e 0x4e4077875702ca 0x204417b886d087a)) (q (w 0xf242c2813b0a6e 0x2dba09dc0930fee 0xbde0d58bd10a22 0xf94288ca491191) (w 0x1abc602494b8792 0x59c5e386a09373 0x53c4b94a298eae 0x39451480bf1457)))) (q (q (q (w 0x53c2884a498792 0x35543ab851187c6 0x9c256dc77b0792 0x29263bd8adb1492) (w 0x292440888fb1a2d 0x227404987f708ce 0xca45504a498276 0x1cc411482ee9543)) (q (w 0x1dec0a58155166f 0x17544bb4b3985a6 0x2cde1d58b3696df 0x59459b8a511471) (w 0x11d4194889294a3 0x1b3435d8401091a 0x248c29f88b500b2 0x28bc5188a0b0d46))) (q (q (w 0x29446aa875707c6 0x2ce45b7889509a2 0x1236169886d0792 0x1aec59b8b3908e9) (w 0x323444a87011246 0x3bc3ab816517ca 0xf24169848d01ca 0x14dc408886d0f42)) (q (w 0x1fdc09d889d1492 0x28a4138413b8126 0x1c06229878e891b 0x224e12a818d0d41) (w 0x44c2464a29985e 0x28aa524c86d091b 0x28ae3ab877b1aaa 0x2924528c75701de)))))))) (q (q (q (q (q (q (q (w 0x2da2524c7f70792 0x10f444e84350f42 0x27a59cc3c9179a 0xb641d181d50442) (w 0x1aec0a3847505c2 0x20d435089230116 0x2bc06880d707c6 0x133c5ef87311452)) (q (w 0x2042c787a10b4e 0x133c2d342e1912a 0xb840b1873117be 0x3232170c8950b1e) (w 0x22c01848939126 0x11d41d183ab0e62 0xf8c41a89230d76 0x224c05780d101ae))) (q (q (w 0x61c2cb4a298792 0x14ac05784f104aa 0x1afc49186e907c6 0xeac10884750d76) (w 0xb8451481630e62 0x163c59c88950102 0x2f3421a843d113a 0x1dec0ab87a10792)) (q (w 0x27c64f88d008b2f 0x27c259cc45b0f1d 0x297c06486bb0c06 0x2eec571843d19a2) (w 0x55c1e482b70146 0x10b422d898493e3 0x17245aa84e3169e 0x27c444e858f0f42)))) (q (q (q (w 0x1dec2cb80f101e6 0xb825b7c3df08ce 0x248c35d846f086a 0x224c51480af07c6) (w 0x1dec0ab88950102 0xca402b42e18792 0x90449481d5106a 0x33640c3818d047e)) (q (w 0x2bc2fd825504b2 0x248c4cc83e30622 0x2f7c23a84d30d76 0xb840b187310756) (w 0x22745b788950102 0x39407880f313e2 0xf243bd81570b2e 0x305445540f18f42))) (q (q (w 0xf2451542e1887a 0x29240788a508b2f 0x23ac3fb83030792 0x23ec48340f19136) (w 0x241e40887a110da 0x2f34057814b1125 0x22724ccc3c911f2 0x48e4cc843d0246)) (q (w 0x2bd24cccd5511f1 0x10d421e889d1236 0x241c40881231332 0xbac55c41239136) (w 0x5541d18b370e62 0x1a435d846f08d6 0xf8c41a88951246 0x34406b85e1087a))))) (q (q (q (q (w 0x30b43bd889d015e 0x1d5c0b28d1f1126 0x2044483812301de 0xf2409d889b01e2) (w 0x3c604987a10fee 0x4ee331892311b1 0x315409280751069 0x224e16982ee85d7)) (q (w 0x21b409c889d02ca 0x1e8441d8955091a 0x126c1208a9c920f 0x133c12a8aaf04ae) (w 0x27c62b983df145e 0x282e50580591a81 0x161444e8d170296 0x1e841e48d5513e2))) (q (q (w 0x27c63ab8879031e 0x1dec6aa81511415 0x241c3ab89f110da 0x24c3d087f70792) (w 0x14dc40880f110f2 0x20d40348d40920f 0x5940dc82eb01ae 0x241c07280ef0eae)) (q (w 0x1e843fb85371022 0xbae07888790126 0x752483c4f31525 0x3842758c8103fe) (w 0xbc42ac82410b42 0x178c4aa825504ae 0x12342cb88111076 0x63c2b987a107be)))) (q (q (q (w 0x9522d0c89b10f2 0x13ac0ea49f1831e 0xca402b8ab11076 0x1a7403488b50802) (w 0x35c1f188350d42 0x6e43d083c9015e 0x2c5444e405793e2 0x266421a843d13e3)) (q (w 0x21b402b85971022 0x15e44d88790b42 0x1aec24d89231459 0xeac5ef8475099e) (w 0x30bc6218731112a 0x1dec0ab85731566 0x273c0ea4597831e 0x12a4240883b0b43))) (q (q (w 0xfec0e1819b0352 0x1aec634846f1102 0x1a7449180690da6 0x2bc06b83e3106a) (w 0x1e841e481570b2e 0x394138886d0372 0x31320dcc18f0ef6 0x20ec4aa8aaf139e)) (q (w 0x3bc3ab81b91022 0x63c175889b00ae 0x1e843fb80f110f2 0xcf45fe40578126) (w 0x20ec55785a081e3 0x6e60e181c703f2 0x2f32138c18f0102 0x33a2175c0e50296)))))) (q (q (q (q (q (w 0xdc18281d51946 0x95c24c89cf0482 0x1e8441d8255155e 0x3e44774481831e) (w 0x28d4501459780d2 0xd6444386028b43 0x17ec66c483b9142 0xe5419383529333)) (q (w 0x15a4e7cb9306b6 0x19fc37740579386 0x63c4d081b88ddf 0x282e0cd81c28373) (w 0x252a514cce50d65 0x149a4a5c0bf029e 0x68435841d783ae 0x1a3c5a446b1865a))) (q (q (w 0xd3211cc58d0472 0x20dc5d6835b064e 0x251c19e84b703fa 0x28022c6c06d0362) (w 0x61c0ea468f8bba 0x251e12c8255047e 0x47251ac29f0ee1 0x6843574a498086)) (q (w 0x1d52357c8d5065a 0x235621d83a50656 0x221640485d31109 0x129a528c14f0ee1) (w 0x282a27ac4f5033e 0x284c3e44a0b82fe 0x284a549cc371427 0x2a7609c80e511e2)))) (q (q (q (w 0x71254bca9707c1 0xd0c00480550f32 0xc341a9834f072a 0xfdc3eb8483152e) (w 0x27fa3ccc7d50792 0xf8454b86a50a7e 0x5fc33649ff89a2 0x299c29281c30dca)) (q (w 0xc341a9834f0746 0x1e6427084f113fe 0x1f741e487d509a2 0x1f7c2bf87e30b9e) (w 0x2a742be854f0aca 0x1f7c0408a930fa6 0x15c3f080930f8e 0x14b437782e88a4b))) (q (q (w 0xf0439081590422 0x252c3b1452d8746 0x30140ac869e8cdb 0x16403f83290e42) (w 0x19b418683530692 0x3bc1e484d10a5a 0x14b454d87d48a5b 0x1f8c3ee87c9056e)) (q (w 0x355c48a857f0bd2 0x149439e87e10fbe 0x14b604980570f8e 0xa7444382af1555) (w 0x1b4c3eb854d0b82 0x2eac2e7866b116a 0x1f74353869d121e 0x1f8c18189ff07c2))))) (q (q (q (q (w 0x2f3421a87df0272 0x3bc0ae89730186 0x1f4c3f080930f8e 0x149439e83c90a5a) (w 0x120c357466d80ae 0x18743558a488d3f 0x243c3ee82510cc6 0x18f42fd869f0fae)) (q (w 0x19b41878cd906b2 0x25cc21d80b50186 0xf240ae8c03179a 0x4e43f187df0606) (w 0x1cf4077852d0fa6 0x1f8404987c70a4a 0xb4c5fd425180ae 0x22ac34fc4350cdb))) (q (q (w 0x1534691869d116a 0x1aae1e485d30af2 0x2c4c021883b065d 0x1b4c35d811d180a) (w 0x248c3358625116a 0x3bc1e486a70d3a 0x1f5c3588aaa8087 0x1b1424282e50cd6)) (q (w 0xdac58989df1472 0xc34342875f06d2 0x1f7414e804307c2 0x30c21d8565186a) (w 0x300c5e687d5016a 0x1f240ae825112e6 0x1f4c09c87e30d56 0x149439e80ef0a5a)))) (q (q (q (w 0x1f7c18183c90fc2 0x10e04980570f8e 0x10c049c8fd0fbd 0x285c47c404380ae) (w 0x14fc384859c80af 0xc3c1f08a970d4a 0x82c174413989b2 0xda62c78a8084a3)) (q (w 0x149626f8319092d 0x25ca296c4631671 0xa943bd4685829a 0x3512357c0430d57) (w 0x1e1c02146b18416 0x24ac54f8d528ddf 0xe541a14721835e 0x12da3afc34f06a6))) (q (q (w 0x93434e476389e2 0xf8a126c3e51322 0xa943b947999246 0x20ee02986b68f8f) (w 0x125a443c6af1135 0x226a487c1910642 0x1a9446c494b8532 0x156c4ef49918cba)) (q (w 0x285e355889a93bf 0x68a533cd2919b5 0xa943bc42b98572 0x248663089209503) (w 0x2afa549c15f17bd 0x32c0514a9797fe 0x227c21e8a90953b 0x2aae0fc81ba953f))))))) (q (q (q (q (q (q (w 0x327a558c1c70386 0x282c4ae4ab9890a 0x31409d899104d6 0x17a44814a0b8466) (w 0x1abe37780430d5e 0x1abc57ac2a50ee1 0x23b444d46af8086 0xb02357c6ef0d5e)) (q (w 0x337c1358b1583e6 0xa8c0f682c0966f 0x337c35a826b08d2 0x52c35441ed8466) (w 0x1ad647c8bcd015e 0x34aa59cc43d0792 0x10c0728741054a 0x2ce640a87411672))) (q (q (w 0x13c41d182230a71 0x1f9464d846b14ce 0x39407788dd0d76 0x23e434e8923099e) (w 0x2ce406283e3145e 0x17bc40a8585087a 0x1e2423380430792 0x299e35786ef1026)) (q (w 0x15940c88ab91561 0x201c18689fe9573 0x10041948ab9069e 0x344c1f1869d116a) (w 0x3e407a869700ea 0x204c1e480e501f6 0x249a59cc741101e 0x25440a581631a5a)))) (q (q (q (w 0x1d0459c8081025a 0x173c40786af0086 0x2546377888714ce 0x17140f583990a29) (w 0xa8c1a68af10ca2 0xc341ac85830b12 0x1e44ff81391406 0x243c1908d308273)) (q (w 0x1a5c03c8139100e 0x1ff4085810505be 0x1ba444385cf101e 0xf8c35287090d46) (w 0x10c1e486ef1026 0x7b60f687e48273 0x10ec21b83290272 0x3944558401086a))) (q (q (w 0x299c2e7880f0b56 0x1a9c312866b110e 0x1a8c374869d116a 0x10c1e480c507c6) (w 0x1bbc4a886af1026 0x221c4908a668273 0x7b445541398272 0x1ba409c87e501de)) (q (w 0x1a8c3358625116a 0x3141f186a70d3a 0x16ac2e7880f12a2 0x10c1e4881314ce) (w 0x4e644386af0dde 0x3ec3ad843d00ad 0x28ba02bc24b01ca 0xf242c28c9b0a3a))))) (q (q (q (q (w 0x221c0fb813883db 0x4e42e9804300ae 0x28c202bc6af110e 0x2ff4057832914ba) (w 0x2ae443e84d10d52 0x3e407a86c300ea 0xf241ef843d02ca 0x3941e486b501ca)) (q (w 0x58431b864e8b13 0xaf415d83ab0546 0x18de4108bcd1212 0x1cfc3ad843d054a) (w 0x1bbc1e480e50b12 0x174c2f380571502 0x10c35788870272 0x1ad60b281fa8b13))) (q (q (w 0x135c26889230349 0x69623588c10d76 0x237435d81ed08d5 0xf241f1869d1246) (w 0x135e35a813883db 0xa9421e83c90c6d 0x30e42798c828c6f 0xf241d5816114be)) (q (w 0x1a2c31a81a5087a 0x18dc079875d0bf2 0x7b415280b9019a 0x1cfc3ad8585087a) (w 0x15c540858909ae 0x1abc37780430792 0x221c09c85e70ba6 0x29ac45540578286)))) (q (q (q (w 0x10f402183c901ca 0x1abc37780571236 0x4e402b87590d6a 0x2e621e81ec80af) (w 0x3360ad83ab08e9 0x586130891d05dd 0x5843fd89e319bd 0x33439a822902d2)) (q (w 0x19ac35d8a810172 0xf241f186a71246 0x5444fd4161818a 0x10f43be81a593fa) (w 0x15c0b083c91236 0x221c09c85d30bce 0x15e02186ef0d5e 0x9f209cc2991021))) (q (q (w 0x5860d7882505b6 0x7b61f1892508d5 0x1dec1d58155124d 0x32e226bc2290e62) (w 0xddc2e1878f0b2a 0x11540b6847b08fa 0x15c2bf445585a6 0x69c5f64057910e)) (q (w 0x15345518d0d14b2 0x5e40e045898aa6 0x32ec2c445c382ee 0x23e22c4c57b0aa6) (w 0xcac667463581de 0xca43b14637865a 0x1abe45188108d17 0x1ad602b80430bc6)))))) (q (q (q (q (q (w 0x21b40218a9d0ef5 0x7940e346ef8d6a 0x1cc411480a1189a 0x11bc23581550746) (w 0x1dec4fe89230d76 0x1e8402183c902ca 0x2044436843d0102 0x10a35ac6b50dde)) (q (w 0x166c48d86ef9146 0xba235ac6b500ae 0x1d5a39ac15f0422 0x23c04f46b58d6a) (w 0x94c14a81848e7f 0x1d761878d34830b 0xeac0af89170e69 0x178c21e886c8ec7))) (q (q (w 0x1ff62cd88111236 0x9362a385430499 0x1ac211bc2370eba 0x17ec1ac864b09a6) (w 0xa243068b6d0c06 0x1d741f286a7052a 0x1d760898a2a8d63 0x1d72309c63b0c25)) (q (w 0x1274159463b8792 0x209665a8a3c8ebb 0x15c02188a30ff9 0x230606288f8910f) (w 0x1b9435849098086 0x14aa11bc2370f32 0x1ba44248cc905ca 0x1a7435188b511ba)))) (q (q (q (w 0x3b411b84f7140e 0x10c062890901d2 0x1d742d842378792 0x183446e829516da) (w 0x31450386a70d3a 0x14ae2c580ed01d2 0x13e44a78cf7105d 0xa5432782b30416)) (q (w 0xc44435849d0d36 0xd542958235049a 0x3a4076823706ae 0x10c06283c91212) (w 0x261c15c887e846b 0xff41948ba71102 0x1a7445a86d311ba 0x20941f282950512))) (q (q (w 0x21e402180c50792 0x20442ef8895046a 0x21b42e5889d0bc6 0x3a4419888700ae) (w 0x1ad407787f701da 0x9360628990846f 0x220453987990e21 0x8dc118854302c2)) (q (w 0x39407787f7049a 0x10c06283c91182 0x177c44a823510f2 0x172c44e85e31022) (w 0x1ad4443805710da 0x6943bd41619066 0x58211ac3c9034b 0xf2435a8887034a))))) (q (q (q (q (w 0x10843c741618086 0x59c54a847b177a 0x8de54a886c834b 0x9365de84490f1d) (w 0x30b2144c21117b5 0x1bbc40882b382ca 0xae63ab81610f42 0x69643681a50ead)) (q (w 0x59c0d282370499 0x22720d2c86d0eae 0x8de21a843d164e 0x15a126c15d12e5) (w 0x1bbc40887a11a7e 0x8a415782f489f3 0x534335873119be 0x25cc1f1877b0d4e))) (q (q (w 0x21b406283c902da 0x76c0e542f581de 0x13e417a87f68397 0x10c15c816110da) (w 0x225227cc6ef1022 0x1aec23683ab12ee 0x1cc43bd89fd1246 0x52c1e482cb02d2)) (q (w 0x8de11b87a112b2 0x12f64ac858f0979 0x14ae3bd815112e5 0x13e411b87f701de) (w 0xae406286ef1022 0x15c02183c902c2 0x15e02b88fd02c3 0x71a15cc5431195)))) (q (q (q (w 0x28dc50844f980fe 0x1a5a2d8c3ab0422 0x93234dc0f501f2 0x3bc358c0c50792) (w 0x66c1948a548d6b 0x2b0a3aec4b30962 0x1b4c46e83ff01ca 0x1d0c4574799916a)) (q (w 0x16fc1cf89da8e87 0x1c9416748258b1e 0x21fe51488aa905f 0x1382443c20304f5) (w 0x20bc17c48c189e2 0x1f02179c7a105e6 0x242647e882f82c2 0x212428f8441065d))) (q (q (w 0x1f02424c46b074e 0x23f43d087570566 0x237435d8848921f 0x1a744918045116a) (w 0x32c4fe8a6311f2 0x22543bd843d0792 0x50c484890f0bc2 0x178c0d240cb91fa)) (q (w 0x32e47e80cb10da 0x166c065891b121d 0x1d5c0b282f28197 0x2126040893e85e7) (w 0x242619081950931 0x35c068858d1069 0x323407281228b1b 0x5943e082710b1a)))))))))) (q (q (q (q (q (w 0xf7c17985e10b9a 0x1f7c44087a10b36 0x32e47e87570196 0x89c18c8c631611) (w 0x89e24a84930b22 0x712179c56b1885 0x89a2c6c9a112aa 0x15ac5528b670aaa)) (q (w 0x2044d0422789ba 0x1aec23547398e72 0x32c47e888888d7 0x245e1948b928197) (w 0x1452417c889105d 0x135c276492183fa 0x21b42f088950f42 0x20413887df0bc6))) (q (q (w 0x20bc25d87c110f2 0x1e8448785e1112a 0x32e06588fd0eae 0x12d20d9c1fd0365) (w 0x10f417a41fd9aa6 0x21fc02c8a0a89af 0x135e06280ef09ae 0x1fdc11b88fb12b1)) (q (w 0x32c47e87a109ae 0xbd629582f4846f 0x227425e87f701de 0xf2406287c1046e) (w 0x135e47e87a10196 0x166c276c0ef0245 0x9d2295c8fd0196 0x8f40d78ca50592)))) (q (q (q (w 0x20bc29587f6905f 0x1f7c3e088fd0f42 0x135e47e888109ae 0x8d62f1823510d9) (w 0x39407781d10fed 0x8d409187de8a57 0x178406587c10a56 0x166c47e87fd0b9a)) (q (w 0x48e47e888109ae 0x1fda26bcca50591 0x8ac17884d709da 0x120443c84bb112a) (w 0x166c11b896f0fbe 0x1f040b087a10196 0xbd211bc8fd1112 0xbd607783c9018a))) (q (q (w 0x2d3443c84bb1129 0xbd44b787df0902 0x8dc44e84bd0fee 0x222406587c102c2) (w 0x1f7a11bc8fd0f42 0x8dc3fe80cb046a 0x21e2065c8fd0246 0x1f040b084810976)) (q (w 0x225444480cb0ade 0x23f409182370bc2 0x48e6a5895c8197 0x2042078c06d01e1) (w 0x752065c8fd0196 0x141c60d423585b2 0xbd60cd868a846f 0x2c8a240ca9d0ec1))))) (q (q (q (q (w 0x22cc60042d985b2 0x135e07d812c897b 0x13b62b1899b0f89 0x176c3db84810195) (w 0x12063d484ed0afe 0x2dfa276c8a30195 0x15cc48445078ac6 0x1a2e18088308a57)) (q (w 0x1cba3fec46116d1 0xbfc53d472f8976 0x138e2e484e2905f 0x251a2c4c5d30b11) (w 0x15d465948319706 0x1bae22786ea90ff 0x1d4a197c2ff065d 0xbfc31b44bf897e))) (q (q (w 0x11562eb84548c6f 0x12f211cc2bb0471 0xbfc68044bd8976 0xdbe594836e85ff) (w 0xbfa3a9c17b12d9 0x176c2bc42ff9676 0x242603183c49167 0x13b647e84ed0fbd)) (q (w 0x1c02487c55904f9 0x28c3bd47018892 0x21b447e80cb127f 0x1f024a3c8fd113a) (w 0x53c3bd495191fa 0x2daa4b6c75712b3 0x2af44ca80a7050e 0x26244148a8501c2)))) (q (q (w 0x25444da8d29131e 0x8f42b787a107be 0x177c27688fd0fee 0x692143c947077e) (w 0x119c47e82870226 0x20ba143c9470bbe 0x2aba4a3c4f709e6 0x34dc3908d51031a)) (q (w 0x254437784bb1102 0x1fdc11e80cb1112 0x23f4143889509da 0x13b407f87c0850f) (w 0xa1e47e82870fee 0x23f41438adb0195 0x50f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,127008694263955),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(20,7674638256168252850309),(24,66800826099900788803485832),(25,98967322140813),(33,6235476935654773530676),(43,761166618121920597),(49,10268844167),(56,792726454156796037),(72,119860593524764),(73,16980017204),(78,140202431144134),(81,38386973832974677137661972),(86,968371786755506323),(92,38388006967742993730805780),(93,14942159953224739758086),(101,139094060081216),(102,1585329197751148561),(103,56493954600969034386773374402056871957),(120,8523422699328428482695),(123,968373436425642131),(127,1116993325049913444),(145,762659319474357768217977626628),(147,84122707067025),(156,136352327770165),(157,170979897286676),(161,548888),(176,9150346227178059522133),(184,30225580658762184805892100),(185,1324114368627269638),(186,314474552673922235021151223861),(193,1315079681447600132),(194,762659319474267695125717221380),(201,9003096601389706944685),(203,810742502202318980),(204,1026919682631049348),(209,32038674285319895036256262),(210,1153060609471545368),(217,1040457420286337199),(218,1040455772025577607),(219,8523413684433464918150),(220,1139536611954204808),(221,1035927981531652230),(229,37480611406059395917062172),(232,9372026980360896454806),(234,102266259734690),(235,111225344864161882049978405),(244,138554573168781),(246,3579091735399373602836),(247,1396146124343336982),(248,13208337187768912715823),(251,136902151168150),(253,92919471218838),(254,9372026980363782176934),(259,77380661294707545201705110),(269,869299194170720401),(274,14647012062339038109700),(275,9445872508951535820962),(278,132502493905041),(282,1148522920018280610),(283,132506655146191),(284,4685968444562810036279),(292,837769598330101906),(294,29319587441478193360584724),(295,122060220833942),(296,11806425149670294937632),(298,12148048020),(303,104465887043734),(305,124826092322162295106363431),(307,14094708658021262041135),(312,9335083925128846000281),(322,155039394127890),(323,9372085483718899834900),(324,111225344855152483302383633),(340,32038895664266476729499676),(342,37480611379034499618013212),(345,1153027618821652633),(348,14093884491596093177907),(352,4649056923323908603948),(356,869299743725289634),(359,106115691282594),(363,1148522920622260386),(364,140200551743650),(368,38386973832974677137874966),(371,1153061709118103647),(373,5940531688610831458386),(377,1139543212245663908),(378,127001042673703),(379,1148544913472086185),(381,80273342496835),(382,1139534415078768836),(383,123324527485173324740878398),(385,1491011),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(393,1747442840008957956),(394,1468220762757849127),(403,1026937276964839556),(407,32040297760945562395926534),(408,7424129475846127265390361259204661),(417,1035945575865442438),(418,1148557008100139191),(428,15053020595190753755202),(430,923326993851793540),(432,932334193106534532),(434,986377388634980484),(435,119860593524899),(436,1153061709319774398),(439,484580867950477526198262923972349360717860),(448,1035950524204638342),(449,1121517267924459668),(452,193520556695584),(453,13208337187768711651407),(457,886471457437845056170932953120),(461,118211594543254),(464,1144045712428351662),(474,9445818456959444811983),(502,120960574849172),(506,1396149973036736534),(514,69521167678161807717236870),(522,58035006949893827085934615),(524,9003029042996780351666),(535,138553499295956),(537,37783433354953239218593817),(544,1720444884026613847),(546,311992929939422362203222278210),(554,140204377383105),(565,228704928907344),(568,12986944728737794727953),(571,1126004372998078611),(576,9335173996571569872981),(579,15436906723),(580,14020088513049937092677),(582,1117016414794096793),(587,129757741613220),(590,1823994134176776196),(606,34156213174254881670037540),(607,279807395833728110513388732462),(609,227056332455986),(610,13577312604388730724423),(611,9298240007366002417800),(612,38387453493357689371549721),(613,9482775006496293314710),(614,1148555905367113890),(619,100616052613256),(624,1121527164602957921),(625,1148557009375305909),(630,139100301221973),(631,1135039063399170220),(634,108203030288100962167349295),(636,96768365985937),(637,14093884496543895789647),(640,15053047628335000698926),(641,17114521735),(643,140204713124045),(644,1085494518957334694),(646,1153061708514443439),(648,215427259534881771005071794196),(649,1144046262788341966),(650,1080995317645164718),(651,1144046262788145326),(652,1144045712428294318),(658,132506520756388),(661,125909249466501),(662,140204377366732),(667,16644022337),(669,5192893615155299808382027172421801),(670,9445872508951535943856),(677,1013427027905642644),(683,1153061708313116883),(704,16980582625),(708,9408961005853435420841),(710,869296994006646920),(715,123706400776327),(719,1148557009912430812),(720,940942028867029695485772079172),(722,1153060609002799277),(724,1148536116574019782),(728,34156213156237184156049425),(733,1585336894333050960),(737,11812544675),(762,1751936540138848260),(763,1121523314164293729),(764,1769950938648330244),(765,1787965337157812228),(766,1121526064957112516),(767,1751958533056086060),(768,32040297616812779986280454),(769,1842008532686258180),(770,959366236768223379),(771,12618144956902162473030),(772,963875881762865205),(773,138546787131445),(774,3547445),(775,2793793),(777,2400521),(779,3547409),(780,815239503753126021),(783,3449113),(785,3514649),(786,3547417),(789,3318043),(791,3416349),(793,3547421),(794,3468379745757912309780),(795,262474421489161483201370275844),(797,9149976920461125296150),(798,3252517),(799,3350821),(800,7748766872050630666602952947974206),(801,3252519),(802,30830043577577798159613956),(803,14352044320389790793794),(804,14499618272979467206722),(805,1783483730447679532),(806,14794766178158820032578),(807,1819512527466643500),(808,1842030525603495980),(810,3350833),(812,3416373),(813,100063947268150),(815,115154169283443240294711316),(816,314474553079800153585719427120),(818,3449143),(821,3547447),(822,1148555360644874433),(826,80273342496875),(831,3547457),(832,3252551),(833,131403921899695),(834,25692699063457092894621713),(836,14942340130748496445506),(837,32039670540121858879045636),(838,92368775725188),(839,139104932602037),(840,14610298737421724516418),(841,1026900988382969956),(842,954843394345042004),(843,864771401797632064),(845,864775251229179968),(847,1148555360644636767),(848,136349710737540),(850,3514709),(852,92919471218836),(853,16644022325),(854,79171347292193),(855,16644571189),(856,29319661241965288959975446),(858,29319661241965289094422553),(859,1134987379439861884),(862,2892057),(864,3579028674008131698720),(865,1143994578694602878),(868,3416421),(869,3449189),(870,3481957),(871,37782769240641937435402317),(872,257522057164172478927826354196),(873,3383655),(875,3449191),(876,3481959),(879,1080944183911415920),(883,38388006967746293204910118),(884,3481969),(885,1040455223410442393),(886,202866405654608),(887,74959636293042663605313601),(888,1860053722890649650),(889,963850593599782998),(890,819735405523927094),(891,1035908187637710950),(892,1139534415078768788),(893,684627416702812184),(894,1008886589873487968),(896,136354543165644),(897,810728206269186100),(902,3137877),(903,136902083248192),(910,657604719426961424),(914,1153060604975915181),(919,108505778346419773397311553),(922,11806425167262682431505),(924,11342733336),(927,7674777876553801015432),(929,9408979014204631015586),(930,136901480063109),(937,77077913330979720920457388),(938,29319919505397767626555414),(942,589329282504243935254789111830),(943,1035945575193837702),(945,4169401061503622692881),(949,9335065928322052685958),(961,869287647956312200),(963,16911966261),(965,125908377272456),(966,1085493419378909320),(967,136354073264332),(970,115759333124481663594061846),(972,8377088290750082539626954920484946),(973,1040456870329131143),(975,139104932864213),(977,16980582613),(984,16845807764),(995,125352714993717),(998,1031423831812767891),(1005,103367843486942513972305945),(1011,127008022667411),(1012,106113677393944),(1022,9408979020803177095330),(1023,8855473082259450224692),(1030,1139531666433941652),(1036,12080619585),(1038,140204712927445),(1039,15237433991081509568534),(1040,38386863152510234679238678),(1041,981901280825409620),(1042,1153061709319626942),(1043,815235655193903188),(1044,134152566751365),(1045,1720444884026400827),(1046,15385147566807795408932),(1047,3763487110841554223108),(1048,1098977826559041684),(1050,136349240836228),(1051,1144046262788145329),(1052,3579051200253008257049),(1053,9298055312498387615868),(1054,3136252754899148914708),(1060,869294245496037529),(1069,981902380337037398),(1077,15089828501747556081668),(1083,14093884498193834369118),(1087,66498779337645340180627590),(1090,9482747976646218530880),(1091,1076464776828543126),(1093,1148557008301703358),(1095,13208337187768711503919),(1097,140200685994144),(1100,1157562001888608368),(1104,12618036870511105556559),(1105,16643530805),(1106,154487894032416),(1107,3579091706258489786388),(1108,1720444885033271358),(1109,1540282755446382614),(1110,1878069770868924493),(1111,1148524020670759074),(1112,1720444882952806462),(1113,139104933019873),(1114,3383639),(1115,3383607),(1116,2547993),(1117,18740379584583234373206036),(1118,25691961310803128658108438),(1119,3416445),(1120,1121523315975774305),(1121,4612235516962065334304),(1122,37783433323428041827393568),(1123,130857387319462),(1124,10330568524683647590420),(1125,14093884496544566927422),(1126,13154451537),(1127,1396183508611162134),(1128,13023973324872827199510),(1129,869287647083937940),(1130,34155954870289456265691158),(1131,9445881522748330311893),(1132,186922815889428),(1133,140202162667673),(1134,3383679),(1135,3137917),(1136,84122774044758),(1137,123709488226454),(1138,1098995421160833157),(1139,117112082702469),(1140,37783433377478385121165392),(1141,16443154556),(1142,1157562001754161216),(1143,123705327009928),(1144,106113140965512),(1145,13208364209916567396422),(1146,1148557009576755393),(1147,1153054008711332000),(1148,423386199433068564),(1149,136350247157824),(1150,2072825),(1151,1157565308677881920),(1152,1157562001888608320),(1153,105561505398837),(1154,1153061709319930076),(1155,108203546882508916916019270),(1156,72543814259588357871050887),(1157,4686022494356415168544),(1158,314473646385412920766806753312),(1159,1130507972356915350),(1160,17114833145),(1161,3449141),(1162,16712081633),(1163,1026937272400904263),(1164,689133215487361088),(1165,141295700901952),(1166,106115690905654),(1167,17181360182),(1168,1080995317645164721),(1169,3416405),(1170,2892117),(1171,29319661241973535297241117),(1172,3579091736498885148704),(1173,1040455772025577641),(1174,127008761372838),(1175,3514721),(1176,176478126473248),(1177,127008023134358),(1178,16376037428),(1179,3449173),(1180,25692699239112873404039188),(1181,115465033918161135642271766),(1182,139102516822221),(1183,74958086725998729373425684),(1184,1720444885033402430),(1185,122060220317831),(1186,1153061709319930092),(1187,38387564236863727164506116),(1188,15237582613718174720022),(1189,138555108630581),(1190,38386973832963681350451225),(1191,38387453479834795660148768),(1192,2072744),(1193,38385793097219529056239648),(1194,869296994543542434),(1195,120960574922900),(1196,136343804190745),(1197,1153054010859290784),(1198,11363577185613537116185),(1199,14130714927699797540944),(1200,136905640345652),(1201,16711122996),(1202,1116976830227316788),(1203,140754468831411),(1204,16980549716),(1205,262470492037476332793191841836),(1206,136349642924065),(1207,16980549684),(1208,136905574195393),(1209,3136315805293932101652),(1210,134154714259603),(1212,968383332164452484),(1213,16980582593),(1214,100617260548159),(1215,106389641590200916993515552),(1216,108864805871761),(1217,104465886789779),(1218,77380661420846271945867426),(1219,14093884491596093440062),(1220,134152700993684),(1221,13758939272),(1222,2793781),(1223,104465886945415),(1225,14430126215),(1227,4686036006804967432272),(1228,2150175607069896720337864199553028),(1230,106115154460822),(1231,118210789007510),(1233,1031448024155627655),(1234,123709488152726),(1235,1720444883154198590),(1236,116010759012502),(1237,1139534415481462938),(1238,9445872500154973159629),(1239,38388006967746293205024816),(1240,125909249728676),(1241,136901480063140),(1243,115465033918152339079282710),(1244,2109625644049759195788039638269977),(1245,1085473624411127944),(1246,1860016886029533206),(1247,37783433336941040001228877),(1248,2040021),(1249,2039989),(1250,1031448573777313925),(1251,1540278906014556182),(1252,9482747966750613733440),(1253,116556621840437),(1254,11275313205),(1255,1026937277165666436),(1256,83567246221336),(1257,9003029041896664555698),(1258,3449175),(1259,1153061709319880926),(1260,3137847),(1262,208923115102330),(1263,76171329727819427079618756),(1264,140750441693329),(1266,1121496924677243028),(1267,12618144956902162448454),(1268,11806488200064608370720),(1269,1396149973036736550),(1270,4686022487209387999264),(1271,9224471039422762541239),(1272,1139547060066328702),(1273,2576128490155799620174094440783916),(1274,3514711),(1275,1153045214430601376),(1276,77078245444448234050519202),(1278,1531270608053510173),(1280,17181909173),(1281,1711436586065731685),(1282,4685909891720541683732),(1283,1531271707766464537),(1284,188572754493472),(1286,28412966863738020437475350),(1287,9224471039422963835027),(1289,105565196886068),(1290,105565197238397),(1291,16913465397),(1292,17181909221),(1293,187475122143340),(1294,604183958513105492054295355412),(1295,186925231808532),(1296,1153054003207970897),(1297,1013430876867526816),(1298,186926976639044),(1299,134152700993700),(1302,186930197864530),(1303,4612235516961259929620),(1304,1855551773201834004),(1305,1148555359906676919),(1306,123153691705409),(1308,34156139369260888378179616),(1309,123314603042287727034376258),(1310,11363577184513824161817),(1311,15237582613718174720038),(1312,1265547233580154912),(1313,959382182505652377),(1314,105559626096665),(1315,1720444882952634419),(1316,6937351691901245574968838457573383),(1317,106115624206481),(1318,26297162157928485549711380),(1319,1099004218328064164),(1320,1008859097451470873),(1321,1585320401456832537),(1322,26297162157928486757777430),(1323,10330415389651463372805),(1325,846811137941312940441556729943),(1327,4685909891720340357152),(1328,1144019866925113397),(1330,16711483516),(1332,999887088206897294),(1334,1153054011731583152),(1335,124825649627337670324174870),(1336,111225344864159682825683021),(1337,14093884496544566927454),(1338,127008694296791),(1339,13245334269153927553118),(1340,136905574195425),(1342,118210789040275),(1343,1117010917370028164),(1344,131949784858677),(1345,1040432131183288470),(1346,9150684039486477885574),(1347,1144046262788087982),(1348,314470321470415540720478142508),(1349,92364681191445),(1350,1098994319703179412),(1351,123707340300436),(1352,3579091735399373209620),(1353,4169450606599229415441),(1354,1153060607928934560),(1355,314473646274736963223181312038),(1356,1153045214095081632),(1357,2040037),(1359,5152355998587603587604857382764564),(1360,114358336675909),(1361,1148524020133937318),(1362,1153060609606951141),(1363,8855473099851636269140),(1364,127008760733831),(1365,1035927981732978822),(1366,9003042556540749947013),(1367,15235195044),(1368,8486322021958314688646),(1369,124806717800596),(1370,1148541614467629206),(1371,140750441676863),(1373,118211795796118),(1374,76473819180408546650243222),(1375,13208364209916567396390),(1376,127007552766087),(1378,100617260679231),(1379,1148524020133961878),(1380,116558434312327),(1381,104465887043719),(1382,38387564200851427920691238),(1383,1099010815599329485),(1384,9445881510650816422063),(1385,106115154362518),(1386,138550679445558),(1387,138553900974145),(1388,140200014921881),(1390,1031432078955454612),(1391,88520953921552),(1392,4686035998008270110752),(1393,572010485097414688),(1394,1396163717401862163),(1395,1396149973036507155),(1396,118210453495986),(1397,1117010918041362486),(1398,1585336894333083680),(1399,38386973864499874327953428),(1401,1153060609204125883),(1402,123153691705397),(1403,140204712845505),(1404,140202162667718),(1405,936862535100989575),(1406,9445872513900345139405),(1407,140202162667727),(1408,9445881522749135560910),(1409,9408979024651468054709),(1410,136354408882380),(1411,1117010919182401686),(1413,13208440776058035019846),(1414,981897982156210240),(1415,1144038015041675390),(1416,1148557008100139198),(1417,1585329197751574560),(1418,4649056923323908587559),(1419,14899929223),(1420,4686036004055785652256),(1421,25502392427),(1422,136353871487108),(1423,1720444884831576111),(1424,1720444882952527919),(1426,1148557009375576286),(1429,9298127387684947132540),(1430,841831266974903526344485814276),(1431,139100503318676),(1432,1153061709319692471),(1433,1135029716073300092),(1434,13134568226422474448964),(1435,421971072473048146018337963683278921867286),(1437,210015244607582),(1438,134702322122836),(1439,130857387704535),(1440,1148550411634622679),(1441,115465402853049207104331808),(1442,108312969494662),(1443,118207567093831),(1444,1720444884026376251),(1445,76171329655755785862004884),(1447,1148557009375428789),(1448,8043748802220791185540),(1449,1148550411634622630),(1450,1148557009375109293),(1451,118211594346631),(1452,85836721911973377791442964),(1453,1117010918779699332),(1454,1950076232515371016),(1455,1153061708313116865),(1456,127008023117960),(1457,136355616866513),(1458,138553499295951),(1462,11363649242107861958661),(1464,2941239),(1465,122408425186410819356295234),(1466,18740379517029239962648584),(1467,119688342092277903713206338),(1468,38386973864499874327928857),(1469,1004420928095387712),(1470,140202162446517),(1472,1585320400316006417),(1473,16376045731),(1474,8523395679381877997718),(1475,1080983771162443888),(1476,7859209291242790887558),(1477,118211795656837),(1478,114362967720069),(1479,208915598770267),(1480,14430126287),(1481,1026937276561686660),(1482,237501021814816),(1483,13960265861),(1484,1026937277233332422),(1485,9002970490152766840979),(1486,77380661420845722727334094),(1487,77380661434356521609445582),(1488,936857587298787463),(1490,122060220588167),(1492,1819512527936462894),(1493,140204444647665),(1495,1531270608053313561),(1496,7261894951168312449307894763348000),(1497,3456759802610970293228846808983953707041439748),(1498,1531279404347629573),(1499,125908847075538),(1500,16712081601),(1501,12987079838376353341469),(1503,38388006967749042185756752),(1504,140204444647649),(1505,92369715404852),(1506,127008022913171),(1507,99516540985477),(1508,1139534415078654100),(1509,140204444647617),(1510,3579091736498884837398),(1511,999917328870596761),(1512,1148555359436914863),(1513,139104933019841),(1514,28412966877248818111520788),(1515,16980582641),(1516,17114800369),(1518,7785255666367503343748),(1520,87971198992519),(1521,202866405539872),(1523,4538335942979289874454),(1524,108864805871769),(1525,14093884496544365289527),(1528,77380661434358718149410989),(1529,1008927827197329615),(1530,127008023118020),(1531,314473646385435442613838397520),(1532,125908847091925),(1533,9408965514402811355326),(1534,1026937276561793160),(1536,13134590746619634556964),(1537,436899197472735254),(1538,12617964804669589348377),(1539,1098999269653364869),(1540,1121517267790217349),(1541,3579051193653321211926),(1542,1585320400517308441),(1543,10330415389651731947542),(1544,10330613566177009647636),(1545,1531270607113789465),(1546,103670074941846170930438166),(1547,1153054010859307228),(1548,1013431976714698897),(1550,140203236540623),(1551,9445881521099398504670),(1552,125908377288852),(1553,1067452079008948356),(1555,1153061708514320574),(1556,16644120592),(1557,127008962683044),(1559,761192459732680849),(1560,1148557009912316094),(1561,127008023093384),(1562,140204444623077),(1563,16711950529),(1564,4686036005155297280032),(1565,9482747966750479745108),(1566,122060220809351),(1567,122060220833927),(1568,38387453493361538668937248),(1570,118211594215559),(1571,115457101809195093984813111),(1572,139102651064525),(1573,12987016787982039588881),(1574,869291496649801881),(1575,108312164221061),(1576,14430101639),(1577,15101255815),(1578,761196308224704647),(1579,125908376780947),(1580,114362498228377),(1581,130857387614374),(1582,11437553318590417354774),(1583,11437553318590417379350),(1584,2039987),(1586,1085493418707820751),(1587,1004416529646256264),(1589,14698602646),(1590,981897982155882520),(1591,122060489285782),(1592,1099008066820137156),(1593,8449559153044570308740),(1594,125908376821907),(1595,87971199107207),(1596,100616052613255),(1597,123709689569415),(1598,15237433991081979469849),(1602,1040435979809603753),(1603,968374537145360519),(1604,96768365985945),(1605,815244452427899013),(1607,13134550211474074664996),(1608,125908511531156),(1609,130857387729111),(1610,4686022490505305563183),(1611,14094316844858177626215),(1612,115457101809203891151839319),(1613,14093884498193632993367),(1614,140204444229813),(1616,140204444393665),(1617,136349240860804),(1619,1148557009174143198),(1620,9224471041622993944754),(1622,1144046262788169905),(1623,12617996332616565071891),(1624,116560313360519),(1627,1121523313090568342),(1630,122060220457095),(1631,122060220211335),(1632,1022438075987951764),(1633,628946386445504106124769886382),(1634,1085498366040055973),(1635,2435051291319650533380),(1637,14093884489946423287870),(1638,1008926177124515936),(1641,122060220588179),(1642,96768366002309),(1643,116551789518869),(1644,119687567288493311217205314),(1646,120960574496901),(1647,11437373172956055117849),(1648,87971199082632),(1649,14093884498193834369086),(1651,15237433991081509568537),(1654,12617996332616565317651),(1655,7342691439533838475398),(1656,1139534415213011077),(1657,999917327058518166),(1658,1603338648727339053),(1660,2251609936497372893390938420232236),(1661,1842030526073315374),(1662,1900524953319499691610939065681275752275786290126536212498),(1663,134702926586022),(1665,32038674276312695781498884),(1666,123709488251078),(1667,7305658333200229924999),(1668,1148522920622260288),(1669,1139543212245418148),(1671,1099008066954502340),(1672,104465886920839),(1674,140200014921894),(1677,13208620918393929523301),(1680,8412399899736201928725),(1682,125906363785385),(1684,105015642783906),(1687,1098978926540464297),(1689,1008906931979452512),(1691,1040432131384615062),(1693,869294794445946934),(1696,8449478080004202184840),(1699,8412526042313049579686),(1700,1139543209829449904),(1704,136351724003460),(1706,136349643087893),(1708,134152700993557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2544246893f10d9 0x23f444e84ed0196 0xebc0074287850e 0x2dc42544721876e) (w 0x25de07781a4927f 0x17242c7852d1309 0x138e3d084e316aa 0x23f42768287112a)) (q (w 0x251657e8944930b 0x25de43685cb12ed 0xb5a4c8c14f0231 0x22040d782751a5e) (w 0x1e8411e80ff0976 0xcf468340ff8ade 0xeac41a87310362 0x20c423a80d101ae))) (q (q (w 0x10d449182f70d76 0x55c4408a9107c6 0x9c443c877b0976 0x3bc4bb87570102) (w 0x15bc3d083c901ca 0x32c37780ff0fee 0x23f427682871112 0x26144a888f901ff)) (q (w 0xf24126875685ef 0x20d401e832e849b 0x34406b84011626 0x248c41888b50d76) (w 0x22041f18bd10d3a 0x21e43bd84bb02ae 0x1e841e4824d04e2 0x2224377858f0ade)))) (q (q (q (w 0x254407f84ed050e 0x10ec21a80cb130a 0x93647e82f7086e 0x3fc065863b0349) (w 0x21b42e5898512a2 0x3fe47e8287049a 0x6960ab815d0e6d 0x2952126c2e10f89)) (q (w 0x9c607789b90a8e 0x32c3d580ef0499 0x158c6ac424d8e76 0x3fc24087b7049a) (w 0x2bc4c48480849b 0x1c7a143c56301fe 0xb843b180e5024e 0x10f43d582b70f7e))) (q (q (w 0x32c5eb80af0f8a 0x1206190834e85ef 0x93407f82f70f6d 0x1cea126c7c1050e) (w 0x244412642879516 0xeac4988734849b 0x163c55242f782be 0x9343e045478b92)) (q (w 0x2922126c7c10b02 0x19ec45b88b50c3e 0x1b4182463b8cee 0x2b743e681b90642) (w 0x13b447e84e28ddf 0x180c18782fe89c7 0x248c46e80f307c2 0x1aec35c8a5f179a))))) (q (q (q (q (w 0x32405b8bbb02ae 0x2cbc3fb82b70ef6 0x21e4271889d087a 0x3fc05783c90dde) (w 0x93406587a11066 0x3ce27688fd10da 0x251c3fb82b70b65 0x39402288dd1a6e)) (q (w 0x2eec52f8bcd0d72 0x55c1e4889d087a 0x844030809685ff 0x1cc430883a50722) (w 0x30bc2fa882f0c2e 0x24a407280450d8a 0x1864198bcd08de 0x18421a8bd11061))) (q (q (w 0x2dc0ab82ff0b1e 0x1dec6aa80bf0192 0x1bbc43c84bb1102 0x13b42b780f3112a) (w 0x1e8407f80af0792 0x222412681610196 0x93424688fd10da 0x23f427680ff1aaa)) (q (w 0x25e14b876080c3 0x1eaa05bc55d04ed 0x4dc20e40c9856e 0x9f415785b28197) (w 0x12d425b855d09e2 0x279c1ff832901ca 0x3ce21e88b511ba 0x75207fc56f1061)))) (q (q (q (w 0x1e9a09bc56f15e6 0x5860bc817d16a6 0x5400c800f0615 0x227444c8576849b) (w 0x25e04b87a885ff 0x20921c8c5910b45 0x1af408c448d859a 0x25a45e987ac89c7)) (q (w 0xfb204bc09700c2 0x13b619289c5006a 0x23ec54a870108f5 0x109c408886d0bc6) (w 0x1f02308c86d0adf 0x5443b04097812e 0xe3e1c78cf88c2f 0x229a0a3c08f028d))) (q (q (w 0x21440e8843d01ca 0x20045eb815d1222 0x746030884d1082 0x25c0e889c10d5d) (w 0x108c215878e83a3 0x25a40e889348d7b 0x13c449d41d180c2 0x1ae425b88b511ba)) (q (w 0x10f43aa84730652 0x1844e087ea88e7 0x228a0e8c1d10fee 0x1f7c03089691166) (w 0x204403089691166 0x74403089691166 0x90c4aa8cd483a3 0xb2c56982751aa2)))))) (q (q (q (q (q (w 0x25a45e987a1035e 0x2f4c3fb46ef80c2 0x1844b481d10dde 0x231c52d4097812e) (w 0x16b415784f1096e 0x10f407985411162 0x1db2079c8dd116a 0xa6c32741d1884e)) (q (w 0xa8432745ad8516 0x8c24846ef851e 0x163c2e585a28923 0x1960328d068e6b) (w 0x1d5a079c1af01e5 0x18404b87471382 0x19161e88644812f 0x1f6c40f82f51275))) (q (q (w 0x1d8e169882485eb 0x1f36408879f1001 0x3bc60889910ee1 0xffc15e8644905f) (w 0xc0c45a8c7d103e 0x2272322c0ef04c2 0x1cd442848318e6a 0x26440e888310f3e)) (q (w 0x20c239ac06112d2 0xda2418c4270f3e 0x20c442688510bb6 0x186c45b8cdf055e) (w 0x25a407787cd0e6a 0x141c666436980c2 0x171c618882508b6 0xc5c380450790e2)))) (q (q (q (w 0x1cc41e0847906a6 0x20bc2c081d1109a 0x46c02c899100c2 0x3bc08c81590296) (w 0x12fc29441d1812e 0x61451d833105ca 0x301420183cf0876 0x190c0b98001008e)) (q (w 0x192c17f86e10c7a 0xc0c2cd88910ca2 0x9ac030896904c2 0xac40778c5f0466) (w 0x11ba000ccdf056a 0xa540008c31086a 0xda4451850702ba 0x1b1466f8c5f055e))) (q (q (w 0x196445b88b50dd2 0x187430d86210c4a 0x25c077849f03a2 0x22d446e82f48003) (w 0x4620b9c43d01de 0x246c0b9861b148a 0x20443e688050af2 0x25a4077859b0002)) (q (w 0x2132000c09700c2 0x119c2f185790ade 0x616171806112d2 0x4640e8c1510ef5) (w 0xa560c2886d01de 0x21b414a81730c35 0x22e466f4185830a 0x20940a882af0232))))) (q (q (q (q (w 0x1dec21386bd10da 0x61448d889d11ea 0x41718bd3109a 0x1844b480ef0b36) (w 0x24443f14001812e 0x1f4c608861b02e6 0x1f3c5e9879f0f92 0x25c07780010fbe)) (q (w 0x100a000c06112d2 0x43ab4097808e 0x1cf44e8874082e7 0x1d1c2b68bd30002) (w 0x6000817300c2 0x40b9c0bd0ef5 0x5400c83048003 0x616192832306ce))) (q (q (w 0x1912000c0010fbd 0x22d4077881f012e 0x647e8000812f 0x317c60a89d9136d) (w 0x33b214ac43d056e 0x43ab42b187a2 0x403087470f46 0xbd6108871e85cb)) (q (w 0x52032c32900c9 0x140217fc3750732 0x31c461043258ca2 0xcc62b684dd063a) (w 0xfaa063c0c716d9 0xda62b6842307aa 0x26ea23cc7390f01 0x157c13a45018102)))) (q (q (q (w 0xc2406f83f28a0f 0xd9c00c800f002a 0xfce2b684e9030a 0x24fa274c5551549) (w 0x152452a826b0a8a 0x118c286427184e2 0x9c607782708a1b 0xc222b7c0a501bd)) (q (w 0x169409b462186ce 0x309c2868234826f 0x14364f0871e846b 0xafa321c1511191) (w 0xa0e4c38a730506 0x191653985410f31 0x126a328cb830f09 0x8a427c449b8ab6))) (q (q (w 0x16b415a825089f3 0x30ba370c68904a3 0x1cd63b2871b01f6 0x1b8239cc5cd16bd) (w 0x3bc607473d9626 0x30405986028f0b 0xece1d9873e8f33 0x191239fc31d0699)) (q (w 0x604248464591ba 0x5f44d8449194ae 0x2ec2d6479f82ee 0xd4c02783488f47) (w 0x1f360b6895a8f93 0x207e1d883b9001d 0x20be076832d0805 0x2642418c3d1195d))))))) (q (q (q (q (q (q (w 0x99425548a78f46 0x229a132c6d314de 0x8a452544ab9492 0x17642f088109163) (w 0x8542ff86529167 0x32606487c49173 0x102228ac39d0a29 0x174c2bf48c7889a)) (q (w 0x24a61e984089193 0x270c3ec82a50eed 0x24c644488fd111a 0xc1249ac5510811) (w 0x43c0fb493f972e 0x2546062811883ef 0x6b4658823d04f1 0x256e47e884e92ab))) (q (q (w 0x1db447882971001 0x4ac4aa88270f9e 0xa64427482781f6 0x270c2be87cf0ac6) (w 0x1a54122899d1002 0x3ec413807500d2 0xaf40cf8a96904f 0x25de2e58b9e92ab)) (q (w 0x31ba4c2c4210721 0x108423d89ab027e 0x26164b48984827f 0x2614030813f10bd) (w 0x10842b185a2827f 0x102209fc13f0b22 0x37c37c45a38666 0x2cd237cc3d319e2)))) (q (q (q (w 0x112c2d149858d92 0x216c03088228b47 0x4fe223813e9047 0x216e21f84f70b65) (w 0x30c08f802307cd 0x1aec49186c50c4a 0x143c19f84b0932b 0x44408483048a1f)) (q (w 0x47400f81189337 0x6841968270803f 0x222e226888a84e3 0x46408f803f1659) (w 0x164c23b49a1976a 0xfc011868a88ef 0x46408f83e707c6 0xc1c1848408807f))) (q (q (w 0x26d61d38a709357 0x1eca4dbc5e51401 0xbc2634827904e 0xd6c1ba8cc2805f) (w 0x5e40be84b486eb 0x24fa4dcc7910672 0xce43f38349188a 0x126461185fc927f)) (q (w 0x5c34645fd8aca 0x329a4e8c013001a 0xf341f149db889a 0x279e21289f693c7) (w 0x293a328c2990ca1 0x1254277817d02ee 0x27de0be8177039e 0x2d22109c6550425))))) (q (q (q (q (w 0x15944fb46558576 0x129c18a84a493ef 0x3400b8834862b 0x1fc11749fb8026) (w 0x1e044ffc1c30b86 0x5e40bb81cf0a36 0x13443494a0b83a6 0x5c28d87a513ee)) (q (w 0x28464fd8013001a 0x5e40bb81cf13fd 0x56c51c41cf83a6 0x1fc104871d0756) (w 0x28444e881c30b86 0x4c006801712f6 0x282c4fd817902ee 0xb8c0e745c388f2))) (q (q (w 0x3400b868d0a36 0x25ec4fb41cf8026 0x12d44648a8693a3 0x1a4c25d879709c2) (w 0x170c0e7878913a2 0x3400b851b13f6 0x74c0be81790026 0x5f461b879282fb)) (q (w 0x170e0b68a98839f 0x73c34b85690ca1 0x1e94009800d002e 0x1e5e14c86968ca3) (w 0x4c0068017039e 0x5c3d286510e06 0x1e4c2c08013001a 0x5c009883502fa)))) (q (q (q (w 0x107c23d417d801a 0x109420f8366839f 0x19461e08a2286cf 0x12e60cd84b90ded) (w 0xd841b2814f0121 0x26923c9c17d06ba 0xd943c98c6d01fa 0x5f41ae8361060e)) (q (w 0x33340ab80908f27 0xd741b083650f26 0xc1c57c409182fa 0x10323c9c17d0612) (w 0x5f41848307021e 0x261c27884b8934b 0xc1c185894f147e 0xba433b88dd02fa))) (q (q (w 0x10d44d544b9856e 0x260438e49ab82fa 0x1a344d584b90422 0xc1c18289a50dea) (w 0x1e4c361809102fa 0x12e61fb88e08123 0x2c340b281fb0d19 0xd741b283610122)) (q (w 0x127225cc4b902fa 0xd3a05ac0b50186 0x145a061c307060a 0x1bd625a84b10406) (w 0x5f418383610b56 0x1e3a38ec51b0616 0xd941ae83610afa 0x15a441a479382fa)))))) (q (q (q (q (q (w 0x1a0418a47938f26 0xf2c4c0c69111c3 0x28bc36983a5074e 0x120c2688a31177e) (w 0x1a4c2c280c50976 0x159c2b286b70d2a 0xbec33a878f0ac6 0x5f41ae836106ca)) (q (w 0x13cc25c86fb07ee 0x1e4c381871d0dee 0xc241838d0485f7 0xd741b082fb199a) (w 0x1e3c2be817d06ca 0x5f41ae836506c2 0x12e62ba83ea85f7 0x1b0a33ac5411405))) (q (q (w 0x24458682fb1796 0x5f41ae836506c2 0x1534230866c8d27 0x2c3417d86c30d26) (w 0xd741b283610122 0x20d217dc83502fa 0x1fc1e2466d8ace 0x37a349c349069e)) (q (w 0xc1c18283f117d2 0x19b4346824b0612 0x30dc3cb466d82fa 0x208c35b878f0d26) (w 0xc1428d868d0cda 0xd841b282fb060e 0x1c0a17dc17d06ba 0xbee41a82fb1386)))) (q (q (q (w 0x30f2336c44b1879 0x1504200468d888e 0xeee1dd834c8d27 0x2a8a37dc0d907e1) (w 0x1c0e11e8ac700a2 0x1c76241888f1761 0xc0c1861300bd 0x3c17d4003800a)) (q (w 0x31ec00c8005970e 0xcd45cc405f876e 0x1e4e4e088508c27 0xc746394797913a) (w 0x319c207488f9842 0x12c41cf8408934b 0xe741cf840e9357 0xf5c2ba8b9a873f))) (q (q (w 0x27de2238c6e93a3 0xfba37dc31f0df5 0x27ee2ba83d701aa 0x242a4ffcb730c9d) (w 0xe5c1e24a0b97ce 0x2d44199800e9423 0xd6c1cc86129447 0x253a309c4b10dea)) (q (w 0x152a291cc410a46 0x2adc4d743238646 0x152c10482f88a97 0x152e3978b0a85f3) (w 0x11f2514c2b71599 0x29ca0a0c39f0282 0x1a043248b770b16 0x267c13e439f8d0e))))) (q (q (q (q (w 0x129c252819b0652 0x2c4c1c9898084fb 0x1926470864a8727 0x1f3a049c0930fc1) (w 0x2406f46879382 0xccc19c8b9c91c3 0x11345e089350a9a 0x5b417c45d18ba2)) (q (w 0x1c611480709303 0x125424c837d005d 0x10f447c402f8322 0x28ae25d8b34933f) (w 0xf245484a3789a2 0xce458587d6947f 0x24841784a498652 0xe9422245bf8b7e))) (q (q (w 0x248646487de888b 0x1384527c54f0af9 0x296654d87de94af 0x20dc52dc1cd1a8d) (w 0x184c2fb8335150e 0x15f44e08a570a9e 0x29643ea84bb0fae 0x146c3d489210fbe)) (q (w 0x1b4c524861294b3 0x10c50187d10dfe 0x15f42a785670f9e 0x146c3f185850fb2) (w 0xc523e7c0930faa 0xe7e36988dd073e 0x23a437f83a7074a 0x1f643e580431406)))) (q (q (q (w 0x1a1c24184d10b0a 0x1f3c3eb851b0ffe 0x1f8c3d48a590faa 0x2a6c3ef80931242) (w 0x2ee43ee46878fbe 0x22a2343c7df0d0e 0x1e5621e80ef0f2a 0x1f7c3438c370fa5)) (q (w 0x137e26f8d0e8d0f 0x307a271c4e308e9 0x155c2d447cb8baa 0x24c3438a128aaf) (w 0xe641ca85568127 0x1b4c46e86408aaf 0xeac23845a989e6 0x19063a1882488e3))) (q (q (w 0x1bd2343c0fd11e1 0x19023a1c339090a 0x9cc20846418b9a 0xca425242738abe) (w 0x1f3e1e385450812 0xce424282030969 0x2faa289c5130a2e 0x11c0d147d1919e)) (q (w 0x68e2268976808f 0xe4a03bc07717b9 0xc7c1a5439395da 0x142c22e8b248fa7) (w 0x1f5632a896a8a17 0x1f5e122810904f1 0xc1a3ecc9850dc9 0x24a461f824f014a)))))))) (q (q (q (q (q (q (q (w 0x2b609980ac8fbb 0x1072008c01111c1 0x2e72099c3eb19de 0x1f741c147df8b2a) (w 0x145a3eec3d31812 0x1f642934205840a 0x27923ecc4f30976 0x1ffe0c681af1916)) (q (w 0x1062368c5450da1 0xf744e9441987ba 0x64e2b9819287bb 0x209624c89c50609) (w 0x65436fc2fb0dbd 0x6d2412c573104a 0x5f43ce41b58682 0x6160c284928683))) (q (q (w 0x612454ca81112d 0x18442f41858ae2 0x441f848cf909a 0xee41a948e187aa) (w 0xd7c2324921862e 0x5843ce435f86b6 0x10943c7416182fa 0x1734246417d883e)) (q (w 0x12362ba897488cb 0x3152056c2470159 0xb1423b479d82ca 0x11de1ec868c858b) (w 0x155a328c16b0ca1 0x1784113455788ba 0xcfe19f89aa844f 0x81a192c4c10649)))) (q (q (q (w 0x17ac47b42078682 0xdd61be83748983 0x1cf2346c179127d 0x3143f048f782ae) (w 0x27343d447e18eb2 0x24a61648c848f53 0x1dfa26fc31909bd 0xffa3f1c7e3054a)) (q (w 0x242c389811513aa 0x24fe21e84f314e6 0x12624bac5851405 0x9fc13449778642) (w 0x121449642818502 0x73e22481ce930b 0x30dc409878712c1 0x25864e783428893))) (q (q (w 0x1f42224c4490af9 0x1b7436c866b0e2a 0x8444f446d9856e 0xdec5cc415982b2) (w 0x3944ce47d18692 0xf5420f8bb6933b 0x2716251893a9357 0x225c25d8a9b10f5)) (q (w 0x56c1d58472939b 0x1fc04087330eb2 0x163466a8b2b10c2 0x2a0c161821f01ca) (w 0x6bc6308c851252 0x162444f89cd1106 0x112443787a5112e 0x112444d42c39772))))) (q (q (q (q (w 0xeee18c83ba88e7 0x28e05780a30ef9 0x11cc43789270ef9 0x338401b883a8b1b) (w 0xd4c0b186a903f6 0xeac399807b06a2 0x11cc437858d0746 0x226a01bc7c30eb2)) (q (w 0x163601b889717b2 0x21bc07280a30255 0x204c5e6875908e6 0x227c21e80811772) (w 0xf2401b88970b1a 0x1f0c44d847310de 0x1c439940378eb2 0x55c0aa80351026))) (q (q (w 0x1aa4670877d01c6 0x1d6401b814b0102 0x11cc43787c30496 0x21bc358803787be) (w 0xbc35b407188e6 0x39413b80b7048a 0x17bc16f898f00e2 0x204c35a87f90af6)) (q (w 0x226c43d856510de 0xbe23980370f86 0x1c617188ff1431 0x56c399807f0f05) (w 0x1c444f843d17aa 0x3bc09d826b0336 0xbc16187f90466 0x1f0c44d847310de)))) (q (q (q (w 0x15c43d8037018a 0x1cca017c7c3111a 0x20840ad82af1162 0xb0c3fc80ef17aa) (w 0x21bc446843d00ae 0x1f0c01b80c508e6 0x1a7c44d40719136 0x1fe42a686350147)) (q (w 0x227c48d85890af2 0x1f0c44d82e300e2 0x3212038c037018a 0x122c51e823105be) (w 0x248c07983e5113e 0x254430e861b0cb2 0x1fe44418cb701ca 0x15c0ae86b50976))) (q (q (w 0x225c01780711026 0x11cc43783c9111a 0xdc06287c31136 0x5745ec8a9e805f) (w 0x226c239886f0792 0x1c60178037018a 0x25c42a9899d11f1 0x1c440980c5005e)) (q (w 0x227a071c0371136 0x1534071843d0146 0x226c239886f12e2 0x38e0388813005e) (w 0x227c5d5854d0145 0xbc239886f087a 0x1c644d80711026 0x56c0cd822d0e65)))))) (q (q (q (q (q (w 0x3bc0388bd5141a 0xbc07187f90466 0x21bc1e48037018a 0x226a017c7c308e6) (w 0xbe017803792c6 0x1c62fd8cd908dd 0x2a32051c1351695 0x40463b40e38aa2)) (q (w 0x10dc51d847481e7 0xf0460c413588de 0x8b632383128277 0x25aa161c15d08e9) (w 0x28ea189c36b171e 0x18ea1e0c4d1171e 0x271c13443e581de 0x29e2239c8b7116a))) (q (q (w 0xb44d8448b8aca 0x4aa016c55b18e6 0x662175c6a905d6 0x7140e181df006a) (w 0x1f322bccbfd0bee 0x243c2e2457b8bd6 0x75426689ee8b13 0x13c40cd8588899b)) (q (w 0x6ea2c4c4a50952 0xce462c458d809a 0x18ee1b187de8c6b 0x5229dc3bf0a75) (w 0x64a23bc4770cda 0x177c4d64193890a 0x248c28e846a8c8f 0x2902235c3e3145e)))) (q (q (q (w 0x29ca0a7c991029e 0x1ec4049451d920e 0xbb42fb81c48cdb 0x15e42a7812f0c26) (w 0xbb65dc89c10afa 0x15e62bf85dd1151 0x1b7a2fbc06b17c1 0x1ac62fb869f81ea)) (q (w 0x1ad6430802f109d 0x18ea3c1c9c30125 0x154c574463b88ae 0x15e62bc87828f4b) (w 0x267c13584c31629 0x8cc0778cdf0546 0x1a74353866b0792 0x1672261c0c511b2))) (q (q (w 0x183467e465f8cbe 0x28c438583cd116e 0x314119859d145e 0x15e65dc85788f63) (w 0x1eca0ffc1ff0375 0x1edc3da87ab0986 0xc9654483248f9b 0xbc23efc43d147d)) (q (w 0x15044f642d385a6 0x1b7a410c43d179a 0x7cc0e5483b98a6 0x72e13582690502) (w 0x22a603580f911e1 0x1b7a47cc42512ad 0x3ce5e380f701e6 0xd2207bc10711c5))))) (q (q (q (q (w 0x1e7434f4337866e 0x1e7612a818d11a6 0x2682469cbc70d61 0x2046a043898712) (w 0x243e0158352920f 0x249e08881090dbd 0x2252494c1050dbd 0xce45cb49578af2)) (q (w 0xefc2f585c292c7 0x266c183834892e3 0xd224c7c1110212 0xa94049499b860a) (w 0x26b6148896a933b 0xbc24d8c02b06c1 0x174c28b421d843a 0xf7400c45178bce))) (q (q (w 0x271e413874687bb 0x326a44bc299112d 0x112443749cd91ba 0x2756030885293a7) (w 0xe742bf85b90409 0x153c67f892b0966 0x100a102c1af0afa 0x45451744039412)) (q (w 0x1bd208ac5851632 0x326c3f6833f0672 0x13c44ba86ff11ba 0x15443fd87ef09c2) (w 0x1fe42e985e90a9e 0x1fc44bd857f0afa 0xcfe10287f51536 0x12ce2be85691031)))) (q (q (q (w 0x81419f87e50ff2 0x10dc461420591fa 0x257c64d433f8b0e 0x16e610287aa8b0f) (w 0x8143fac9c30f51 0x230e2c084489033 0x8143df48199032 0x279619c86129257)) (q (w 0x153c49a857f0b6e 0x27b62be833914ae 0x27043d949ef87be 0x171c59849ef93de) (w 0x81454d89ee9413 0x28361668bf093df 0x251a509c9c113d9 0x181c64d88ab008a))) (q (q (w 0xb2c6884045887a 0x1a7423589cc8c0f 0x10f41e48a07018a 0x334286446b8b0a) (w 0x248c3e286bb0ba6 0x92c503846b142a 0x2b6454386128a1b 0x295c2a785530d06)) (q (w 0x1ecc286873b0afa 0x1ed447e87c31382 0x16e410283411536 0x1edc3c189ef1256) (w 0x135a102c2051032 0x274a03ec07d02c6 0x8145eb84d78532 0x14345dc88048a1b))))))) (q (q (q (q (q (q (w 0x34cc69b450d840a 0x143404987b70ffe 0x2454102450d8fde 0x10f4237450d8a1a) (w 0x184e49a857c8b73 0x146c2bc865b0fc9 0x2804049465b840a 0x196c5eb87f88d07)) (q (w 0x267c401465b840a 0x1ffe14c80c5102a 0x200c46c870d1935 0x1c3614c80c5102a) (w 0x1c340f68a210229 0xfdc06283c90ffe 0x2fd208ac43d0b56 0x2c3429786970636))) (q (q (w 0xf6427081b5046e 0x15fc2f3850d0ab6 0x196c19c8a7d040a 0x2e5c2978a5683db) (w 0x29f40f68b570d2e 0x179c32d850d0672 0x24a0f6c2050afe 0x295c2b484f10e1a)) (q (w 0x204c28685cf0afa 0x179c40081ed0bb2 0x8de4e082050afe 0xca44918a2d0691) (w 0xf2464d81750e22 0x200c278852f0126 0x127c0f68a571386 0x8dc3a089c1104e)))) (q (q (q (w 0x1764409850d0cb6 0x5d6102857f0bce 0x263a0f6c2990d69 0xfdc49989631372) (w 0x1384049852f03da 0x153c2a885690ace 0x196c28681750afa 0x5d6102857f0bb2)) (q (w 0x205428d84b31131 0x15fc2f385cf02ea 0xa642614175840a 0x816030802f03db) (w 0x8de0308299005d 0x218c03087e3005d 0x298444c431b9386 0x24c509851b1772))) (q (q (w 0x130e2bf831b1386 0xd44036800b0d85 0x21c453a8b0f172e 0x1f1418d83390986) (w 0x97218dc7931536 0x168212ec24101aa 0x130e26886c9117e 0x204c286c9030125)) (q (w 0xc6c48885a19386 0x92c000860a8cb7 0x182e32d82990226 0xd4232dc69f0251) (w 0xbfe1a784b705fe 0x1d3234fc2090a51 0x1123c9c4d11536 0x24dc15883e1004a))))) (q (q (q (q (w 0x1bfc38288b511ba 0xf2405c859d004b 0x10f40ba89c10e8e 0x1163c9831b0b0a) (w 0xac625989c112b5 0xbb21f0c2a31359 0x270c4ce42ed8102 0x25ec427876d0f27)) (q (w 0xac615888010fc7 0x1ffe54d8bb91425 0x15e2158c9c10561 0x1ad43a488c9008a) (w 0x11615883df12f6 0x10f405c83c90049 0x15fc54d82ec804b 0x11602288c91386))) (q (q (w 0x30dc4e18af50125 0xac41ef897b0d6a 0x2a6c4324045808a 0x14364e1850c85db) (w 0xa6448148198966 0x158c40c86b4904f 0xac402283df0afa 0xb8406788d8808b)) (q (w 0x311c38882991246 0x33e1e482610606 0x3942d989d918bd 0xadc204840d086a) (w 0x15f42b1878685c3 0x20dc2578a5a9033 0x206404944af950e 0x1ffc3a548199386)))) (q (q (q (w 0x11440c8741186e 0x15fc29786348fff 0x18d602287ff14ae 0x27b237ac4af0de9) (w 0x2a6c15883df0c6a 0x1bac4024635808a 0x1ffc31a881908f2 0x174c4f24635808a)) (q (w 0x2a6c2a786351772 0xf7c022857d0afe 0x275442040458562 0x6404888228563) (w 0x10a4213800f002a 0x9601289748123 0x196a31acaa91581 0x196e0b180630c32))) (q (q (w 0x1f0a375c0450fe9 0x2412022c6eb008a 0x23f402246eb8b8e 0x3245bc8760808b) (w 0x1ffe3db87ad0f66 0x2e5a40cc8d112fd 0x2fc51747218e42 0xcf4554834e9047)) (q (w 0x18860078620906f 0xbfa410c2b71041 0x222028c04b00a2 0x22604f809b03c2) (w 0x2082002c0150009 0x120f0c0ef02ba 0x13dc62040058032 0x20865bb869105ff)))))) (q (q (q (q (q (w 0x226640080611005 0x24ae26888230ee1 0x1f52310c0150c41 0x216c107820b0a42) (w 0x2bb4589847513d2 0x984181815d056e 0x148638886bb0cf2 0x24e21c4c1510711)) (q (w 0x120c0c1810da2 0xf72368c4230856 0x8dc40243dd848e 0x20023eac84110a6) (w 0xc6c386883f0992 0x23f435a804502ea 0x182c304483f8f06 0x11435a883f0b56))) (q (q (w 0x2304304c8fd0f06 0x18243ea460b8faa 0x14bc5cc46098f06 0x145c2bf452f8962) (w 0x80e25884b50406 0x12d60048327106d 0x1fc2bf852f0789 0x6dc2588b990732)) (q (w 0x2a6c2be8567096a 0x10220dbc17504c2 0x2e4c007860908b2 0x13c41cc8203036e) (w 0x159c2a884b11732 0x1e0a0dbca9b0afa 0xf243ae44b58c16 0x1384429884101de)))) (q (q (q (w 0x1140ba87830466 0x7cc02086008a2f 0x19ac31283f50236 0x295415182910d66) (w 0x3bc06283c90802 0x8cc42988691082 0x7ce17184b48083 0x12be2bf85d3095d)) (q (w 0x20042bc851b0f9a 0x92c13081ed03e6 0x1ad40208517066a 0x2a6c194833911fa) (w 0x127c0ba80450f06 0x1e0c12584ae8083 0x200c2bc851b0f9a 0x1ad428b80410532))) (q (q (w 0x159c0db83350672 0x5d43c182610afa 0x293c54d88fd008a 0x7b62db831a836f) (w 0x1645ba857f056e 0x24d4619819b01ca 0x12d449689330672 0x153c2a8856709c2)) (q (w 0x5740db81750afa 0x11447e89d31026 0x7ce4e086b4808b 0x153c52b85d30de9) (w 0x29942be857f0637 0x274c02285790a36 0x2a6c47e87830496 0xc6a022c1b706b6))))) (q (q (q (q (w 0x15e42be857f0a36 0xd6c54d87830496 0x41c1ae431b836e 0x24cc619817900f2) (w 0x153c2a884b5125a 0x92c2be89c10f36 0x5e60db8a9b0f06 0x159c020431b8636)) (q (w 0x214c0bc857d0406 0x10618d81b706b6 0x154449a82e103d9 0x15f42bf84f1100a) (w 0x10419c8b3f0406 0x6dc1ad878302ea 0x1143fa8a4f0636 0x10428684488083))) (q (q (w 0x11243c1829911fa 0x1122022c8fd0082 0x30dc02241758532 0x155c0a040418082) (w 0x11622681a313b6 0x11220a0c0270459 0x12cc3b341798f26 0x5e62248c3702f2)) (q (w 0xc4a0d1c2a50ee9 0x2fdc5158291098a 0xc0c2688b0b12aa 0x1b5c36484f304c2) (w 0xa8c38a86e90e26 0x21dc38888bf0b0a 0x5e62c08178836f 0x24c477816711a5)))) (q (q (q (w 0x23b461b890283db 0x2ac2101c4670afe 0x3ec2cb86b1006a 0x2040b386a903f6) (w 0x102a0fdc041122a 0x25d2116c3db020e 0x16040ba42e1917e 0xc4e2f7857e82eb)) (q (w 0x23a437f83a7073d 0x13cc26884bb1406 0x2c2a18dc5850906 0xe240e543358da6) (w 0x1834491892f04a6 0x1b5436d866b0c4a 0x72e06282330dba 0xe7e1128b771895))) (q (q (w 0x1b7a226c8fd0b41 0x14083898b00f2 0x2e444c9840d08b2 0x1ad42be8551126a) (w 0x12be2bf85dd1772 0x5fc3d884f90e59 0x197c15182910756 0x12bc2c284d111d2)) (q (w 0x13cc1308303018a 0xca424184bb09ea 0x10d430944af9616 0x23b402b81b710a6) (w 0x2c2c19484af10d2 0x15e425d857f02f2 0x26d41cf41b7889a 0x274c44681cb0e66))))))))) (q (q (q (q (q (q (q (q (w 0x94c0bf84f905c2 0x183449786e316da 0x1b7436a86db0da6 0x15e427984bb036e) (w 0x314226857f0bba 0x6de13083030466 0x3340bf84f90e55 0x1c24306892f04a6)) (q (w 0x220c2c28a030e16 0x10411981b710ce 0x15fc2ee857902f2 0x215a0dbc0c5089a) (w 0x1043f9857d0f4a 0xb8627d831a8397 0x24c418088dd0396 0x13442358a2f1462))) (q (q (w 0x72e06285790b0a 0x72c3fc81f70d69 0x2ba442941cb8bba 0x15f425d855300ae) (w 0x72c3f7886710d2 0x15e40bc8041036e 0x6de3c1844d0afe 0xf820e5c58505c1)) (q (w 0x26d429384c503e2 0x1b5c3748b8f1616 0x1c443898715117e 0x205c4e180930396) (w 0x12ec0bc8841108e 0x7c62688041108a 0x28ac6008b8f0281 0xe9c1d286c9117e)))) (q (q (q (w 0x7c464d85870e22 0x210442784bb09a2 0x205c4228847154e 0x15e40bc8041036e) (w 0x11342bf85dd1772 0xf2449f80b88283 0x1f1c04941b78b0a 0x15fc2ee887b1386)) (q (w 0x5062268a9b0282 0xbaa0fbc0810d0d 0xf2421e80b9015e 0x21ec04081f710aa) (w 0xb863a6857f0bba 0x50c3a787510395 0x21640e5885685d7 0x50c02082eb03ee))) (q (q (w 0x13442ce86ff11ba 0x15a0a1c5850af2 0x326c2dd8b3b0a3e 0x23744978143087a) (w 0x13442ce86ff0e12 0x1d6202bc5790b0a 0xb8402b86b503ee 0x15fc2ee85791536)) (q (w 0x28aa02bc141089a 0xe8c3648353061a 0x12ec43b8bf70e22 0x1b9a0a1c4d10b0a) (w 0x32240e182090336 0x346c0e242e18102 0x12f436382090da6 0x204170817f1802))))) (q (q (q (q (w 0x1d2c27984bb09a2 0x10443388ed10ca 0x7c421e814285c3 0x210c42787470102) (w 0xb8402b8845154e 0x2ee42bf85dd0282 0x10454d844d0af2 0x23f42f7405782f2)) (q (w 0x4cc1f741418afe 0x4ce2c884230ada 0xa0415681a1114d 0x317c136820b041e) (w 0x19fc335862505d2 0x188c45387608287 0x12b433481a1033e 0x2fac2a1853f04d2))) (q (q (w 0x32436c81430e32 0x1ebc0ae810f0f56 0x1eb407283290f7a 0x13cc2ed87b70bba) (w 0x1043dd85d90f7e 0x50e3e185c70f8a 0x50e0a180fd0e75 0x32e1ec84590195)) (q (w 0x1a120d0c7fd0125 0x1ea20f8c3c9017e 0x185c3db4281993a 0x34417d42ad986e) (w 0x1c7c32d80630c32 0x2ee43df876102aa 0x1ea40a58c370f6e 0x1ee2156c2ad0e76)))) (q (q (q (w 0x1ef43d7831b1536 0x10f421f80410f76 0x1f1427985851216 0x1efc02087bb0502) (w 0xab461b87b71772 0x72c46f89748503 0x1b4c36283928397 0xab6279861b0c4a)) (q (w 0x242a170c4230721 0x54450542eb8a82 0x27ca180c43d01de 0x25ec3e1431b936a) (w 0x20a404942818502 0x51e23181468723 0x123a1cfc107081d 0xfa0ebc4d503ae))) (q (q (w 0x1043e043d9818a 0xef432343e18f76 0xa0414c87ac877b 0x1012226c7830f86) (w 0x2f3c679840f00aa 0x97c04941038206 0x906120809284bf 0x24a202c7450125)) (q (w 0x92c1244187830e 0x95e12b80928493 0x24a12dc25b0125 0x36c049425984b2) (w 0x95612a809281b7 0x24a06fc24b01bd 0x35404940d181a2 0x35e06b809281ab)))))) (q (q (q (q (q (w 0x24a06ec0dd0125 0x15d404944638ad2 0x12b62b9809288d7 0x24a0c6c18d0125) (w 0x8fc049423d847a 0x63e0c78092847f 0x65a0cac1950125 0x92c0cc41978496)) (q (w 0x12be47580928333 0x24a25aca270125 0x262404944c59366 0x1386563809289ab) (w 0x24a27cca430125 0x2a1404944fb8e4a 0x145e55780928a1b 0x24a28fcab30125))) (q (q (w 0x2c0c049452f95d6 0x15a659e80928aaf 0x24a2b9cb550125 0x2b2c049457591ce) (w 0x16465e380928b0f 0x24a2cbcb7d0125 0x2e2c04945a18c0a 0x16ee43f80928b6f)) (q (w 0x24a300cb890125 0x2af40494605993a 0x182e3a980928c13 0x24a309cb4f0125) (w 0x349404946179a82 0x6e60dc80928c33 0x2295c52b0125 0x3fc04940018496)))) (q (q (q (w 0xfce12583f281ff 0x17f209bc1370125 0x26dc04945fd8496 0xb9612582e48c8f) (w 0x1be22b7c24b0add 0x27ec049465b8496 0x12e625c80928cbf 0x24a342c9d10125)) (q (w 0x92c019448d891a 0x1a1e38180928067 0x24a358c24b0fc1 0x92c47046b3904a) (w 0x4612580108dcf 0x24a016c24b0059 0x1e7404940e381c6 0x3ce07980928deb))) (q (q (w 0x223a12ec25d0125 0x2124049424b8496 0x1c0e48380928df3 0x24a0c9c1930125) (w 0x10442240938d1e 0x12144bb468f909a 0x120c27983148e17 0x42c08286f2862b)) (q (w 0x67c1058952820b 0x222c2e580448217 0x172e4ef8c20808b 0x126a02fc3af00bd) (w 0xec1f881e983d2 0x1a1441a819501ba 0x10242ad8c1c832b 0xddc3c743af8672))))) (q (q (q (q (w 0x159c53c449b882e 0xcec5d08aba8acf 0x34c23c83068de7 0xd7238ac11319ba) (w 0x44c66e80d308f2 0x93c487856e8e4b 0x1bcc39284b9089e 0x23e41db831707a6)) (q (w 0x1b7c2b38834849f 0x238c4fb8018862f 0xc5a052c24f014a 0x285a18bcc530b6e) (w 0xc5c06f865b1812 0xd3a052c3d3014a 0x1c541828abb0242 0x337412783d308ee))) (q (q (w 0x294089847901a6 0xc7c1c18834814b 0xf4c052847707da 0x2a420e4121849e) (w 0x48400c844718de 0x2941f7854d0b46 0x62052c3d3049e 0x294212841f01ee)) (q (w 0xd2c65f89b08153 0x255c40740f787d2 0xfc418f883a8243 0x288c225893501ee) (w 0xf4c1a0800500be 0x2a40528425083e 0x3dc4728360849f 0x1e84199893507a6)))) (q (q (q (w 0xefc05480a518a6 0x3de225824f0ace 0xd9c00783071335 0x93c1df80f7002a) (w 0x29420f84250152 0x10842148a22814b 0x28dc0408aa08153 0x1b4c36587b311e6)) (q (w 0x23a437f87050746 0x12ec24f8aa712ea 0x3de42584d10b0a 0x2132127c5dd0565) (w 0x9c68140938126 0x134441684c30526 0x165422b85bc8567 0xbe030802e862f))) (q (q (w 0x28321b3c46916b1 0x18944c843838b9a 0xd9c23a43b7815e 0x16b44b5862b0262) (w 0x25240f78ae7087e 0x187430d862f116e 0x2164608829b0516 0x269c36280af1036)) (q (w 0x1dbc0ae83b70e32 0x2bc3b7814f056e 0xa5c3b741ef856e 0xede0c7849686cf) (w 0x1ed210ec5d50439 0x217a0fdc85f03f6 0xfa640183670f06 0x323a1bac375064d))))))) (q (q (q (q (q (q (w 0x21640e5441d8d9a 0x214c02088571036 0x21742e9886303f6 0x15fc42f83e90bce) (w 0x7ee42f8a9b10aa 0x2182214c57f10bd 0x217c3c881fb049e 0x9620fdc7b507d2)) (q (w 0x2ee442f424f8482 0x5b426043e99006 0x1e7c03b878a888f 0xe54310446998ea) (w 0x15c4249834f06f2 0x1dc1ea855b063a 0x1de2348c750f3e 0x109463d8afb0009))) (q (q (w 0x1ac5db831d1356 0x1dc37d8c750dbe 0xe5448444698ae2 0x1bec63a86df08d2) (w 0x1dc5db83770ae2 0x31d436f806b069e 0xc7403b85710df6 0x31d436f806b06a6)) (q (w 0x1dc2b886fb063a 0xd3c04085fc872b 0x1e7c18388350616 0x1bec18e84f918ea) (w 0x15f2234c57100ee 0xa5c40844778ae2 0x1dec3e085010927 0x1ac1a7805508ee)))) (q (q (q (w 0xc7403b84f908d2 0x13740c2406b872a 0x285a03bc431049a 0xec403b84231536) (w 0xc741a48377077e 0x31241b48076830b 0x14ea126cc65063a 0xac04143778bd6)) (q (w 0x11f4016816f1842 0x1ac18e838106ee 0xb62f5878d077e 0x285a041c1bd032d) (w 0x15c4052824d0afa 0x33140418538814b 0x2d8c01a839d0ebe 0xcc426e86bd0002))) (q (q (w 0x61418e8a1706d2 0x29442f806b0eae 0x2d940168138806b 0x30ac68583431136) (w 0x2940c2831d006a 0x13742ec8534805b 0xd1c1ce856716ca 0xb4020875f0686)) (q (w 0xb618e8185014a 0x1b4567878d0861 0x3084198824b0ab6 0xb400480110dce) (w 0x46035831d0ae2 0x156c1eb84ed01bd 0x15c400883eb07da 0xcda008c06b063a))))) (q (q (q (q (w 0x1da016c0150762 0xc241a484b9077e 0x1e7c183835d06c2 0xd618e80110d0a) (w 0xb601683b90f91 0x1de295855b0ae9 0x1dc18e802d0069 0x14cc0e2402d8022)) (q (w 0x13c02a87c1076e 0x1dc1b287c90afa 0x4401686850f3e 0x51201ac571063a) (w 0x2e543db404f8296 0x1cec027811f0c4a 0x1b402580490746 0x1ac01a834f00b2))) (q (q (w 0x105c61080af1356 0x1f241ea84b90836 0x1e7c03b802d06ca 0x4618e80110d0a) (w 0x339c3ed89c5012d 0x237445a843d01de 0x1f040368616805b 0x1d5c4ac8810806b)) (q (w 0xd441a404980d6 0x13b4035879f01be 0xfac1f6855b07ae 0xd6024831d0ae2) (w 0x8a4610803303d1 0xa40ca80310136 0xc742b8800900e6 0x12417186110296)))) (q (q (q (w 0x23c00889ab00be 0x1cc4436803502fa 0x1ac3ab877b029a 0x1b7c5348c568053) (w 0x23c014808900ce 0xd4212817d0e02 0x17c3bd814d0e62 0x1d5c008886d1356)) (q (w 0x24ea014c14b00d6 0xa2018c8b511ba 0xa6035875703a2 0x1ac3ab80cd1851) (w 0x18943628011112a 0x2f402c8029023e 0xce03587570ef6 0x1e40c7825d1945))) (q (q (w 0xce01985710f82 0x172a01ac02b1945 0x15c401a83231792 0xcc4368011063a) (w 0x126152889a806b 0x1a143bd83d705fa 0xcc436831d006a 0x26a452687f68067)) (q (w 0xfb41f580af078e 0x19f436288f6806b 0x14c02a80348097 0x217c014831d0ae2) (w 0xca4035875717f2 0x33041eb86b2806b 0x1e7c01a86010b76 0x131a01ac011063a)))))) (q (q (q (q (q (w 0xc741db81b906f2 0xc741a687c10022 0x131a01ac0350066 0x1f041db81b906fe) (w 0xcc008831d006a 0x10f42798c38806b 0x26ac02f8352809f 0xcc008831d10da)) (q (w 0x19e50b803480a7 0x2292039c333069d 0x292a03bc0530052 0xa5c40882290596) (w 0x47c3fb805d0e62 0x1f0406080770f0a 0xa401a87570ef6 0x1894025405d80d6))) (q (q (w 0x124a025c6430c46 0x10f421a803513e2 0x1dec033805300ba 0xccc2b789a480bb) (w 0x217c6488bf90d7a 0x1ac18e801d00ba 0x17603380350066 0xc745fc80730d79)) (q (w 0x1fda039c0670066 0x1ce451988110096 0x100c21e889d0b1e 0x22244198329073a) (w 0xcc39f404b817a 0x1af43bd8c030096 0x217c000888111aa 0xd4029806700e6)))) (q (q (q (w 0x225403587570052 0xe8c271404b8022 0xa43bd80bd0096 0x1ac3ab803500a6) (w 0x1de35780348097 0x1fdc1a285b91139 0x19c01a80290f0a 0x1cc42f806b0eae)) (q (w 0x1dc35c861b00a6 0xdcc09e40838ef6 0x18cc37486910a52 0x1b1435f8b211142) (w 0xa0c51d8541050a 0x13cc2208a7308de 0x18a41a2889d087a 0x1c2fd87f70ce6))) (q (q (w 0x3a4077886b093a 0xb8c444883301da 0x10f42798030800f 0x22447a889c8113) (w 0x1dec05e80070096 0x14c02e80290ae2 0x44408011112a 0x1ac3ab8067006a)) (q (w 0x237445a807310be 0x1e01a86af0106 0x116c36883f311ad 0xf12025c5cd08ca) (w 0xd343e083971162 0x150415783fd0652 0xd7c2798a731996 0x225442f8467113a))))) (q (q (q (q (w 0x17646e88b5086a 0x18943c2804b0fed 0x1743bd846f0d8a 0xcc014831d00ee) (w 0x4440801100a6 0x1ac3ab8067006a 0x1c21a807310be 0xce35c846e8003)) (q (w 0x14c00384350002 0x11343e040018052 0xa64e087c0800f 0x29cc29f86d304f9) (w 0x16cc064810f055e 0xd63da85ab09e6 0x12e10781dd0a4d 0x1022029ca9b0f81))) (q (q (w 0xfa02ec40b0286 0xba01fc3e706d6 0x289412d4067819e 0x150464b87ce80e7) (w 0x2f5c226407789e6 0x26d40eb896a8107 0x1c744158439087e 0x1b4c46e80350dd2)) (q (w 0x1b1435c86bf0cfe 0x12ec24187af0f7a 0xd627980530f72 0x14c3dc84bb07c1) (w 0x1b2401a408f8f7e 0x2fc28840358d76 0x18400340978792 0x1baa003c0290f66)))) (q (q (q (w 0x18ec2b18b9f17e6 0x1ed423080410b8e 0x186014844d000e 0x1cec17a81631785) (w 0xa5c27987ff129e 0xa43e281570192 0x1eec14087ad0f6e 0x268204dc7610082)) (q (w 0x148415680a59246 0x1ebc3de873b050e 0x14c3dc8483000e 0x55c01487b3011e) (w 0x1eac3b082810f5a 0x26c21f80410f76 0x1843e287b70f7e 0x35c12c40c982f2))) (q (q (w 0x1742af83db0612 0x10d458b80c90d06 0x1e0403082970136 0x1eb400387b50f7e) (w 0x158c2cd87610502 0x1c7a02ec179089a 0x40c03e843508e2 0x113450487c5006a)) (q (w 0x1eb43b081570f6a 0x1c02087bb0502 0x1b5421f80a480c3 0xa1c1c9846f055a) (w 0x13cc01a80610e76 0x1ebc3de8a090f8a 0x1eec24180070f6a 0x1efc02987b90082)))))))) (q (q (q (q (q (q (q (w 0xa43d9844d011e 0x1eb40bc87b702ae 0x20c02e87610502 0xa62108090800f) (w 0x1f0201ac05f0b85 0x25c401a4007800e 0x233a01ac5e3027e 0x11fa01ac035186e)) (q (w 0x178c170805f02da 0x109c2bd856d084e 0x85c0034035806a 0x17653b8b0a80a7) (w 0x250a030c41d0d45 0x62c00340838202 0x12941058046811f 0x18640034047894e))) (q (q (w 0x26e0d780068123 0x32607380eb0be9 0x33e1d5815508e9 0x1a06fc339118d) (w 0xd8c216407b80f6 0xbac548410186b6 0x4e64af85ae8207 0x1fb412f84050209)) (q (w 0x97a082c2af056e 0x61c69485871252 0x1e443f684c5080a 0x16cc5a489fe8287) (w 0x1ba438c89b50096 0x9a425d86670cd6 0x7ac0c7823110aa 0x7bc07f825504b2)))) (q (q (q (w 0x2174279881b10b2 0x218c082804110ae 0x24442ed88530286 0x1d242b18bd7000e) (w 0x15fc2ee880303f6 0x1b944da896a8097 0xdbc25e86c9041e 0x269c5a4885b097e)) (q (w 0x51625d848309e6 0x56458580650e4d 0xe4a032c67f0dae 0x1c4c38b86d7125e) (w 0x574279881b10b2 0x53642e84bb0906 0x384004802b1561 0x5fc12b82411382))) (q (q (w 0x16bc2a1810b028a 0x13cc40d8859029a 0x1d24130810502ba 0x2174020885703f6) (w 0x1c4c0d480648057 0x9040a282fb0e32 0x9640f5817f031a 0x215401580ff04aa)) (q (w 0x50c02580e51536 0x158c40d8859020a 0x7ec3a4804110ae 0x24444318bd710ba) (w 0x214c2ee8803000e 0x28ea015c57f0bb6 0xd9c401404b99f6 0x1a015c02b12f6))))) (q (q (q (q (w 0x71c0034065831a 0x4164b7825881ff 0x1a085c187000d 0x6c4003406980d2) (w 0x5160c780068287 0x5362a7855d04b1 0x5be068824104b5 0x1a061c9b90185)) (q (w 0x6160fd817d83ee 0x1a0c5c0d1049d 0x6ac003418d837e 0x6561158c4c831f) (w 0x9540bb81870dea 0x1aa40034177800e 0x65e0008878830f 0x6520d5c8890085))) (q (q (w 0x1c17181210df2 0x22420cac11308f2 0x6ac021860500ae 0x5dc06d818505c6) (w 0x181402b887c8087 0xb8c02184bb10f2 0x1c381817701b6 0x10e0ca811308f2)) (q (w 0x146c30280f710a1 0x11e43818843032a 0x10c04980370226 0x2594003817701b6) (w 0x3c2021c1770086 0x20d43d080db0e06 0x22040bb80d101ae 0x1bda049c0070086)))) (q (q (q (w 0x10406b80d11152 0x10e02181770126 0x10a049c057000d 0x3c6464877f054a) (w 0x3c41ef82e300ad 0xf7c0494057800e 0x24042bf409385c6 0x1f8c02b82e30126)) (q (w 0x70c00340579382 0x3c64dd80068127 0x30e1fb87e70185 0x117428785550f95) (w 0x5de13f8b4881ef 0xf4c62481331445 0x10442b41338676 0x1bf40ab801a830b))) (q (q (w 0x694528874a8037 0x6960a58c78832b 0xd841b286470f1d 0x35c068835d0dbe) (w 0x694547811308f2 0x1ca40a98770834b 0x35c092806f0d5a 0x1be07d81a50296)) (q (w 0x1dc40a981270e51 0xda092c1a501f6 0x1a093c2b1053e 0x6c0938153990e) (w 0x1dc409280db01a2 0x49603781a5047a 0x34435680630035 0x1a00dc06f034a)))))) (q (q (q (q (q (w 0x57c0ab82610e6a 0x54a00dc1250036 0x6b4003406f847a 0x49e08584b4824b) (w 0x6c0ca817912d9 0x54e2c789448037 0x57e22b845d0009 0x1a0a0d2c79f0609)) (q (w 0xe842cf86b70532 0x10436f81d30a6a 0xc1417d85790f12 0x176425986b68357) (w 0xbec2bc87890356 0xd6c36f83b9060a 0x20d4193837d06f6 0x6ae18287a11382))) (q (q (w 0x31412d41a5834a 0x159423c8a1d015e 0x1a542c2830502f6 0x2d140d582f30d6e) (w 0x69441a86df0616 0x5ec61a87a682f7 0x6ac18287a10dbe 0x1b7c5eb883482f7)) (q (w 0xefc02f41a58d6e 0x6ae020888480bf 0x32a0d6c2470589 0xe5c24d40cb8b32) (w 0x6c622e83ae835f 0xba0dcc2d10439 0xa7c0174025804a 0x6fe27e8954837b)))) (q (q (q (w 0xba0e1c4bb0629 0x87c00341c7854a 0x776110800683a7 0x1a0f4c223000d) (w 0x8a400341898312 0x7be115800683d7 0x1a0fbc219000d 0x204003407f80fe)) (q (w 0x1d603a80068103 0x1a036c06d000d 0x6a400341a7834e 0x6460c880068353) (w 0x1a03cc079000d 0x71400341c18382 0x71605f8388800f 0x85e25681450931))) (q (q (w 0xc1c10cc081069d 0x5ee089847902f6 0x14140b083070961 0x586361830b0dbe) (w 0xbec14c85790d2d 0x1e0c0d2c835034a 0x2c7c45c421d906a 0x46c0108252843f)) (q (w 0x624049411b8182 0x9d40c482c88443 0x278c24e42238126 0xc645834229816a) (w 0x125c1908b1d092e 0x268421f85b48457 0x244c4f5812303ea 0x18c445b88dd126e))))) (q (q (q (q (w 0x91e15e80c50c5a 0x27ac0f7819b0319 0x1bbc15e86650497 0x5fc14b8811093a) (w 0x2ddc27f85b4849b 0x93e609837107b2 0x93c353866b0495 0x1640bf824d0e26)) (q (w 0xaf42fd80c5023e 0xa5c408849d0dde 0x2374352824e8497 0x2082126c6570cba) (w 0x225451d883906e2 0x93412986030496 0x17ec24e86ef057a 0x1c64127424b818a))) (q (q (w 0x936331866b1246 0x104441897b1011 0x93c571824a849f 0xa5c12689eb033e) (w 0x192c15e8233054a 0x16d20cfc28f0542 0x19ac46e89eb03ea 0x104c1ec86a70d3a)) (q (w 0x4f4098835706aa 0x189c0628247033e 0xa3c150864b057a 0x21404a846c8263) (w 0x11d2042c61516ee 0x1aec09e808506da 0xf8c35389230c66 0x47c0988541050a)))) (q (q (q (w 0x21631382a1018a 0x15040fa8b770b69 0x27f44f58171061e 0x22dc46e82531826) (w 0x187430d86591246 0x192c31c82bd010a 0x3ac11982250192 0xa8414780c501ce)) (q (w 0x15e45eb8812810b 0x26345da40958242 0x212063c233018e 0x1b145a1408582a2) (w 0xa844f9854111ba 0x25cc187861b0c4a 0x21441e8951117a 0x3260a880bf018e))) (q (q (w 0x1043a780571011 0x7a40fb81d48263 0x1c5c36d851c827b 0x67e040835082e3) (w 0x6320fac09b1545 0x44413d42478312 0x2e5c10e4111824a 0x121428983990c6a)) (q (w 0x872125c3391926 0x14e207ac0f901ea 0x50c25b424d827a 0x301c2b7424f867a) (w 0x237403b86f084a7 0x90c11140778da6 0x74c029819903aa 0x88e04d80070126))))))) (q (q (q (q (q (w 0x23744c38b470b51 0x97e0728c5c84bb 0x9a606b806504a9 0x9f607f8aab0125) (w 0x9f20f4c1e901fd 0x1d7c627803901f6 0x20402083f70012 0x27044b08b9281f7)) (q (w 0x2040208a9b024a 0x2044e08b928503 0xa0413e80551536 0xa0604080410126) (w 0x1c0ef81990f05 0x2e4c4e7834300aa 0x270414080810082 0x21b41fb80fb1536))) (q (q (w 0x10041c683fe81f7 0xfdc4e082b08333 0xb340f782f083bf 0x54e4b781528503) (w 0x3c2141c81f1719 0x93a142c06d024a 0x42c07f42878a0a 0x1360d4804d03aa)) (q (w 0xed2156c18f0a11 0x62c34b42b18896 0x13a4179418b84d2 0x54007821c858b) (w 0x73c229800f8032 0x11ec20f805e802b 0x23c24a401988fa 0x3fa0e7c56b09d6)))) (q (q (q (w 0x49a0f1c1e303ce 0x3ec429412792de 0xb262af825a83cf 0x5c00680130439) (w 0x4e08581e8801b 0x1254186855d00e5 0x104200bc4ad092e 0xcec0868ac90592)) (q (w 0x24c02a827c80e7 0x7ac03f80fe80ab 0x7a65738bb2821b 0x3a164c1511625) (w 0x79c3a542d188b6 0x86419080c283cf 0x26140a183390102 0xb860c8870a8433))) (q (q (w 0x2740d8898b0009 0xc22002c3390102 0x2ad439083db00a2 0x37e53a833901be) (w 0x1a34061809d103d 0x141462d82870102 0x30e5a0855b0672 0x141c2ae83830999)) (q (w 0x26c0fa8ad119fe 0x3a0d8c5cd059a 0x14142ea831701ee 0x54c18b800e81ef) (w 0x95a0a9c50b0b92 0x26c68a42eb847e 0x7541ee816085eb 0x137c38582ad183a))))) (q (w 0x12140c98145095a 0x7d20b0c2870b56 0x29b407b4193847a 0x3de0f785d50a0a) (w 0x73416e888713f1 0x39b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644874453),(1,1918659562391637983241),(2,1148549861878718617),(3,11812520072),(5,127008694263955),(6,163),(7,14631420108),(8,16175112405),(9,132502762094644),(10,9445746398265291145376),(11,12544848945539642466356),(12,1153045214564884640),(13,100609676443681),(15,1261025489527685125),(18,38387564191842029173121079),(20,9335065932723051700289),(21,139104932773974),(22,124826276785102180816461828),(23,8322211925),(24,15237582622516214161430),(25,226505905651744),(26,16980385985),(27,16912449588),(31,6896712543703238288210665618481172),(32,2040039),(33,12953264180),(34,9408979020254428274903),(35,3991987216445864941503620972687679548872335404),(36,138555108532253),(37,2292174757820739162940201278808110),(38,6862981520774464069684),(39,38388006967746292936794144),(40,1040451373978804359),(41,12953460911),(42,1035937327917334664),(43,16711688345),(46,38387896287281850947977286),(47,15101280465),(48,12581147889262788116516),(49,10268844167),(50,11074052148),(51,38386973832974677137874972),(52,10268778631),(53,15369674905),(54,1122439),(55,118209782014004),(56,58488181990140950046975194948603789316),(57,604181842487308991056233685044),(58,10268778629),(59,8377167518912928885890822242582578),(60,1122437),(61,10268844169),(62,12282175633),(63,1187977),(64,1253513),(65,122060220342407),(66,172881056634385090884906225984717472325636),(68,124826276857168573766492182),(71,15369347237),(72,15369429044),(73,11141415048),(74,136897520074816),(75,3210116310531607601177),(77,15503646887),(78,140202431144134),(81,623995532539928878130448728211),(82,8458458083185007224679361182638100),(84,9335065932723656384674),(86,118210050556051),(90,14942245541958624911366),(91,124807321936022),(92,38388006967742993730805780),(93,14942159953224739758086),(97,1148550411634532505),(99,30528513139489035794980869),(100,172881056715544447115117537700392363859993),(101,120960977658043),(102,1585329197751148561),(103,1585329197751181329),(104,84122639949876),(106,117107988783156),(107,84122639835188),(109,117108257234996),(110,117107988668468),(111,1148544913673740450),(113,116009483796532),(120,132504104517768),(121,1080982118807576628),(122,10268893316),(123,1148550411634532545),(125,123155570753623),(127,11812503688),(128,123160135106767),(129,38387453493361539004235796),(130,139100167503924),(133,11611185204),(134,12953354385),(136,118210252169351),(138,42540184401239151077975702679794917401),(141,93097618525725993520513029),(144,16107044928),(145,762659319474357768217977626628),(146,12282290311),(147,139100503253044),(152,136896043286552),(153,9335052418626105172130),(154,1010265461698437987236072407072),(155,77380587593326032367927348),(156,314473646385444452012183388222),(157,123709958094993),(158,132503634845858),(159,1153060607929049303),(160,1144051210657726656),(161,15503515783),(162,15369281588),(163,9408771827179080302737),(166,15234924596),(167,19647332181191590783664148),(169,9408979020804720877620),(172,96718751551107551914565649),(175,1148549861341847756),(176,9408924972111029878836),(183,1098968479300739124),(184,129359748680723983330164806),(185,136342998818837),(186,136904297685045),(187,210015244632123),(188,2040033),(189,84122438516868),(190,14429986969),(192,257522056684557133011377881093),(193,1315079681447600132),(194,136903559790678),(195,10738671764),(196,11611185285),(197,9002875883220348960820),(198,96768164659336),(199,15503581351),(200,15369281669),(201,1148544911525994548),(202,123155503390753),(203,16644743268),(204,1540278906820091926),(207,13960265881),(208,9408979020803176939572),(209,126452226637877),(210,80273342496821),(211,12282355879),(212,11745419399),(213,1157562001888428096),(214,139101174456467),(215,136354408931537),(216,9408979015304142577826),(217,1040457420286337199),(218,1040455773166428295),(219,314474553079777631738218061849),(220,140203907358895),(221,1035927981531652230),(222,47834460594205),(223,38387896246749454301323311),(224,11812520100),(225,886463600268612827217258004558),(226,7140250064340820585500926894383129),(227,47834460495901),(229,2576175538829649066693219771400258),(230,77078245372369198998896790),(231,139103590695085),(232,136345951674393),(233,12953460909),(234,102266259734690),(235,911231467481445198121057140781),(238,11879686289),(239,1139547609955565655),(240,4685909891719199383577),(241,15906218120),(243,123159664394264),(244,3456759802610970303133274002117163114507214852),(245,12953460881),(246,1080987615895814196),(247,16174817457),(248,3210116290738384977937),(249,138555176960124),(251,16174686383),(253,14362550358),(254,9372026980363782176934),(255,1035932929870848134),(257,136904297676853),(258,3579060210200169848857),(259,77380661375799826956157078),(265,15089724909611687182352),(267,125909249589300),(268,127008962699417),(269,869299194170720401),(270,9798992004),(271,7748194942241286634869824764084240),(272,95118896988293),(273,69823878667337790664015925),(274,14647012062339038109700),(275,1139543212245393570),(276,122416283404793580322078724),(277,9150648035980508545188),(278,14899929235),(282,9445881516149313994914),(283,47834460594229),(284,4685968444562810036279),(286,12282388532),(287,12550823988),(288,12013690932),(291,792728653314195589),(292,837769598262722613),(293,9372026980363983839378),(294,8892402629995650302114),(295,15973802119),(296,1000352269977598010409147957277),(297,604181237950603193650416623669),(298,11007066164),(299,134152365310004),(300,134152365178932),(301,1098976176620339252),(302,1022603457747123634779745738814),(303,11437661439067005837362),(305,124826092322162295106363431),(306,1022571721747150195295640870967),(307,14094708658021262041135),(308,10268745780),(312,3837386685925652897799),(313,8191322751510859112615),(318,1035927980860309638),(320,1153061708514205879),(321,1085487370722148485),(322,132504104657031),(324,111225344855152483302383633),(330,38386973832963681350492182),(340,32038895664266476729499676),(342,132506655146159),(344,9445818456959310553295),(345,69288544861295685584007325708196347933),(348,14093884491596093177907),(352,4649056923323908603948),(353,1585320400517603353),(354,1153060609002872996),(356,12987016787980898770969),(359,106115691282594),(360,140202699505868),(361,140754602696880),(363,1148522920622260386),(364,140200551743650),(368,134155922612357),(370,1139537709519003701),(371,1153061709118103647),(373,134152969289780),(374,136904230862944),(377,1139543212245663908),(378,140203236188338),(379,508960088569397265),(380,633883636688441236072824627301),(383,314470925711982435748956061728),(384,38387453493357688700248089),(385,1491011),(388,950348591616016516),(393,9372081033455855206592),(397,275381894428727563850984708452245631397117784807104556),(402,21103766337811040899765554716277588012),(407,32040297760945562395926534),(410,15237582624166085697606),(415,4612172460519565484064),(416,1966243),(428,15053020595190753755202),(442,5152328795948107138985327016132740),(453,13208337187768711651407),(455,2251609936497299083896645445173292),(456,134152365056052),(461,118211594543254),(463,122060220711059),(473,932341890627543176),(477,1031437027898433672),(478,1139543211977195725),(480,8276163990502839726534314276036674),(498,11843201538727830822919),(500,132505513148480),(506,1396149973036736534),(513,3579091736498079531030),(522,58035006949893827085934615),(524,9003029042996780089491),(532,17181622358),(535,138553499295956),(537,37783433354953239218593817),(546,20937633108370245921905885530626293826),(547,132506252222626),(548,138555177050236),(554,140204377383105),(561,16712114228),(562,1148557007093506231),(565,16443416628),(569,15237402456538739040278),(576,125907370049669),(579,15436906723),(580,14020088513049937092677),(581,136905372770529),(582,14295392308),(584,7221231096757792477544315527307269),(587,129757741613220),(590,1823994134176776196),(597,31243054494587687110318993799893260657014773850134),(598,16443547700),(599,16442687540),(602,134152700854324),(606,34156213174254881670037540),(609,15385147569556574478404),(610,136901479923764),(612,38387453493357689371549721),(613,9482775006496293314710),(618,134152700723252),(619,1135044001738006581),(624,1148524020133707828),(625,3579028655863706599444),(631,1135039063399170220),(634,108203030288100962167349295),(637,1153060604707446836),(641,17114521735),(646,9150684039484464480308),(650,1080995317645107374),(651,15235055668),(652,1144045712428294318),(655,124805576818740),(657,2576145827361974932342054689685536),(658,132506520756388),(661,125909249073204),(662,140204377366732),(663,1117010918040322100),(667,16644022337),(670,9445872508951535943856),(675,140204713058533),(677,38388006967746293205090369),(683,9408979024651468054580),(692,134698496589876),(697,1148557009375043636),(698,117112082309172),(700,16711688304),(704,16980582625),(708,59488125375526724659727937540952178758),(710,1035927981531652233),(712,87971198967860),(715,140202162446388),(720,959351393092788276),(722,1153060609002799277),(726,1819512527936405533),(728,34156213156237184156049425),(731,118211795263540),(735,633902378359568160581247049918),(744,1148554810285105367),(762,1751936540138848260),(763,10738671751),(764,1769950938648330244),(765,1787965337157812228),(767,1751958533056086060),(771,106115154362503),(772,76473819180403598176731188),(773,77077913330979720786182196),(774,3547445),(775,2793793),(777,1148557009375428660),(783,3449113),(785,3514649),(786,3547417),(795,262474421489161483201370275844),(798,3252517),(799,3350821),(800,9408979014205570556066),(801,84628386433217747979804692),(802,1022593785491953435013056020567),(804,487302628465918862921509093492559708536876),(805,1783483730447679532),(806,14794766178158820032578),(807,1819512527466643500),(808,123709823836305),(810,1720444884026351671),(812,3416373),(815,120960574447668),(816,314474553079800153585719427120),(821,3547447),(822,16845537332),(826,1711436585461653587),(831,3547457),(832,3252551),(835,1148524020133584948),(836,14942340130748496445506),(837,32039670540121858879045636),(839,14227914836),(841,1540298698364862486),(845,864775251229179968),(847,13577600837514064396368),(848,136349710737540),(850,3514709),(853,16644022325),(854,79171347292193),(855,16644571189),(856,9297843628468399939605),(858,138552828133500),(862,1139547059999383758),(864,3579028674008131698720),(868,3416421),(869,3449189),(871,37782769240641937435402317),(872,1139542661952872654),(873,3383655),(875,3449191),(876,13245334262553636167702),(879,131951194325124),(880,435580207154399965940830382033066233430045),(884,3481969),(886,202866405654608),(888,1860053722890649650),(902,5152261935697389953410177455005721),(903,136902083248192),(910,886461786031288140784654999584),(919,108505778346419773397311553),(926,3925366735148544090211014647609288722236047389),(929,9372026980363983839438),(938,29319919505397767626555414),(945,1153061709319626945),(949,9335065928322052685958),(961,2039860),(962,84628017354219986402648089),(963,16911966261),(970,38388006895679900456771609),(971,17046683732),(972,15089733919008555704326),(977,262463238002808170769694236678),(1000,1026942225304125638),(1001,959381083127873669),(1003,118209782268051),(1004,38387564223370526038982704),(1006,9187478468785342161058),(1007,4685909891720541372436),(1012,106113677393944),(1030,1139531666433941652),(1036,21103786620222760761853058180589027350),(1038,140204712927445),(1041,37783433354946641343520793),(1043,12885925941),(1046,15385147566807795408932),(1047,12618036868861837647879),(1048,1540282755445891091),(1052,3579051200253008257049),(1083,14093884498193834369118),(1097,140200685994144),(1099,1135039055009423413),(1100,1139528367697559616),(1104,12618036870511105556559),(1105,16643530805),(1106,154487894032416),(1109,1540282755446382614),(1110,1878069770868924493),(1111,1148524020670759074),(1113,141304224686144),(1114,3383639),(1115,3383607),(1117,18740379584583234373206036),(1119,3416445),(1121,16711950460),(1122,37783433323428041827393568),(1124,17114800321),(1125,14093884496544566927422),(1126,13154451537),(1127,139104865665236),(1128,13023973324872827199510),(1130,34155954870289456265691158),(1132,186922815889428),(1133,140202162667673),(1134,3383679),(1144,106113140965512),(1145,13208364209916567396422),(1149,136350247157824),(1150,2072825),(1151,1157565308677881920),(1153,105561505398837),(1154,1153061709319930076),(1157,4686022494356415168544),(1158,314473646385412920766806753312),(1160,17114833145),(1162,16712081633),(1163,1026937272400904263),(1164,689133215487361088),(1165,141295700901952),(1166,106115690905654),(1167,17181360182),(1168,132505447014536),(1169,3416405),(1170,2892117),(1171,1080982120351064196),(1173,4543569273104202437356101883805721),(1175,3514721),(1176,107),(1177,127008023134358),(1178,134705074331846),(1182,139102516822221),(1184,1720444885033402430),(1188,15237582613718174720022),(1189,138555108630581),(1190,38386973832963681350451225),(1195,16107708528),(1198,11363577185613537116185),(1202,1116976830227316788),(1203,140754468831411),(1204,16980549716),(1205,262470492037476332793191841836),(1206,136349642924065),(1207,16980549684),(1208,132506252402881),(1209,3136315805293932101652),(1210,1711437685778686053),(1211,1099004218327728261),(1212,968383332164452484),(1213,16980582593),(1214,100617260548159),(1216,633893309312483261971052683365),(1217,104465886789779),(1219,14093884491596093440062),(1221,13758939272),(1224,10330469431197724491796),(1225,14430126215),(1226,1589817399853654021),(1227,4686036006804967432272),(1228,2150175607069896720337864199553028),(1231,4685909891720541290516),(1233,1031448024155627655),(1239,38388006967746293205024816),(1242,111225344864159682825822285),(1246,1860016886029533206),(1247,37783433336941040001228877),(1248,2040021),(1251,1121512867729408024),(1252,9482747966750613733440),(1253,116556621840437),(1257,138555176222816),(1259,1153061709319880926),(1260,3137847),(1262,208923115102330),(1264,140750441693329),(1267,1153045213960839328),(1268,11806488200064608370720),(1273,2576128490155799620174094440783916),(1274,3514711),(1276,77078245444448234050519202),(1281,1711436586065731685),(1282,4685909891720541683732),(1283,1531271707766464537),(1287,9224471039422963835027),(1288,8855446084306689687696),(1291,16913465397),(1292,17181909221),(1293,187475122143340),(1294,604183958513105492054295355412),(1295,186925231808532),(1297,981902929958592674),(1300,314470925933374897526504087590),(1304,1855551773201834004),(1305,1148555359906676919),(1306,123153691705409),(1307,13134644792563942072388),(1308,34156139369260888378179616),(1309,123314603042287727034376258),(1311,3579091736499086163988),(1314,105559626096665),(1315,1720444882952634419),(1321,1585320401456832537),(1337,14093884496544566927454),(1338,127008694296791),(1343,1117010917370028164),(1352,3579091735399373209620),(1353,4169450606599229415441),(1357,2040037),(1363,8855473099851636269140),(1366,9003042556540749947013),(1375,13208364209916567396390),(1378,100617260679231),(1386,138550679445558),(1387,138553900974145),(1388,140200014921881),(1391,88520953921552),(1392,4686035998008270110752),(1393,572010485097414688),(1394,1396163717401862163),(1395,1396149973036507155),(1396,118210453495986),(1399,38386973864499874327953428),(1403,140204712845505),(1407,140202162667727),(1408,9445881522749135560910),(1410,136354408882380),(1413,13208440776058035019846),(1416,1148557008100139198),(1417,1585329197751574560),(1419,14899929223),(1420,4686036004055785652256),(1421,25502392427),(1422,136353871487108),(1430,841831266974903526344485814276),(1433,1135029716073300092),(1435,421971072473048146018337963683278921867286),(1439,130857387704535),(1445,76171329655755785862004884),(1453,1117010918779699332),(1454,1950076232515371016),(1456,127008023117960),(1457,136355616866513),(1462,11363649242107861958661),(1467,119688342092277903713206338),(1468,38386973864499874327928857),(1469,1004420928095387712),(1472,1585320400316006417),(1474,8523395679381877997718),(1480,14430126287),(1483,13960265861),(1486,77380661420845722727334094),(1487,77380661434356521609445582),(1490,122060220588167),(1492,1819512527936462894),(1493,140204444647665),(1495,1531270608053313561),(1497,3456759802610970293228846808983953707041439748),(1498,1531279404347629573),(1500,16712081601),(1506,127008022913171),(1510,3579091736498884837398),(1515,16980582641),(1516,17114800369),(1521,202866405539872),(1525,14093884496544365289527),(1531,314473646385435442613838397520),(1533,9408965514402811355326),(1534,1026937276561793160),(1536,13134590746619634556964),(1537,436899197472735254),(1539,1098999269653364869),(1541,3579051193653321211926),(1542,1585320400517308441),(1544,10330613566177009647636),(1545,1531270607113789465),(1547,1153054010859307228),(1556,16644120592),(1563,16711950529),(1564,4686036005155297280032),(1565,9482747966750479745108),(1572,139102651064525),(1576,14430101639),(1577,15101255815),(1589,14698602646),(1598,15237433991081979469849),(1610,4686022490505305563183),(1612,115457101809203891151839319),(1616,140204444393665),(1617,136349240860804),(1620,9224471041622993944754),(1622,1144046262788169905),(1630,122060220457095),(1635,2435051291319650533380),(1641,122060220588179),(1643,116551789518869),(1649,14093884498193834369086),(1658,1603338648727339053),(1668,1148522920622260288),(1680,8412399899736201928725),(1684,105015642783906),(1689,1008906931979452512),(1693,869294794445946934),(1700,1139543209829449904),(1704,136351724003460),(1706,136349643087893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc2e2851504e5 0x7362ac81cd04f6 0x7d611d83cd0de1 0x51e0a382d1040d) (w 0x1d32103c2df0ff1 0x39c608423b8086 0x984181849d016a 0x8ee11d8806816b)) (q (w 0x31240af81330811 0x3a139c34107a6 0x17345cf42878846 0x1044055824885a3) (w 0x121c163839d0ac2 0x15b42e68b1113ae 0x341e9858f0c82 0x340e682768157))) (q (q (w 0x64407f41cd821e 0x2ac168424980f2 0x5ee06c817a8157 0xb1e49389830349) (w 0x442168c0811241 0x2ccc0e641118596 0x7363fc889f040e 0x602103c43f05fd)) (q (w 0x4cc5ad41818622 0xf4c6248c07160a 0x21344b4800d05bb 0x220425d819685f7) (w 0x4b656f812c832f 0x249c20380791315 0x57c2be857f0996 0x154457f8b9c82bf)))) (q (q (q (w 0xbf602085770a9a 0x9da0e6c0410399 0x3469481d50486 0x139c28c824c85ff) (w 0xb6c16a8d290772 0xe6c6358277001e 0x43c2a88553081a 0x93600680410afa)) (q (w 0x25da16ac459001d 0xbfa16dc5650322 0x2dc13d81cf034e 0x644556818c816f) (w 0x6d40fe821d0366 0x6ce04d856b090a 0xef409f82b1001d 0x94c1f7413f8bbe))) (q (q (w 0x4e62798138836b 0xb720d9cbc50365 0x328a0e7c00d0ada 0x26c11187d700f2) (w 0x2bdc44e41fd801a 0xf4c0da89328447 0x4620dac84d12d2 0x1b144ca8625010a)) (q (w 0x2141e5897284a7 0x2f40a880c70192 0x2f40a88252810b 0xe8c03f8b60818f) (w 0x31c06684750e62 0x20cc4448223036a 0x21b43bd8151112a 0x3263bd80490eae))))) (q (q (q (q (w 0x1fdc0d881b303f9 0x12400680c90363 0x6b410e40c98ef6 0x23c0c881d50367) (w 0x23404581bb031a 0xe8c0b481eb013e 0x11d443c87311852 0x22240638085019a)) (q (w 0x3413081511066 0x2ecc013895c8117 0xf341508659116e 0x22e0458222811b) (w 0x3fa047c89505f6 0x74c04fc18900f2 0xb1c12181a703aa 0x4441658ae904f6))) (q (q (w 0x6263fb800d021e 0x1dec4368757011e 0x23e3bd80490192 0x1922055c45d0155) (w 0xc6c1fa40c989ea 0x1b74369866b0dc6 0x13cc150828f0192 0x162c486418d8906)) (q (w 0xd2c1d1818d0872 0x103c03c831f01ca 0x45118b5b10f2 0x984055889d08be) (w 0x544419888907ee 0xe1444a81971102 0x1e43e940ab801a 0xe6c2048a7f035e)))) (q (q (q (w 0x10ac05587f71446 0x1dec1e984230da2 0x22c0c440ab801a 0x21b43ab80ab109a) (w 0x22e047877b112a 0x2ae36883d31721 0x16ac042874310f1 0x6c411188331112)) (q (w 0x22c055884d0202 0x23c3ab877b10da 0x22e3bd8049001a 0x28c2047c5831405) (w 0x2e5c5ad40ab937a 0x2c14211813316c6 0x4060068c49039e 0x11d443c83a30a79))) (q (q (w 0x20cc0638151010a 0xaf404640c79112 0x25cc30e861b0576 0x54460581191176) (w 0x2132046c233017a 0x1dec0f78101018e 0x12411182e31166 0x27c0ea40c78ef6)) (q (w 0x91412181a7043a 0x4441658ae904f6 0x1fdc00681ef021e 0x22c3ab886d018e) (w 0x27e03c82468117 0x1112045c08b0d5d 0x2c4c23784750796 0x189449186c507c6)))))) (q (q (q (q (q (w 0xdac34540c78c3a 0xf8c1f38475004e 0x196449186c512ba 0x406062861d0c4a) (w 0x2044088c035142d 0x34457408b8116 0x62600681d48267 0xb5a0c6c00d059d)) (q (w 0x343b541a7801a 0x6c60068308835f 0x288a0d0c00d0341 0x3410d41b5801a) (w 0x75600689f8839f 0x34a20fec00d0c11 0x3409b421b801a 0x88e00682d8826f))) (q (q (w 0x2782121c00d0fb9 0x342234245801a 0x89e0068226848f 0x25e2054c00d0151) (w 0x3411a4253801a 0x4f6006813c846b 0x37a026c00d0099 0x340b040df801a)) (q (w 0x22e451808a801b 0x2042054c0a90fa1 0x1dec14b808b02fa 0x8c44be8a468117) (w 0xec4199819e82c3 0x21cc046877282fb 0x67e3a6884310ea 0x90a118c5d31431)))) (q (q (q (w 0x24f45c88b7b0da2 0xcd4403424387a6 0xca41f182db0d3a 0x102c20783c70ab6) (w 0x1d9a147c0411012 0x1b7c14780e5011a 0x9841818b17045a 0x90c40080c51016)) (q (w 0x2364bd80411012 0x23421a8a450205 0x13cc1218801018a 0x1d0440a8809100a) (w 0x220a046c04112f6 0x1df20d1c0410346 0x270443d884f010a 0x1d6444f888d1536))) (q (q (w 0x210a042c2610606 0x90e42388510396 0x265c1308303033d 0x9f401c83530746) (w 0x102c36f80e500f2 0xe64c98261045a 0x25741f380270245 0x192c3a68d210c7a)) (q (w 0xa8c58d89750522 0x1c443068923117e 0xe421a8a730e32 0x9841818243192a) (w 0x7a201cc58507ee 0x22dc36984f50582 0xa440c081239462 0x12ec24182a309a2))))) (q (q (q (q (w 0x1d6c448887d018a 0xc0c12182330072 0x1bfa01cc3f704c2 0x12ec241897500ee) (w 0x154401c40778b0a 0x68c020857d1536 0xe604689c1010a 0x21c4437807705d9)) (q (w 0x8cc046803910ce 0x2ba43f940398082 0x2ba43fc40778082 0xc0c0e587f0810b) (w 0x2361fb8ae91262 0x2140468ae90ff5 0x15f454d855300ee 0x1fba03bc03911fa))) (q (q (w 0x15f403b855315d2 0xe610180390282 0xb8c18988fd0115 0xe40ba808b0072) (w 0x15e40a040398116 0x4840ba808b0072 0x22a01cc08b0072 0x27242bf40779382)) (q (w 0x66c0ee809e810b 0x39405583c509de 0x125c20584cf06f2 0xc841a983330ab6) (w 0x1e424082db0322 0x1184281822d0dbe 0x286447f89110ba2 0x15fa046c0c50466)))) (q (q (q (w 0x1344091409f91fe 0x202c40384bb0906 0x1b7c2e981ab003a 0x1184281822d05fa) (w 0xa8c13083030b56 0x1d04062808d0522 0x16ac03b8085013e 0x8cc04580391192)) (q (w 0x236488878680ef 0x1da055c2990eb1 0x1de0458039011a 0x13c40cd822103a9) (w 0x1e436988f30952 0x12ec24184d11462 0x201c06283290dbe 0x153449a8ba519a6))) (q (q (w 0x15f40af8a9b010a 0x1d0440487e51382 0x23242d58041013e 0x24442d581cc810b) (w 0xe403b80850532 0x225c40740778116 0xe448888c900ee 0x7d434e40398116)) (q (w 0x98418182290bf6 0x2161ed81b080ef 0x15fc02b81790bdd 0x154446d857d0ac6) (w 0xe604580390afa 0x2360e0858d01fd 0x209a04fc2990ff1 0xe428d80950af2))))))) (q (q (q (q (q (q (w 0x16414141238116 0x103c08f81a5036a 0x31ac0808b17045a 0x3940758435087e) (w 0x1ac415b88bb15de 0x574427889f111a 0x27a080c29917ae 0x2f5c4e08101049a)) (q (w 0xe40918bd709ae 0x2f5c055409f8116 0x27c28d85790e82 0x22c5ec808b0072) (w 0x240c04a409f8072 0x1e1a04ac0570a36 0xe404f809517ae 0x27d445040398116))) (q (q (w 0xcac02e81710a82 0x110c02e408b887a 0x33d202ec5850656 0x3bc4f980890d8e) (w 0x1ae452940958906 0xafc0e486450556 0x261c0bb80950fee 0x19c4337843d09e6)) (q (w 0x22c44488330c9a 0x226c408803510da 0x24bc0e8846e8117 0x21b421e808b0e2e) (w 0x21e444d8811006a 0x217c44d88cf0002 0x1bb44da408b8072 0x7444854095874e)))) (q (q (q (w 0x10f444a84f30b16 0x254045803510da 0x21b421e800110f2 0x65c3ab8811006a) (w 0xb9444084f3119e 0x225401c885f1136 0x109c09d408b913a 0x25621a843d10da)) (q (w 0x22e35588a30115 0x22dc0778233166d 0x2f4321861b0542 0x226c01a877b10da) (w 0x217c40885ab1112 0x22c355809f8072 0x25a448240ab8eae 0x217c44d802f1236))) (q (q (w 0x119435e41018b56 0x1aac408889b0202 0xe404580ab0fee 0x21340e3877a8157) (w 0x2ae01c885f0156 0x2ac080c2e51295 0x12a091c03910be 0x57445d84e3056a)) (q (w 0x1b146638b5c8097 0x28ec26984751526 0x304059879906b2 0x21e4601815d0096) (w 0x233c0cb82710002 0x235444488331136 0x1fdc07781231102 0x1d5c44a80ab02ba))))) (q (q (q (q (w 0x2ac14c803910be 0x217c08088808097 0x2ea2080c0ab0072 0x188c369867d0e3a) (w 0x1a240b981190c36 0x22540cb88891066 0x48e0008879093e 0x48c1d38be31369)) (q (w 0x10d421b8a3309e2 0x226c2c78879032e 0x57446a849f0002 0x48e01c885f112a) (w 0x18dc312860d0235 0x15241e783d10d8a 0x5742018bcd08de 0x20c41448cc68237))) (q (q (w 0x22d4374811d003e 0x1ae435f832d0c4a 0xe9c23787550d8a 0x20cc091811b09a6) (w 0xe442f815d1112 0x21e424f8895032e 0x26d44cc411b8002 0x189436486e30922)) (q (w 0x13c436e86d50da6 0x10d41fd8a330b12 0x3a407680e50906 0x12745d4412385be) (w 0x1b24369871d0922 0x1aec35c867f0c4a 0x2224419846f0d8a 0x127c44a819702ba)))) (q (q (q (w 0x3b400088790906 0x48c01c885f01d2 0x20cc44d858f0236 0x57401c885f1112) (w 0x443c8895032e 0x2132074c299093e 0x12c08080e9046e 0x22c3ab803910be)) (q (w 0x20744a5404b8156 0x12c436808b0156 0xbc14c80aa8097 0xe442f804b109a) (w 0x19645b6802c8097 0x27c30e861b113a 0x8cc05e82a50c86 0xb601c885f0fee))) (q (q (w 0x127433489f5105d 0x2cc151864f1766 0xaf421e82330182 0x1dea045c7950576) (w 0x1d5c0088879005a 0x1fdc102884d0096 0x4601c885f0eae 0x2044008811110d9)) (q (w 0x7bc16582f08023 0x1784024402d9022 0x2044025877b005a 0x463bd82970022) (w 0x23c409780d90d41 0x44408808102ca 0x4601c889b119e 0x42016c1d30311)))))) (q (q (q (q (q (w 0x5ea008c8a30d56 0x126031812f01a6 0x12e1a88cad000d 0x233a031c29f1135) (w 0xd4408409f884e 0x8040a440ab9136 0xce32280328167 0x1ec02440c1887a)) (q (w 0xac15288608093 0x1e5a03dc0110072 0x1e12069c02f087a 0x22430d40d9914a) (w 0x177448f40e98232 0x1fe414b80110fca 0x23f400840d981b2 0x1d6402b831281db))) (q (q (w 0x34c06c801101da 0x12439140d380f6 0x52c2ee87411132 0x1d6402b88128093) (w 0x364024857e81b3 0x34c0a8815702aa 0x7ca024c0110072 0x4401c80d39222)) (q (w 0x25ec42740498092 0x4401789c11002 0xabc05b884281db 0x3a429184bb01ca) (w 0x213c553843d0182 0x27044258851108a 0x2f4008802f0082 0x27044e340b781da)))) (q (q (q (w 0x2de008802f016e 0x2dc4e08911109d 0x1c8a05bc02f0022 0x3644bd874100fa) (w 0x2dc0a8815702aa 0xa9403d80110092 0x154c56c85ee8093 0x3a203dc57d0afe)) (q (w 0x17743bf877d0116 0x3bc3b6857f1942 0x1da40208775040a 0x25ec3be408b8eee) (w 0x2fec0478772816f 0x10d448e82310e12 0x281c51f877f0d4a 0x27043b68cd7009e))) (q (q (w 0x22c05b80410eea 0x27043b6404f8ece 0x13c14c808b805e 0x394096404f8ef2) (w 0x10f427982950b62 0x1d9c06980810efe 0x1ac3b984bb00ae 0xe43b7802f0eda)) (q (w 0x4402087750e6e 0x15c14c876680d7 0x4439b806b80d6 0x22c2cd807a811f) (w 0x1cdc02b808f0eca 0xe43b78011009e 0x21da027c0490ef2 0x10f43be826b13b2))))) (q (q (q (q (w 0x1c3cb85dd0336 0x1fc0f58ca10afe 0x8cc10280ef0eda 0x15c39b80410eea) (w 0xb2c0f582ee80f7 0x56c38d807b0eca 0x15e0a580570e6e 0x1ab403e806b0ec9)) (q (w 0x15c52287670e6e 0x1243b78779009e 0x274a024c0110072 0xe4429804f83be) (w 0x1243b882a50022 0x15e69d82f88093 0x338a035c1fb0e91 0x1ee27988dd04ca))) (q (q (w 0x4203ec69b1231 0x2704008407f82f2 0x12603f80488117 0x872015c02b10c1) (w 0xfa203fc07900da 0xac14c80490072 0x42047c0390022 0x179c38740b78afe)) (q (w 0x2f60248011016e 0x3060088bb90091 0x154c20a82e71155 0x205445a8bab0a9a) (w 0x81408a869d0fca 0xbc024880507c6 0x30404780c50792 0x4448a8011017a)))) (q (q (q (w 0x58437840c18092 0x3943f284a111ba 0x81421e870d0d3a 0x16141f1899f140a) (w 0x179c40a88051012 0x31406085cf0bca 0xe405e802f0792 0x23c02480110082)) (q (w 0x176401c81f2811f 0x2de0088049016e 0x2da00ec01d0439 0x30ea047c08f0532) (w 0x146c045857f1396 0x1d9a045c0110092 0x12428d8579038e 0x23c045803900d6))) (q (q (w 0x22c01782990022 0x4601c808f00d6 0x4f2016c0530059 0x4fa007c00f0196) (w 0x10ac1434039884e 0xd441ed807e8093 0x29d402f844f0812 0x279c00a40538672)) (q (w 0x117c16a40158032 0x560b680148033 0x872005c00b0495 0x6d422f8c51073e) (w 0xfc42118049063e 0x17e2b683d3101a 0x17a045c4a317d5 0x3bc271405f9892)))))))) (q (q (q (q (q (q (q (w 0x145c24a408f82ba 0x64e08000816f 0xbca05ec19b1589 0x30600881450a2e) (w 0x204292800f01fd 0x3e008814502fa 0x1d610e807504f9 0x119c000842f001d)) (q (w 0x3e03580c10eae 0x62204cc0991421 0x24c27d81a905d6 0x306008806901fe) (w 0x5bc06082690439 0x262c04c40c18022 0x24c02a8cbd06a2 0x204079807501fe))) (q (q (w 0x514256816f0432 0x1ac00784670022 0x10c408400f8eae 0x55c570406b8eae) (w 0xbc21e82b700ce 0x88c305825680cf 0x20429280130a5a 0x1d5c0088145095a)) (q (w 0x21343fb8067113a 0x87204cc00f0002 0x4425682e10286 0x12b40f180b6818b) (w 0x51a05bc011028a 0x88c11781630776 0x1d402a80f9016e 0x3fc04981f9018a)))) (q (q (q (w 0x514256816f0102 0x1fdc033889d0022 0xfdc46785f3109a 0x26423382e30002) (w 0x44035800f0eae 0x22fc4ee8016801f 0xc9200bc0111246 0x2fac133821f0752)) (q (w 0x1aec38889e90586 0x10fc00b86790cc6 0xa3414e8ae115c6 0x16140a2815d056e) (w 0x156c11540178022 0x5c44d84dd05e6 0x2224000884d028a 0x4444a81e110be))) (q (q (w 0x22742a38062802f 0x2ca00bc895002e 0x7fc0dd8b1d014e 0x121428f806d00fe) (w 0x3fc0e08249160a 0x5140f78525143a 0x226c000884d095a 0x226c2c28011044e)) (q (w 0x5c4088895044e 0x1f7c42f83030fee 0x44c6aa877b02a2 0x156000884d001e) (w 0x340f781b90119 0x5c4088011028a 0xc0c00787f70ef6 0x3644a8055113a))))) (q (q (q (q (w 0x2c4c609860f0dc1 0x3ac66389950046 0x5744c8811f01ce 0x19f4362873c802f) (w 0x57400b86230c4a 0x5c1d28206802f 0x2b8c3bd8d5505ee 0x44c408815d056e)) (q (w 0x8e4448001109a 0x304c1868517042d 0x1cc406686bb1246 0x4426877b021a) (w 0x102a02ac011028a 0x2142b0406b8abe 0x21600884ad0a56 0x1ac042855b0815))) (q (q (w 0x217c230889b0b1e 0x1ae000884d005e 0x138c03c83211199 0x1aa03cc0e5163a) (w 0x217c230807900e6 0x35540a284ad005e 0x44000884d0226 0x57444e877b053e)) (q (w 0xc0c02a88110046 0x3600687f7001e 0x872007c1b30311 0x2a6c0064023815a) (w 0x1560088782801b 0x95a035c02f0055 0x4412d40738022 0x216008825880f3)))) (q (q (q (w 0x34204cc01104a9 0x4406a40a78022 0x2ce00880d6815b 0x90205bc01101b9) (w 0x440c140c58022 0x34600884628197 0x11aa069c01112dd 0x4425640d58022)) (q (w 0x366008823c81af 0x12ba06ec011047d 0x444b240e78022 0x3b600884b481d3) (w 0x1352079c0110989 0x4427040f98022 0x446008850c8203 0x14ba08ac0110a2d))) (q (q (w 0x44336411b8022 0x4b600885568247 0x15ca097c0110ad1 0x440d0413b8022) (w 0x4fe0088590827b 0x165a0a0c0110721 0x442d041478022 0x52e00885b68293)) (q (w 0x7f20aac0110ae9 0x4430941578022 0x57e00882a882b7 0x197a09bc011026d) (w 0x4424641618022 0x5b6008868682cb 0x38a001c0110005 0x4401b40e38022)))))) (q (q (q (q (q (w 0x36e00880da806f 0x5120b8c0110565 0x4402141458022 0x41600881048087) (w 0x1920a6c0110299 0x4400d40658022 0x42e008810a8037 0x2420b7c01102dd)) (q (w 0x4413440918022 0x49e008812682e7 0x62a009c0110025 0x440f641758022) (w 0x1be008806e82ef 0x64a026c0110099 0x4411d41798022 0x46008815282f7))) (q (q (w 0x35c0b789a300e9 0x2a6c4364075828a 0x5be02a889482a7 0x3d410e80a70251) (w 0x54a094c5f7027e 0x177c162413f801a 0x4fc245889b028a 0x4fc245853682a7)) (q (w 0x25c3bd415382a6 0x91c48a8810812f 0x20420a9c13f02a6 0x22520bec8090082) (w 0x12520a9c1531536 0x4562ce84cf022a 0x4fc03a8a9b0ead 0x16ac0a9851b0016)))) (q (q (q (w 0x97c12e4075827e 0xa20c0c2b7116e 0x824328816b0766 0x5644f48c290e62) (w 0x44c01a881112da 0x248c50f88ca8053 0x355433b867911ba 0xd440882b70052)) (q (w 0x1fa01ac1131136 0x10d4629827d045a 0x22040a2803510ee 0x54c03a8001109a) (w 0x4520acc13f1536 0x16140ac8711117e 0x35c4268881006a 0x2a6c0a281530002))) (q (q (w 0x146c0058075027e 0x2e09f85ab02a6 0x220201ac9d31135 0x5da03ac809186e) (w 0x2a6c42640d78102 0x35c3ab41158002 0x146c09f805501af 0x1ac467413f82a6)) (q (w 0x7c439841598d6a 0x4360a2810d0ef6 0x4340a2c5371021 0x56409f885f01de) (w 0x15408a80010016 0x4560c2885e8017 0x11409fc5370069 0x37c00681530a36))))) (q (q (q (q (w 0x20420b5c00b113a 0x22740b5817788aa 0x217c005800d10da 0x43404b88108017) (w 0x2c43680d701de 0x21340a9851b001a 0x1fda000ca9b0002 0x604880011536)) (q (w 0x1a7435c803f08e9 0x5fc079400b8c36 0x52c58b821c801b 0x19418f803a807f) (w 0x4c0b180f5010e 0x20416881290256 0x6401f403b81b6 0x6602f8c49015a))) (q (q (w 0x6402fc0630ef5 0x21e408885f109a 0x3540b281410439 0x2b405b821c8123) (w 0x2dc032807881e7 0x494048407981aa 0x364093821b04f6 0x2cc1298bfc8123)) (q (w 0x4040812b014e 0x21c3ab80fd07be 0x12744ca8b80814f 0x57414585ad12d6) (w 0x3ac1878c0a81eb 0xa6c14580f512d6 0x187c49781c481eb 0x19e433d867d1246)))) (q (q (q (w 0x194c00b8214821b 0xba413385ff01ea 0x2b9c145829b021a 0x10fc00588b711ba) (w 0x2b8c3bd8d5516f2 0xadc053811302ba 0x1fdc444887910da 0x20440008303010e)) (q (w 0x5e059821c8017 0x9dc10d812700c5 0x364408877b021e 0x3522005c85f0016) (w 0x19404c408783de 0x1b40d480f0814f 0x87405b80a68167 0x50c07840a782ca))) (q (q (w 0x8c0c440b780da 0x5340858065055a 0x12241f340238132 0x382078c923117e) (w 0x156c0a08411020e 0x1ca07ac54f0aba 0x63408584e512ce 0x21e06985e1010e)) (q (w 0x1940a1818f001d 0x3e07f80070216 0x6b4082814101c1 0x386069804301ba) (w 0xfc129898b1609 0x52201fc14b1946 0x2c7401f80ad0146 0xfe1e980d50296))))))) (q (q (q (q (q (q (w 0x894398805b022d 0x192c5da83c300ee 0x189449185390c9e 0x13c42a282bb057a) (w 0x1b1435d84cf09b6 0x2c6461c8a9115c2 0x1614444883314a6 0x16e000815110f2)) (q (w 0x2dc05983750699 0x7bc004806d0676 0x151441140098002 0x8a03bc4d90d9e) (w 0x220419c8b3f01ea 0x25ac4a084fd09e2 0x8e444883313e6 0x1dc15380a38526))) (q (q (w 0x16142d583a30012 0x10fc21c843510f2 0x1dec4268d5500b6 0x10c3ab889503de) (w 0xf459640778002 0xa9c14989230046 0x11d418783110d76 0x21e444480771072)) (q (w 0x10fc21c843502a2 0x1dec4268d5500b6 0x10c3ab889503de 0x67413740238002) (w 0x8942a4896b13e6 0x2cb41498b77054e 0x248c4568bb5175e 0x10e438c87110cd6)))) (q (q (q (w 0x286c6094077887e 0x28a056c30f09b2 0x30341d182a70012 0x16ac01180f10d76) (w 0x16140568077086a 0x16c21f843910f2 0x7bc3bd884d1aaa 0x22240218757112a)) (q (w 0x226c01f80011066 0x24bc066400990da 0x91450187310e12 0x16ac004851b0bda) (w 0x1614021875710f2 0x46c000886d1136 0x292004c00b10be 0x1b1435d84f70c4a))) (q (q (w 0x544444846f0206 0x443c80430eae 0x3e00788808047 0x2ddc61486810386) (w 0x1b4c35d82c9019a 0x2224419869d1246 0x10fc021875710f2 0x164007403f8002)) (q (w 0x189436981170386 0x1d5c43c86c50d72 0x3fa007c0010086 0x73c050818d03ca) (w 0xe8c3988c2902d2 0x1a040078475019a 0x2cb418780eb16ee 0x20cc01f8c13176a))))) (q (q (q (q (w 0x10c3ab81511112 0x8c21f802d10f2 0x3554000885f0236 0x225400c884d01c2) (w 0x10c42f886d010e 0x1543bd800b0012 0x9e409280f28013 0x443c400b81f2)) (q (w 0x213401d8756801f 0x22540a28009005e 0x574468846e8033 0x3bc21e8811056e) (w 0x1a00cc0090032 0x29c2d3806d0a62 0x4940534023826e 0xfdc04888ce805b))) (q (q (w 0x164c011403b8012 0x58403f40238312 0x8e01181f7000e 0x36403c8d510075) (w 0x1fdc00483f7119e 0xfe10d82748077 0x51400c803b1135 0xb4093803e8033)) (q (w 0xfe03387468077 0x225200cc0550031 0x16e00c889b010e 0xe3a033c0430ead) (w 0x242c201827f054e 0x54460188c515c2 0x21e43bd8585087a 0xc0c03380ef1112)))) (q (q (q (w 0x6402d800904c2 0xa14053405b8002 0x6402d89570fee 0x35540a88a3e80b7) (w 0x16c033884d0ef6 0x640218009087a 0x1a8200cc0190af2 0x20409580c100ca)) (q (w 0x1d5c06d802f025e 0x16ac00c851b0be2 0x132201bc009006e 0x574077894d1032) (w 0xadc00c8009087a 0x2134408803700b7 0x226a01bc009005e 0xdc3fb80d90076))) (q (q (w 0x514004802f109a 0xda01dc9c1006f 0x1de2cd85ef0afe 0x1b5c03289171615) (w 0x2040cd87130126 0x16c01f8a29130e 0x210c400843d056e 0x6401b806b0d1e)) (q (w 0x401d800907ee 0x1fac00d8032807f 0x12ec400843d007e 0xdc035868f1086) (w 0xec00483f70032 0x6428d80770002 0x13cc180401b8b56 0x13c418040338ef6)))))) (q (q (q (q (q (w 0x29c0198881049e 0xb430340338ef6 0x1d5c05380330fee 0x6c02180190012) (w 0x10cc3bd402d80aa 0x84a019c00f09a2 0x1bfc1d583c103b2 0x6fc0448bf70cc2)) (q (w 0x25ec42640378976 0x241fb802f0d6a 0x4c201dc02d0036 0x1bfc46e87571932) (w 0x10c171817b12ea 0x10f4019403f8002 0x6c01d803f0b0a 0x21ca019c0090032))) (q (q (w 0x10e0008843036e 0x9442380371089 0x10f413080ef0606 0x9602184d10b0a) (w 0x134421981b70ed9 0x10421e85850086 0xb401d803f0066 0xde00480190036)) (q (w 0x1fcc05c80af01f1 0x9406880370d1e 0xec01f80330082 0x6400d82e3005a) (w 0x13c43640198012 0x9b200dc0190012 0x22dc46e84730116 0xfdc00c81e701de)))) (q (q (q (w 0x132012c2b70012 0x29c042800701ba 0x47410480af00b2 0x3bc06a89e90232) (w 0x201400483f703ce 0x2407d81950032 0x219c012861b0cee 0x161400c88050082)) (q (w 0x35400540258036 0x1e4699800b81b2 0x943f780d90032 0x21b2012c01910da) (w 0x9601285790032 0x2afc67183f904c5 0x1b4c46e807b0062 0x13cc241801b0b0a))) (q (q (w 0x21b402088670976 0x79c077802510ca 0x400483f70032 0xb437f8974805b) (w 0x9400c88650036 0x2f4671402d8002 0x6c36988dd157e 0x10443384bb09e6)) (q (w 0x1fbc06c802510ca 0x400c886d005a 0x1b1c0068c008063 0x219c01687ef0062) (w 0x94268886d0082 0x400c88650036 0xbc51a8804801b 0x64004800d1082))))) (q (q (q (q (w 0x24ac00c886d0af2 0x210401783c90b0a 0x6443281e7001a 0x26000800907ee) (w 0x177c1df80a9182d 0x22006c0010072 0x113c0064019922a 0x55c04d8ca8801b)) (q (w 0x8741ed81090fae 0x36403781270282 0x6ba00dc00101a6 0x3401a402581e6) (w 0x177c214800908ce 0x360048467006a 0x2429b89711021 0x360048915001a))) (q (q (w 0x5bc006801910bd 0x59c06d8186801b 0x59c09487568033 0x8a016c7570012) (w 0x169409b80250352 0x354404840238bbe 0x8c467403180f2 0x119c01a80e7013e)) (q (w 0x3429b83f70012 0x341238810801b 0x3600489150012 0x36403c8d510015) (w 0x8e03388108017 0x3602a800d1129 0x1dca016c0550059 0xde0008033853e)))) (q (q (q (w 0x119c01a80290059 0x602014c00d0012 0xa433b88dd0572 0x2202014c2b7001a) (w 0x24014802d80a6 0x12ec01640298fee 0x21e400680090052 0xd400d85370002)) (q (w 0x15429b800908ce 0x6c015885e8037 0xae00d885e8053 0x83c14683870191) (w 0x152c39789af0272 0x215c27984bb0906 0x1614268802b0082 0x216442a800d0052))) (q (q (w 0x1fb400082b70036 0xa74023402b8036 0x9d415789af051a 0x120c3978abf0336) (w 0xa408a84f30976 0x6c42c8855001a 0x401580d904c2 0x17fc31c80ca8037)) (q (w 0x6c05580088053 0x22015c0091186 0x30dc403402d80a6 0x204201cc00110f2) (w 0xfe00d803b80aa 0xe2c0eb86550191 0x1b4c46e86cb0dd2 0x265c37f87050e0e))))))))) (q (q (q (q (q (q (w 0x13cc61b888912ea 0x6c01c84bb0906 0x1d201cc00d0012 0x30dc3fb8039005a) (w 0xac004801b007e 0xec61b811a805b 0xb4004801b04c2 0xac2f48980805b)) (q (w 0x217c08a800d10aa 0xb4004801b1006 0x9c014401b8002 0x160401984488057) (w 0xb6000800910f2 0x242c080190ead 0x252404a87308033 0x4640a7861b0422))) (q (q (w 0x120c36c84f50f46 0x2224016830309e6 0x25b43bd80ef056e 0x9401e8113001a) (w 0xce004801b0fee 0x50c19e804b049d 0x1b4006851b0b56 0x22040cb80328073)) (q (w 0x642c080250072 0x17e200cc00d0012 0x28dc2478699004e 0x19ac36483ad15ca) (w 0x1c643888211137e 0xadc5f589af0272 0x13442c2800908ce 0xcb424184f300ba)))) (q (q (q (w 0x9600d800d0a96 0x242338019027d 0x2b5c25d80248067 0x340048467006a) (w 0xcc0208ad5004b 0x6601683030032 0x2423388cf027d 0xb600c801b07ee)) (q (w 0x1d92019c8c30011 0xdc01287eb037a 0xb402080330b36 0x6600c83030036) (w 0x119c01a85810155 0xac25e40258012 0xae00684f30fb2 0xabc67181710e21))) (q (q (w 0x23ec015820905de 0x242338293054e 0x6fc26888111112 0x161400688790976) (w 0x43fb8019004a 0x220401c80a68057 0x1dea015c77b0056 0x21341e4802d9046)) (q (w 0x8c43c84d10056 0x6401285850036 0xbe2015c001001a 0xaa019c5e90fd2) (w 0x1a403e40379382 0x119c3a0817502e6 0x4c401980d10012 0x34004846702f6))))) (q (q (q (q (w 0x12f2019c001004a 0x208c0af81d903b6 0xf2427981bf0472 0x5f426884bb0906) (w 0x6c403880b1002 0x30dc000800d0b0a 0xce01280090066 0x1fc43f985e900ad)) (q (w 0x10401b80330fca 0x2423380250056 0x660008019001a 0xc2012c32f08e5) (w 0x119c01a801901b2 0x6c017884d0012 0x2e00580188057 0x146c004802d01ad))) (q (q (w 0x3401584d10b0a 0x2c42683c910f2 0x2602a80010036 0x1a8403280e302a9) (w 0xf7c07480810256 0x8b400b400b8eae 0x3f404180810256 0x1d5c0ac889d08c2)) (q (w 0x36004800b109a 0x4ec11a804902b5 0x4b444d40178b92 0x66004889d10be) (w 0xc445da802100c1 0x264408f80eb016a 0x1dec05f8251018e 0x12ec3fb88890606)))) (q (q (q (w 0x114436815d109a 0x6409e8895093e 0x227444d800f001a 0x1dea00dc00910be) (w 0x114436801b021a 0x34007849f027a 0x217c44d889d1112 0x660048019109a)) (q (w 0xfdc46780171139 0xe9c047401b8012 0x57412886e10176 0x2c4c05880708043) (w 0x187c4978991003e 0x300c010867b0cfa 0x57446a82710ef6 0x12ec07788890606))) (q (q (w 0x1fdc44d801b112a 0x360078019001a 0x2274006881d10d9 0x226c00c83f7119e) (w 0x1062006c5370012 0x8741f78b4b018a 0x3e28180d501e6 0x3cc10e8123141d)) (q (w 0x42c076401981aa 0x640928275034e 0x6606c80d500f2 0x3444e814710bd) (w 0x6f43bd401b8012 0x3444e8019109a 0x2400d849f090e 0x30c440400d8002)))))) (q (q (q (q (q (w 0x1d5c42f889d001a 0x14440401b8012 0x1d5c44e885f001a 0x17a002c0090036) (w 0x3444085050022 0x46004885f113a 0x2e1405a81430039 0xe7c4c880e501d6)) (q (w 0x43412880c708c2 0x37c347886d1aaa 0x2224181833904e6 0x3444087f710f2) (w 0x4444a885f113a 0x14089896d0ef6 0x14dc44d80010012 0xfdc29b8158800b))) (q (q (w 0x34002800b0d1e 0x227400b805e8017 0x22d425540118012 0x1b1435c866b0c4a) (w 0xad463e401781de 0x57423786b9002e 0x1b0410580168037 0x9200ec15d08ea)) (q (w 0xe9c370867707ca 0x5740778c03003a 0x16b200ec01b0876 0xad400b82c90d12) (w 0x300c00d843b003a 0x3bc00688890ef6 0x2c008889502ba 0x4618187f7000a)))) (q (q (q (w 0x2c00880970d1d 0x4600687f7000a 0x22743bd881d00c5 0x46004801110da) (w 0x1a3c3fb80970015 0x16002800d0022 0x2e06c80d500e5 0x36444e82f51101)) (q (w 0x154004800d000a 0x36004889c800b 0x460f785d505a5 0xbc403680130265) (w 0x20442ea81ef014e 0x213400680050242 0x2d2c02880f28027 0x3544998339013a))) (q (q (w 0x121c007401787a6 0xf4c096814b002e 0x3e0008467001a 0x246c44d87631601) (w 0x240028811001a 0x83400181168013 0x1b1451c85f50c4a 0x4d451d803d015e)) (q (w 0x18e431f80a70132 0x9c0bf80cb0052 0x130c4168293054e 0xe2688151067e) (w 0x1cc40f581691125 0x20440068017819e 0xe9c34f401b800a 0x50c19784f1000e))))) (q (q (q (q (w 0x29c01e806d049e 0x65c2a086930332 0x22d43748a030976 0x1ae435f88bf0006) (w 0x54419f801b0d76 0x3bc00484d10ef6 0x8c3fb800f10be 0x14009888910f2)) (q (w 0xe0008303109a 0x21b42eb80151099 0x3400288110006 0x3424085800a8007) (w 0x364002809b04ea 0x1c2438018800f 0x4006884d0006 0x204457b889a8007))) (q (q (w 0x4ca003c00d000a 0x6e4178808d0216 0x20440f785d501ee 0xf8a004c005001a) (w 0x2e49188bf0cea 0x1dec00586bb002d 0x1c00488951aaa 0x21b4408811310f2)) (q (w 0xc002800d0046 0x4440840078002 0x6a004c00d000a 0x35543bd88d9124a) (w 0x1c42f8009112a 0x14011811310da 0x1400681770006 0x262ea8280800f)))) (q (q (w 0x1dec00586bb0035 0x44c43c886d1aaa 0x5b408880e70046 0x1c00488950202) (w 0x3400180051022 0x11442e040018002 0x2400085d70b7e 0xb340bc81110a9a)) (q (w 0x2044003810102da 0x2a8005001a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨(R u100 Z187 100),(R Z4151 u60 60),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u30 (R u21 Z1452 21) 30),Z2488,Z3620⟩,⟨Z547,(R u37 (R u1 Z1677 1) 37),Z2829,Z3874⟩,⟨Z903,(R u101 Z1940 101),(R (R (R Z3104 u92 92) u108 108) u116 116),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1220,Z2358,Z3436⟩,⟨Z405,(R u30 Z1517 30),Z2606,Z3710⟩,⟨Z593,(R u100 Z1754 100),Z2869,Z3901⟩,⟨Z956,(R u101 Z2000 101),(R Z3206 u94 94),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4115,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1271 121),Z2394,Z3500⟩,⟨Z473,(R Z1577 u15 15),(R u37 (R u21 Z2716 21) 37),Z3762⟩,⟨(R u79 Z756 79),Z1811,(R u57 Z2924 57),Z3925⟩,⟨(R (R Z1037 u92 92) u116 116),(R u100 Z2055 100),(R Z3260 u123 123),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4131,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1341,(R u79 Z2427 79),Z3572⟩,⟨(R Z507 u78 78),(R u79 Z1599 79),Z2792,Z3825⟩,⟨(R Z798 u15 15),(R u101 Z1894 101),(R (R u121 Z2945 121) u123 123),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u85 Z1105 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3305,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R (R Z2217 u108 108) u123 123),Z3333⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4156 u60 60),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u30 Z1501 30),Z2553,Z3645⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),Z2839,Z3878⟩,⟨Z921,(R u37 Z1960 37),(R u57 Z3112 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1225,Z2369,Z3446⟩,⟨(R u65 Z443 65),(R u30 Z1521 30),(R Z2618 u59 59),Z3716⟩,⟨(R (R Z614 u92 92) u108 108),Z1765,(R Z2883 u64 64),Z3909⟩,⟨Z968,Z2026,(R Z3210 u94 94),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1282,(R u79 Z2412 79),Z3519⟩,⟨Z477,Z1584,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨(R u79 Z776 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2928 57),Z3930⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z3292,Z4035⟩⟩,⟨⟨⟨Z175,Z4135,Z175,Z175⟩,(R (R Z1364 u28 28) u59 59),Z2444,Z3578⟩,⟨Z516,(R (R Z1631 u28 28) u64 64),Z2796,Z3829⟩,⟨(R u79 Z811 79),Z1905,(R u121 Z2976 121),(R Z3947 u78 78)⟩,⟨(R u85 Z1112 85),Z2161,Z3309,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,(R Z2222 u123 123),Z3351⟩,⟨⟨(R u79 Z343 79),Z4160,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u30 Z1507 30),(R Z2565 u58 58),Z3665⟩,⟨Z558,Z1732,Z2850,Z3882⟩,⟨Z925,(R u37 Z1971 37),(R u121 Z3137 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1235,(R Z2379 u78 78),Z3454⟩,⟨Z460,Z1554,(R (R Z2641 u116 116) u123 123),Z3722⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1788 u36 36),Z2900,(R Z3915 u60 60)⟩,⟨Z972,(R u100 Z2043 100),(R (R Z3234 u59 59) u64 64),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u30 Z1305 30),Z2416,Z3525⟩,⟨Z488,Z1588,Z2764,Z3783⟩,⟨Z790,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2933 121),Z3934⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z3296,Z4040⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,Z1378,(R (R Z2459 u46 46) u64 64),Z3610⟩,⟨Z528,(R (R Z1654 u92 92) u94 94),Z2806,Z3833⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),(R u121 Z2980 121),(R Z3952 u78 78)⟩,⟨(R u21 Z1133 21),(R Z2167 u108 108),Z3315,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,(R u101 Z2310 101),Z3412⟩,⟨⟨Z399,Z4164,Z399,Z399⟩,(R u30 Z1513 30),(R Z2591 u116 116),Z3690⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1750 100),Z2858,Z3886⟩,⟨Z934,(R u101 Z1987 101),(R u121 Z3150 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1248 57),Z2385,Z3488⟩,⟨Z469,Z1562,(R Z2646 u123 123),Z3758⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1799 100),(R Z2908 u116 116),Z3921⟩,⟨Z985,(R u100 Z2049 100),Z3246,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R (R Z1337 u92 92) u94 94),(R u79 Z2421 79),Z3564⟩,⟨Z500,(R u79 Z1595 79),Z2770,Z3789⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3938⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u121 Z2102 121),Z3301,Z4044⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4145 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1391 u92 92) u123 123),(R Z2483 u108 108),Z3615⟩,⟨(R u79 Z543 79),(R (R Z1658 u92 92) u94 94),Z2815,Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R (R (R Z3100 u92 92) u116 116) u123 123),(R Z3957 u78 78)⟩,⟨(R u85 Z1156 85),Z2181,Z3319,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z188,Z4152,Z188,Z188⟩,(R u21 Z1462 21),(R u57 Z2490 57),Z3632⟩,⟨Z548,(R u37 (R u1 Z1678 1) 37),Z2832,Z3875⟩,⟨(R Z904 u20 20),(R u101 Z1941 101),Z3105,Z3983⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1221,Z2361,Z3437⟩,⟨(R u1 Z408 1),(R u30 Z1518 30),Z2613,Z3712⟩,⟨Z602,Z1755,Z2878,Z3903⟩,⟨(R Z957 u20 20),Z2011,(R Z3207 u94 94),Z4013⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1274 121),Z2399,Z3501⟩,⟨Z474,Z1580,(R u37 (R u21 Z2719 21) 37),Z3763⟩,⟨(R u79 Z760 79),Z1817,(R u57 Z2925 57),Z3926⟩,⟨(R (R Z1039 u92 92) u116 116),(R u100 Z2056 100),(R Z3262 u123 123),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z172,Z4132,Z172,Z172⟩,Z1352,(R u79 Z2428 79),Z3574⟩,⟨(R Z510 u78 78),Z1606,Z2793,Z3826⟩,⟨(R u79 Z808 79),(R u101 Z1895 101),(R u121 Z2973 121),(R Z3944 u78 78)⟩,⟨(R u85 Z1106 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3306,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,(R (R Z2219 u108 108) u123 123),Z3337⟩,⟨⟨(R u79 Z331 79),(R Z4157 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u30 Z1503 30),Z2557,Z3651⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),Z2840,Z3879⟩,⟨Z922,(R u37 Z1961 37),(R u57 Z3117 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1226,Z2372,Z3447⟩,⟨(R u65 Z446 65),(R u30 Z1524 30),(R Z2619 u59 59),Z3718⟩,⟨(R (R Z615 u92 92) u108 108),Z1782,(R Z2884 u64 64),Z3911⟩,⟨Z969,Z2031,Z3211,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2413,Z3521⟩,⟨Z478,(R u79 Z1585 79),(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨Z777,(R (R u100 Z1866 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3931⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3293,Z4036⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4136,(R u100 Z176 100),(R u100 Z176 100)⟩,(R (R Z1365 u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3579⟩,⟨Z520,Z1641,Z2797,Z3830⟩,⟨(R u79 Z812 79),(R u37 Z1906 37),(R u121 Z2977 121),(R Z3948 u78 78)⟩,⟨Z1129,(R Z2164 u108 108),Z3310,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1203 u20 20),(R u37 Z2291 37),Z3352⟩,⟨⟨(R Z349 u69 69),Z4161,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u30 Z1510 30),(R Z2588 u116 116),Z3666⟩,⟨Z565,(R Z1734 u36 36),Z2853,Z3883⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z3138 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4097 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1239 57),(R Z2381 u78 78),Z3458⟩,⟨Z462,Z1557,(R (R Z2642 u116 116) u123 123),Z3724⟩,⟨(R u79 Z656 79),(R u100 Z1796 100),Z2901,Z3916⟩,⟨Z980,(R u100 Z2044 100),(R (R Z3236 u59 59) u64 64),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1312 u28 28) u58 58),(R u79 Z2417 79),Z3545⟩,⟨Z489,(R u79 Z1589 79),Z2765,Z3784⟩,⟨Z791,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2934 121),Z3935⟩,⟨(R u85 Z1065 85),(R u121 Z2093 121),Z3297,Z4041⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4141,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1381,(R (R Z2460 u44 44) u64 64),Z3611⟩,⟨Z532,(R (R Z1655 u92 92) u94 94),Z2811,Z3835⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1915 37),(R u121 Z2981 121),(R Z3953 u78 78)⟩,⟨(R u21 Z1140 21),Z2168,Z3316,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1216,(R u101 Z2311 101),Z3432⟩,⟨⟨Z401,(R Z4165 u60 60),Z401,Z401⟩,(R u30 Z1514 30),Z2592,Z3696⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1751 100),Z2859,(R Z3896 u78 78)⟩,⟨Z936,(R u101 Z1995 101),Z3158,Z4008⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R u57 Z1251 57),Z2387,Z3489⟩,⟨Z470,Z1566,Z2648,Z3759⟩,⟨(R u30 Z683 30),(R u100 Z1800 100),(R Z2910 u116 116),(R Z3922 u20 20)⟩,⟨Z988,(R u100 Z2050 100),Z3247,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,(R Z1338 u92 92),(R u79 Z2424 79),Z3566⟩,⟨Z501,(R u79 Z1596 79),Z2771,Z3791⟩,⟨Z795,(R u101 Z1889 101),(R u121 Z2942 121),Z3939⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u121 Z2106 121),Z3302,Z4045⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,(R (R Z1392 u92 92) u123 123),(R Z2484 u108 108),Z3616⟩,⟨(R u79 Z544 79),Z1659,Z2823,Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u85 Z1157 85),Z2188,Z3321,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4070,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),Z2211,Z3328⟩,⟨⟨(R Z270 u5 5),Z4153,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1467 21),(R u121 Z2516 121),Z3635⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1692 65) 101),Z2837,Z3876⟩,⟨(R Z906 u20 20),Z1958,(R u57 Z3106 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1222,Z2366,Z3439⟩,⟨(R u65 Z434 65),(R u30 Z1519 30),(R Z2615 u59 59),Z3713⟩,⟨(R Z612 u92 92),Z1758,(R Z2880 u64 64),Z3905⟩,⟨(R Z959 u20 20),Z2019,(R Z3208 u94 94),Z4014⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1277 121),(R Z2408 u15 15),Z3505⟩,⟨Z475,(R u79 Z1582 79),(R u37 (R u21 Z2720 21) 37),Z3764⟩,⟨(R u79 Z772 79),(R u100 Z1848 100),(R u57 Z2926 57),Z3927⟩,⟨(R (R Z1040 u92 92) u116 116),Z2061,(R Z3263 u123 123),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,Z1358,Z2429,Z3575⟩,⟨Z512,(R u30 Z1608 30),Z2794,Z3827⟩,⟨(R u79 Z809 79),(R u101 Z1898 101),(R u121 Z2974 121),(R Z3945 u78 78)⟩,⟨(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),Z3307,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1192,(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u30 Z1504 30),(R Z2562 u58 58),Z3661⟩,⟨(R u79 Z556 79),Z1712,Z2841,Z3880⟩,⟨Z923,(R u37 Z1969 37),(R u57 Z3118 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1227,(R Z2377 u78 78),Z3451⟩,⟨Z455,(R u30 Z1525 30),(R Z2620 u59 59),Z3719⟩,⟨(R (R Z616 u92 92) u108 108),Z1785,(R Z2885 u64 64),Z3912⟩,⟨Z970,(R Z2033 u36 36),(R (R Z3232 u59 59) u64 64),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4121 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 Z1293 30),Z2414,Z3522⟩,⟨Z479,Z1586,(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨Z788,(R (R u100 Z1867 100) u116 116),(R u121 Z2931 121),Z3932⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),Z3294,Z4037⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4138 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2457 u44 44) u46 46),Z3598⟩,⟨Z521,Z1652,Z2802,Z3831⟩,⟨(R u79 Z813 79),(R u37 Z1909 37),(R u121 Z2978 121),(R Z3950 u78 78)⟩,⟨(R u21 Z1130 21),(R Z2165 u108 108),Z3311,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1205 u20 20),(R u37 Z2296 37),Z3375⟩,⟨⟨Z366,(R Z4162 u60 60),Z366,Z366⟩,(R u30 Z1511 30),(R Z2589 u116 116),Z3668⟩,⟨Z566,(R Z1735 u36 36),Z2855,Z3884⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z3143 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4098 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2382,Z3470⟩,⟨Z463,Z1558,(R (R Z2644 u116 116) u123 123),Z3752⟩,⟨(R u79 Z657 79),(R u100 Z1797 100),(R Z2906 u116 116),Z3917⟩,⟨Z982,Z2045,(R Z3237 u59 59),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1335 u92 92) u94 94),(R u79 Z2418 79),Z3551⟩,⟨Z495,(R u79 Z1591 79),Z2766,Z3786⟩,⟨Z792,(R u37 Z1875 37),(R u121 Z2939 121),Z3936⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3299,Z4042⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R (R Z1389 u92 92) u123 123),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3613⟩,⟨(R u79 Z539 79),(R Z1656 u94 94),Z2813,Z3840⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u121 Z2982 121),(R Z3954 u78 78)⟩,⟨(R u21 Z1142 21),(R Z2169 u108 108),Z3317,Z4061⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,Z1217,Z2325,Z3433⟩,⟨⟨Z403,(R Z4166 u60 60),Z403,Z403⟩,(R u30 Z1515 30),(R Z2593 u116 116),Z3707⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z1752 100),Z2862,Z3899⟩,⟨Z953,(R u101 Z1996 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u121 Z1265 121),Z2388,Z3491⟩,⟨Z471,Z1571,Z2700,Z3760⟩,⟨(R Z693 u46 46),(R u100 Z1801 100),(R Z2911 u116 116),Z3923⟩,⟨Z1027,Z2051,(R Z3258 u123 123),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z152,Z4129,Z152,Z152⟩,(R Z1339 u94 94),Z2425,Z3569⟩,⟨Z505,Z1597,Z2790,Z3792⟩,⟨Z796,(R u101 Z1890 101),(R u121 Z2943 121),(R Z3941 u78 78)⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u121 Z2109 121),Z3303,Z4046⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4147,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1393 u123 123),(R Z2486 u108 108),Z3618⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1666 1) 37),Z2824,Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u123 123),(R Z3959 u78 78)⟩,⟨(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),Z3322,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1171 85),Z2214,Z3331⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4155,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R Z1496 u94 94),Z2537,Z3644⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),Z2838,Z3877⟩,⟨Z920,(R u37 Z1959 37),(R u57 Z3111 57),Z3986⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1223,Z2367,Z3445⟩,⟨(R u65 Z437 65),(R u30 Z1520 30),(R Z2616 u59 59),Z3715⟩,⟨(R Z613 u108 108),Z1763,(R Z2881 u64 64),Z3908⟩,⟨Z967,Z2025,(R Z3209 u94 94),Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1280 121),Z2409,Z3517⟩,⟨Z476,Z1583,(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨(R u79 Z775 79),(R u100 Z1851 100),(R u57 Z2927 57),Z3929⟩,⟨(R (R Z1041 u92 92) u116 116),Z2064,Z3291,Z4034⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4134,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1363 u28 28) u59 59),Z2435,Z3577⟩,⟨Z515,(R u30 Z1609 30),Z2795,Z3828⟩,⟨(R u79 Z810 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),(R Z3946 u78 78)⟩,⟨(R u85 Z1109 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3308,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1197,(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨⟨(R u79 Z335 79),Z4159,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u30 Z1506 30),(R Z2563 u58 58),Z3663⟩,⟨(R u79 Z557 79),Z1729,Z2849,Z3881⟩,⟨Z924,(R u37 Z1970 37),(R u121 Z3132 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1232,(R Z2378 u78 78),Z3452⟩,⟨Z459,Z1553,Z2639,Z3721⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1787 u36 36),Z2893,Z3913⟩,⟨Z971,(R u100 Z2042 100),(R (R Z3233 u59 59) u64 64),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 Z1294 30),(R u79 Z2415 79),Z3524⟩,⟨Z480,(R u79 Z1587 79),Z2753,Z3782⟩,⟨Z789,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2932 121),Z3933⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),Z3295,Z4039⟩⟩,⟨⟨⟨Z178,Z4139,Z178,Z178⟩,(R Z1367 u59 59),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3602⟩,⟨Z522,(R (R Z1653 u92 92) u94 94),Z2803,Z3832⟩,⟨Z823,(R u37 Z1911 37),(R u121 Z2979 121),(R Z3951 u78 78)⟩,⟨(R u21 Z1131 21),(R Z2166 u108 108),Z3314,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1213,(R u101 Z2304 101),Z3399⟩,⟨⟨Z378,Z4163,Z378,Z378⟩,(R u30 Z1512 30),(R Z2590 u116 116),Z3670⟩,⟨(R Z587 u44 44),(R u100 Z1749 100),Z2856,Z3885⟩,⟨Z930,(R u101 Z1986 101),(R u121 Z3144 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1245 57),Z2383,Z3473⟩,⟨Z466,Z1560,(R (R Z2645 u116 116) u123 123),Z3756⟩,⟨(R u79 Z660 79),(R u100 Z1798 100),(R Z2907 u116 116),(R Z3918 u78 78)⟩,⟨Z983,(R u100 Z2048 100),Z3245,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R (R Z1336 u92 92) u94 94),Z2420,Z3563⟩,⟨Z499,Z1592,Z2767,Z3787⟩,⟨Z793,(R u37 Z1879 37),(R u121 Z2940 121),(R Z3937 u60 60)⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),Z3300,Z4043⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4143,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1390 u92 92) u123 123),(R Z2482 u108 108),Z3614⟩,⟨Z542,(R Z1657 u92 92),Z2814,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R (R (R Z3099 u108 108) u116 116) u123 123),(R Z3955 u78 78)⟩,⟨(R u21 Z1144 21),Z2170,Z3318,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1219,Z2356,Z3434⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,(R u30 Z1516 30),Z2594,Z3708⟩,⟨(R (R Z591 u28 28) u44 44),(R u100 Z1753 100),Z2865,(R Z3900 u20 20)⟩,⟨Z954,(R u101 Z1998 101),Z3205,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4114,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1268 121),Z2390,Z3496⟩,⟨Z472,(R Z1574 u15 15),(R u37 (R u21 Z2710 21) 37),Z3761⟩,⟨(R u79 Z751 79),Z1808,(R u57 Z2923 57),Z3924⟩,⟨(R Z1036 u92 92),(R u100 Z2054 100),(R Z3259 u123 123),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4130 u60 60),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1340 u92 92) u94 94),(R u79 Z2426 79),Z3570⟩,⟨(R Z506 u78 78),(R u79 Z1598 79),Z2791,Z3823⟩,⟨Z797,(R u101 Z1891 101),(R u121 Z2944 121),(R Z3942 u78 78)⟩,⟨(R u85 Z1103 85),Z2117,Z3304,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4149,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u30 (R u21 Z1449 21) 30),(R Z2487 u108 108),Z3619⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z2826,Z3873⟩,⟨Z883,(R u101 Z1939 101),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),(R Z3960 u78 78)⟩,⟨(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),Z3323,Z4066⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
