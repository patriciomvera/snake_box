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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874332) (lf 57349) (lf 57349)) (lf 15906218125) (lf 16175079633) (lf 1139548161054703804)) (node (node (lf 112161729937549) (lf 15772074038) (lf 112161729937549) (lf 112161729937549)) (lf 34638307680295) (lf 53332690034775) (lf 3408153)) (node (node (lf 100615582834823) (lf 15435915366) (lf 100615582834823) (lf 100615582834823)) (lf 12953575607) (lf 61029808136231) (lf 3162443)) (node (lf 811043) (lf 127008023109831) (lf 13577312605488510795824) (lf 3391859))) (node (node (node (lf 1409359877) (lf 15302156388) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 5704818709) (lf 141304359002353)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 8254873627) (lf 15101321423) (lf 3309863)) (node (node (lf 1261025489527668744) (lf 139654083887216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221944865) (lf 876643) (lf 3359063)) (node (lf 125906229436549) (lf 1794253) (lf 679987) (lf 3408255))) (node (node (node (lf 2617319431) (lf 15033761888) (lf 2617319431) (lf 2617319431)) (lf 132503030833321) (lf 122060220809366) (lf 141303956250817)) (node (node (lf 29139004465157) (lf 117661971955796) (lf 29139004465157) (lf 29139004465157)) (lf 68723839311917) (lf 141302345490593) (lf 3522869)) (node (lf 4093911069) (lf 680003) (lf 139104127590605) (lf 3440993)) (node (lf 127005875364007) (lf 6376005711) (lf 16712114357) (lf 16644177936))) (node (node (node (lf 1188959098322862084) (lf 126455917625396) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12282388627) (lf 8389402709) (lf 3416479)) (node (node (lf 954862087250813060) (lf 138552827412566) (lf 954862087250813060) (lf 954862087250813060)) (lf 1135012671898730668) (lf 55531981545509) (lf 3440961)) (node (lf 53330676293661) (lf 15369543813) (lf 132507192058031) (lf 3457383)) (node (lf 1433763) (lf 62128917192783) (lf 8389615675) (lf 131951596797976)))) (node (node (node (node (lf 1106053) (lf 16912449564) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 8855446076609906966672) (lf 1720444884832075838)) (node (node (lf 927837190414786694) (lf 139650191573046) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146124410372118) (lf 69825498701903) (lf 3522841)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 17114341567) (lf 13208364209916567142438) (lf 3293515)) (node (lf 1859747) (lf 13960265924) (lf 141303419347121) (lf 3449251))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (lf 35737416622097) (lf 134154714497172) (lf 141304358969569)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 17114587355) (lf 3260715)) (node (lf 87971199107220) (lf 1441187619047604256) (lf 1925347) (lf 3490135)) (node (lf 1368103) (lf 1053962173398220994) (lf 2007251) (lf 3539327))) (node (node (node (lf 4765048839) (lf 16107503728) (lf 4765048839) (lf 4765048839)) (lf 132503030800529) (lf 778331) (lf 9482770506746634698944)) (node (node (lf 83418980840616371454885892) (lf 14227955796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570810909) (lf 140752589668512) (lf 3473719)) (node (lf 12819112091) (lf 1728707) (lf 1957999) (lf 3539297)) (node (lf 8486322024707295297670) (lf 5302181903) (lf 16443547861) (lf 10939990040))) (node (node (node (lf 10268778631) (lf 16644472884) (lf 10268778631) (lf 10268778631)) (lf 29140480991253) (lf 8389402653) (lf 3383707)) (node (node (lf 30238247673863) (lf 15033262176) (lf 30238247673863) (lf 30238247673863)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3547567)) (node (lf 53330676293649) (lf 1630279) (lf 140203773452463) (lf 3228009)) (node (lf 3288703013) (lf 62128917192721) (lf 16980599003) (lf 286748)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 4228243471) (lf 5839151123) (lf 141304358887647)) (node (node (lf 82209907429036952849055752) (lf 117660629778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104465887019158) (lf 12913288357932669026382) (lf 3440925)) (node (node (lf 14429905047) (lf 2031723) (lf 14429905047) (lf 14429905047)) (lf 12819292335) (lf 127008761233574) (lf 3293521)) (node (lf 55528894275589) (lf 13960265864) (lf 1085498367919390896) (lf 3391869))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 62126769446929) (lf 1761367) (lf 141304358772929)) (node (node (lf 46730922074131) (lf 16107044931) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311931) (lf 17114587343) (lf 3522863)) (node (lf 1269787) (lf 141300197728417) (lf 62129722662989) (lf 3277149)) (node (lf 10847144907794593103878) (lf 630853) (lf 2056371) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 8255135771) (lf 3187075)) (node (node (lf 99516071190661) (lf 138552693194836) (lf 99516071190661) (lf 99516071190661)) (lf 106115557187765) (lf 6913040483) (lf 3178813)) (node (lf 14966513807) (lf 55531042021381) (lf 69826572574799) (lf 3391845)) (node (lf 92919873962120) (lf 14966989007) (lf 17181909236) (lf 10201096216))) (node (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (lf 11363464594523139899412) (lf 8389238813) (lf 3326217)) (node (node (lf 47832446984199) (lf 138553498501216) (lf 47832446984199) (lf 47832446984199)) (lf 69823216672815) (lf 1099008066820260004) (lf 3293509)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 9372022478413690945710) (lf 3342703)) (node (lf 11879686309) (lf 16174948559) (lf 2072701) (lf 12214255644)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14698602707) (lf 1153061709118423230)) (node (node (lf 7674638256168252833928) (lf 12885778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1531963) (lf 123710025162959) (lf 3309861)) (node (node (lf 10330320810210796666888) (lf 17046683755) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1581121) (lf 1621357445551800420) (lf 3424597)) (node (lf 95119098552453) (lf 745551) (lf 1007699) (lf 3506557))) (node (node (node (lf 13221666949) (lf 1376323) (lf 13221666949) (lf 13221666949)) (lf 132503030849705) (lf 1540282755446358038) (lf 141304224686305)) (node (node (lf 29139004497941) (lf 16912449603) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977645) (lf 6510338081) (lf 3391797)) (node (lf 12550627475) (lf 1153027620231053472) (lf 110016382146554406048989228) (lf 3277151)) (node (lf 127005338443943) (lf 15906480325) (lf 1126034062429536434) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282405043) (lf 6510305309) (lf 3260675)) (node (node (lf 810731505810817156) (lf 126458199326806) (lf 810731505810817156) (lf 810731505810817156)) (lf 139101174472885) (lf 1876069) (lf 3277119)) (node (lf 18143888220177) (lf 15369609413) (lf 69826438291503) (lf 3539301)) (node (lf 876591) (lf 13893165199) (lf 17181909236) (lf 123155503644696))) (node (node (node (lf 10268844169) (lf 123157516910646) (lf 10268844169) (lf 10268844169)) (lf 1098981675319574676) (lf 12839492374438240419868) (lf 3178773)) (node (node (lf 118207768879251) (lf 131956697071716) (lf 118207768879251) (lf 118207768879251)) (lf 106115691405495) (lf 1099008066820014244) (lf 3227975)) (node (lf 123708011454617) (lf 13893165191) (lf 62129856716849) (lf 3457393)) (node (lf 11611185293) (lf 16174948557) (lf 1153060609606975724) (lf 14227767324))))) (node (node (node (node (node (lf 155653) (lf 876572) (lf 155653) (lf 155653)) (lf 1433647) (lf 15101206673) (lf 1153060609204256956)) (node (node (lf 112161729912964) (lf 131953610063926) (lf 112161729912964) (lf 112161729912964)) (lf 34638307581975) (lf 69825498701915) (lf 3424537)) (node (node (lf 118207768879239) (lf 15772467302) (lf 118207768879239) (lf 118207768879239)) (lf 140200686117047) (lf 13208364209916567371846) (lf 3195211)) (node (lf 1351843) (lf 127008023044231) (lf 13577312605488242360368) (lf 3424627))) (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 1531270608053633044) (lf 141304359002337)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 94905178124558541550665754) (lf 17114603743) (lf 3162411)) (node (node (lf 84122774184073) (lf 16913465468) (lf 84122774184073) (lf 84122774184073)) (lf 1441187619047702576) (lf 1007723) (lf 3408215)) (node (lf 6641602578041397330052) (lf 1695939) (lf 1666398938913718322) (lf 3441023))) (node (node (node (lf 4764803079) (lf 15302197348) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 118211594469526) (lf 141303956119745)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311901) (lf 141302345375905) (lf 3359031)) (node (lf 4093878293) (lf 811075) (lf 139104127590573) (lf 3473761)) (node (lf 127005875298439) (lf 7449747535) (lf 16980549861) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 6510256157) (lf 3449251)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 57731139018789) (lf 3473729)) (node (lf 35736342700049) (lf 125908377247941) (lf 140203907735759) (lf 3506535)) (node (lf 1532079) (lf 62127843434513) (lf 8523833435) (lf 16644243480)))) (node (node (node (node (lf 1204357) (lf 17046683676) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 1728595) (lf 1720444884831944766)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 69825364451415) (lf 3195163)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 12819325111) (lf 131407143297191) (lf 3342667)) (node (lf 1351717) (lf 114362498449544) (lf 141303419117745) (lf 3187075))) (node (node (node (lf 4630683653) (lf 2031651) (lf 4630683653) (lf 4630683653)) (lf 62126769446959) (lf 1098995421161226388) (lf 141304358969537)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 140202699579599) (lf 3309867)) (node (lf 84122707067016) (lf 1441187618913386528) (lf 2056427) (lf 3539287)) (node (lf 56628540203047) (lf 1679437) (lf 2007219) (lf 9663905808))) (node (node (node (lf 10134560903) (lf 2031784) (lf 10134560903) (lf 10134560903)) (lf 8855301943827497320592) (lf 745555) (lf 9482770504547611443392)) (node (node (lf 99516071190675) (lf 15772319828) (lf 99516071190675) (lf 99516071190675)) (lf 68723570745373) (lf 1153045214564843680) (lf 3506487)) (node (lf 12819112087) (lf 1859779) (lf 69826572574823) (lf 3195235)) (node (lf 792726454291169416) (lf 7449862223) (lf 16443547829) (lf 11275534360))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 1387141674136125476) (lf 8389304397) (lf 3178761)) (node (node (lf 47830433718279) (lf 15772418144) (lf 47830433718279) (lf 47830433718279)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3178821)) (node (lf 10805780625) (lf 56630687948871) (lf 9372026984762366017742) (lf 3309933)) (node (lf 4094042157) (lf 12396644407632502292496) (lf 16980598971) (lf 1335324)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 14430150867) (lf 141304358887615)) (node (node (lf 6493974569610265067656) (lf 123158187999296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617260679318) (lf 123710025195735) (lf 3490077)) (node (node (lf 118209782145159) (lf 2031851) (lf 118209782145159) (lf 118209782145159)) (lf 140200551833775) (lf 130857387475110) (lf 3342673)) (node (lf 10773132750418740527108) (lf 13960249480) (lf 1153054011731607728) (lf 3416479))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126800) (lf 52232641470535) (lf 141304224751857)) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (lf 33539064504349) (lf 9371954918371161194702) (lf 3211569)) (node (lf 1270064574820999186) (lf 869299194305052832) (lf 62129722662957) (lf 3293533)) (node (lf 10847144912192639614982) (lf 893005) (lf 1859795) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 16846151899) (lf 3195139)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 999903581619536014) (lf 11953868503918561476612) (lf 69826572574767) (lf 3424613)) (node (lf 96768366002312) (lf 16040730831) (lf 17181909236) (lf 13087473688))) (node (node (node (lf 10268778629) (lf 13087719478) (lf 10268778629) (lf 10268778629)) (lf 1387141674136010772) (lf 12839492374438240485452) (lf 3457297)) (node (node (lf 10256632912558071889926) (lf 139653010145376) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11732417495893935570990) (lf 1062975421309026468) (lf 3342661)) (node (lf 15100813457) (lf 12027736546106338197510) (lf 1974385) (lf 3375473)) (node (lf 12685025453) (lf 132506252353743) (lf 8389615725) (lf 12885426204)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 14430134419) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 15772155968) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 140202833862871) (lf 3326245)) (node (node (lf 1261025489527685140) (lf 17047576702) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738356260913) (lf 197919140266084) (lf 3473749)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1007667) (lf 3539325))) (node (node (node (lf 13221798021) (lf 1597608) (lf 13221798021) (lf 13221798021)) (lf 132504104607919) (lf 1540278906820018198) (lf 141304224686273)) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (lf 35738221977629) (lf 6510223393) (lf 3424565)) (node (lf 14698111123) (lf 1153027620096835744) (lf 139104396091621) (lf 3318163)) (node (lf 100616656707719) (lf 15906480269) (lf 16980582645) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 8389353557) (lf 3293443)) (node (node (lf 954846693886673028) (lf 15772336214) (lf 954846693886673028) (lf 954846693886673028)) (lf 139101174472877) (lf 59930430972003) (lf 3350935)) (node (lf 35736342732825) (lf 13758931077) (lf 110620845065368920025317422) (lf 3359079)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 2056315) (lf 125354526933016))) (node (node (node (lf 11342585993) (lf 125356540198966) (lf 11342585993) (lf 11342585993)) (lf 1098977826827436180) (lf 12839492371139302883356) (lf 3277077)) (node (node (lf 10268893319) (lf 16644866148) (lf 10268893319) (lf 10268893319)) (lf 12953575611) (lf 1892455) (lf 3260743)) (node (lf 1008911880453030032) (lf 15503909063) (lf 62129722499121) (lf 3482023)) (node (lf 15906218149) (lf 14027432081) (lf 9445872513900345131196) (lf 14362001436))))) (node (node (node (node (node (lf 155655) (lf 16107044892) (lf 155655) (lf 155655)) (lf 3288719399) (lf 16174948497) (lf 2089087)) (node (node (lf 9731956871) (lf 16644489270) (lf 9731956871) (lf 9731956871)) (lf 1396149973036711974) (lf 53332690001999) (lf 3473689)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 12953575599) (lf 13208364209916567371814) (lf 3244363)) (node (lf 1368227) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 3539315))) (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 134154714497220) (lf 141304359002305)) (node (node (lf 14161191059) (lf 14227767363) (lf 14161191059) (lf 14161191059)) (lf 12819341499) (lf 140202699612375) (lf 3195179)) (node (node (lf 720660063086346376) (lf 17047683198) (lf 720660063086346376) (lf 720660063086346376)) (lf 1441187619047702560) (lf 1941739) (lf 3424599)) (node (lf 8412490009117514285188) (lf 1794255) (lf 2056437) (lf 3473791))) (node (node (node (lf 2617434119) (lf 1376363) (lf 2617434119) (lf 2617434119)) (lf 106114751733905) (lf 122060220711062) (lf 141303419248833)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 33538661785629) (lf 140752589668560) (lf 3408183)) (node (lf 85835946946058649289785356) (lf 1614019) (lf 8855504637150434525356) (lf 3490145)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 16980549845) (lf 139647641436176))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 33538661834789) (lf 8389402701) (lf 3514795)) (node (node (lf 30238247673875) (lf 125359358771296) (lf 30238247673875) (lf 30238247673875)) (lf 35738356244535) (lf 59930162274341) (lf 3506497)) (node (lf 53328528744465) (lf 125908377182341) (lf 140203907735727) (lf 3539303)) (node (lf 1053944579064430754) (lf 62128917192781) (lf 8523833403) (lf 138548666662936)))) (node (node (node (node (lf 1335429) (lf 1376419) (lf 1335429) (lf 1335429)) (lf 3154436111) (lf 5839167571) (lf 1720444884026638398)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (lf 105015642742935) (lf 69825364418639) (lf 3326235)) (node (node (lf 12282159239) (lf 16107044971) (lf 12282159239) (lf 12282159239)) (lf 140200551866551) (lf 130857387704518) (lf 3178833)) (node (lf 29140078338053) (lf 114362498449544) (lf 1153054011731837136) (lf 3219847))) (node (node (node (lf 4630814725) (lf 2031779) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 1098995421161226388) (lf 141304358904033)) (node (node (lf 15944596496403) (lf 15033983072) (lf 15944596496403) (lf 15944596496403)) (lf 35738222026805) (lf 14967038159) (lf 3326251)) (node (lf 87971199107208) (lf 106115691421857) (lf 1941613) (lf 3178845)) (node (lf 56628540137479) (lf 5436448837) (lf 2056419) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 16912810108) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 1007707) (lf 9482761497348356702400)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (lf 95507501207548606221221916) (lf 1153045214564843680) (lf 3522871)) (node (lf 14966595735) (lf 1613893) (lf 62129856897103) (lf 3228003)) (node (lf 96768366002340) (lf 6375989263) (lf 16443416757) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 1387141674136125460) (lf 5704884253) (lf 3211529)) (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956079) (lf 13134568226422339960868) (lf 3227973)) (node (lf 12953329817) (lf 47834057990151) (lf 8855513644349823500462) (lf 3211631)) (node (lf 4094009381) (lf 12396716465226540220432) (lf 17114816731) (lf 1376284)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 91277957943850287122137102) (lf 14698586323) (lf 1153061709118554334)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465886920854) (lf 140202833862875) (lf 3178789)) (node (node (lf 1253401) (lf 16912449643) (lf 1253401) (lf 1253401)) (lf 17114325175) (lf 1071983720075411622) (lf 3375445)) (node (lf 10773348923200854310916) (lf 647245) (lf 1153054011597390000) (lf 3441021))) (node (node (node (lf 11074117765) (lf 12080971828) (lf 11074117765) (lf 11074117765)) (lf 106114751783081) (lf 52232641372183) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 2031683) (lf 46732801122323) (lf 46732801122323)) (lf 68723570860085) (lf 1843297) (lf 3326257)) (node (lf 1270064576834273307) (lf 1153027620231151792) (lf 68727060930605) (lf 3342685)) (node (lf 100617059377319) (lf 14027432133) (lf 1859763) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 1126021967331868826) (lf 3227907)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021045) (lf 15504023779) (lf 3211583)) (node (lf 999903581216882830) (lf 11953940561512599404548) (lf 62129856700463) (lf 3457381)) (node (lf 96768365985928) (lf 14966972615) (lf 2040052) (lf 116558433779736))) (node (node (node (lf 11342520453) (lf 116560447045686) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 12839366270349736509468) (lf 3391763)) (node (node (lf 10268893331) (lf 126459138850916) (lf 10268893331) (lf 10268893331)) (lf 11732696719620923932718) (lf 1099004218327990436) (lf 3162439)) (node (lf 15101075617) (lf 14430101703) (lf 62129856946225) (lf 3408241)) (node (lf 15906250925) (lf 123709085573265) (lf 8389500989) (lf 548892)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 1744981) (lf 1148555359906676926)) (node (node (lf 82814444134824463330082835) (lf 131954281152576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094124083) (lf 15101321431) (lf 3211559)) (node (node (lf 1261021641035644936) (lf 16644964464) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356260897) (lf 893035) (lf 3490133)) (node (lf 125906229469349) (lf 1695949) (lf 811091) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 14228455508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766697) (lf 1540282755446259734) (lf 141304224555201)) (node (node (lf 29138736029701) (lf 17046683715) (lf 29138736029701) (lf 29138736029701)) (lf 68723839311925) (lf 1585320401457250336) (lf 3473717)) (node (lf 14698373275) (lf 565315) (lf 139104396091597) (lf 3375457)) (node (lf 127005875314855) (lf 1695823) (lf 16712114405) (lf 126453501706256))) (node (node (node (lf 13745036271623) (lf 123157382692916) (lf 13745036271623) (lf 13745036271623)) (lf 12148170899) (lf 6107602973) (lf 3326211)) (node (node (lf 954862087250813074) (lf 131955757547606) (lf 954862087250813074) (lf 954862087250813074)) (lf 139100905971885) (lf 57731139264549) (lf 3375425)) (node (lf 53328528777241) (lf 15369674949) (lf 110621361574202983892762670) (lf 3408231)) (node (lf 1433773) (lf 16040714383) (lf 8523849851) (lf 126454038577176))) (node (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 1098981675319459988) (lf 12839492374437837766684) (lf 3211543)) (node (node (lf 12282175639) (lf 138553766936676) (lf 12282175639) (lf 12282175639)) (lf 140200686117051) (lf 57731273482279) (lf 3293511)) (node (lf 303139) (lf 14430036103) (lf 13577312605488510992464) (lf 3539313)) (node (lf 12684992653) (lf 132506252353741) (lf 1153060609606975676) (lf 15033171996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031644) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 132506252353681) (lf 1720444884832075870)) (node (node (lf 13892706439) (lf 138550679928886) (lf 13892706439) (lf 13892706439)) (lf 1396149973036711958) (lf 69825498701911) (lf 3490073)) (node (node (lf 12282159251) (lf 16644882534) (lf 12282159251) (lf 12282159251)) (lf 140200686117039) (lf 13208337187768711561254) (lf 3260747)) (node (lf 1466531) (lf 14027382981) (lf 141303419363537) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1925283) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 117112082825364) (lf 141304358969585)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 14967070935) (lf 3244331)) (node (node (lf 720660063086346376) (lf 139654889193596) (lf 720660063086346376) (lf 720660063086346376)) (lf 11806208975238779502624) (lf 1958123) (lf 3473751)) (node (lf 8412526040113556504708) (lf 1794243) (lf 2007267) (lf 3506559))) (node (node (node (lf 4764917767) (lf 1925288) (lf 4764917767) (lf 4764917767)) (lf 132504104607913) (lf 1794139) (lf 9482770506747171700928)) (node (node (lf 83418980732527781374738436) (lf 126458065109076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570810925) (lf 123709957996704) (lf 3424567)) (node (lf 10805797015) (lf 1630403) (lf 9298240007368015970476) (lf 3514795)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 16980549813) (lf 10200776728))) (node (node (node (lf 92919001325703) (lf 131953475846196) (lf 92919001325703) (lf 92919001325703)) (lf 33538661834773) (lf 6510190621) (lf 3547567)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3522881)) (node (lf 53330676293657) (lf 8412670172895966150788) (lf 140203773452495) (lf 3211625)) (node (lf 1417261) (lf 62127843418129) (lf 17114833147) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 82209907429036952849072136) (lf 116561118134336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 104465887019174) (lf 12913153249393756520526) (lf 3391773)) (node (node (lf 14429642887) (lf 16108052592) (lf 14429642887) (lf 14429642887)) (lf 17114325179) (lf 130857387704486) (lf 3211601)) (node (lf 55528894341157) (lf 13289160840) (lf 1153054011731837104) (lf 3375485))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 134154714382484) (lf 141304358904001)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 35738222026781) (lf 17114587351) (lf 3457327)) (node (lf 87971199090824) (lf 141300197728433) (lf 68727060930661) (lf 3195229)) (node (lf 10846928735012479320070) (lf 663629) (lf 2056403) (lf 11275468816))) (node (node (node (lf 13355786375) (lf 17047027838) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 745499) (lf 3162371)) (node (node (lf 117110136283283) (lf 16644735060) (lf 117110136283283) (lf 117110136283283)) (lf 95509714830349899919622172) (lf 140752589553824) (lf 3391803)) (node (lf 14966841505) (lf 55531042086981) (lf 62129856897071) (lf 3375461)) (node (lf 792726454291169416) (lf 14027448519) (lf 17181909236) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 1387137825643986964) (lf 8389304349) (lf 3227913)) (node (node (lf 47832446984211) (lf 16644833376) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705591) (lf 1099008066820260036) (lf 3260741)) (node (lf 15100813465) (lf 56630687883271) (lf 9372026984762365821102) (lf 3285391)) (node (lf 7315234853) (lf 15101206735) (lf 17114816699) (lf 12080021532)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 14295916691) (lf 1153061709118554302)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 855784546461073558) (lf 15101321435) (lf 3227941)) (node (node (lf 10330320810210796666888) (lf 16913358972) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17114325167) (lf 62129454243941) (lf 3391829)) (node (lf 99517413531813) (lf 745549) (lf 1007715) (lf 3473789))) (node (node (node (lf 11074183301) (lf 12886278208) (lf 11074183301) (lf 11074183301)) (lf 97318524493969) (lf 1540282755446358086) (lf 141304224751809)) (node (node (lf 15944596496389) (lf 2031811) (lf 15944596496389) (lf 15944596496389)) (lf 68723570860061) (lf 6510338129) (lf 3375413)) (node (lf 1270064576834265106) (lf 1153027620231151776) (lf 68726792429613) (lf 3211615)) (node (lf 96218610196615) (lf 15906513101) (lf 1728691) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 8389402715) (lf 3252619)) (node (node (lf 117110136283269) (lf 125358687682646) (lf 117110136283269) (lf 117110136283269)) (lf 106115557138605) (lf 8634112179769926238370) (lf 3244351)) (node (lf 1318945) (lf 14295867589) (lf 69826438291535) (lf 3506533)) (node (lf 385069) (lf 16040714439) (lf 2097401) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 1098981675319574692) (lf 12839492374438240485404) (lf 3522835)) (node (node (lf 100615582834835) (lf 15772450916) (lf 100615582834835) (lf 100615582834835)) (lf 11732696719070832541742) (lf 9003074083391570215076) (lf 3211591)) (node (lf 123705863905425) (lf 15503843527) (lf 62129856913457) (lf 3441009)) (node (lf 12684992677) (lf 15101206733) (lf 1711436586065690684) (lf 1597468)))) (node (node (node (node (lf 872488965) (lf 15033720928) (lf 872488965) (lf 872488965)) (lf 11745419407) (lf 5704933445) (lf 141304359002361)) (node (node (lf 10134659219) (lf 16644571200) (lf 10134659219) (lf 10134659219)) (lf 4228341787) (lf 140202833862863) (lf 3227943)) (node (node (lf 1261025489527685128) (lf 138554572243056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356162593) (lf 909419) (lf 3539285)) (node (lf 125905424130181) (lf 1679555) (lf 811059) (lf 3383707))) (node (node (node (lf 1105927) (lf 14362673238) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 122060220809414) (lf 141303956250849)) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (lf 35738221912093) (lf 141302345490641) (lf 3506485)) (node (lf 2214830101) (lf 581699) (lf 139104396091565) (lf 3408225)) (node (lf 127004935774343) (lf 5436465223) (lf 16712114389) (lf 131951059927056))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (lf 12550856883) (lf 8389353501) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 16644751446) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 864795044787683500) (lf 59930162520101) (lf 3408193)) (node (lf 35736342732817) (lf 14295801989) (lf 140203907735783) (lf 3424615)) (node (lf 1417379) (lf 1712209) (lf 8389615707) (lf 15771828248))) (node (node (node (lf 42333143965709) (lf 12214689846) (lf 42333143965709) (lf 42333143965709)) (lf 1499191) (lf 1826911) (lf 3375385)) (node (node (lf 14429659287) (lf 139653278580836) (lf 14429659287) (lf 14429659287)) (lf 106115691372719) (lf 61029808365639) (lf 3342663)) (node (lf 319523) (lf 15503777927) (lf 13577312605488510992432) (lf 3359091)) (node (lf 15906349229) (lf 123709085556881) (lf 1153060609606910140) (lf 15301640220))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a61b58485086d 0x1d02495c2bb100d 0x9f23a0c6830f12 0xa4213ac2750b56) (w 0x1774305427d84b2 0x24be2068438925b 0xbf617e830703c9 0x1d42183c5990c15)) (q (w 0x24c63ba87518f26 0x19fc33487210879 0x17fa49ac11f1267 0x9b22ffc6030b4a) (w 0x24de1278603817e 0x1c8249cc4ab087d 0x1e7c361493b8f3e 0x46c143867f127b))) (q (q (w 0x1e4249fc0bf049e 0x169c27c49418f26 0x1a540ca44f389e6 0x13e6003864f0ca2) (w 0x46a4a1c5b50a1d 0x152c304494581da 0x25262d78614928f 0x10e44a5c93b0cfd)) (q (w 0x253e2cd8286929b 0x1e8c36589518c16 0x1c9439486630cca 0x254e2d084388cc7) (w 0x109e21785a9084d 0x17142fc85af0851 0x25561278286885f 0x17144abc5e70bf1)))) (q (q (q (w 0x256e07f844092b3 0x1e3c4aec79f0f39 0x12641ba844492bf 0x56c05d811692c3) (w 0x35c1af842a92c7 0x259e2d785a512cb 0x9b24b4c9410ee9 0x168415d896b8172)) (q (w 0x16ec30f895692db 0x17042e3892292af 0x18dc31a889292df 0x23c432188a092e3) (w 0x5bc096497192e2 0xbec18281e492e7 0xc160b6812c85f7 0x1a3a4bac4d10a05))) (q (q (w 0x18942fe468f8f26 0x16ec2ec49778bce 0x227a4bcc6350bb3 0x168a4bdc8ef02ea) (w 0x1b7a3bfc6690efe 0x187c450497d8f26 0x18dc451497f8c56 0x1c0a4bfc97f124e)) (q (w 0x179c2fe49818f1a 0x26163cf873c9307 0x173a4c3c4bd0f3a 0x187c2eb49898b7e) (w 0x1aee3c486ba9317 0x12f24c6c63f0bad 0x1d1425e498f8e7a 0x264e37289918cca))))) (q (q (q (q (w 0x248c4928625113d 0x1dec393499592fe 0x24f435b49978ec2 0x266e18a82949333) (w 0xa424cec5d71109 0x1e4c38b499f862a 0x1c864c287208e2f 0x14424c2c1bd0a21)) (q (w 0x1d1c3a249a186f6 0x268e4be86b88e8b 0xa8622882a1026d 0x181a228c37b0885) (w 0x1e2438c49a58bba 0x269e24e84408e33 0x10924d4c5990c0d 0x177430449ab86ae))) (q (q (w 0x26be2f385fa935b 0x11124c9c9930655 0x26ce25789b186fa 0x17744dac2eb0c15) (w 0x26e63cf86dc936f 0xca2345c78d0d15 0x1e7433489bb8dba 0x26fe3cf878e937b)) (q (w 0x1b72079c67d01e5 0x1aec139467d927a 0x270e11e81e49383 0x836108820d0509) (w 0x133a108c357084d 0x93c13749c58802 0x27263cf8772938f 0x16ec43549cb8eb6)))) (q (q (q (w 0x35443a49cd8b82 0x27342ea49cf90a2 0x21a406a88ce93a3 0x275629d85fe93a7) (w 0x275e2d585b10bf5 0x233a332c6650d25 0x1dd2349c5bb0b8a 0x1cec38449d98f26)) (q (w 0x276e0ed839b0d56 0x27762e385bb10d1 0x9e24efc1bb0525 0xcd24f0c0cf04ba) (w 0xdf400d49e3848e 0x279e31b85d693cb 0x1a460a289c10d21 0x27062e382d90bf9))) (q (q (w 0x1ab60ed865f0d59 0x256a4f4c5eb03c9 0x152c306495b895e 0x27b612c827893d7) (w 0x27be1c783b50721 0x1ae24f8c1f103c9 0x22dc00d49f38f26 0x1d1c35f48b7905a)) (q (w 0x1c6a4fbc71d13eb 0x108c4fcc7550ef6 0x6d414a49fb89d6 0xc3618681e493fb) (w 0x18324dcc9b90f39 0x1d1c38e49bd937a 0x27fe30f85d08e3b 0x2792500c3010521)))))) (q (q (q (q (q (w 0x6140e849e5868e 0x124c4d84a038306 0x281e24e8444940b 0xa4a3cfc79f0eb5) (w 0x17a422a4a098b6e 0x28362d084229417 0x1332355c6ab03b5 0x1e72507c16f0946)) (q (w 0x284630489c99392 0x17e2509c1bf03a5 0x9042ca4a158b56 0x169430c4a178a7e) (w 0x286e18384389433 0x6140c382931021 0x287e12381d2943b 0x1e5233ec67d0649))) (q (q (w 0x1e243ca46bb8d76 0x288e2df85d49443 0x49a512c9a304d9 0x55c1954a2780f2) (w 0xbac1424a29844e 0xbac33e82849457 0x25f64be8790945b 0x1db2517c35d09e9)) (q (w 0x156e2ad839b1302 0x1e24392476d85da 0x28c621b87a30e4b 0x1b1a519c5e70c29) (w 0xa14363c7a30f12 0x1e1c32a4a358c16 0x28e600386a7146f 0x13bc27a81fb0a8d)))) (q (q (q (w 0x7d40fd81d49477 0xb740f24a3d8a8e 0x28dc38242d585aa 0x9aa51bc39b000e) (w 0x1e1c3824a3f849e 0x290e2cb84e89483 0x10da522c25904f5 0xbac1944a47890e)) (q (w 0x292e2cf82849493 0x1972526c24f0509 0x974054465d8cbe 0xc2c0fb81e48153) (w 0x96413e827b04f2 0x1ca63a387288cbf 0x97c0f24a4f8d96 0x294e1758a4c94a3))) (q (q (w 0x174252ac4630f8d 0x1b2c1454a578b82 0x21ec297888294b3 0x29764d1832494b7) (w 0x7d42c64a5f84da 0x17bc0f24a618b26 0x25f64be85f694c7 0xa22532c2bd0656)) (q (w 0x14d42fb4a67949e 0x29ae2ba85f694d3 0x12f2344c6670d11 0x16f42e84a6d87d2) (w 0x195c32a800694df 0x195e15589368cab 0x1642538c5bd09dd 0x96413b45918a5a))))) (q (q (q (q (w 0x1b3633386cc94e7 0x271a53ac1b903c9 0x199c36049c7817e 0x28e651c81da94ef) (w 0x139a353c6a703b5 0x1c141cd4a798b2e 0x29ee16881e48e0b 0x1d0c3bcc77b0ef1)) (q (w 0x187c313891e94fb 0x249c319892094ff 0x1e4c3404a7f94fe 0x199c3be4a818d72) (w 0x9e2333c6e70b0a 0x2fc1374a8383ee 0x2a1e2cd89b4950b 0x19a4361879d1456))) (q (q (w 0x1b0e37083288cd3 0x1fca3cec54309e1 0x182a544c16702ba 0x1c5c3404a8b8b36) (w 0x19443278006951b 0x2a3e49d86b68c9f 0x3b44a2894b0875 0x10ea548c40d1297)) (q (w 0x38c21e4a9394ce 0x2a5e16187f0952b 0xcca295c52b14c5 0x118c3f94a6382e2) (w 0x194433580609533 0x1a0e3c486828ca3 0x2a7608d8a9b8dc2 0x19461cd86510e01)))) (q (q (q (w 0x220a54fc5e70c2d 0x166c3034aa181da 0x2a962dd85d49547 0x9b2553c5790979) (w 0x1752330c6610d72 0xd9427a46b98b82 0x2aae2d0843a9553 0x2ab61958a9b023d)) (q (w 0xa42557c3150c39 0x2f40904ab18b56 0x1a1c4fa826c9567 0x202255ac11b13eb) (w 0x1c8425e4ab792da 0x11a43f64721887a 0x20fc243884e9573 0x105c13085b89577))) (q (q (w 0x2afe2318808957b 0x16ec2df8ac191a2 0x2b162308ac38baa 0x9aa563c4611079) (w 0x104c2204a5d94ba 0x14d416385f69593 0x15ee2bd832a9597 0x26061cd89810e6d)) (q (w 0x4ba044c21f0111 0x5843d5421f80fa 0x8c41934acd82d2 0x293e527843a959f) (w 0x1fe2568ca23111d 0x2b145118ad388d2 0xb0c3f74ac39586 0x29ee16b8a7a95ab))))))) (q (q (q (q (q (q (w 0x15fa56bc1f705c1 0x9b256cc6071392 0x127426349999332 0x13d41dc84f095b7) (w 0x2b7e237880a95bb 0x249c2ea85bf11a6 0x175c56188f30c6a 0x2a7654e832a95c3)) (q (w 0x2b8e161815b0655 0x230c572c46f0ff9 0x18a447885d50b7e 0x2b0c2eb8ae10c3e) (w 0x2b9e2cf84e895c3 0x1e24360875304de 0x1b063cd87950dd2 0x183a508ca110afd))) (q (q (w 0x140a307c5030b2e 0x2bae21d8ae98b3a 0x17ec2d881f104ed 0x152c3034aed83ea) (w 0x2bc64e4858295df 0x1742579c7890f45 0x28843a94af58c7e 0x124c21f4a218bee)) (q (w 0x128c30c4af78832 0x1d6e4df875a95f3 0x134429785050bee 0x15402b8292937f) (w 0x27c01b88b695f7 0x2bf612c827914e6 0x276a57fc3d70add 0x141a580c5570ab2)))) (q (q (q (w 0x1e243bb4b038b3a 0x71a3bbc75f0afe 0x1ddc28241c7843a 0xa4457d81c68eef) (w 0x71e08284430526 0x2bee2ee854b137d 0x13442a5852f0eed 0x2c1e498857e960b)) (q (w 0x133a584c5970a05 0x1e243a94b0b87ee 0x27e64fc84e68ea7 0xbea579caf30ebd) (w 0x2c3619b833b0486 0x13323b0c77b0ec1 0x41450e4b0f893a 0x14bc2fb41c7838e))) (q (q (w 0x15241b48514943b 0x1d563bd87549623 0x2c4e096802f0251 0x2b5a58ac5bd0ba9) (w 0x2b5e13d8279054a 0xb8c58bc0e30521 0x2c6e0e0828e9633 0xa3a581cb030875)) (q (w 0x152c4634b1d8606 0x7e404c4b1f919a 0x7e610c89f08133 0x9da4f8c04f0a21) (w 0x164a590c5a70b6a 0xeec0414b238802 0x197632e8006964b 0xcda593c49b0889))))) (q (q (q (q (w 0xc32594c2ab05c6 0x10042ca430d8626 0x9f410e82929657 0x17ac0f2827d84b2) (w 0x2cbe2688504965b 0x9ea598c37f0721 0x126c2204a839506 0x6a417182949667)) (q (w 0x1e444ec857e966b 0x1b9e37486e68f23 0x197a4ecc2e3051d 0xbec19c465f84fa) (w 0x2bcc3064b3782ea 0x1d7e3c4875e9673 0x2cee16d82d303c9 0x221a59ec3010529))) (q (q (w 0xb0c4004a97952e 0x29043764b3f9212 0xcea520c3550736 0x18625a0c2d70486) (w 0x2d0e29581e5061e 0x15c2028c0510111 0x149c2b540898a4e 0xe161a383848ad7)) (q (w 0x135a2b6c5270ad9 0xd141b344d78696 0x7160c281c486cf 0x15ba0e4c1850391) (w 0x14942a2456f8a4e 0x151e29285468a8b 0x68a0d2c1830349 0x60c0d341a38306)))) (q (q (q (w 0x15c62e08a72834f 0x7e2522c5c11489 0x149c57f41f98306 0x14e628e853895ff) (w 0x6ba0d9c17f0365 0x5fc0d841af82fe 0x6c619e835482ff 0xdca1aac33f06e1)) (q (w 0x5f40c94371867e 0xd4e19e83528327 0x134a1b9c51f0ab9 0x5f40ca44d38a42) (w 0x157608789b2832b 0x28ba4d9c06b1425 0x170c3ce4a138b92 0x28be2e48aa88f3b))) (q (q (w 0x28f2554c2dd15d9 0x145c58245258a4a 0x2bb628b8afa947b 0x26fa57dc51f1601) (w 0x9fc0e349bf8a2e 0x5f60be84f8838f 0x1a27cc65b000d 0x196400346538ca6)) (q (w 0x196633a809c800f 0x76a04ec6770139 0x1a940ed465b8d46 0x76e35481da8ceb) (w 0x85233bc6af0429 0x1b3c15142158d62 0x1a8e380839a8547 0xe6a352c7030735)))))) (q (q (q (q (q (w 0x1c241cd46a98e0e 0xe6e385839a8d5f 0x134a358c74d09a5 0x1e042d144d38e96) (w 0x1c063c185a28d9f 0x19622d1c7850b45 0x1e4c15146598f26 0x1b3e3c986ce8547)) (q (w 0x19da339c77b0ce5 0x1e2438046778ef6 0x1a1e3a386868e03 0x85204ec6e90139) (w 0x1e2c37a42158dd2 0x196e3c5865a8dd3 0x1cba351c78b0d45 0x1e3432946f58f1a))) (q (q (w 0x19d63c686748ca7 0x134a352c78d0d49 0x1e1c33744d38f1a 0x1a5e3c386968cdf) (w 0x1bb234fc7870d3d 0x1e1c37c46ed8f0e 0x1c0e3c387688df3 0x1bba358c7870d61)) (q (w 0x1dbc37d46ef8ede 0x1e3b780068df7 0x1aa20edc76f03b5 0x1cec37846a98ede) (w 0x1bf639d86fc8de3 0x1cca383c73b0e21 0x1cec27c47098e76 0x1abe39d86ae89f3)))) (q (q (q (w 0x1a3234dc6db0d35 0x1b6c338468d8db6 0x1ad636d86b48ce3 0x6a1d1c3a30035) (w 0xd1400d43498692 0xd1e1a3801a868b 0x6a1a5c34b0035 0xe9c00d439f873e)) (q (w 0x1b6e41d801a874f 0x6a385c8a70035 0x22ec00d4711911a 0x1cce45f801a8e5f) (w 0x6a39dc8b30035 0x21cc00d47479152 0x1d36457801a8e97 0x6a3b4c7d30035))) (q (q (w 0x215c00d476f915a 0x1e063d9801a8ef7 0xea200dc7f70035 0x205c1d440198032) (w 0x3e00783a88f07 0x1e0a00ac0150751 0x62426b43a9904e 0xd2e0c4834a89af)) (q (w 0x1ac2269c18109a5 0x203436d41818302 0x1b6e40d870a8d63 0x1cba385c8130e21) (w 0x20cc39947119062 0x1cce414873a8e5f 0x1d2a39dc81d0e8d 0x208c3a647479022))))) (q (q (q (q (w 0x1d363e487688e97 0x1dea3b4c81f0edd 0x1eb43c0476f901e 0x6e3f5801a8ef7) (w 0xd223c0c5c71551 0x10a4213841706be 0xaf440447838b8a 0x94451c47858576)) (q (w 0xd741c9478784a6 0x5400c88b68f13 0xa1a3c5c913001e 0x1e4e3d4878d8d9a) (w 0x16542f5824105bd 0x170c29d85ff0bf2 0x15140ff85fc8f5b 0x109c1dc85af0f67))) (q (q (w 0x10be21785c50852 0x26cc0e881f1034d 0xb8413c47d3837e 0x17be2d885ef1506) (w 0x21823fbc30d0521 0x9ea408c8670a96 0x205e2e382590336 0x2b522f7c5a50bdd)) (q (w 0x1ecc2fc481d857a 0x208e1f984c48f67 0x179c21283b90f65 0x24ba413c5c512b2) (w 0x6f4287483b8cc6 0x13a2439c55f10af 0xce2446c6bd0eaa 0xdc13b48a785fe)))) (q (q (q (w 0x22b637583529153 0x27cc38b8a0d04d9 0x17f40fa89e8915f 0x179c30c48b38bfe) (w 0x22fe07286549177 0x26ce1f083e50735 0xa1a4f4c5310af9 0x3960728a3984ae)) (q (w 0x160a554c1111401 0x17ac2fe4ad58a92 0xc2618488ba9603 0x10fa003c0070cf5) (w 0xdd449c467b895e 0x28406b89e4960b 0x129422a8429087e 0x171c58289ab0f16))) (q (q (w 0x2d162f38413105a 0x2d1e25684a70f15 0x140a5a4c0ad09f1 0x16125a5c4d10a96) (w 0x543974b4d89ca 0x22ea5a7c91b001e 0x107c3674b518c4a 0x22fe07488be96a7)) (q (w 0x26c2184c6250611 0x25744a84b55821e 0x25463a4873d0d9a 0x147429185f71229) (w 0x2d662ee8a1c96af 0xb325adc8d1118a 0x76c36c42cd8da2 0x2592368c29b05ea)))))))) (q (q (q (q (q (q (q (w 0x43c45b49658b9a 0x8243044b5d8212 0x1a8c3864b5f840e 0xdec21f43ed87da) (w 0xd4c32e86f296c3 0x28ca5b1c33d0056 0xc5445d4b658c42 0x1ad635a839a96cf)) (q (w 0x141a003c0070191 0x81459740c9808e 0x1140644b698412 0x2dae1d683528193) (w 0x139a2c9c55f0b25 0xc0c19a4b6d89a2 0x2c4056847a96df 0x1c1435486550e62))) (q (q (w 0x2dc620984288163 0x2dce291851f0c0d 0x139a5b1c42116c5 0x17344684b758766) (w 0x2de61bd850c96ef 0x122425e83c30c0d 0x17cc26f877e96f7 0x17ce53c85f689bf)) (q (w 0x2dda53cc03b0689 0x1a1c08d4b778b8e 0x29e60c18a7896fb 0x11125bfc111052d) (w 0x18225c0c36908fe 0x14fc4d74b838bca 0xd1a4d7c5c705ba 0x1dac29c4b858032)))) (q (q (q (w 0x157c28745398d5e 0x15840e0850e8ed7 0x2e2631089ae970f 0x6400780150e75) (w 0x1b6417b473b91b6 0x1b66234880685ef 0x1e2c1fc83570715 0x10fc22184a50096)) (q (w 0x236e1be8413160a 0x2c1634186e10649 0x180254dca9b0241 0x2d1c2224b8b8bd6) (w 0x2a1c1434b5d96ba 0x182a543c93d12ba 0x17a43c54b8d92ba 0x2d862098b60971f))) (q (q (w 0x22ec51982231685 0x14fc2fd4b91935e 0x29e25c9c1e505aa 0x1b343b24b95802a) (w 0x25f64be8324972f 0x120e24484830e09 0x2d3e48d8019169d 0x267a5ccc687022d)) (q (w 0x8ec0f24b9b8222 0x60c13b423b8486 0x26bc17e4243830e 0x4843a084bc935f) (w 0xdd41be8b848e83 0x6400a8732970b 0x24f41434b9d921e 0x33c1a34b9f8dba))))) (q (q (q (q (w 0x2e8e20989649743 0x2e964f78367071d 0x712543c2eb150d 0x716288850d0442) (w 0x135a361c6830d85 0xcc1c444d78a52 0xd9c1c44ba78722 0xbac54389ba9753)) (q (w 0x2eae067842a9377 0x15b2454c8a904f1 0x22ec5198bad8446 0x2ec6025838a975f) (w 0x2ece1be81130889 0x2e6a5dac41b0691 0x14f44ac4b9b84b2 0x159418b8616976f))) (q (q (w 0x2c6e1888b1a9773 0xca25ddc3d30add 0x1241aa4bbd96d2 0xba40d58284977f) (w 0x2f060d68288850b 0x1aac35384f9117e 0xf0c1df85029787 0x2f1e3028ae0978b)) (q (w 0x6925e4c2bd0bed 0x19042eb41a586ba 0x2f361f784cc9797 0x1b3c3d04bcf8942) (w 0x152c2ee8ad897a3 0x1e844a08a1c95b3 0x2f5631485d297a7 0x284629785dd1421)))) (q (q (q (w 0x2f5e03980d1025d 0x17e25ecc6390bf1 0x3fc4d34bdb8a76 0x27c602689f097bb) (w 0x2f7e3f684691099 0x2a7a5f0c52d09cd 0x1b40974be38c4a 0x2f9e31b85d297cb)) (q (w 0x174a5f4c93b125d 0x16125f5c5bb0c66 0x1a41a44bed87d2 0x2fc607d812c97df) (w 0x4b2031c06302d6 0xd7c0d24bf38206 0x193c37581b0834b 0x2fd626a8a708dd7))) (q (q (w 0x109a5fbc4130885 0x154430341a5834a 0x10f44cb850297f3 0x265e4cb850697f7) (w 0x2bbc4e4c9c90af9 0x104c2124bfd8a96 0x30061ae842497ff 0x2bae49d879f15d5)) (q (w 0x18225f4cbe90cfd 0x27e42114c0395e6 0x134428b84e893f3 0x301e20084cc980b) (w 0x9b2604c0ed0875 0x2df435f4c0b849e 0x109401c842896fb 0x46a607c5bf181b)))))) (q (q (q (q (q (w 0x59c08d4c118172 0x305605d8a909827 0x305e24382eb0cc5 0x1e3c1918a6b0c11) (w 0x1b3c3bf86df0f42 0xd0c1a0824f057a 0x9b2535c2eb0bba 0x159430d4c1993ee)) (q (w 0x306e11281528acb 0x131a60ec4010989 0x100c2634c1f82e6 0x256e209895a9843) (w 0x283a611c49f0c35 0xd742154a0f8c5a 0x309e061826c984b 0x30a62b184b10c35))) (q (q (w 0x17ea5d4cba71751 0x150c2e185e705b6 0x30b634b81949857 0x10a23c6c78d0e55) (w 0x29dc3ac4c2f8b8a 0x11041ea84429863 0x289e0b58a2687ab 0x30ce3bf86b704d9)) (q (w 0x49261ac6cf0e45 0x22ea61bc16b00ee 0x2e7c1924c398c3e 0x175a61ec2bd1877) (w 0x5cc2664c3f8c86 0x10fc02a84409883 0x31161dc85449887 0x13c2623c4131885)))) (q (q (q (w 0x14c2214c498a76 0x139c498857c9897 0x313623088a49263 0x108a42ac6b910a9) (w 0x313e19e8341017e 0x1b3a628c4a10989 0x2eb430c4c538bb6 0x121c4db4c558c2a)) (q (w 0x3166055826c98af 0x26aa612c5c91849 0x31762098c5b8b8a 0xcca0b2c16514d9) (w 0x170c5ed4c5f85f6 0x318612786ce97b7 0x318e161815b0649 0x492632c49d16a9))) (q (q (w 0xd641c54c6781f6 0xd74213438b87ee 0x2584502801498d3 0x1a4081837d0716) (w 0x281610085468717 0x13d2635c4171849 0x124c5054c6d89aa 0x306660c84229417)) (q (w 0x17e2637c07d0721 0x29ac4454c718b5e 0x190c45e88b91162 0x222e31486350c7e) (w 0xa1a160c2c114d1 0x31ce1278a6985d6 0x128c6204c7581da 0x31de2eb88b49883))))) (q (q (q (q (w 0x21c463b888b10a9 0x27cc1354855916a 0x288c62648718316 0x22e242ac8551156) (w 0x114242ac855154a 0x261c30644518836 0x313623088b89117 0x22d25c8c6211721)) (q (w 0x584192485590aa 0x31e61ae8bfe98ef 0x31aa63dc4190881 0x1a40964c6b819a) (w 0x313263fc10118fb 0x288c4524c4d954a 0x25ca626c8b5189a 0x320e07e8c8180fa))) (q (q (w 0x313445588551072 0x321603e8392989b 0x1092643c5b70521 0x6f41494c898b8a) (w 0x32360b781289917 0xce01980390255 0x323e12c85cb04f5 0x323a648c07d0259)) (q (w 0xaf41924c8f833a 0x325605f89449927 0x1b6a64bc9530511 0x232c00a800f0032) (w 0x11041c18bb49933 0x86c2b74383888a 0x67412d8276976b 0x270e11a89c29937)))) (q (q (q (w 0x32761d984490735 0x327e17782f113b5 0x140c283820f035d 0x328e26a89849943) (w 0x3c00a80190e99 0x33c05447df8fbe 0x106450540a9882e 0x16bc3118af89417)) (q (w 0xfbc1fb8014994b 0x32a61868a9e994f 0x24f40768953050d 0xa940f24cab9276) (w 0x32b62fe85f903fe 0x2e76487800f1739 0x32be01b802f0395 0x31e23c3c78704d9))) (q (q (w 0x8fc0e74c798b92 0x15b2037c06f0332 0xdc2112c22507ba 0x1e8c30543dd877e) (w 0x6f41474cb18e02 0x2c16582811a9967 0x752089c11313bd 0xbc0e84cb580fa)) (q (w 0x5dc04b4cb78336 0x26a421c4cb9880e 0x32ee2db827a9353 0x2a7a533ca670871) (w 0x13545bc4cbd8abe 0x2ce659c8504997f 0xbac660c6c70c11 0x177424386069987))))))) (q (q (q (q (q (q (w 0x331e3158a56998b 0x5bc07f8b130705 0x317e0b68c5e9993 0x332e2e582d11935) (w 0x20aa666c5a70a1d 0x1fa240cc8191446 0x4923f4c81908de 0xf7c1c4481980fa)) (q (w 0x33461a68ccf86d2 0x1fa44178aa51055 0x20ae31a89888fd3 0x11ea417c5c50ba9) (w 0x16645234cd3875e 0x2f8a66acb7b077e 0x2c444d44cd78606 0x28a42674b11887a))) (q (q (w 0x1c40974a299656 0x114607c84509657 0x336629e83fd0b29 0x1f4266dcaf315dd) (w 0xd0c0c047d1989a 0xd0e1a184d28303 0x2dc2269c3bb1409 0x313c3e84a058b7e)) (q (w 0x30ae3128c2a989b 0x3002627c6211979 0x147464e4c018b92 0x326e2e58c9a993b) (w 0x17ba5a5c5171695 0x243e945ef8bce 0x209e31188268fa7 0x26ba65ec5c51305)))) (q (q (q (w 0x171c5c9462f8c5e 0x37400580e0935f 0x38630f898281bb 0x2e923e9c06b0fa5) (w 0x1f024c1c38f0072 0x22da5c9c84b00f6 0x2d2266ec84b00d6 0x2e525a4c7e9016e)) (q (w 0x6441374b958032 0x1bae3f486ea99bf 0x9ca670c6231465 0x135c2dc49f793ee) (w 0x24f449d8c9699c7 0x9bc61884ea992f 0x2fa65f4811a99cb 0x8241038a4b0a09))) (q (q (w 0x2eee10d8bba9497 0x339e29f82dd0bfd 0x10e2674c041035d 0x6ec0e84ceb81ce) (w 0xdac51b4ced80ce 0x1fa4497843701ce 0x1a9439b8490946f 0x2e8606b8ba08e6f)) (q (w 0x95c1444cef8852 0x83c1b9425781de 0x2f960688be499e3 0x1872679c179025d) (w 0x290c50e4cf58ad2 0x33de2d58c8a9487 0x33e6102820f0b05 0x2bba5fcc59917f1))))) (q (q (q (q (w 0x2e7c1914987930e 0xe0a5cfc2eb049e 0x5c005849d0212 0xe0e578860c8017) (w 0x181a578c37b15ed 0xdc267dc5e30916 0x12344ed4cfd8dfe 0xc8a67fc7e90916)) (q (w 0x180a680c79b0dce 0x188c5b3460384a2 0x1ecc2a185f89a07 0x169c2d9842c9a0b) (w 0x34261d784bc9a0f 0x193a57dc7e915f5 0x1fa4329464f8fd2 0x19763f4865c8ca7))) (q (q (w 0x13e232ac7e90ca9 0x1fa435544f98fd2 0x1ab63f486ac8d57 0x196a353c7e90d4d) (w 0x1fa433a465b8fd2 0x76e3f481da8ceb 0x2d8a4edc7e913b5 0x1fa40584b638fd2)) (q (w 0x1e3f480068163 0x22fa368c7e90da1 0x1fa45e148bf8fd2 0x327e3f48c9e9787) (w 0x23323c3c7e90f0d 0x5fa3f4c8d10c66 0x1cc2350c4f90d42 0x334e6698d0b8d52)))) (q (q (q (w 0x276a686c4f90d55 0x1752687c3ed045a 0x135442b4cf799ee 0x1ea437383249a23) (w 0x152c28b8b389a27 0x193c3354b3989a2 0x1a7c0d74d1580c2 0x12343064d178d4e)) (q (w 0x346e243860c9a33 0x2ec68ec0ed17d1 0x3c00a87689a3f 0x1632690c8eb0032) (w 0xe6a691c53d07f2 0x33045264d258cba 0x33060d5855905e2 0x349e20d810b0881))) (q (q (w 0x34a6200853b0b29 0xc60e980310399 0x29d250ac5b11429 0x1cb423a4a75830a) (w 0xa40be44758d46 0x3ca396c26b04da 0x78c16f40f38ca6 0x120438241e383ba)) (q (w 0x6d45284d2b890a 0x309a3fbc2950fee 0x34c2134a518576 0x3b41434c2786be) (w 0x1be41b84d2d849e 0x27c0974d2f8e0a 0x17744a34d31825a 0x28462a58a109a67)))))) (q (q (q (q (q (w 0x33ca69ac6890239 0x9b2679c07301a6 0x12432a4aa39546 0x34e6069812e9a6f) (w 0x10f269dc0ed192d 0x197467e4d3d81da 0xa5c1b48a9499fb 0xa242d08c08952b)) (q (w 0x31662d08c589a7f 0x350601c80a1068d 0x121c0b380ed1375 0x14a429388569377) (w 0x17142098c0c90af 0x351607e89729a87 0xfaa6a3c07b0725 0x268c1914d4982c6))) (q (q (w 0x284628b8a109347 0x17546a5c5ab051d 0x353617182eb1102 0x2c0e1b780f11605) (w 0x2daa6a7c1670651 0x15c6254b6b88b6 0x354624e843e9897 0x34b26a9c54f13b5)) (q (w 0x1184465467d8cfa 0x232e48b85d50b7e 0x175c32188eb0c6e 0x254c3c9860c9aab) (w 0x121c07682eb182e 0x232e55288ca9aaf 0x9b4143809b0e59 0xb0450e81ad049e)))) (q (q (q (w 0x1b342ee82bd14a6 0x1e844a087a914ee 0x294a396c2eb1a66 0x215c28788810352) (w 0x3532293c5290a4e 0x240c5768d330352 0x25743cd86cd0a4e 0x246c2ee8a1d0f1e)) (q (w 0x1ae443282bd0c52 0x18fc4878d551136 0x2a9448b88cb11d6 0x23da293c8470bae) (w 0x9ca293c527162a 0xb8c69945298316 0x17745e98608908f 0xc6c4a348578a96))) (q (q (w 0x1dcc3d28a1d0afe 0x1d743cf87611282 0x21962ee854b0a5e 0x2206299853113b5) (w 0x26dc33189530f25 0x2bba3c9c2eb01da 0x340450e489b9462 0x34cc4dc83229197)) (q (w 0x23de0578bc291d7 0x34f2481c2ab04d9 0x444564490f890e 0x12242ab8606922f) (w 0x246e246839a8913 0x10da5b8c5c516e1 0x26ca5e1c3bf17f2 0x19725e9c4bd08ae))))) (q (q (q (q (w 0x17da680c0e701d6 0x46a69ec5e1056a 0x17745774b17962e 0x18433786a69a9b) (w 0x324e0b38c928cdf 0x3b402180411a7d 0x355620184ca9a7f 0x16126acc6750d39)) (q (w 0x35640bf4585875e 0xbb417386aa9ab3 0x357658489469ab7 0x14125eec5a917b9) (w 0x357e2a58aef0b2e 0x2c0a6b0c0f10ca9 0x84c2824b03835a 0x34c09542138416))) (q (q (w 0x35960b688189ac7 0x160a293c5271225 0x340a489c3cb0782 0x188c45d4d038946) (w 0x35a61b7843a9acf 0x34626b5cd010cba 0xd3c5ba4d6d9ab6 0x35be0b1806096eb)) (q (w 0x11e26b8c4030719 0xe126b9c6a90e62 0xe3404b83d9010a 0x35d60b984ce87b3) (w 0x17da17ac6d505e9 0xbac30446d58bc2 0x35e61d886ea9aef 0x29026bdc0250dd5)))) (q (q (q (w 0x10ec08e83c5004a 0x35fe01281209afb 0xec449784491af9 0x9ca6bec40d0846) (w 0x76c3694d818576 0x39c37542cf859e 0x9ca369c33f01d6 0x35ba6c1c2b9031e)) (q (w 0x13fc3bf4d6f8086 0xe642268cfb06e2 0xac436a437192ba 0xb6431e833a89ff) (w 0x357c59a89ea8dab 0x2cb62938b2c966b 0xf1e1df83c70af9 0x6c26c2c08500b1))) (q (q (w 0xec423c87310dde 0x11ac22d87048ddf 0x35e66bc84229b0f 0x11246b983b30b09) (w 0xc0c5a845859226 0x2d46132877e9227 0x36260c38185051d 0x33826c5c5ad09dd)) (q (w 0x3bc51c4d8d8ad2 0x68e2a181a29473 0x4fe0a1813f0649 0x7920a1c52705f9) (w 0x149c17d41e58a4e 0xbf6293865e85f7 0x29ea32fc5271475 0x149c5864a3b8a4e))))))))) (q (q (q (q (q (q (q (q (w 0x7e629381f894f7 0x2cda186c5270619 0x149c59d4b0d8a4e 0xb5629382d4966f) (w 0x3a59dc5271685 0x149c459400f8a4e 0x5629380149167 0x2e4200cc5270031)) (q (w 0x149c4d74b438a4e 0x8ee293823a935f 0x2e12317c5270c5d 0x149c1c54b858a4e) (w 0x2e462938cac8717 0x270a654c5271951 0x149c65349c38a4e 0x317e2938c5e994f))) (q (q (w 0x29d25cac5271729 0x149c3fb4a758a4e 0x1fde140877e8a4f 0x3ce3e8809b01e5) (w 0x32b609480f50e21 0xa526c7c00f0edd 0xba43554d91821a 0xb3632d82cc9b27)) (q (w 0x25ca6cacc9f0e6d 0xfbc5a7407980f2 0xc541474b4f87ee 0x36660d48b2e9b2f) (w 0x363e00c80151b1d 0x1ac2317c62f13c5 0xce24f1c00f0032 0x18943174d9b9386)))) (q (q (q (w 0x18be2e382d90486 0xb6436a82351165 0xbe44e146d58b8e 0x229a19bc33b066e) (w 0xcdc1698b371386 0x229e03d838e866f 0x1592459cbb91675 0xc5c0f24565862e)) (q (w 0x97c0a382a89677 0x3282293c52703ca 0x10c21d4bb98192 0x367e2cd826a9b3b) (w 0x368615682b90d55 0xe3a6d1c0c31011 0x2fc42e4da580fa 0x60c13d4da78fb2))) (q (q (w 0x13442754187830e 0x36ae0db81d09b53 0x36b63f080bf10cd 0x1ff267ac31719e9) (w 0x1dc0974daf82de 0xf7c1138ad49b63 0x6f41c680310a26 0x36ce12481d295ab)) (q (w 0x1cda276c52f09d9 0x36d6224846108d6 0x7926dbc05d023d 0x6526dcc2390482) (w 0xc842c24dbb845e 0x172c0ce8a728643 0xc4418581e48b0b 0x32862688ca08617))))) (q (q (q (q (w 0xcd411a823d0a4d 0x31407945278606 0x1bac34e8ca081e7 0x14f42fc4ca18ca6) (w 0x36fe2e38dbd8bce 0x6a6e0c19714e5 0x370e0078019002a 0x1faa536c16914d9)) (q (w 0x1ca421b47eb88de 0x371e0168d789b8b 0x372615c818f04d5 0x29326e5c2611915) (w 0xdce1b98cf105d2 0x163e2af82410b1d 0x5f24f1c01513c5 0x7920bec02d0572))) (q (q (w 0xd4469242f985f2 0x373612c8c8a99e3 0x373e64585b51309 0x21e26e8c20b02fd) (w 0x18f436a4dd382ea 0x37560dd8d908dab 0x27f26ebc2a903c9 0xb746ecc2d50616)) (q (w 0x18f40ba83369bb7 0x332c4e181d49bbb 0x19c6334ddf833a 0xb4c4e18b0c98cf) (w 0xbfc17c4de185b6 0x41c086876885f3 0x35fe0ad8d7e85ff 0x2dd26f1c5530c11)))) (q (q (q (w 0x34426f2c75109a2 0x9aa6f3cca315fe 0xfcc26541ef83de 0x2d7c1914de98c72) (w 0x37ae2a9857e96bf 0x1d341b4807515a9 0x2b5607181070876 0x143c57f83111835)) (q (w 0x170c6c54c1b930a 0x33f26c5cbdb0a76 0x69c0e64ded878e 0x18ec19a4def8062) (w 0xb427086ea9be3 0x1386211826f0762 0x22da646c0fd1919 0x219a6f9c10d020e))) (q (q (w 0x2bfc2874df5931a 0x201c05d87e29bef 0x37ee31485d69bf3 0x134e27984d30079) (w 0x2bfa6feca7d0b05 0x322c4a182950446 0x28026e7c1bd1b9e 0x35ca6ffc5d50b56)) (q (w 0x11bc4914e018762 0x376240bc8171c07 0x25bc49182791506 0x20b412c8df308de) (w 0x22da40bc807102e 0x3f406880cb13be 0x6d465b49df84b2 0x9646f988a905aa)))))) (q (q (q (q (q (w 0x11bc491896f105a 0x2cb44fe8dd69bb3 0x36c0cb80a10616 0x37646ed88a914e6) (w 0x277c4168259083a 0x201c237892312de 0x273240bc6b9102e 0x277e43487ef08de)) (q (w 0x277c6ebc5d510d1 0x27c14a4817902e 0x7340e8821919ba 0x6d40ce8c8f196e) (w 0x248c47d858505aa 0x25a450e49df905a 0x323e03d8db292d3 0x22da6d9c46f100d))) (q (q (w 0x143a6ecc0f501f6 0x2bcc59745618ac2 0xfd41ff878a95e7 0x108c546894487eb) (w 0x265c6044a8d881a 0x5bc5eb8dd8932f 0x8a41934e058fc6 0x38167028c809c0f)) (q (w 0x23bc403815b0fc6 0x382e250878a9c13 0x37a2706c34f1ae5 0x4547024de98942) (w 0xa2a707c8ef1c0b 0x24f41758a391a6e 0xd4433f87370e0a 0x347c546811b078a)))) (q (q (q (w 0x383c6fc87e3182a 0x3824403846d08ba 0x3b464087e29a6f 0x221442a8d3701c6) (w 0x12a43c54d3791de 0x383e23188069c13 0x38462438c17125d 0x2c1269bce0f1a6d)) (q (w 0x384e3f182ab1bf2 0x2c1270ac2310f81 0x25ec36a4e1782b6 0x383c44f882d11de) (w 0x36cc69b86d59246 0x1ca46be4d37902e 0x1b1436587170d0e 0x386e23088ee9c33))) (q (q (w 0x2c225edc63917b5 0x93413b4b098a96 0x1242709ce13050e 0x1aa439c8e1305d6) (w 0x347c1e2846d08ba 0x172c0ad8c151c32 0x37e43f1880711f6 0x32bc10e81e48923)) (q (w 0x9742fd80db0a86 0x9d413b83350b62 0xb64665863d1386 0x12d47028491113e) (w 0x20b44428855083a 0x248c47d819d0b96 0xc261848924843b 0x874248ce0f11dd))))) (q (q (q (q (w 0x150e3ce81e4843b 0x32042fdc46311dd 0x3b43f1880701c6 0x221469b8db3043a) (w 0x2c842a1421d902e 0x75410b82d51936 0x33746d5454383a2 0x97401c834503ca)) (q (w 0x2c8413b84f50f3a 0x6744168c9b04ea 0x1ce607a87468d53 0x1e7603380fb12e5) (w 0x205e0b78c671959 0x34ca581cb030cb9 0x34aa64dc78f12ba 0xd9c1c94cad8caa))) (q (q (w 0x32be5d2839d079e 0x1df210ec6b90439 0x280c2a14ccb8dce 0x6a40e84543833a) (w 0xa2c6d5c05b1a6f 0x1f8417580ed023a 0x384e34486cd113a 0x2be614382e315f1)) (q (w 0x302270ec6c5050d 0x1ca408d811d1ade 0x1caa6b7c0ed0d0e 0x4d404e4d359a6a) (w 0x2ec0ad8a8c813b 0x4d60f4857e8177 0x251270fc05b0239 0x2f445c14e218d86)))) (q (q (q (w 0x18225e8c5e504aa 0x388e4ae82870b36 0x1fca712c46f1009 0x18dc52b4e2788de) (w 0x35bc36580e49c53 0x34fc08f4e2b8cba 0x38be3918d6a9c5b 0x12141f0836b0e41)) (q (w 0x38ce0ad87fc9c63 0x153e2a781ab0a09 0x33fa71ac0f50edd 0x62c69b4e378a6e) (w 0x21ac23787ee9a6f 0x2c5442f4e39843a 0x38f655288689c77 0x296210ec21d1c72))) (q (q (w 0x30546b78e2b0092 0xe6c6b9867102b6 0x10341a783510842 0x34fc08e467181da) (w 0x34fe115832894b3 0x183a6b7c3f70f65 0x1c9c39487610f4e 0xdac2468557086e)) (q (w 0x117424686708c1f 0x201c0ad8d1f0176 0xbac3f1827f10aa 0x125424f878a8177) (w 0x347e2588e088ce3 0x1b3c211826909d5 0x3272704c7170ea2 0x24bc129848d1ad6))))))) (q (q (q (q (q (q (w 0x1c8c38a819109be 0x382421189fb13f2 0x2fc26885dd081a 0x9cc2728bc889bf) (w 0x1cac3918a771282 0x10c6974e09857a 0x474497843b091a 0x38ae20686810e46)) (q (w 0x1e1c5afc2ed16bd 0x29dc1398d830322 0x38e636f87a10e3e 0xbac1b48a4f050d) (w 0x22bc71c4a4f849e 0xf1c6da4e398846 0x24ec3bc843b125e 0x38fe13686b70d7a))) (q (q (w 0x12405a80c51bd9 0xa24136843b09a2 0x29dc49d877f0ef2 0x1e6c3c787970d9a) (w 0x93c297840d143a 0x24bc1e38d949bdb 0x1dd41438dc90876 0x1d443668a771276)) (q (w 0x139c23587590e9e 0x165c127852f081a 0x139e15e8ded0bbe 0x10ec49783c70e6d) (w 0x1af46cac93b0ef2 0xd3c210826d0d6e 0x10346f685df09ce 0x139e127852f057a)))) (q (q (q (w 0x10343c78d950f2d 0x2f242cd8e3e9b2b 0x2fc15e840d1b2a 0x38fe10e845b08d6) (w 0x8ac1cd85550afd 0x6440c787871a02 0x1e5c3608a770ef2 0x248a2aac0eb0f36)) (q (w 0x36bc10f4e419b66 0x37aa721c46f096a 0xdb421b4deb8456 0x37ac3c38cff13b6) (w 0x202c1b6c26d04a2 0x1b046c1845b0322 0x1de472180ab08d6 0x1e3c3cb8a771276))) (q (q (w 0x14bc50e846f0f36 0x87415e840d1c4a 0x2b7a712c1150fa2 0x38aa712ce250bba) (w 0x116c23588af09be 0xe3c3438e1e89bf 0x10ec13983690d7e 0x137c1a68e0909ca)) (q (w 0x387e15e85dd081a 0x35ac3078c9d146d 0x373c558890505c6 0x2484458840d0baa) (w 0x382455086290c7e 0x39c0758e3906a2 0x10342358e1f01c6 0x18a449085dd08b6))))) (q (q (q (q (w 0x18fc10e82bd1162 0x24bc6b5891a9543 0x346248dc40d1c56 0xe6c48282e30ab2) (w 0x34046e782910f0e 0x94c48d80e301d6 0x384c1368883049a 0x63c53b893b12ba)) (q (w 0x1e3c4a0818b0322 0x2a842fb86c10f36 0x1f842ee846b08b6 0x98c6d688b11242) (w 0xaf431f86290632 0x1f4c56a46c1843a 0x30141a687dd1b9e 0x24ec297840d09da))) (q (q (w 0x1de43ca87530f1e 0x1f9c2ee8a1d0f2e 0x261426887dc89db 0x175413485a70efe) (w 0x10ec3e7836909da 0x24ec131840d1bda 0x1e5438c8c4d0f1e 0x1f72276c0bf143a)) (q (w 0x3cc6e780471696 0x38c05f87e70f9e 0x1cb407886a081e7 0x13b4079824f1456) (w 0x2d406287e71bd6 0x1e6c366852f017e 0x1e5c3bc878f0f3e 0x28743ca8719189a)))) (q (q (q (w 0x365205ac21d057a 0xd441b687e70aaa 0x11ac2118d8308b6 0x1c643bc8c4d016a) (w 0x1e543cb8a771276 0x103450e879b0f1e 0x2d610e852f057a 0x1a7448583c71771)) (q (w 0x1e7c3bc8dcf1b0e 0xd4444486550ca6 0x39c07586b70d7a 0x9b44fc80e301da) (w 0x22f43f380bf1c7e 0x2d42cd85970bba 0x103471286c10a5e 0xaf431f8629096a))) (q (q (w 0x320c44340b5843a 0x5bc5958816818b 0x8141a886a081e7 0x251c2118323008a) (w 0x1b7c51582871472 0x27cc49e895d0e3a 0x2ac13686b70d7e 0x31412782eb01e6)) (q (w 0x31649388b9081a 0x34321b6c369086d 0x1141028351045e 0xa1c51c84230646) (w 0x24f438e86df1456 0x9b435b86bf13e6 0x221c17580f30156 0x3142cd85e51906)))))) (q (q (q (q (q (w 0x249c45c821d081a 0x37da062c21d0f0a 0x3ce0de89851636 0x22bc71c87231ad1) (w 0xe12276c0bf081a 0x1b061c78393079e 0x24242768719869a 0x434388807501e6)) (q (w 0x249c45c8431020e 0x6a4579894689db 0x16ac558829305c6 0x38c276477f8a96) (w 0x16ac07989090efe 0x18fc48f85d50b4e 0x13b6314821d124e 0x35cc02d8d0112c5))) (q (q (w 0xda41b5838f0736 0x16ac07989091696 0xd341a885d50b4e 0x1a1c38e842316ea) (w 0x1af435f879f0eaa 0x165c2f1826d0d6e 0x12d420684ed0b36 0x87405f89271172)) (q (w 0x18fc48f80c50fca 0x13b67208629016a 0x1c5235ec5490a25 0x205e21189fb16a2) (w 0x43438880750e32 0x2424268877f020e 0x17542d385ab01e6 0x18fc48f840d0862)))) (q (q (q (w 0x1f9405f8629124e 0x2d431f891f018a 0x8742768e410c52 0x4746d58b2e820f) (w 0x1c540c586890f3e 0x2fc2118ce50e3e 0x2fea086c5970b36 0xd3c6b9848d06d6)) (q (w 0x3cc484854b021a 0x10342ea85a70b56 0x1f9410e88b9096a 0x178c2cb891f018a) (w 0x37946b9410d924e 0x6a43078b2f0eba 0x242414982e30a96 0x17546e785ab1562))) (q (q (w 0x41c2f1810d01c6 0x12d420684ed0576 0x18fc48f89271172 0x87472080b50c52) (w 0x1de41908936820f 0x1b14364815b13e6 0x3b4696893f1076 0x1f94083888705d6)) (q (w 0x22e425a821d018a 0x2d4493863f123e 0x2f2205ace410c52 0x11bc3ff40c58aea) (w 0x2d605a88fd020f 0x4360a982250c39 0x54e0cf836109e5 0x9b2190c3f70f15))))) (q (q (q (q (w 0x1a640ca44ed92a6 0x1a1c38e8d7c8c1f 0x1a6635b86bf1276 0x472364c5b30cbd) (w 0xb401188af0d02 0x2d23bfcd250e33 0x345a05ace41162a 0x30c40348b985da)) (q (w 0x1ce607d8738920b 0x246e07d80f50e5d 0x2d447784611245 0x1b1443881d492c7) (w 0x1c45cf8287044e 0x23cc3b4824f05d6 0x3ec07a846110f2 0x87415e862701fa))) (q (q (w 0x139c476487181c6 0x3f4230887911ca 0x38c43886490c0a 0x8744b180b50632) (w 0x36ba273c1150fa2 0x118403e812d08de 0x2df413944e789ce 0x7543dc818b02c6)) (q (w 0xda41c6858b080a 0x1d41a68e090876 0x23cc2ee82ff09be 0xaf418c840d0c92) (w 0x38c10e80b51156 0x23b42978e3e880b 0x258c20286050c4e 0x101607180b51156)))) (q (q (q (w 0x2bec26fcc03165d 0x6a4171830b03ce 0x93412882930522 0x177447384d11866) (w 0x22ac15e88f319ee 0x10d4650458b903e 0xd4449d879f146e 0x9b44fc88e70d6e)) (q (w 0x266c2cd8597037a 0x39c0758555143a 0x189c476852f1c7e 0x9fc202858b0c0a) (w 0x116c23588ab081a 0x87405a8963057a 0xbac1e28db4880b 0x24ec696892f1812))) (q (q (w 0x3b449b86b7127a 0x23943ec840510f2 0x98c2068da71156 0x139c10e82bd016a) (w 0x2afc478440588c2 0x2c5420280b509cf 0x1a6413640b592c6 0x72610b81c8880b)) (q (w 0x271a2aac1d503a2 0x386434c82891a6e 0x162e12780bf116a 0x21c6235845b13b5) (w 0x2d46d986431c4d 0x25c4491496395ca 0x1b4205ac0b512c6 0x34b414486d18416)))))))) (q (q (q (q (q (q (q (w 0x27e623088a092c7 0x2d455f84610169 0x27ee2308abe816b 0xa5a515c3f30f15) (w 0x6f46f383118622 0x2ac61fe84ce9543 0x2afe25181750991 0x33fa56ac4950f15)) (q (w 0x2fa417382ed045a 0xc92116cb05153a 0x2d42eb4af39536 0x27cc52840b59c82) (w 0x1b4616386d095f7 0x2cae0c181850399 0x34925a8c46f0f8d 0x1af25bac36f06d6))) (q (q (w 0x2bec36246bd86d2 0x38c143880715f7 0x221412782eb1902 0x87431e889f1906) (w 0x108a5bec491016a 0x1c5c1378d79005a 0x188c2484bb993e6 0x1f8c5be80b5124a)) (q (w 0x9bc15c819496fb 0x3834211419584da 0x2fee4f9871714a2 0x3064601c34f19e1) (w 0x28e402288070576 0x2fec3628a53050e 0xbac12788b5081a 0x1bba626c48b091a)))) (q (q (q (w 0x29441378423005a 0xa1c36289f30e2e 0x3062377c24f081a 0x8dc0f24ca19256) (w 0x1e344974cf1847e 0x18f424388ee8f1b 0x34362f8889f132a 0x19b4345809d0ca5)) (q (w 0xab453b8cdf00c2 0x2762118c190e3e 0x2741a783510ca1 0x46c08e815b02c6) (w 0x27605f8bfb0d02 0x167c2cd88171c71 0x19b61298c030ca3 0xe6c35385311bd5))) (q (q (w 0x29dc66f865d0caa 0x306438f82b9055a 0x39c40bcc030846 0x19b45fd809d0eea) (w 0x2fc05a85f1081a 0x367408e409d843a 0x300e07586810e46 0xaec0ad8d5b1609)) (q (w 0x108c1a78d730d5e 0x300c4f987171b06 0x17c4206809d01d6 0x2df468680bf116a) (w 0x123431c891d043a 0x23bc31189250916 0x11b43bf409d816a 0xaec528827304a6))))) (q (q (q (q (w 0x108a3bfc0bf116a 0x1dfc4034c199c02 0x343405f88b50d32 0x122c246821d16fa) (w 0x2d44778623124a 0x13e46ad477f813a 0x328605f8ca09a4b 0x2fc136817d1509)) (q (w 0x35e46bf8e0082fb 0x32840be86bf0e3a 0x17c42068bb90d02 0x87468680bf116a) (w 0x188c492848b091a 0x39c04e80b511de 0x3602542cb7d0efe 0x108c6bc8e01005a))) (q (q (w 0x1d943ae8a770e2e 0x2a84483854b0a06 0x2214542824d0b3e 0x38c07680e7086a) (w 0x22d42f8840d0efe 0x8745be8d0d017e 0x122c2468639123a 0x2d44778623124a)) (q (w 0x2a723bfc09d11f6 0x56c34d82731b76 0xec4700839b0576 0x300c34c87170846) (w 0x2743bf800101d6 0x249448e848d0916 0x103447786230c72 0x343405f88b50be2)))) (q (q (q (w 0x383c10e8b7d016a 0x15443848d6c813b 0x2d3234dce0108f2 0xc7c383827307d6) (w 0x178c3058d5b063a 0x108c1a7869b0732 0x1c5c3bc87a71b06 0x1ca40ad816314ee)) (q (w 0x2fa439587230e4e 0x2d42f8840d125e 0x205a18fc21d017e 0x19b63368bfb0eea) (w 0x356c36f822f0655 0x56c5288a5f13e6 0x13e439a84790576 0x103421183511a02))) (q (q (w 0x11e607580e7017e 0x2f0c68c831b0b05 0x24ec4ae877904da 0x1c7c38a871b14ee) (w 0x19b42a8839508f2 0x2fc18f80e701d6 0x103410e80b50be2 0x6cc115821488f3)) (q (w 0x28dc3558d5b0792 0x1c9434e8d83086e 0x1e8c32984f914ee 0x194430383510f52) (w 0x154423c859b04a2 0x17c4206866d072a 0x3b410e80bf016a 0x6ce18f80eb01ce)))))) (q (q (q (q (q (w 0x360c2708d5b1961 0x856211835109f2 0x1adc49d8371086d 0xd4468086ff042a) (w 0x39c05f840d0846 0x182a10ac5e301d6 0x25746c18cdf1a4a 0x85438f871514ee)) (q (w 0x178c07580e7017e 0x26f46a48382842b 0x1aac6ad822b0aa6 0x63c299888c86e3) (w 0x13e438983711b06 0x94432883511a02 0xe641cb82150b3e 0xc7c07380eb0366))) (q (q (w 0x6ce10e80bf081a 0x1a6c2a882b91545 0x1e9c21183b11c02 0x1c8c394815b0e2e) (w 0x10344978be90d32 0x22e46af4215817e 0xda4651890713d6 0x24ec3cf895d086e)) (q (w 0x108c15c82ad0e2a 0x2fc206817d04da 0x24740d988fb043a 0x249431e889f0c72) (w 0x27405a88ef0c46 0x221407580e7116a 0x2aca0becb7d01da 0xec47008a4102b6)))) (q (q (q (w 0xc7c1b58906863f 0xda41d88ca31af6 0x1a1c38e84370846 0x103435b86bf1276) (w 0xdc647d80bf116a 0x108c6bc8025063d 0x1ea43d086890e2e 0x241c44d8aef06d6)) (q (w 0x5f4126859b1542 0x39c075888506e2 0x103410a80e301da 0x23ec10e80bf0be2) (w 0x227c31c891d0366 0x23bc31189250c7a 0x22d45be809d016a 0x241c688888482fb))) (q (q (w 0x33ec57789b50a92 0x2e4c6b8431f8bc6 0x35ec09081630f82 0xd3407380eb06d2) (w 0x1c942118d7d086e 0x1e843d186890e2e 0x5f41cb831f0f52 0x227c48e81b311f6)) (q (w 0x188c31e8639124a 0x22d405a840d11de 0x27410e8b7d017e 0x2fc0b38be8813b) (w 0xf7c1b6839082fb 0x1cfc09084bd00b6 0x1c5438b86891276 0xe0e05f840d0e3e))))) (q (q (q (q (w 0xe6607580e71af5 0x1d2421b8ccf0979 0x48433f86891276 0xd3445a840d0732) (w 0x59c1c184230762 0x2721c1c40d017e 0x2fec70e409d9c1e 0x1034246848b05d6)) (q (w 0x5bc2644399849e 0x6b41b78a928793 0x138658588ee88f3 0x160e5e784970f15) (w 0x1322328cd0311dd 0x8c45f6466d8946 0x1c1e1728d928dff 0x1bba384c2fb1b35))) (q (q (w 0x2e3a377c48b05d6 0x1c4e6f48bdb07fa 0xf2647783c90fc5 0x170c5ed85ad1891) (w 0x16542f58db88e2b 0x20b429d871317b6 0xf2427085828b2b 0xf2647787e302de)) (q (w 0x1ab22c1ce0f013a 0x360c3018d5b1c0e 0x1a0434389f30dca 0x1c4e0ad82bb017e) (w 0x46c090805f1a01 0x11b41cd86af0e26 0x122c246815b017e 0x1c760b98d548e37)))) (q (q (q (w 0x22d423f871b0f82 0x6f414b4727900e 0x285c044830b0e6b 0x17fc50a81e31a46) (w 0x125c3c583fd0a7a 0x340c4168c071bd2 0x1c4c02f8ab283c7 0x11b41cd86af1a02)) (q (w 0x14414b471382b6 0xb7c12f82a702aa 0x6d409e81e480a3 0x16a42d5829708aa) (w 0xc2c2f480510bfa 0x8e439a808880a3 0x14f46918cd9142a 0x1e2c24b8050827b))) (q (q (w 0x285c1858d03027a 0x1c4a09ec82d0802 0x1f0422e813d077a 0x38c48e81e302e6) (w 0x24943938be90366 0x22d405a82631a06 0x23bc18c80bf013a 0x160c403815b043a)) (q (w 0x97c2b081e4827b 0x6ce18582970b6a 0x4f64428e0f0279 0x22bc38c86ed0361) (w 0x11b434082730e0a 0x2fc45a811b0d32 0x6c6403815b0576 0x17a41f983fd1729))))))) (q (q (q (q (q (q (w 0x2f6c38a87ad1b16 0x17a46828050854f 0x132c1f783f70f16 0x9ca028c82d1aaa) (w 0x27cc38b88af1b8e 0x1a6619586df0ac3 0x1440b987c10462 0x98c20682a7123a)) (q (w 0xc6405f809d116a 0x56c15d88fb0b86 0x39c071847f100e 0x123424581b101d6) (w 0x23bc05a8d03124a 0x8742c18885027a 0x1e1c011827280a3 0xc7c176822f06e2))) (q (q (w 0x1e84192832b0242 0x24742b086df0d02 0x17c4131840d054e 0xaec47d8319116a) (w 0x2fa407580e7124a 0x201c0ad88ef1a06 0x27405a8051017e 0x160c10e813d110a)) (q (w 0x121c5b3892480a3 0xe0c0be471988fe 0x221409e80510e32 0x8742c1809d016a) (w 0x1cac53b893680a3 0x3474497878d063a 0x4f6076824f017e 0x56c5288a811929)))) (q (q (q (w 0xe0e403817d849e 0x14610e858300a2 0x227c4168ddd0169 0xb1449b473580a2) (w 0xf144f98737193e 0x2a4449f86810762 0x201c0ac8c95151a 0xfdc1f7878b088e)) (q (w 0x22d46aa84cb0f82 0x5d423f80ed017e 0x7b4167444791de 0x82c0a0829b059f) (w 0x29dc1448937138e 0x24bc3c6872b0d9a 0x93c07684471a3a 0x17c44778735110a))) (q (q (w 0x160c05f809d016a 0x276028889f043a 0x132e19b85e70a4d 0x2a9404ece0f0139) (w 0x166c4a340b5816a 0x160e03d81d48a4f 0x29b21ccc3990ddd 0x1bbe1f482311bfa)) (q (w 0xb9c176822f1a2d 0x1ca43d38cfa8e6b 0x12f23bfc92f042a 0x195a3d6c57d14fa) (w 0x10e439585fd14ee 0x3c423c4657881a 0x6a41b48a9288f3 0x2cd240bc50f0a1a))))) (q (q (q (q (w 0x1e7c4ae843901c6 0xf6c45d488d9276 0x24ba44dc5e70c2e 0x138c21148b99a6a) (w 0x29dc38b89c7127f 0x3b4497872b0e46 0x25da4dac0bf081a 0x50c5f18569166e)) (q (w 0x271e2e1882d1856 0x170c27781a309e9 0x28de5528e0e8347 0x28dc477863d0791) (w 0x68427a4a51954a 0x1b544254a6d86c2 0xa3a53ec8690be2 0x3122542c2f904c2))) (q (q (w 0x270c0e94a918b86 0x15a45f14aa39406 0x280e03e8a02966b 0x1f222b4c5690a1d) (w 0x67c63647c99406 0xda45d24a0386c2 0x1e7c4ae8d5e969b 0x2e5631e849096fb)) (q (w 0x111a5e1c63d0bf5 0x162a5edc911090e 0x2f6c4da88b900b6 0x244404e80bf01da) (w 0x383c4bd83368b17 0x20b42c58337910a 0x111a45cca51154a 0x22144da84479c1e)))) (q (q (q (w 0x24944e384cb11f6 0x2944425809d1172 0x2a94483882d1222 0x271e1bb85129173) (w 0x22e655288b914f9 0x2cdc16d81431669 0x22145428cdc8287 0x270c2c58aa30062)) (q (w 0x50c492884b14ea 0xb6c16982d910d2 0x241c4168a511172 0x1b5443442d3954a) (w 0xb4c5528b9485b7 0x162e2e188fa85a7 0x13f42e18c530bf9 0x24bc53388fb0e46))) (q (q (w 0x1034076824f136a 0x244404e882d066e 0x221219bca51154a 0x121c5ed88ef1bba) (w 0x2a944168a51066e 0x2a9442585f105b6 0x195c4da858a85b7 0x244404e844701da)) (q (w 0x23ec28b891c866f 0x277443486a90c5e 0x179c2658885066e 0x212c04e82db124a) (w 0x2a94416891114a2 0x27655282d3172a 0x2a944168de10921 0x2f0c552809d1096)))))) (q (q (q (q (q (w 0x2caa04ecaa5100e 0x2a0413942d3848e 0x22bc271827285b7 0xcde395872314ee) (w 0x15a2223c53f0b1d 0x227a265c1e514ea 0x32a204ecaa5013a 0x14fc0f244fd8abe)) (q (w 0x16b42f58b870bfe 0xc3c0f245698bfa 0x163e4dc8a8a8b17 0x18be1758a2d064a) (w 0x1af232bcd1f16cd 0x118c3f646a98352 0xc3e1878b3a8d7b 0x30122b6c56d153d))) (q (q (w 0xfbc62846d5960e 0xcf445786de9173 0x213a34cc6990656 0x196439149b593fe) (w 0x39c10a8439089e 0x39c202421584a6 0x1b1c4f5440584a6 0x17c420682148cb3)) (q (w 0x1af44204215813a 0x276a4ffc5d70c6a 0xedc3d94a5184a2 0x15b644d856c94cf) (w 0xc42533ca670bf1 0x8ac6d041c18382 0x29d62a68d528623 0xf2468183831109)))) (q (q (q (w 0x29f64778623013a 0x264a542cad50991 0x163c52f499382d2 0x27fe4ff884a8b1f) (w 0x93c17589a304d9 0x3862dd80e09347 0x2d8a39cc0fd0e71 0x18e466c4a8b8762)) (q (w 0x2a8e0bb8c20953f 0x29b256ac63f180d 0x18e46944a6d8b96 0x2cd62578b42960f) (w 0x2192375c33d0dd5 0xcfc67e48658a2e 0x2d8e3108dbe9677 0x33ba0c3c18705f9))) (q (q (w 0xcf452042fd8b9a 0x2e1e24e8cc89483 0x22025cac33f1a5d 0xcfc5ba48818a3a) (w 0x2afe3188abe867f 0x292a28fc51f14e9 0xbbc5e84a4b8356 0x1b5628b86d485df)) (q (w 0x2e4253ac6350ba1 0x2f3a45dc8bb1b1a 0x26344204b7582de 0x2f4649e8e229787) (w 0x1b3429185210b45 0x93c09e8d2d0732 0x9fc42a82eb081a 0x9ba09ec0ed1c22))))) (q (q (q (q (w 0x29dc38b8bb9127e 0x27249fc72b0e46 0x2f8e5528bdb9256 0x2fb65528a3711dd) (w 0x2fa4501872711f5 0x201c0718df302b6 0x285c41689250366 0xe0c44281bd0802)) (q (w 0x1f8c488809d0c72 0x20b427e8aa517da 0xe0c4428401142e 0x2fb43f1809d0c72) (w 0x117438944fd954a 0xdac0f181730f82 0xcdc5f4843701c6 0xc6445a840d0e4e))) (q (q (w 0x24441c1888500a2 0x201c15d815b120e 0x1f8c04e89ff0c72 0x23ea0f1caa510d2) (w 0x18e418c81e3054e 0x2a944ff8bed013a 0xa9e53e892483c7 0x12d427e81e383c6)) (q (w 0x2a9443489ff17da 0x38c0ad8be888bb 0x24940d98727100e 0x221441681bd10e6) (w 0x244404e86390706 0x23ec0f18aa50fc6 0x285c22e85a70b86 0x2fb425a84010c72)))) (q (q (q (w 0x78e552886913fe 0x1a6a1c1c1bd1835 0x108c305834f0bc6 0x1c8c39487170f4e) (w 0x10345f4892f063a 0xd3e1298b3a863b 0x11765528bdb10d1 0x2cec3d08351115d)) (q (w 0x15bc17183bd0c1a 0x16d42a481c1052e 0x3ac1b489850a26 0x24bc21b80e301ce) (w 0xd460de84fb081a 0xc2c11f8099039d 0x5cc1c185b5052e 0x1c6c5c987c10806))) (q (q (w 0x21a441688b5100e 0x249448887e3013a 0x9b204cc47f037a 0x1c5c53b8c03069e) (w 0x27cc139423f8e3e 0x306423684e31c56 0x10ec00e823f0846 0x123404c80e31be6)) (q (w 0x117419b83510916 0x244402888b5081a 0x13ec4ff8bed096a 0x17c409e888503c6) (w 0x1f8c434809d124a 0x9841a34099954a 0x379c1bf8df30382 0x26447d8ca31406)))))))))) (q (q (q (q (q (w 0x17c4492813d110a 0x1f8c04e89ff105a 0x29f40f18aa510d2 0x2a944348bed096a) (w 0x8fe2d882968133 0x9b21a7c4971c15 0x2bbc18f859b06e2 0x3ac49585610f42)) (q (w 0x22d4206877f042a 0x14428b88fb096a 0x4f4442854b1222 0x856552809d0be2) (w 0x8ac173846d19fd 0x56c34c8325045e 0x3ac2b086df100e 0x27448888b5081a))) (q (q (w 0x2f8c20281b1154a 0x249410a848b091a 0x2740288517116a 0x29f4552891d1222) (w 0x2fb425a8099120e 0x78c43487e313fe 0xec467f4099954a 0xae41568423063a)) (q (w 0x1c8c19b87170576 0x80c0e080e30876 0x2614287836915fe 0x249409e8885037a) (w 0x22d420685f114fa 0x2740288517120e 0x23ec552891d1222 0x2642d385ab0b86)))) (q (q (q (w 0x21a45f684b503c6 0x26655287e313fe 0x27fc04c8c8317d9 0x24fc1b68982827b) (w 0x38c07880ef1032 0x17c403e8c4d0f1a 0x27fc02888b5083a 0x2640b784b51222)) (q (w 0x1034434824f17da 0x221404e82eb09b2 0x21a41538aa5027a 0x6c65f684b5154a) (w 0x19d20e0c6390b29 0x268c2f2822f0456 0xd0c40382bb1866 0x244427d851b0ece))) (q (q (w 0x78e492891d049e 0x85617583991075 0xaec5518e151345 0x1e844f5880708fe) (w 0x78c48384791772 0x85407782eb00a2 0x6c447d81c1123a 0x2640b7840d049e)) (q (w 0x2fb425a892513fe 0x244445a8869013a 0x2a9409e88850be2 0x21a45f684b514fa) (w 0x2a944254099954a 0x6c60ad8806827b 0xc46f941c18fc6 0xb546ed81b50472))))) (q (q (q (w 0xaa44d741e3905a 0x36c59689fd0142 0x78c4f688a915fa 0x4f450b830b1baa) (w 0x9642e3882d083a 0x18e404c8aa5110a 0xf22050cbed0802 0x12d455280a1022a)) (q (w 0x2c82050cbed0c72 0x3cc6f982d50336 0x145c4838dcd1636 0x20b4488813d00a2) (w 0x2644428259013a 0x28655280a1123a 0x2642f889df1095 0x28655280a1110a))) (q (q (w 0x384448885f10175 0x28404e87e301da 0x275205dcaa5124a 0x14ec2c6821b05aa) (w 0x20b431c8401160e 0x3b470888ef0132 0x28404e87e3124a 0x2ee55280bb11f6)) (q (w 0x388433f857717a1 0x6c407682eb128a 0x2ec48e813d00a2 0x27405089110fc6) (w 0x1242050caa5124a 0x26405dc13d1c0a 0x50c0a1154a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(5,127008694263955),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(24,96768366002309),(25,108312164221061),(40,74959636293042663605313601),(49,10268844167),(55,779215655408902277),(60,123705327009937),(68,1144045712428351662),(76,1139509667610402836),(78,139094060081216),(80,1144053399412187156),(84,959366236768223379),(88,20605184092936967036127233118293770244),(90,761166618121920597),(93,1139547057314537557),(98,940872213290266487855325290545),(100,13208337187768711176199),(110,116560313385109),(112,140204713124028),(114,1396149973036507155),(131,125352714993749),(134,631424986754742959875395158166),(137,968374537145360519),(154,111225344864161882049978405),(158,2072744),(159,1441187619047448597),(161,9408979015304142626978),(169,129757741392005),(178,12987016787982039588881),(190,26297272815874931079487513),(191,1324114368627269638),(192,218259904036963),(195,1098978926540275860),(201,1315079681447600132),(202,762659319474267695125717221380),(209,76473007717332334281031812),(210,959361289905545364),(211,1026919682631049348),(215,1324087980348203014),(216,136343804190745),(217,72846303851796762539081878),(224,136349642924065),(226,8523413684433464918150),(227,69521167673649411661299865),(228,1035927981732978822),(237,1806001728584532012),(242,102266259734690),(247,11363685274753373192237),(252,105015844151461),(262,1396146124410445839),(264,14295867540),(265,13208337187768711503919),(270,761166616981053492),(271,92919471218836),(274,131957436235919),(278,11601851304241952313836607379128857739730062835729),(285,1085473625552068770),(287,1130507972356915350),(289,134153036538019),(299,1396163716931960851),(314,103366241058964),(318,100617462079638),(322,11437445232199360462895),(336,155039394127890),(337,126035017979635242799349786),(352,14020088513050473668653),(358,262462633392378466706752110620),(359,307041168638452088749129244700),(361,132504104542371),(362,1139514621721690274),(365,1265544484197007380),(375,4685968444562810036279),(378,14462814842529937571886),(379,14757962747159199006766),(380,869299743725289634),(381,106115691282594),(382,7859258840735571787910),(383,1008906931979452512),(386,106113140965512),(387,1720444882952806462),(388,1139547060066328702),(389,105015642783906),(390,1148522920622260386),(391,140200551743650),(392,122105677222655503727239217),(400,1117016417277452494),(415,262474421489161483201370275844),(417,216060880781411),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(423,136354543165644),(425,1459212463857246212),(426,1468220762757849094),(435,1026937276964839556),(441,7424129475846127265390361259204661),(450,1035945575865442438),(453,1031448024155627655),(461,15053020595190753755202),(463,923326993851793540),(465,932334193106534532),(467,986377388634980484),(468,119860593524899),(483,13577312604388730724423),(484,140754132140056),(490,118211594543254),(492,569517103277352646072343863432),(494,1468229559052197894),(502,277330608654923736974124138512),(506,1117016417277452433),(531,14295793812),(535,9445872508401713062036),(547,77380661434357071431966889),(552,127008022667411),(570,262472305868963647901279993884),(577,119688342092277903713206338),(580,14093884496543895789647),(584,16644833365),(613,77077544414110445611589794),(617,623994323798500117755466940549),(619,15436906723),(623,314473646274736963223181312038),(624,1153057857807319136),(627,138553498501205),(630,846844077627690166491336065044),(633,129757741613220),(636,1823994134176776196),(639,1711436585125814331),(655,279808000370424893023302664236),(658,9298240007366002417800),(659,14093884491596093177907),(660,1387199398966370324),(661,1148555905367113890),(668,2271899778577775274351287710793772),(673,1139536611954204808),(674,1080994217999302828),(675,1135039063399170220),(679,108203030288100962167349295),(682,8486322021958314688646),(685,2271904730338006202848682145497134),(686,17114521735),(690,1153061708514443439),(692,633901773675301928530320220322),(693,1144046262788341966),(694,77380661434356521609183406),(695,1144046262788145326),(696,1121499673590669476),(701,96718235024267886302036000),(705,96768365985937),(706,1031427681043259561),(709,1148522920018280610),(711,6510967947954319809606425690505236),(712,1085498366040080493),(713,9445881516150924902576),(721,1945622115810689074),(748,17181942009),(759,1148555906575147156),(761,940942028867007175288410374204),(765,136354474926109),(767,140754468831420),(769,11363577188362718978073),(775,1819509227992162308),(791,38386863053417298511839264),(807,1751936540138848260),(808,1148557009844887648),(809,1769950938648330244),(810,1787965337157812228),(811,9445881522749135487159),(812,11474446833129337110590),(813,1751958533056086060),(814,1842008532686258180),(815,76171329727819428086251716),(816,1878034033519509524),(817,12655038443398636167190),(818,3514653),(819,11843318661460032880688),(820,15237582613718174720038),(822,140754602959008),(823,262460819450183652363227676676),(824,1148554259522642124),(825,3481873),(826,1769972931565568044),(827,128452426897000134244352014),(829,140202162667718),(830,215421214167891416914290016281),(833,3449113),(835,3514649),(836,3547417),(837,3219739),(838,3350811),(839,3416349),(840,148568824309665231264286933004),(841,16980549716),(843,3252517),(847,3252519),(848,30830043577577798159613956),(849,14352044320389790793794),(850,14499618272979467206722),(851,1783483730447679532),(852,127001042673703),(853,1819512527466643500),(854,1842030525603495980),(855,14942340130748496445506),(856,92368775725188),(858,11252991316006586122306),(860,2039989),(861,3121461),(862,11275083861),(864,1035945575193837702),(865,1265547233580154912),(867,3137847),(868,76171329727819427079618756),(870,3547447),(871,1878068121400131634),(872,311998672742776795077575876647),(873,247614304797877565876598923268),(874,34156213174254881670037540),(876,16644022369),(877,954843394345042004),(883,3547457),(884,3187015),(885,3689691126247949647876),(886,3252549),(887,34156213156237184156049425),(888,3318085),(890,3219805),(892,3252551),(893,3285319),(894,3318087),(895,111225344855152483302383633),(896,1896082519909613618),(897,3252585),(898,14610298737421724516418),(899,14905446628856175190060),(900,77378373736312819101745312),(901,864771401797632064),(904,1134987379439861884),(906,1139543212245655716),(907,3416405),(908,77380587624830883626475607),(910,140752589668497),(912,29319919505397767626555414),(914,3449175),(916,3514711),(918,314474553079777614694311190581),(919,1143994578694602878),(921,1080944183911415920),(922,2576145826151573220057150113767430),(923,311992929976338370547801489474),(924,84122774044726),(925,981902380337037398),(928,29319919473846178935898120),(930,3514721),(931,819735405523927094),(933,1035908187637710950),(934,684627416702812184),(936,3416421),(937,3449189),(938,3481957),(941,3121511),(943,3449191),(944,3481959),(948,1008886589873487968),(949,1148550411634622630),(950,172882053839387668386208036979474164097087),(951,810728206269186100),(955,279807698323500495343442067494),(956,3481969),(957,657604719426961424),(960,1153060604975915181),(961,1139527814585942150),(962,138542827675701),(963,51177427936563469212387987540404125700),(964,125908377272456),(965,136354073264332),(968,14056927951404959334448),(969,38388006882169101775986713),(974,123706400776327),(975,3383655),(982,279807698323500492044639010848),(985,77380587633871627583520972),(996,11342733336),(1000,548888),(1001,1040456870329131143),(1007,981897982155882520),(1012,9482747966750479745108),(1013,10939768917),(1019,124826092322162295106363431),(1032,8855473082259450224692),(1035,589329282504243935254789111830),(1038,98964435640381),(1041,1153054010859307215),(1043,77078356133923176916361426),(1045,139104932864213),(1047,16980582613),(1059,14094172729670303096935),(1066,1491011),(1067,38388006967746293205024828),(1074,108505778346419773397311553),(1080,309517049491862665987245850668),(1081,9408924972110828724393),(1088,279807395833728110513388732462),(1093,38387453493361538668937248),(1094,8377088290750082539626954920484946),(1101,1153061709319626942),(1107,108864805871761),(1108,1098981675319574661),(1110,1747442840008957956),(1111,15384967400829514850324),(1113,77380661420846271945867426),(1115,136349240836228),(1116,17181712591),(1117,5192928284428645734138162731270306),(1119,14647012062339038109700),(1125,309521886228262374873621823536),(1133,9408956502805040504967),(1141,314474553079777614144354091056),(1147,28317776302989068642130713966038496449290116964356),(1153,1387212592636117012),(1154,136345146531861),(1159,103367843486942513972305945),(1161,1148557008100139191),(1163,122060220833975),(1165,1143998428126150782),(1172,12618036870511105556559),(1173,136343804420149),(1174,1720444885033271358),(1175,1540282755446382614),(1176,279807698323500494243930701892),(1177,1265563178176659478),(1178,28412966809682178847457288),(1179,11363577188362450542617),(1180,1148536116574019782),(1181,3383639),(1182,3383607),(1184,3416445),(1185,130857387319462),(1186,10330568524683647590420),(1187,14093884496544566927422),(1188,1153061708313116883),(1189,26297162157928485549711380),(1190,1265563178176757782),(1191,1396183508611162134),(1192,13023973324872827199510),(1193,1540282755446104086),(1194,1396149973036736534),(1195,140204713124076),(1196,1153061709319864533),(1197,140202162692249),(1198,3383679),(1199,3137917),(1200,123709488226454),(1201,3456787025699210412184038061023333265229160470),(1202,117112082702469),(1203,138003004956805),(1204,13614260143428863828028),(1205,11363464594523139842073),(1206,11363568183911840456729),(1207,16443154556),(1208,1157562001754161216),(1209,123705327009928),(1210,13208364209916567396422),(1211,1148557009576534204),(1212,16980582625),(1213,136350247157824),(1214,37783433354935644885319712),(1215,1157562001888608320),(1216,12950091770787864870978),(1217,1026937276561793160),(1218,1040455772025577641),(1219,314473646385412920766806753312),(1220,17181909205),(1221,17114833145),(1222,16712081633),(1223,1855536379099480096),(1224,1932097572764778528),(1225,29319919473864323226796049),(1226,141295700901952),(1227,2109625644049759195788039638269977),(1228,1400652473018236948),(1229,140200014823574),(1230,17181360182),(1231,140200014921878),(1232,127008761372838),(1233,38385793119740276307787796),(1234,1720444885033402462),(1235,123709488251030),(1236,115465033918161135642271766),(1237,134154714497229),(1238,1720444885033402430),(1240,122060220317831),(1241,123314603042287727034376258),(1242,1139547611298332798),(1243,14093884498192558989367),(1244,3137857),(1245,38386973832963681350451225),(1246,38387453479834795660148768),(1247,309521886228302928163606331430),(1248,1153060609606557877),(1249,869296994543542434),(1250,140753663434912),(1251,130857387548838),(1252,14130714927699797540944),(1253,3023207),(1254,136905640345652),(1255,6715303975492518330420),(1256,16711122996),(1257,1116976830227316788),(1259,1153060608666992819),(1260,100617260679231),(1261,262470492037476332793191841836),(1262,16980549684),(1263,9150409318808891129956),(1264,1098995419684708499),(1265,119860593524904),(1266,968383332164452484),(1267,16980582593),(1268,111225344864159682825683021),(1269,14093884491596093440062),(1271,13758939272),(1272,127008760733831),(1273,3416373),(1274,1265544484197122068),(1275,1535760461839237140),(1276,1135012665723887680),(1277,16912228437),(1278,855784546259771542),(1280,106115154460822),(1281,1099005318040723589),(1282,136903627808916),(1283,123709488152726),(1284,116010759012502),(1285,1139534415481462938),(1286,1531270607113969684),(1287,1148550411231821977),(1288,38388006967746293205024816),(1289,125909249728676),(1290,140754468831411),(1291,9445872508950126370985),(1292,1153061708782878910),(1293,115465033918152339079282710),(1294,14020088513050473963580),(1295,1085473624411127944),(1296,1607853794636169276),(1297,2040021),(1298,1445688469291941908),(1299,84122707067025),(1300,792359005287492328951701315644),(1301,9150670551779823460556),(1302,38385793119740276106379296),(1303,1031448573777313925),(1304,1724930340168548422),(1305,1153061709319880926),(1306,38387896201690914952200230),(1307,16979337301),(1308,1396163717401862163),(1309,869298644079460514),(1310,38388006967746293204910118),(1311,1387141674270367780),(1312,32040223973969267557703684),(1313,7708197100478707265419444872511524),(1314,1121496924677243028),(1315,12618144956902162448454),(1316,11806488200064608370720),(1317,108210298305266000844955695),(1318,1396149973036736550),(1319,492738522240456913618874048534),(1320,2150158270771006118239079124811820),(1321,11437553318590417379366),(1322,83569393967128),(1323,17181909173),(1324,6937351691901245574964989965533191),(1325,8855464076159572877366),(1326,19647332235247982129479712),(1327,19647332235247982129446932),(1328,1153054011731607725),(1329,869299194305052817),(1330,37783433354935644281241632),(1331,77380587633871627583520977),(1332,11437553318590417354774),(1333,38388006967726499579748405),(1334,125909249466501),(1335,17181909221),(1336,1121526064957112516),(1337,1098981675453816996),(1338,139104933019873),(1339,3547445),(1340,108312969494662),(1341,9445818439364976591008),(1343,1157562001888608368),(1344,2531609),(1345,1098977826827509908),(1346,77380661411830275524624544),(1347,15237582613718174720022),(1348,105559626096665),(1349,37934560591878),(1350,26297272829385728552280084),(1351,2810165),(1352,1139543212245663908),(1353,26297162157928486757777430),(1354,846811137941312940441556729943),(1355,1135007166018068534),(1356,105559626522688),(1357,1445673074249859080),(1358,19647258394216945212899348),(1359,1139543211977056432),(1360,628946084029577244384978870422),(1361,123709957546129),(1362,2072825),(1363,106389641590200916993515552),(1364,118210453495986),(1365,1540278906014556182),(1366,19647258394216945212899336),(1367,1148555359906676919),(1368,1153054010859167904),(1369,10330415389651463372805),(1370,18135842874288826065534996),(1371,93096585827831583955394585),(1372,11275313249),(1373,1144031964371361887),(1374,9224471039422963835027),(1375,17114603713),(1376,138552693194849),(1377,2039905),(1378,16710901845),(1379,116559507857505),(1380,122060220833942),(1381,14020088513050473570349),(1382,79171347292193),(1383,96718234826099057001496593),(1384,136902083248192),(1385,116556621946964),(1386,1121528813467713696),(1387,76171329511625752231428244),(1388,314474553079800153585719427120),(1389,123709488234656),(1390,1099004218328064164),(1391,139646433468501),(1392,2039934),(1393,11806479192864883712025),(1394,123153691705429),(1395,13134568226422339821604),(1396,13208364209916567248966),(1397,124825649627337670324174870),(1398,38388006967746293205008422),(1399,14093884496544566927454),(1400,127008694296791),(1401,19647332235236435579535368),(1402,136905574195425),(1403,123709756727494),(1404,767600205018356607902101684246),(1405,11474257655553352679453),(1407,1144046262788087982),(1408,1153060609203863739),(1409,67964043233924354043150126101660057604),(1410,19647332235236435579551764),(1412,108203546882508916916019270),(1413,140752589529248),(1414,9445746381770133438626),(1415,1153045214095081632),(1416,7748727289405614060789395989651478),(1417,87971199107205),(1418,2040037),(1419,84631817960028642350407700),(1420,100617259835415),(1422,1148524020133937318),(1423,8855473099851636269140),(1425,1153054011731746992),(1426,130303671771268),(1427,1148541614467629206),(1428,1153027618216861757),(1429,11812544675),(1430,76473819180408546650243222),(1431,13208364209916567396390),(1432,127007552766087),(1433,1148541614467727510),(1434,9408979020803177095330),(1435,1139516821281816738),(1436,38387564200851427920691238),(1438,106115154362518),(1439,1135033556780195901),(1440,9445818439364506919072),(1441,9408979020803646857378),(1442,9408979024651468054709),(1443,136354408882380),(1444,14942159953224739758086),(1445,13208440776058035019846),(1446,1026937272400904263),(1447,1144038015041675390),(1448,83571273015320),(1449,15385134050510079828018),(1450,14899929223),(1451,208924121587772),(1452,14020097521898996146236),(1453,940910600596194861120471334972),(1454,1117010918779699332),(1455,115464222261428487545389103),(1456,127008492937429),(1457,1148557009375305909),(1458,1148557009375576286),(1459,1153061709319749815),(1460,13208337187768912715823),(1461,11954053159750426206212),(1462,13134568226422474448964),(1463,9445881489759759950000),(1464,139102651064468),(1465,210015244607582),(1466,140752589545625),(1467,134702322122836),(1468,130857387704535),(1469,115465402853049207104331808),(1470,124826276857169123925016614),(1471,968378385771675814),(1472,118207567093831),(1473,1720444884026376251),(1474,8043748802220791185540),(1475,1040455223410442393),(1476,1148557009375109293),(1477,1139544861982556347),(1478,1860056473280430142),(1479,1139548711078707404),(1480,77380587633871624294744226),(1481,16644120592),(1482,32040297760945562395926534),(1483,2941239),(1484,15827450544176243048456),(1485,140202162446517),(1486,1080983771162443888),(1487,38385793119740276307787798),(1488,7859209291242790887558),(1489,118211795656837),(1490,1026937276561686660),(1491,13960265861),(1492,1026937277233332422),(1493,9002970490152766840979),(1494,1080995317645164735),(1495,77380661434356521609445582),(1496,936857587298787463),(1497,122060220588167),(1498,1144046262788145329),(1499,9445881522748665798861),(1501,1144046262788169905),(1502,7261894951168312449307894763348000),(1503,1468220762757849127),(1504,11437445226701466550279),(1505,136905372270688),(1506,13208337187768711651407),(1507,2089209),(1508,14020088513050138124341),(1509,16712081601),(1510,1153045214564835488),(1511,140752589545632),(1513,8276094665860639745236720700375072),(1514,140204444647649),(1515,99516540985477),(1516,9335178535360469500129),(1518,134705275658393),(1519,16912810081),(1520,13135149190774271000644),(1522,815239503753126021),(1523,139104933019841),(1525,16980582641),(1527,7785255666367503343748),(1528,87971198992519),(1529,968361891083649159),(1530,1121526065091354820),(1531,118211795796118),(1532,14093884491595489370191),(1534,314473646385435442613838397520),(1535,134154848739524),(1536,15369674962),(1538,13134590746619634556964),(1540,12617964804669589348377),(1541,1387141674270367764),(1542,134154714497157),(1543,136903493566597),(1544,10330415389651731947542),(1545,10330613566177009647636),(1546,26297272838392927807053849),(1547,103670074941846170930438166),(1550,140753663434974),(1551,123709957996689),(1553,9445881514501254799550),(1554,125908377288852),(1555,14295441541),(1556,1153061708514320574),(1558,1787984030600568836),(1559,139102516822164),(1560,2924853),(1561,36875853429412795251048468),(1562,1544801748974714930),(1563,761192459732680849),(1564,1148557009912316094),(1565,19647332235249081641074710),(1566,309504657153557798708773650454),(1567,16711950529),(1568,1153061707440586897),(1569,122060220809351),(1570,1080994217999245484),(1571,122060220833927),(1573,118211594215559),(1575,1148557009375518910),(1578,77380661420845722727334094),(1579,115457101809195093984813111),(1580,1387190604416909365),(1581,139102516822221),(1582,139102651064525),(1583,7121289985950399873177),(1584,15385134050509878386741),(1585,11806479192865823236121),(1586,15101255815),(1587,761196308224704647),(1588,15369674900),(1589,125908376821907),(1591,114362498228377),(1592,1153060609204256979),(1593,11437553318590417379350),(1594,93696436884977388666396697),(1595,11806353092076257116189),(1596,15369691349),(1597,122060489285782),(1598,87971199107207),(1599,100616052613255),(1600,123706400776342),(1601,123707340431513),(1602,114362364010649),(1603,116011228913814),(1604,139102516822212),(1605,1040432131183288470),(1606,123707340300436),(1607,132502493905041),(1608,92919471218838),(1609,96718677692073663508422681),(1611,15237433991081509568534),(1612,981901280825409620),(1613,14056991010046415265854),(1614,1837528577726857282),(1618,1148557008301613246),(1619,123709689569415),(1621,15237433991081979469849),(1622,2150175607069896720337864199553028),(1623,1026937277165666436),(1625,1040435979809603753),(1626,96768365985945),(1627,815244452427899013),(1628,72846082459332233862955144),(1629,1098994319703179412),(1630,1153061709319676092),(1631,130857387729111),(1632,4686022490505305563183),(1633,11474446838077608960055),(1634,14093884498193632993367),(1635,140204444229813),(1637,3023169),(1638,134706148204710),(1640,5436399685),(1641,2515281261345065992355733280669724),(1642,7748752081750438496603893685411872),(1643,1148557009173881015),(1645,13245334269153927553118),(1646,136349240860804),(1647,11363649242107861958661),(1648,1148557009174143198),(1649,9224471041622993944754),(1650,257522057164172478927826354196),(1651,1153060609002479789),(1652,1324087980348203017),(1653,12617996332616565071891),(1654,824251651548455047),(1656,837766848812695697),(1657,1013427027099984005),(1658,1148555359436914863),(1659,1121523313090568342),(1660,13577312602188096593959),(1661,1720444884026613847),(1664,15089828501747556081668),(1667,124808865546388),(1668,1585320401457225760),(1669,12876304794493026664514),(1671,152464114477142015958780054190553332850734),(1673,1724914395572043808),(1674,2435051291319650533380),(1675,32038674285319895036256262),(1677,14093884489946423287870),(1679,140204377366732),(1680,1008926177124515936),(1683,122060220588179),(1685,119687567288493311217205314),(1686,11437373172956055117849),(1688,87971199082632),(1689,14093884498193834369086),(1692,959354691828908165),(1693,15237433991081509568537),(1694,1711436585125765173),(1695,11806425149670294937632),(1696,7342691439533838475398),(1697,139102651064453),(1698,123707340300424),(1699,114362364010641),(1701,134702926586022),(1702,14093884498193834369118),(1703,11806353092076257017881),(1704,123709488251078),(1707,38387453493357689371549721),(1708,32040297616812779986280454),(1709,14905541226988472623148),(1710,7748766872050630666602952947974206),(1712,119989097627488584571437060),(1713,959350843336884357),(1714,869287647083937940),(1715,1148557008301703358),(1719,633901773896676373164203974865),(1722,140752589553809),(1723,14093884496544365289527),(1729,11363649248705133256724),(1730,7305658333200229924999),(1731,14610384314611207356482),(1732,12752183459),(1735,981897982156111924),(1736,104465886920839),(1739,140200014921894),(1740,13208620918393929523301),(1743,1387176309222187044),(1744,14905446628856040955950),(1745,1134975281522974741),(1746,108864805871769),(1747,8264952076524132671509),(1748,13134550211474074664996),(1752,761196308224704657),(1753,16644022357),(1755,10330320810210796642311),(1758,9445881522748867354829),(1760,9002857885317668905129),(1761,119860593524764),(1762,1932095923027591238),(1764,11363649248705133297709),(1765,1040432130579153043),(1766,1040432131384615062),(1767,9372026980360896454806),(1768,1324114369768120326),(1769,869294794445946934),(1770,104465886945415),(1771,16376037428),(1772,136349710737540),(1775,8449478080004202184840),(1777,14093884496544566591535),(1783,8412526042313049579686),(1784,9335137974922853712048),(1785,136351724003460),(1786,1121520014353891380),(1788,136349643087893),(1789,17114800353),(1790,13023910283276955811888),(1791,136902151168150),(1793,138555108794397),(1799,16643792981),(1803,19647332235234786312110100),(1805,136354475253845),(1811,105561505570880),(1812,139104932602037),(1814,6937351691901245574968838457573383),(1815,8438495061204280295303905735229444),(1816,34155954870289456265691158),(1817,1008859097451470873),(1818,6641517000300547833908),(1819,172884213794315999365151217887529065201710),(1821,136901278072884),(1822,16980017204),(1824,16913465429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e1fb83ef001d 0xf22079cb970a0d 0x347c45941e381da 0x2d8c5c486210bce) (w 0x264050891d105a 0x188c0f14215954a 0x56c08d41e391de 0x11241d88736854f)) (q (w 0xf1445a8911151a 0xaa6403815b182a 0xc4c18682d51b81 0x145c48381bd051e) (w 0x20b42f8825913be 0x383c0f143138b8e 0x2740288313110a 0x2a9404c80a11222))) (q (q (w 0x1a2415383c883c7 0x27420684390e56 0x201c10a813d03c6 0x28451b88ef0c46) (w 0xaa41e441e3954a 0x14418988850c0a 0x85409e8911013a 0x28451b88ef0c46)) (q (w 0x1460f18aa50132 0x188c2708bcf1509 0x163c192409991de 0x5840b387c6813b) (w 0x265c2cf8a928143 0x154c4de413d81da 0x856261812e83c7 0x24f449d86831c59)))) (q (q (q (w 0x21a2154c6dd0dc2 0xc4e5528051120a 0xc76117822b0d59 0xc4c02880bb1bf1) (w 0x125c2644051954a 0xc4e15d87ec8177 0xc3218fc37f068d 0xcde3108c4f088e)) (q (w 0xcde19b818910e5 0x152414b82e30c19 0x38c28885130b6a 0x2574523843906d2) (w 0x7921a8c4871276 0xdb62e382d51602 0x6140c4876b1065 0x16b42d385fc86e3))) (q (q (w 0xe660718c808707 0x38d21decd6f0725 0x29fc2e743c981f6 0x18cc4254405924a) (w 0x1a4c2e7884a888f 0x111e223845d80a2 0xc1c3038b7b0ed9 0x1d243d48d0916e6)) (q (w 0x46a1a0c3410b32 0x2642236c0e3129a 0x78c35544799366 0x78e15682b91ab6) (w 0x3ac02189330235 0x9cc0c88786892f 0x33ec4ed44e19b06 0xcac1f08579045e))))) (q (q (q (q (w 0x1d1436f8d09097a 0x1adc35f89f312ba 0x27417382ed09c2 0x20e40b384970626) (w 0x10c455d884f108a 0x112c21b43139092 0x125e37e86af07ba 0x10e20f1c31103c5)) (q (w 0x1abc24b844b01d6 0x138e6ad809c892f 0x12f41f0849703c6 0x24ec3a48d831a12) (w 0x1a0433f868913e6 0x2aec42483130242 0x20e44228843109e 0x59c27d84310c3e))) (q (q (w 0x111c22e88351096 0xc4e4bc88c283c7 0x212c41e882b1081 0x1eca0f1c05103c6) (w 0x78c3e544478bd2 0x7ec01b81a483c7 0xd745098a710346 0x1354028884b107a)) (q (w 0x37f425e41a383c6 0x1960328d84834b 0x20da0f1c3031135 0x68c028869317ce) (w 0x50e0a189768347 0x28bc22ec037084d 0xd3c26444fd86ca 0x23bc31e897b1616)))) (q (q (q (w 0x68c425451b913e 0x14ee66a84bc8347 0x1960e1837f00c9 0xca20e1c4031ae9) (w 0xc466ad83250622 0x9b42a984971b41 0x26a45fc8d09097a 0x25741a8874912a6)) (q (w 0x19fc34489f31276 0x121c071811b0d02 0x262c46688d31b9e 0x230c4478beb02ce) (w 0x13ec45288c9119e 0x1c6224bc1bd00a2 0x158602886930ba6 0x15de2d880e31915))) (q (q (w 0x19fc49d895d1621 0x227c49281670236 0x15842f385770ba6 0x14434983830bfa) (w 0x24ac1364383837a 0x158644f8297049a 0x2494243892b0139 0x38c2b082e3062a)) (q (w 0x158644f8167037a 0x15cc1a0c40f0681 0x249432584870872 0x76c17b4577913e) (w 0x9440edc1e90456 0x9b41398a9d160a 0x59c48888070576 0x15dc19b891d0c0a)))))) (q (q (q (q (q (w 0x46c33f86891276 0x288c44f81670ac2 0x68c24b84fb0706 0x1684236829285ef) (w 0x792236c26d049a 0x76c58242198432 0xa4c48e80e3153a 0x9442438925066e)) (q (w 0x6f4136846d049a 0x227c0b3891104e6 0x125c17b82ab1446 0x7fc16f41db8346) (w 0xb8c14b825f142a 0x38c1c182ab064a 0x174c44f81670236 0xbde0de80510d26))) (q (q (w 0x192c2b9834106a1 0x227c0de84fb124a 0x132c03788b68683 0x9841f487c100ca) (w 0xa4c48e85b504be 0x6f425e8341066e 0x7d40e74065905a 0x73a037c1bd03f6)) (q (w 0x1bc30081f303ee 0xa4c67a825f03ca 0x11fc24389250bce 0x46c02d80e300ca) (w 0x20b444f81670242 0x1d1436f82f71446 0x1afc4f98a770d0e 0x14434981db0d6e)))) (q (q (q (w 0x1960d18497037a 0x125c0328a2311dd 0x1443498dd70346 0x144511887480cb) (w 0x1e2a032c065110a 0x1be2d785e918b6 0xc2c14b825f05bd 0x1bc2fe85f903fe)) (q (w 0x29d441681bd1172 0x2a7c1f98b8e839f 0x7fc1208a170bf2 0x20b40de85690366) (w 0x53460e41b394ea 0x14434981b3138a 0x280c03a83bc829b 0x22e46f9806f06be))) (q (q (w 0x233c0a68a75039e 0x536028869314ea 0xc7a0d9ca751255 0x16dc1308985181a) (w 0x378c27041cf8b6a 0x1b7c2cd895d13e6 0x56c1928a5f0dba 0xa5c47d82e3100e)) (q (w 0x38c07581b31542 0x249445a8911037a 0x20b446781cf123a 0x76e028869314ea) (w 0xa5c1718e17100d 0x29d441681cf037a 0x10541bb8320839f 0x1d4606838f0726))))) (q (q (q (q (w 0x6cc0e78df306be 0x1a4c53a88cf03b6 0x18e4311886900a2 0x6ce028869314ea) (w 0x227a0e7c05b1535 0x1443498a750366 0x20ac43a414d829a 0x144032814d110a)) (q (w 0x270c01840658346 0x2cf41478df304be 0x2f9c41681bd0602 0x2212018c0510d26) (w 0x1a4c032803117ce 0x356a018c1a300a2 0x250c54a4065845e 0x181c17185490a26))) (q (q (w 0x121c1a88599060e 0x26120a6c95d1276 0x1aaa0d1c34b068e 0xcaa0d9c2af057e) (w 0x1aaa032c32500ca 0x13aa0edc2b3058a 0x16bc5ec41f5804a 0x22ea0fbc53d18b6)) (q (w 0x7ee2f386230946 0xc4403281d71b41 0x75e128826c80cb 0xc43ea8a230fc5) (w 0x1044350403180a2 0x325c35489a883ff 0x20ac4474297921e 0xa9c3fe42af913e)))) (q (q (q (w 0x7fa159c0ed1826 0x32ac64b843905e2 0x3b413f88551276 0x20b40fd892483ff) (w 0x206c0fd88d285bf 0x14434982df1056 0xc6c29481cc83f7 0x240c07042df844e)) (q (w 0x7a419540e191e6 0xd3a15cc2b904e6 0x100c263839306ae 0xacc4bc88cf0f82) (w 0x55c08e805b00a2 0xc4076811b02c6 0xb7c495832a8567 0x1a044f988ef02ce))) (q (q (w 0x6a469686870dca 0x31cc0fd824f0512 0x3b4159867f127a 0x22042c042df8062) (w 0x6544d983730636 0x10f4207848504da 0x5fc00080491812 0x10143b886970d3e)) (q (w 0x17c448c86ad0d4e 0x144349827f10aa 0x3b4639824f0512 0x669682e905ca) (w 0x11ec1ee86fb0e61 0x12f4207896d0092 0x11fc21c843d1a12 0x59c15c80011872))))))) (q (q (q (q (q (q (w 0xb8c0fd82df01c2 0x1d24696828918e6 0x24f449d87790dca 0x1a14343868913e6) (w 0x17c415986810cfe 0x93c07684fb00a2 0x257414b40018062 0x38624380ed1276)) (q (w 0x38433f8a890235 0xabc44985d1132a 0x3b42f88001113e 0x601880510d26) (w 0x12d431e85d10a35 0x65618c80510d26 0x3b408d815d100d 0x19fa0fdc19511de))) (q (q (w 0x65447781fb01c2 0x6540a18924832b 0x1a4c0008be7105a 0x21b2000c03100a2) (w 0x304c33f80e11316 0x2f9c415885310ba 0x3b4000886910b2 0x602886930062)) (q (w 0x19fc49e8c731369 0x1a4c07688411826 0x4018884b12f2 0xc6000883700a2) (w 0x1742070c0011095 0x38431b80510d26 0x600088350062 0x1f8a018c0490879)))) (q (q (q (w 0x20ac3ea40e18002 0x2b0c3ec414380a2 0x600080e10286 0x201a070cc69085d) (w 0x600081438172 0xea400a80190689 0x21a20cac36506c6 0xc40ff40018002)) (q (w 0xc649d80ed192e 0x286a000caa50001 0xbac6398c170d8e 0x152455741fb890e) (w 0xa5e207843883ff 0x19e406342af8916 0x1f8a063c7d10c9e 0x1443ea882f0002))) (q (q (w 0x8c43d742b38002 0x3de07b8dca85bf 0xbde06680d30ed1 0xc1e1da83d30029) (w 0xc460b786391389 0x1e2a18dc0cd0e65 0x2a04605431f88aa 0x1f2440643218236)) (q (w 0x57405c8ab4866f 0x13b21a0c24f01da 0x1a0433f89f31276 0xd8e05c83518236) (w 0x10b21b2c19704ed 0x3c00a834901b2 0x15040ca83a90032 0xc5c5c843738b8a))))) (q (q (q (q (w 0xb6c09043178bce 0x304a16dc2bb0172 0x93c15d80b913ea 0xa242ce80f28707) (w 0x3ce09e85a11526 0x159209ec5af0849 0x3b407943b58962 0xef6379835281e7)) (q (w 0x3621eec3ef0989 0x15142ff43f3813e 0x1ecc2d882d906ca 0xfdc26243658b8a) (w 0x10b64cc8d2c880b 0x6541b98c711911 0xea41a441958b8a 0xdb6673836c885f))) (q (q (w 0xed661483b50b15 0x10a4093841717dd 0x3d41a2446d984e 0x309c236842701f6) (w 0x2560b8809488db 0x2512058c0b70161 0x166444640b782ba 0x4f42fe417195de)) (q (w 0x90c407413d8b8a 0xc9411787068487 0x342c23d44978656 0x257449d853a88f7) (w 0x10e40238b948963 0x76c1364047886e 0x12f422c89b283b7 0x13b62a58cfa8997)))) (q (q (q (w 0xc6a28dc2450b05 0xba469f431b81a6 0x1abc294c4970366 0x1eac07e8c368a77) (w 0x3bc6b0453d8fe2 0x15060d9849681df 0x30422b0c4670a75 0x2bc32e456581da)) (q (w 0xd741c64569817a 0x15e61328c048aef 0x160e2ce84330a05 0x7d20b8c95d02e1) (w 0xd220facab30322 0x624509458b801e 0x17140fb458f8306 0x6ce5a481b283ef))) (q (q (w 0xc5e31183171949 0x13e1c9804f0711 0x4f22cac1751389 0x18f41b282d906ae) (w 0x3ac1b7843c86cb 0x10462088cea8b3b 0x56c1538b490a81 0x3ac1b78aea8a83)) (q (w 0x2bac14185088b3f 0x38b42a042838f3e 0x15061228a628a13 0x227a04dc09b018d) (w 0x29722d7c6330c76 0x9aa2d8c2bb02c2 0x1a740c88675055a 0x3c46e4817f0d42)))))) (q (q (q (q (q (w 0x29dc5268a39050e 0x10fa0bfc24f0d9a 0x1cc6b145b78936 0x173e209843e8b87) (w 0xa422e8c5a9087d 0x37fa2e9c2e30222 0x117c06345f98222 0x1f4432a87051b0e)) (q (w 0x23c431f891e818f 0x1e6c06286088bfb 0x268c35b8a7712ba 0x17fe2ee824f04da) (w 0x2342303c35d17e9 0x230c234860b954a 0x187a33cc7f90c3f 0x187e07e87f912e6))) (q (q (w 0x2bb4466898d0cf1 0x16ec46288d1057a 0x1ae42ea8b1510b2 0xa4c44788d30352) (w 0x1b6c1308a01133e 0x231c30f807100ce 0x137a30fc0fd19ee 0x8ea26fc2f10356)) (q (w 0x2d0453d8b0d05a2 0x19e63118bae8477 0x17a42008c0114cd 0x282c0a38c7a8d2f) (w 0x105434b44c98992 0x237a34bc8cf0d26 0x131434b80510992 0x160666585808993)))) (q (q (q (w 0x16ec2008a6f14cd 0x132626284c90bd2 0x22141278afb18e5 0x237c02886928d2f) (w 0x1a6e1ba843e8d33 0x104c6a180d9185d 0x1bee3a88b6c8de7 0xcb619689fd166d)) (q (w 0x1a6a37ec051107d 0x2e9c1a4469b8932 0xdd434d8bb31a4e 0x2f32389c49907de) (w 0x2c2c4f187198932 0x1bf637e883c8e37 0x1c7e39d80511931 0x1c6c393c4930991))) (q (q (w 0x2e146d281790c7a 0x5400c83a9068a 0x1c643938b0b001e 0xd021d4c63d02f2) (w 0x8408d47198592 0xdbc0794021823e 0x11941cd40f3835a 0x1c6e24d8d66835b)) (q (w 0x141a09cc13905c1 0x8ac1f640438086 0xd2421f42298452 0x177446542e1868e) (w 0xf944f443ed85d6 0x1cde31f8a568e63 0x20f239dcb8d0db9 0x147c2be461f8c3e))))) (q (q (q (q (w 0x10b6127842c8ed7 0x74467680710345 0x14420d1c0f7037a 0xc8a3b6c1850312) (w 0x26042474771857a 0x1dfe24d8ce0891f 0x269a3c6c34d084d 0x171c12147ab8b52)) (q (w 0x90a2e3c80f05b2 0x2b72121c2ab057a 0x13c42a381890306 0x16f40c4818303be) (w 0x14145df850289e3 0x3400b88b68a8f 0x1ec12547af8026 0x15cc40681d11656))) (q (q (w 0x7840c2818303be 0x1d445738cde83bf 0x204a125c19113e6 0x118440d45c78b8e) (w 0x1ebc4f388311446 0x2a3c60441df83be 0x77c61f881e8f5f 0x1f260ba8b0e8f8f)) (q (w 0x15cc3148aff0ed9 0x175c0ef881f03c2 0x6260c481850a1e 0x152c2ee89690afd) (w 0x207a3b6c52f0a2e 0x20323e8c5c117aa 0x20cc3b68227039a 0x60c2e082430fa2)))) (q (q (q (w 0x1f1c38581df030a 0x3400b81890e96 0x2e0a0c2c8310026 0x362468b895d05c6) (w 0x81411780490f1e 0x1db44ba8a1d0e8e 0x152c2ee872d15da 0x145c412881510ca)) (q (w 0x1c2c15e81890e96 0x4c00680170f8e 0x6245ea88328313 0x206a0c4c1df103e) (w 0x1dbc0c485bf0fd6 0x3400b8831030a 0x13c441041858026 0x207c4bc8573030a))) (q (q (w 0x5c00988b703be 0x58c1954185801a 0x100c56d41898462 0x6a428a874a83bf) (w 0xe9c0ad8dc28487 0x13c60c2839f0746 0x13c43ef80ff140d 0xe7c1d18347074e)) (q (w 0x5846e144f1830a 0xe8c1d384f11a42 0x30f2278c185073e 0xd1c33d4515849e) (w 0x110a33dc1850692 0x6141a483470222 0x27ac2a482428e97 0xd1c1a589bd0cd2)))))))) (q (q (q (q (q (q (q (w 0xca436e895d030a 0x11fc170424385d6 0x229c3bd4669830a 0x1ac433482430462) (w 0xd1c1a2874b0e8e 0x19ec39784f1030a 0xd1c1a2838e8487 0x1434110856e89e3)) (q (w 0x118436d46698a22 0x16ec2df87110cf7 0xe7c1d183a70f16 0xd1c6a84747830a) (w 0xe8c3a38d210692 0x17540c283a7073e 0xe7c1d383a30f16 0x17342124747830a))) (q (q (w 0x197e2de865e8e97 0x367a3e3c0e71a29 0x1f4656582c7031e 0x10223efc5bf116d) (w 0x1fae1c4838f00f6 0xd142158da501b1 0x1ac41318349068e 0x2a6a215c1850fbe)) (q (w 0x2fc15e818902c6 0x30fc3a6877b0e16 0x1fac02d807d00f6 0x1c7c388878b071e) (w 0x15cc358842b0db6 0xe9c3a38347068a 0x10ae0c2839f0746 0x22dc21586b90edd)))) (q (q (q (w 0x1ac624c8c428857 0x10ea385c4931885 0x188c264471f8b32 0x13441098bbc8993) (w 0x2e74007842a8427 0xfdc65380190e8f 0x10343d789368e9b 0x1ebe1bb8ba88ef7)) (q (w 0x276a3efca2311a5 0x56c16d47eb88e2 0x117601d845c85b7 0x3b451f8a81023d) (w 0x204e15e8a5c901b 0x9ac40ac59b1439 0x1d643aa8a770f2e 0x10fa40cc52f180a))) (q (q (w 0x111240dc50d07b6 0x2eaa410c3d707b6 0x2e52412c4170b9a 0x36dc119482f878a) (w 0x19d427c86b301d6 0xcac19282070d56 0xb0c0af832a9063 0x20de2498c7a9067)) (q (w 0x29dc3cb881504e1 0x14bc60287590eaa 0x11ac28f877684e3 0x14bc50e8d3d0bbe) (w 0x15522efc51709a2 0x14923aac1d11896 0xd840a9839307ee 0x105c067842882a7))))) (q (q (q (q (w 0x7a413947778b9a 0x2e452f479783d6 0x182241cc24f02b6 0x257406389b70796) (w 0x1b7401480b3008a 0x204c52f8c3b08e2 0x17741278a2d064a 0x31e16182eb1072)) (q (w 0x204e4c58bd511e1 0x3a2c9c62d0b25 0x1eba1bacb8506ea 0x1434334839d07a6) (w 0x1db45948a108f5f 0xb8c64d85f69077 0x89c19d83390556 0xcee2ee852f1076))) (q (q (w 0xc9c201815f0f61 0x1fbc01c82eb0726 0x5bc07e821f10a2 0x5dc097432780e2) (w 0x8c40ea87b1006e 0xc9a41dc071044e 0x14bc2fb879b0dce 0x20d440e883b0bba)) (q (w 0x30fc4298b1510be 0x21b2193c5d5139a 0xc9e6fa83271bf6 0xc9e193816f1625) (w 0x20ee4be859b1875 0x2d2a421c55110e1 0xc9c1e4484590ca 0x1ec416f8832864f)))) (q (q (q (w 0x1e6c03c8c810dce 0xc9c3f7881d143a 0x214c31a886b0bba 0x219c314886d0c86) (w 0x2c5442f85d70c7e 0xb7e1758b3880f3 0xc9e410814b0999 0x1a9424185e315dd)) (q (w 0x21aa1e4c6f70df2 0x2406c46a59c7a 0x26ac34d8d8e8def 0x354237cc5bf0826) (w 0x15cc26c87af0b66 0x38ec57886f906f6 0x1fbe0ba833a8df3 0x14bc410c51716d9))) (q (q (w 0xdec5a588609093 0x169c2ea486b86d2 0x7760ee8dee90e7 0x151a440cac310d1) (w 0x30fc42e43c98792 0x16e22a3c8691102 0x27c051844108a6 0xf3c4a489388147)) (q (w 0x24a44ed445387a6 0xd742d9865e8b73 0x25746ae465f984a 0x2f02446c54b0f3e) (w 0x4243b7489b8192 0x229e07f83048edf 0xdec26a82210a21 0x35da2b5c56b0ade)))))) (q (q (q (q (q (w 0x12468b48b3929e 0x232e2018c409177 0x2fba33cc49b0cf1 0x12ac5b2407380e6) (w 0x7f404145638ac6 0x98408582928107 0x1bee37d877483fb 0x25d2481c9cb0af9)) (q (w 0xd1a482c8650a2e 0x173c6238ac9013e 0x43e087876e9267 0x2ac2107c20f0d55) (w 0x4437b476f8c8a 0x10946a084548023 0x124c24c8d8e8def 0x24fe2d284549273))) (q (q (w 0x2eda4a1c5ed18a9 0x88c51949458c42 0x25262f386191722 0x104c60789331409) (w 0x171431089489267 0x1d444a085f2929b 0x88e111856e8be7 0x152c28b86fb0afd)) (q (w 0xd54374870c8df7 0x1241df823107d6 0x14144828bfd15b2 0x13442a5851710ca) (w 0x1aba1aac52f0bba 0x17dc2468d5b0766 0x1e6c67d89a50c12 0x177435b8a7712ba)))) (q (q (q (w 0x12c624384b0877f 0x7ce15281f30431 0x66c0de8cb71489 0x1f5c05c87fa8433) (w 0x1ba615b89da854b 0x1baa1a9c02506a5 0x11da375c4230762 0x143a1cbc47d072e)) (q (w 0x28bc1a244778446 0x10ac399447d89ea 0x172c23e81a109eb 0x11f60c288288343) (w 0x13d2386ce41119d 0x14446f473386fe 0x97c0fc4905919e 0xd5c1fc839283f3))) (q (q (w 0xe741d084b2929f 0x6141b888288967 0xa1c6e88288830b 0x108e4fb842286e3) (w 0x78a34cc5bb0d31 0xb4c23e41e38c4a 0x20a62e689e085a7 0x132248bc49d122d)) (q (w 0x5b463344c9892a 0x106620c870a92d3 0x114a0efc17303bd 0x29ac39644538956) (w 0xc5e2d483168e17 0x8ea1c0c3811035 0xebc669423b8c8a 0x7660ec82288e5b))))) (q (q (q (q (w 0x343a0a9c07502a5 0x5842b041d983b2 0x14ac10b850e8453 0x17444a442178b5a) (w 0x25aa295c49b0c46 0x40c3b445618592 0xa6c14345ad81f2 0x344c6bb429b853a)) (q (w 0x10e214ec15b05d6 0x206e0768c09105e 0x2224437884510f5 0x38c57c482f910e) (w 0x249c31488130b4a 0x12d412780e318e6 0x1e1441c88089027 0x52c56a496b85d6))) (q (q (w 0x2ccc34d837b175a 0x16a42e886150c32 0x18a424d8bd50b4a 0x25ae4b589270297) (w 0x27324c0cb990d7d 0x26462df88d11b46 0x93c3aa818b19c9 0x1d5626884fb04fe)) (q (w 0x25ae4b58111110d 0x265e61f88a1139a 0x41403e8755110d 0x27342d489970fca) (w 0x12d42eb85fd0a2e 0xe4a3aac5bd11fa 0x130e03e821f0986 0xd34261896b0fc9)))) (q (q (q (w 0x26444e685d70eaa 0x130e4268c3f1142 0x17f628b85fd0bad 0x23f425a8915016a) (w 0x1d562df88d10b7a 0x2134261896b91c2 0x1b0408285548987 0x1543888039006e)) (q (w 0x1f94091809f1306 0x13ec42685bf0b7a 0x4442aa49838986 0xbc01b896b09f6) (w 0x260c08a80df0012 0x16fc4b784c3013e 0x18fc23b40df909a 0x175c0de8cb30c52))) (q (q (w 0x130e4b885d688ef 0x1b144f9878504d9 0x130c4e6824f1026 0xddc23b4785896a) (w 0x169c3c28887130a 0x264406f89090b56 0x11de3d580df909a 0xe122fec4b50bf9)) (q (w 0x17f405a4785995e 0x23843aa884c8bfb 0x293c3d7475588ee 0x37ec4c684c3124e) (w 0x27342de85a7096a 0x221c2df88d1081a 0x1d5448488e119ee 0x37e42680df08ee))))))) (q (q (q (q (q (q (w 0x242223bc0e3134d 0x3b44438cf70bfa 0x11dc47083990fca 0x23f446880df01c6) (w 0x24542d485bd0b7e 0xe662ea80df909a 0x1d8436687a51165 0x73223bc2eb0eca)) (q (w 0x5dc6d844c3844e 0x58c1188a488bfb 0x1d8631488ca8eab 0x26a23d5c4151801) (w 0xe6449147e58a02 0x274449144e789ce 0x197469584ca9027 0x32ea003c0070caa))) (q (q (w 0x40c63e48b38b52 0x121424081ac9197 0x100450741ad97a6 0x25ae3168c1c924f) (w 0x307a419c2311065 0x1a8c45649838806 0x276c3788b6a8d47 0x30ea1d6c3ad0d56)) (q (w 0xaa2158c2b104aa 0x2aac14342a981da 0x20d2355c93d1276 0x218c5118859043a) (w 0x18a450c8bd48de3 0x16f457a48598946 0x17540de8ccc90c7 0x11fc1d58354915b)))) (q (q (q (w 0xda457b843f1b1e 0x2c542d4885f108a 0x214c40787130baa 0x21b435284b50a8e) (w 0x263443386f910c2 0x175c31486f110b6 0x106c087844086ab 0xd841ac82431272)) (q (w 0xe4c435837d10be 0x1ec4201807b0722 0x1e8c373875f0eaa 0xd544288d770f52) (w 0x177437c8811106a 0x219c2eb862910da 0x1f34378885b131a 0x151c42986a500f2))) (q (q (w 0x1e4440885c80f3 0x43e322859480f3 0x187203cc07910d1 0x141c2a481a9047e) (w 0x804592423f8a06 0x90e1d289428403 0x1e21aaca3b00f1 0x1ac400a42d985b2)) (q (w 0xac35143598832 0xe962f686188057 0x30ea20cc6390989 0x59c60b848712a6) (w 0x141e07681fa8a07 0xf2c4ed8de30a71 0x1b0a29cc92d0c12 0x2bba2a3c2a702b6))))) (q (q (q (q (w 0x17bc03c45959612 0x23b423488048bdf 0x175c31b891f0c86 0x1a45f8461d9796) (w 0x1a9607a84f480d3 0x139c46846b180d2 0x1bc635c80788d87 0x210237cca231199)) (q (w 0x292c33b4713958e 0xbc410685590356 0xa6c10582ce8357 0xe22106c289050e) (w 0x25a4352428786f2 0xa6e13a819b1aca 0x71a167cbd70d61 0x13d413084510836))) (q (q (w 0x4144658c911626 0xbc60178392838f 0x114620086450f91 0xd2233bcd3d13b5) (w 0x1734214877708ba 0x1a962308ad288bb 0x15be320862b0add 0xcaa3d8ca311349)) (q (w 0xab430145818b02 0x1f3631a8726855b 0x299436f859b0cc1 0x203e2cd8bc88cc3) (w 0xe92408c39911e1 0x14446a43a5892a 0x214635d8bc8906b 0xf5c2eb86130445)))) (q (q (q (w 0x169c6a589850a1e 0x21e2111c1bd0baa 0x1fc21ebc2231586 0x221c511887508de) (w 0x88e1eb822312f2 0x9b21ebc9c91989 0x11bc41e4613901e 0x214e51187ed101f)) (q (w 0x25e41cc485b8446 0x6b242dc85b10bb 0xdec3d7485f8cba 0x21861808d908f5f) (w 0x14bc3a889411485 0x216c561884090cf 0x169c4d042238446 0x8b242dc1bd0baa))) (q (q (w 0x1f646d3816308d6 0xaf413188e91156 0x22b42c38c84845b 0x68c07b85d714f2) (w 0x1f4c46187b9045a 0x6f41318a23191e 0x2f1c4798beb1022 0x216c67b80e311aa)) (q (w 0x207c43c8223162a 0x2f2c44940f79082 0x373207bc22301ee 0x1e4420821905fe) (w 0x88a07bc87901ee 0x28a207bc0f7131a 0x1b7c3cd8bc90a5a 0x177420089f314ee)))))) (q (q (q (q (q (w 0x11a43f841a3857a 0x88e2e885d48433 0x24b207bcac301ed 0x1b0a116cc931372) (w 0x11843ef47d388c2 0x216e02889fa903f 0x24ec3438a591035 0x1afc235845b127a)) (q (w 0x3b405f89370d6e 0x14427382bd081a 0x14456f84e69037 0x2c397486991c6) (w 0x2d3c5d3839100d6 0xdec56188f315e2 0x1f7e3ef884f10d2 0x2ffa14bc481052d))) (q (q (w 0x11a43f9484f8b7e 0xa24368826c90d3 0x3b436586bf1a5a 0x21a445046d1849e) (w 0x20c2434c7df1316 0xcac0f486ad035a 0x1d1436e826b16ae 0x24f44f989410d0e)) (q (w 0x2bc0b386c50d96 0x2f22365c2bd017a 0x2d5c38f86ad193a 0x7a424289411276) (w 0x2ab449a86810cfe 0x104024811f101a 0xb9436582890d42 0x215415e867d05d2)))) (q (q (q (w 0x93c0b380ed04fe 0x21a440480bd015e 0x405c84fb01ee 0x30220f4c11504c6) (w 0x1a741b88049156e 0x427d89150cea 0x1a044f9811504c6 0xba412782891276)) (q (w 0x19fc49e8d2d05ca 0xdc607b80ed1826 0xdc434ec2bd1815 0x1a1c4f986e50572) (w 0x3b40f48c130d02 0x7a6434816701ee 0x264a158c2e50561 0xc1c1c843718462))) (q (q (w 0x1f52183c38f0a26 0x17f43da46a19446 0x17fc1f680ab0462 0x17c418c86f90c92) (w 0x231407b82eb0c0a 0xaf43508a23162a 0x1b2e35288c28d43 0x175c51186a10c7e)) (q (w 0x3c401484f88d43 0x9ac1368dc90e0e 0x29dc526828904ae 0x93c13f88550d9a) (w 0x175c31486ca84af 0x1bc435087df1446 0xa24511860a8513 0x182e56586768513))))) (q (q (q (q (w 0x230c4f38ad311a1 0xa244478677987e 0x1a8657282899446 0x10744f386c3187e) (w 0x2012365cac30512 0x2d7c0bf46f9931a 0x31842d186df0f42 0x1034127827f10aa)) (q (w 0x5fe17585dd057a 0x137426d8851147d 0x5fe15e85dd02fe 0x318424687a1136d) (w 0x1d9c38183431b0e 0x11bc37c43438a32 0x5fc1a144db8512 0x9fc42a84fb016a))) (q (q (w 0x177420680f711d2 0x224c3788bc70fbe 0x1b2c14484db11aa 0x5fe0bf80b48687) (w 0x8c405585fd0f6d 0x1f7c17583ed0bfe 0x3dc3eb85d70c52 0x5fc3ef43ed857a)) (q (w 0xfb440185d70c52 0x1a8414484fb08de 0x5fe03c80f70686 0x1e40618b150ffd) (w 0xbac2ff40c38512 0x3dc3ef80c307db 0x5fc6fd8079057a 0x389c35c83430d42)))) (q (q (q (w 0x2042061c6cb0512 0x30e061817f954a 0x30e0618ac50511 0x38c30686c718e5) (w 0xbac21f844308fe 0x136e52a82888687 0x1f644bc8b511021 0x1f7a26dc28909b6)) (q (w 0x142c0ee44dd978e 0x156a0eecaff176a 0x2d7c6bb85750796 0x1ea45ab8bc90646) (w 0x24f436689410dba 0x6a45298a350d8a 0x11ac22d81dd0a1e 0x192406f82bd0bba))) (q (q (w 0x9fc42a84fb0cd2 0x2c5403c824f0632 0x18142eb85bb0b4e 0x2042285c0f705d6) (w 0x17542dd8ac315ca 0xe0426e850b0c7e 0x17542eb85a70b52 0x142e06182890d72)) (q (w 0x142c19b8b871125 0x136e06184db1586 0x136c5e5862b0f5d 0x17542eb8b150b4e) (w 0x30e144841d0186 0x308a144c8351185 0x1e342f944db8ace 0x27c4598450b8a5e))))))))) (q (q (q (q (q (q (q (q (w 0x146606188528a1f 0x30e28c80c31099 0x30a1fdc3fb0725 0x1af441e40c3954a) (w 0x254455345199082 0x36e06d8ba68ab7 0xfdc1f78ca70b15 0xdfc4f8838e8aeb)) (q (w 0x10be007842e8b17 0x14e0258053060d 0xc1e00c80150e8d 0x10ba2d1c45f13b5) (w 0x4fc08d442f802a 0x20e209fc6dd0cfe 0x206c44945fd8576 0x1a8646188d511d2))) (q (q (w 0x11844608d57111d 0x1b0c06180f70fbe 0x118446046bd954a 0x1b0c35e860503d2) (w 0x7a655286f10186 0x1a8235ecac30d41 0x30c07b84fb03d2 0x161c5d441e98de2)) (q (w 0x15bc2eb45878a1a 0x88628685110442 0x15be00483670b15 0x1ec2eb85870811) (w 0x7142868ba907a6 0x2c542ea85bf0ade 0x10fa0e2c0f704fe 0x2e9400781e9094e)))) (q (q (q (w 0x15241e98221038a 0x16fc2d4850d1752 0x1af20e2cb150baa 0x1bc406180f709f6) (w 0x3b4206881683d3 0x93c56188d51186 0x15be06180f70de2 0x47410580411ab1)) (q (w 0x1cac366868912aa 0x10ec54982c7056a 0x3b405f840d0ef6 0x93c46a88e91186) (w 0x7a618c81e88083 0x1c4c2eb862b03b9 0x7a4447861d0ae6 0x15bc1bb826308c2))) (q (q (w 0xdec55286c30082 0x30c3788b1506d2 0x714020c4fb01ee 0x71643985d50b7e) (w 0x20420eec6110fbd 0x10ee55281e99586 0x15be2ee8cc318e5 0x2b821fdc07b07f5)) (q (w 0x1ee40b18c3b05d6 0x224c1ab82bd07f6 0x1bc412784fb0d42 0x2354076843b038a) (w 0xfee07b80c31586 0x175411085bf0081 0x1060e2839d07f6 0x16a42e8834303b9))))) (q (q (q (q (w 0x17542eb85491126 0x1041bd8b790442 0x7141ce86f101ee 0x2104020c8731586) (w 0x7140208ab8838b 0x389c44740418876 0x1040eec399038b 0x18fc5914221954a)) (q (w 0x2fc2a48227119a 0x3b4216856f173e 0xe6417582bd0186 0xd0e07b86f1154a) (w 0x237449b863f0345 0x30c07b83431182 0x1041cc86f1057a 0x30ca0d1c4dd154a))) (q (q (w 0x206c20685230a42 0x1f7a1a1c24f017e 0x3dc17182eb10b2 0x1774062856e87f7) (w 0x1ed43b887610fbe 0x24f40b189410dba 0xfec696867d0d8a 0x3dc27d80ed0686)) (q (w 0xe6437882bd0186 0x1f7a062caa50082 0x1edc1fd87610bfe 0x24dc4f986df0312) (w 0x68c06288c1017e 0x3dc3788221057a 0x2a9402083990186 0x22542968606818b)))) (q (q (q (w 0x29dc3cd8a1d0bee 0x22743f985610592 0x1bc407b8af5049e 0x2f543ef85dd0186) (w 0x2a9402083990b7e 0x1ffc4a08b588347 0x31d4108865f0d8a 0x2bd42ff87fb0156)) (q (w 0x1f7c17585fd057a 0x1041cc85bf17aa 0x3dc06186f1154a 0x68c17585fd100a) (w 0x16fc57a8bd50fbe 0x10406180f7018a 0x263433440c38de2 0x169c2d483810b6e))) (q (q (w 0x104061837b0baa 0xfb2020c041187e 0x1aec60540c3857a 0x2e416480c58bee) (w 0xb1c0f785f681ef 0x7be171842c8347 0x19e43bf8453064d 0xb435142218936)) (q (w 0xb242378b5a864f 0xd0e35c8a2300f2 0xd0c511846f11a5 0x1f9c0c487c48687) (w 0xd341c9807d00f6 0xb0c29784bf1042 0x242c45188ff0bae 0x231a1c0cc3f0082)))))) (q (q (q (q (q (w 0x353451183ed88de 0x1b9c4ae87530702 0xd0c3cd878f0f2a 0x37ec23f8399162a) (w 0x11bc46643438082 0xe641a18a230703 0x35344af8b588687 0x202c35c881d07f7)) (q (w 0x20143f988010ffe 0x37ec0208b150686 0xd0e1cc8c3f08fe 0x20843e2834d1a8d) (w 0x1e5437387530312 0x81468b443b8f36 0x6441d640498092 0x2ff44108d3d078e))) (q (q (w 0x14bc5a58c0509be 0x1d442a5827f10aa 0x1e943bc87a30ebe 0x1e844a085dd1596) (w 0x114e28b83ad9a9a 0x27cc2f9842104d9 0x147c1e389748843 0x13fc22d846b10e2)) (q (w 0x1eca25fc5170a5e 0x31d226ecc0118b6 0xd0a290c2eb0cb2 0x24c21a1c98d12f2) (w 0x31bc1c783df069a 0x25e4408452380fa 0x162e38586f08b0f 0x211a2fec0410fba)))) (q (q (q (w 0x6a43c78d4b12ba 0x1f6c15e8aed143a 0x1f3c2e085bd00f2 0x1043ee85fd0baa) (w 0x17f64bc83990bba 0x145c42283690a45 0x148e2a584d10a5e 0x32422ffcc8310f5)) (q (w 0x17fc0a9816f0e72 0x162c1cc85730a46 0x5bc16741538732 0x2002167c07912e6) (w 0x17f40a988c708de 0x10451189790732 0x25c461f81c482a7 0x54c51184b50bae))) (q (q (w 0x155401b82e082a7 0x87c02081c71196 0x15520e2c07d1a62 0x3f43ce86b1006e) (w 0x1f40b7821f1922 0x1f8201bc041131a 0x54e0a98037131a 0x324201cc0390d81)) (q (w 0xe20e3c16f1236 0x87c0e281c70012 0x1f9c4c6807d02de 0x37ec020833702a6) (w 0x205421040398686 0x177a0a9c52f1282 0x10ec0e882270352 0x1f14201807b03aa))))) (q (q (q (q (w 0x63c0a986df0312 0xaf405f82710316 0x248446985170a5e 0x288c47f80df00f2) (w 0x175435c898d12f2 0x242c45e88a3162a 0xe461f8dfb0082 0x1db40d484c281bf)) (q (w 0x260c3de41c595da 0x2084668857c838f 0x71c2a588450a2e 0x28740c487950ea6) (w 0x1b7c3ba85dd0a5e 0x2c6408b41c7857a 0x1efc0b1805d064a 0x1e6c53b84e11306))) (q (q (w 0x2fc06285f71106 0x243445885ab057a 0xbac58b8a5a80bb 0x16f42d5832505c6) (w 0x9c40ad880484e3 0x177405f8b5f00ba 0xaf436f87a10d02 0x283202ec041038e)) (q (w 0x9cc13685f709ca 0x1744f987171282 0x41c15e85dd017e 0x1761cc85bd131a) (w 0x41e20d81090881 0x37c1a1805d0ba9 0x2d4a02ec9790072 0x54c602882104ca)))) (q (q (q (w 0xda44ba875d0ea2 0x145c05a88910ba2 0x16f444a84d10a5e 0x226444e854b0baa) (w 0xe642ee8041112e 0x1744c68c3f12f2 0x17637880df0686 0xaf440c818b0389)) (q (w 0x1452084c9790732 0x42446241c585d6 0x175c31f88cd162a 0x223c46386b900f2) (w 0x37c61f804100ba 0xbac52f405d9446 0xdbc39a40df849e 0xe4c20b85748213))) (q (q (w 0x71e1ae87ab1802 0x223a132c6490bad 0x174138c89313f2 0x9bc231820c85c3) (w 0x1d943668a7704da 0x592106c0bf049e 0xb821a1c8bf0906 0x18dc36142e1954a)) (q (w 0x88a210c4610bae 0x2d41d688d508fe 0xda421088e912e2 0x145c2eb805d1696) (w 0x2082111c2e10c3a 0x17742978c61083e 0xd0a1d6c75109a2 0x245410687c30e62))))))) (q (q (q (q (q (q (w 0x62c28d83ad1022 0x1d143b98cdf04de 0x1d743b1879f14ee 0x152c28b82230eca) (w 0xb842eb86370c3a 0x9fc42a824f017e 0x88e2308908841b 0x174020820d11ce)) (q (w 0x83617085d70c6e 0x23521a1c6370fa5 0x145c2d580b51552 0x21e447388e90baa) (w 0x174020820d0686 0x1bc417085d70c3a 0x12dc48183c8816b 0x13446a6848908ca))) (q (q (w 0x83629785dd0a2e 0x15fc1e38b690c15 0x1de422b8b4b0e62 0x1e8c3d289410ebe) (w 0x1ae403c820d0f42 0x17446188c9114a 0x177402088c70a2e 0x115c193420d8a5e)) (q (w 0xf843a88821180a 0x33141eb87a107ca 0x234428b852f041a 0x231c4648b1f1186) (w 0x17402080b5114a 0x175c31b8bcb0c3a 0x118447e40b585c2 0x17405a88e5118a)))) (q (q (q (w 0xb842eb8637162a 0xc9e03e88a6816b 0x20821a1c42105c1 0xf7c3a88393069a) (w 0x145c6a68bfd0f42 0x28f21a6c52f0bba 0x32d40e882270352 0x36640e943ad80fa)) (q (w 0x1b543a782270f3e 0x1f41d6818b180a 0x1f642a585170a5e 0x104473897111ca) (w 0x834243834c875b 0x231446887d500fa 0xeb41a188c7163e 0x2f2c2eb8637016a))) (q (q (w 0x10458a82e10c3a 0x63c36a40b580ba 0x10a2106c22f0a66 0xb862f485c50dee) (w 0x111a1a1cb3500f1 0x1254121434d8742 0x22a403c42438082 0x14cc09a84e88743)) (q (w 0xeb61fe8418826b 0x168412882070b71 0xae422b8c930656 0x27cc49d86e504da) (w 0xaf4340867f0d0e 0x1e21e3c46502ce 0x2944136425d84ba 0xc9419582070572))))) (q (q (q (q (w 0x56c05c82b88793 0x65e0cb807887af 0x1e213bc27700f1 0x9e403c427b84f6) (w 0xb46168807884f3 0x1e216bc2d700f1 0x9d403c40d581aa 0x36613180d884eb)) (q (w 0x1e2065c0cb00f1 0x34403c40cf819e 0x35e06b807881a3 0x1e21fec5c100f1) (w 0x172c03c44198b9a 0x66e0cd8078883f 0x1e212cc25900f1 0x67403c425b84b6))) (q (q (w 0x10864b38078833b 0x1e20d3c263034d 0x25bc03c42dd85ba 0x111e53980788877) (w 0x1e2241c57100f1 0x1e0403c4187830e 0x130e5418078892b 0x1e2272cad700f1)) (q (w 0x9f403c42d585aa 0x14565a2807884fb 0x1e228dcb7700f1 0x259403c45239712) (w 0x15c65eb80788aab 0x1e22bfcb9b00f1 0x2a403c458b9382 0x16ae5d180788153)))) (q (q (q (w 0x1e22dccce700f1 0x2f9403c42fd85fa 0x17065d080788b7b 0x3722e5ccc700f1) (w 0x2cb403c40dd84c6 0x17461318da68b9b 0x1e22efcb4300f1 0x161403c45fd9bbe)) (q (w 0x150e2a180788b0b 0x22ffca6d00f1 0x98c1b9400184c6 0x656131819486e7) (w 0x1e21b6c36d00f1 0x8ec03c436586ca 0x181e39b80788477 0xfca159c2630565))) (q (q (w 0x98c37943f384c6 0x18de3bb80788c23 0x1e232cc74b00f1 0x20a403c465f904a) (w 0x6860d080788cd3 0x1e2008c2630021 0xa6c03c42639166 0x117622e80788537)) (q (w 0x231a03cce2900f1 0x183a33cc8cf0082 0xf2c247460f8d5e 0x4ec49f84288797) (w 0x1743e5413b882e 0x17437e467d8fc6 0x1c6a350c3991056 0x18a41cc86a10442)))))) (q (q (q (q (q (w 0xdec29546a18082 0x1c6c31182208a57 0x1c6c29582208d63 0x384311847d120a) (w 0x38635089230c46 0xd742e486c91849 0x88610880e10be2 0xb0c28586df1065)) (q (w 0x1e2a285c89f100e 0xddc1bf84f10276 0xe4c1c8890706be 0x19c43e0850b0a2e) (w 0x11f426381730422 0x23ec1088671123a 0x2e4a09dc0e10442 0x158431b43778116))) (q (q (w 0x27cc4a085f70b36 0x1ac45b88330dbe 0xddc3e0884b00ea 0x201c16188fb0a5e) (w 0x15242c04377913e 0x145c2d389070a1a 0x8c428583870852 0x1e2c3e08427082a)) (q (w 0x4ec1ef83ef0806 0x201c161815b06ee 0x23ec29782110cfa 0x227c070891d0442) (w 0x127c1ee40e1957e 0x18a41088243060e 0xfbc3a640e181c2 0x4ec25184c48277)))) (q (q (q (w 0x622110c6290486 0xaf40b182310cc2 0x9b435d84be86ef 0x1d7440c818f0b36) (w 0xaf428b81530eea 0x45c6748042870f 0x138435380c90d3e 0x2f243cd8a770c06)) (q (w 0xcac1158387018a 0x63c26880bf0a5e 0x1d7434086df1032 0x10e15e851702a6) (w 0x23ec2378c79119d 0x63c40c40c996b2 0x25043094117858e 0xbc1a3415393e6))) (q (q (w 0x105c2ba83890022 0x30041ae81c718d2 0x1d6c5a540118f56 0xdec48383690192) (w 0x71e2df8af48193 0xe1e1be8bb117ed 0x309c0668337068d 0xcdc1cf4389822a)) (q (w 0xf7608a8c27019a 0x127456482f107e5 0x104c1c383dd0cb2 0x84610883f706ae) (w 0x51c606893f001d 0x104c34d8ac907e6 0x2afc49241478422 0xb241bb80c9113e))))) (q (q (q (q (w 0x247440387c10a5e 0x100447d89230fc6 0x13d40e388b68193 0x258441b8018838f) (w 0x71a04fc211013e 0x131a0e3cc650b56 0x18440a38c0f0192 0x12742e781c701b2)) (q (w 0x31e4209809f03be 0x48c1c7409f8156 0xd641c4834517ee 0x33461382110826) (w 0x27e04f8115066e 0x109c1af8a05116d 0x844209809f06b2 0x31ec05384548193))) (q (q (w 0x1a6c06480190926 0x84404f84290b4a 0x1e4467409f8826 0x17b4252861480f3) (w 0x3260a08396814f 0x16f2091c05109cd 0xaec61d414182ee 0x166c14e4147849e)) (q (w 0x13ca0bbc2eb1876 0xdc41f41c7833a 0x326c5e4403791be 0xa4c14a825905c6) (w 0x17744328b2f0352 0x2382108c52f0a96 0x288c34c88c108c2 0xdc178c8d50baa)))) (q (q (q (w 0x175c46f403791be 0x8ee0ba823a86b3 0x31ac2c780730f11 0xedc1e7842e870f) (w 0xd742e484ef071e 0x163c03984150b66 0x1ce600838718d6 0x16cc20b84fd01b1)) (q (w 0xd742e48425084e 0xfc4143438780e6 0xd2432c4287802a 0xd741c3865f0b1e) (w 0xa1c1fc804e8713 0x17fc2d98554809f 0xd740278388850f 0x1962027c387050e))) (q (q (w 0xd741c3804f082a 0x105c20a842e809f 0x243c3f28030850f 0x24ec24380ed1a76) (w 0x1ac2fe403192ba 0x76419543879096 0x1f8c0d8889e8713 0xe1c45b41b180e6)) (q (w 0x13f4039858f01b2 0x109421385b3082e 0x6c60d8835d0b92 0xe1e49d895d1351) (w 0x33721cbcc7911bd 0xbe1ae8427005e 0xbc20b85c90849 0x252c442402f86ba)))))))) (q (q (q (q (q (q (q (w 0x1094055840b1412 0x1b9411443cf884e 0x15402b83ce8453 0x237c0d8835d0b92) (w 0xda403987e318f2 0x341c20b81a080ab 0x163c02a85c105fa 0x149202ac04f06ba)) (q (w 0xd740e38543076e 0xd741c6884b009e 0xe4a02ac055005e 0xd7447787ab0276) (w 0x248a0d0c02f009e 0xbf60d081c78db2 0x24ec3cf8ae9086d 0xe4e242854d06d6))) (q (q (w 0x1a1c3a2802110bd 0xf3e394859d076f 0x227c15589771249 0x16644b6826d15de) (w 0x15dc1b484370b42 0x25743a484bd07be 0x19fc34489f31276 0xbc0d885c90d02)) (q (w 0x241c027891d0342 0x1f8c17e80550002 0xc0453143dd80e6 0xaac15d889f048a) (w 0x227c1968b6e87df 0x31dc492899507b2 0xa6414f8aef19e2 0x1a341ef81370542)))) (q (q (q (w 0x51426584bd089e 0x257433287450dbe 0x9cc35b86bf13e6 0x7c02f87c107de) (w 0x48407188850046 0x163c1ee811b0aca 0xbc48888b506ba 0x10c405e80030be2)) (q (w 0x448388071096 0x1540d087e305fa 0x1cc027891d0362 0x2dc34382288007) (w 0x5140138272826f 0x1a42013c68f13e6 0x1a040908023003e 0x8940aa8131004e))) (q (q (w 0x22146f98aaf062a 0x22d444f82bb026e 0x247405e801d1222 0x40d8804f0612) (w 0x11fc03987e300aa 0x24942f38481090a 0xbf40d08003090e 0x26a2001c397100e)) (q (w 0xbf200fc4870a96 0x30b413940278612 0x201c23382bb0e0a 0x1364013889f0572) (w 0x38c40018911116a 0x27cc483804f123a 0xa5c34386e50d02 0x6c408d867f1276))))) (q (q (q (q (w 0x15400080e30342 0x237c03987e305fa 0x24ec4ae801f18f2 0x6840d8811b0cfe) (w 0x4483804f123a 0xbf402a8c7911be 0x50c07180730fc6 0x7e03987e300aa)) (q (w 0x4840c480eb0f8d 0x201c05c82bb0236 0x1540d888b5113e 0x237c03987e30006) (w 0x1b74027891d18f2 0x340408d40278cfe 0x249424381318996 0x2e42b288851226))) (q (q (w 0x1540d88911116a 0x1cc3f1800305fa 0x24740d08c7911be 0x9c39e867f009e) (w 0x119c3824027900e 0x33ec57785991252 0x244c49284870a96 0x39c0768655110a)) (q (w 0x50e48888b501d6 0x516243854b070d 0x244c15583411109 0x50c0a2892512ee) (w 0x68400185c9100e 0x4483804f123a 0x1cc3f182fd00aa 0x257449d8c7911be)))) (q (q (q (w 0x119c3074143804e 0x1a0411789f304e6 0x2e415d82a7153a 0x24ec14b8155900e) (w 0x44838e31004e 0x237c0a1889f05fa 0x1540d0800318f2 0x1cc3f189110362)) (q (w 0x1364027891d116a 0x18603087408453 0x119c69584591366 0x2ac403817b0116) (w 0x1f8c25a8911116a 0xc546438c248117 0xc54086808b02f7 0x6c4027891d0bce))) (q (q (w 0xbf402a80010342 0x19546808143003e 0x193c33580ed110a 0x3ac45a800301ce) (w 0x1f8c63c88df0452 0x11e4372401f80e6 0x1962a5806519f6 0x13e400f8925090e)) (q (w 0x8a407580e71a02 0x9c4ae8143113e 0xc0d88911116a 0x241c027891d0342) (w 0x15463c88df0002 0x7e03987e305fa 0x5ec4958c591251 0x221468f83ab0736)))))) (q (q (q (q (q (w 0x29dc44f80e301da 0x19744d984bd0e92 0x241c2ce80030822 0x22d417e80550002) (w 0x237c03987e31222 0x6c4027891d18f2 0x9e00f847f0342 0x13640138e3102a9)) (q (w 0x13c48e81b11222 0x448388b50006 0x68463c88df05fa 0x1cc3f18055113e) (w 0x1861b88060804f 0x2ac03083df0aed 0xda4442817b1256 0xa5c21b80e301da))) (q (q (w 0x1944928027081e 0xbc0d88911113e 0x19744ae804f123a 0x1044327866b09f2) (w 0x24ec2ce88b50006 0xbf402a8001120e 0x31e446f801f08fe 0x9e03987e30342)) (q (w 0x78c254837312b1 0x150420440618c4a 0x2cdc1c6884b07a2 0x10dc17983690406) (w 0x16642f282e301da 0x152c5778d1b070e 0x237c25a89250966 0x257449d847f123a)))) (q (q (q (w 0x18444240658632 0x132c3a486890aca 0x1b5c0138065100e 0x1674208865d0caa) (w 0x22d41ae858f1276 0xc01781b11222 0x241c027891d0342 0x1f8c17e80550002)) (q (w 0x11fc63c88df00e6 0x2e40984001803e 0x15448888b5100e 0x439e867f0006) (w 0x31e446f804f123a 0x7c23f80730fc6 0x2b2a000c1b10342 0x177453b83bf0f36))) (q (q (w 0x7e511884a8007 0x20fa013c13b0989 0x18e460e402f893a 0x18615d80de80ab) (w 0x162032c2eb18ed 0x2fac5ef4059810e 0x165c5f08600810f 0x11bc091408b8bb6)) (q (w 0x1fb400f883d021b 0x1fb400f880e8263 0x1314098802e8287 0x213431a87cd0276) (w 0xbe098883f0286 0x7e017801f0a31 0x7e00f80871785 0x126c31184c9004d))))) (q (q (q (q (w 0xbe09d87c8804f 0xba00fc01f1095 0xbe31e872708a2 0x271426780bb0275) (w 0x4c60bc863d010f 0x4c60988c3f0fc5 0xbe0178c3f1209 0x307459183db0029)) (q (w 0x171c1b28247068a 0x10841ab835d003e 0x18dc2c5813d0bd2 0xbc31e831905b2) (w 0x50e31e88b8827b 0x133a0aac7ab0329 0x18f41a6813b02ea 0x50c0aa810f0b8a))) (q (q (w 0xbc09881150c7a 0x8d400f402f827a 0x8042f486008263 0x24c1ff83f50106) (w 0x19741de4083812e 0x13ac27480250a62 0x25e66d8b4a8127 0x7a081c1031361)) (q (w 0x6f400f413d8b0a 0x5563528ac08287 0x7a0bac37b0b6d 0x17400f407780ee) (w 0x6564e4860882f7 0x17600f805d05e1 0x7a0cdc19b003d 0x65c00f41a183aa)))) (q (q (q (w 0x19e033801e8363 0x7a0dec16d1195 0x67400f41bf837e 0x32c12e827a833b) (w 0xdc193801e83ab 0x72e0e5801e83c7 0x317a0dcc1b9003d 0x60c0cb829b048e)) (q (w 0x7a0cbc01f04ea 0xb4c3844201843e 0x65c16882d7003e 0x447d420382da) (w 0x80c1988200843f 0x244410e4197832e 0x30fc11d891c8407 0x7a114c115066e))) (q (q (w 0x344065842b0f3a 0x2462114c229032e 0x80c10e85cb016a 0x65c06a81e30632) (w 0x55446141e3803e 0x78c03c82290407 0x1ff203cc19701aa 0x65e2eb864308c2)) (q (w 0x65a05ac0b5003d 0xe400f419788de 0x190c31588f28073 0xc6420e80b483c7) (w 0x2d44bf85d6816b 0x288c33b81970632 0x65e0e8801e816b 0xdd20e8ca1f003d))))))) (q (q (q (w 0xdf42098c5d05c2 0x26e014809a843b 0x6a114c04111b1 0x1f6200dc76902c2) (w 0x31fa050c0a11c66 0x181c3c5423582ae 0xe7c27a83a3074e 0x45419b80d10196)) (q (w 0x1ff211ac235191a 0x1b456687b902be 0x8d40ab80d1024a 0x289c3dc406d81fa) (w 0x8d407e87fd02be 0xa242378812824b 0x44c00f423b9186 0x32c00d823b0227))) (q (q (w 0x9643fe812501aa 0x6a092c06d046a 0x8d40658acd00c6 0x14f400f401b80da) (w 0x6c0b4816104fe 0x964089401b824a 0x44e0dd801e80db 0x111a092cdd5003d)) (w 0x5ec0e041698362 0xc1a00dc01b0142 0xbdc4a50956 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644874453),(1,420610109544294034534921802653665629536309),(3,263407994123709836569747424195309331632810708187529220),(5,127008694263955),(7,119860593524869),(8,8449622212783994241077),(10,119860593524871),(12,119860593524883),(13,100609676443681),(15,168),(16,1261025489527685125),(19,1148557009308360919),(21,262470492258846274375257702421),(23,16980385985),(24,124826276785102180816461828),(25,108312164221061),(27,14362550358),(28,16711950360),(32,2040039),(33,170159960956100157832075112300878797996057),(35,6936846558568276579038940627583052),(36,32039153918684608376176679),(39,16175112405),(40,16979255381),(41,1040451373978804359),(42,139104395993310),(44,7637843850511506276487),(46,16711860310),(48,38385793097221177249865748),(49,10268844167),(50,96718751479049958212427805),(51,10268778631),(52,10738671751),(54,118209782014004),(55,1139548711078764750),(57,15369674905),(59,10268844169),(60,12953264180),(65,42041866008462417837441503851799707780),(67,17181712544),(68,1144045712428351662),(69,881489781532139233350628712516),(73,484580867950477526198041508983773958578182),(74,7674714826158011170956),(75,38387896287281850947977286),(76,1148557009844699232),(77,25388807397082652425232390),(78,314465182133603519358027694100),(79,15101255893),(80,123155503390753),(81,73752813911220226362613907),(83,1153061708313092311),(84,959351393092788276),(88,20605184092936967036127235317585584134),(90,2040001),(91,84628386433217747979804692),(93,140752589643936),(97,38388006967725399397015572),(98,37783433354932895636430868),(99,314474552821352054828417941533),(100,12839492374437837643809),(101,84122639949876),(103,117107988783156),(104,84122639835188),(106,117108257234996),(107,117107988668468),(108,684629066775560245),(109,123709689479301),(110,116558434312245),(111,38385793119740276307656724),(112,9408920465211793801364),(114,1396149973036507155),(119,14647106643980540108804),(121,3837386685925652897799),(123,37783433354930146722947097),(129,122060220342407),(131,14899929235),(132,172882219891467661308025227170367893020711),(134,5839167517),(135,16175079617),(137,12282290311),(139,4612194981816908029997),(145,8322211925),(146,12752183431),(152,12953460911),(154,911231467481445198121057140781),(155,1260136399559269766586853486936634398634876948),(156,9298023808193461969043),(157,131956496613585),(158,125906699345972),(159,124521757776277158265823254),(160,1013394038529761332),(161,15503646887),(162,124826276857168573766492182),(163,19647332212729982784610326),(165,140204444491991),(166,124830114095222515898785879),(169,126035128867268016761905172),(170,16913170529),(178,12987016787982039588881),(180,1098981675453751348),(184,1022593785491953435013056020567),(186,1148544913673740498),(187,2576138386119663353243921593606166),(189,1148549861341847756),(190,26297272815874931079487513),(191,16711123040),(192,218259904036963),(194,15503483006),(195,1098978924459884596),(196,11806425149670160539665),(201,1315079681447600132),(202,314473646385444452012183388222),(203,11141415048),(205,11074052148),(206,15369281588),(208,11812503688),(209,114859316620756203868667949),(210,279807698175895012607363776544),(211,1026915284114505781),(213,8620910540316525224013882622099503),(214,8276094665860639745236720230613024),(215,1324087980348203014),(216,11611185204),(217,2150098845719558013830939430526982),(220,15503581351),(222,118210453250183),(223,15503515783),(224,136349642924065),(225,17181712529),(226,38388006751547119590703126),(227,16913465441),(228,1035927981732978822),(229,96768164659336),(231,1445730799080120340),(232,132504104517768),(234,1098968479300739124),(235,1387141674538803220),(236,18611342099260499994968268333807779889),(237,1000348642941646050462498267156),(238,9298280533166116044864),(239,15101255825),(241,1157562006384918624),(242,102266259734690),(244,16913473660),(247,57729417890313586323169300),(249,105016045478050),(250,7221231096757792477544315527307269),(251,1139543211977121997),(252,860288146155643045),(253,38386973832963681350492182),(254,118209782268051),(255,1148555358832615535),(256,10738671764),(257,138553499222100),(262,34156213151735781605679149),(263,14905469169393964777511),(264,3712052377868048269411659817984065),(265,886461786031288140784654999584),(266,9482639878712101863560),(267,77078282337941328869294242),(268,100063947530294),(270,9335052418626105172130),(271,16644743268),(272,140204444614881),(273,1135033556780458069),(274,131957436235919),(276,136903559790678),(278,314474552489441271389002047513),(287,59488125375526724659727937540952178758),(289,9445881520549575532763),(293,126034501659974902866935813),(299,8782545832198088765692615363829798),(300,12282388532),(301,12550823988),(305,116009483796532),(306,9372081033455855206592),(312,1135030265628328000),(314,103365100077108),(315,1098981675118133300),(316,1098981675118002228),(317,1098976176620339252),(318,100617059221556),(321,1022571721747150195295640870967),(322,11437445232199360462895),(323,117112150016204),(324,1139533865390080096),(331,1540284404982276118),(334,314473646274561299195126587417),(337,126035017979635242799349786),(338,963853888912793621),(339,10330469431197724491796),(340,11843201538727830822919),(342,11363577191111498047513),(343,1540300897656692758),(344,4611978784842451255318),(345,1139537709519003701),(352,14020088513050473668653),(358,262462633392378466706752110620),(359,1080987615895814196),(362,1139514621251829812),(364,139101174472756),(365,2398315440155648008200),(366,139100905906228),(367,314470925933374897526504087590),(375,4685968444562810036279),(378,14462814842529937571886),(379,8265100695865148883040),(380,869299743725289634),(381,106115691282594),(382,138555109974229),(383,1008906931979452512),(386,106113140965512),(387,131956026753228),(389,105015642783906),(390,1148522920622260386),(391,140200551743650),(392,139104395993241),(393,1139547609150259284),(395,1148557008301613218),(397,8855396506223854534768),(398,15089945617330784911409),(399,75567014310889463180001434),(400,18135916674775919785852948),(411,1335320),(413,633883636688441236072824627301),(415,262474421489161483201370275844),(416,29319661129369800717606937),(417,9408979020803176939572),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(423,136354543165644),(424,232759023736076107084845989908),(425,1459212463857246217),(426,869298643609600052),(428,17181622358),(433,232759023736076107085114449942),(435,1026937276964839556),(438,9445872508947844579380),(440,34155733495845923638968337),(442,981902929958592674),(443,309519165960538665034744758289),(448,1080980467190988829),(449,29318849450111458238210070),(450,1035945575865442438),(451,15237582622516214161430),(452,3568271695879376844661673703677928394424008736),(453,1031448024155627655),(457,124825760307802113252712527),(460,138555177050236),(461,15053020595190753755202),(464,1098981675117879348),(466,1153061707440677054),(468,1139534415212847257),(470,1139543211977195725),(474,9445881516149313994914),(475,4783680005045774749157731231672740740323229702),(483,382498151756759435198178190410558245904404),(484,3568538477255042852988783921808678113652244500),(485,274854728797776962301364633666),(487,39187906601334986866819359137068886097504411762706),(490,118211594543254),(491,96725429056282854917644313),(502,1035944470917201949),(505,684630166488514613),(509,38388006967746293205286972),(510,16712114228),(514,140752589668557),(520,1540282755445891091),(524,16443416628),(527,16443547700),(529,25692699239116721896062996),(534,26296424243129542303227924),(541,16442687540),(547,1098981675453677620),(553,2576175538829649066693219569819701),(558,7859056158409160179764),(566,9002970463762071625876),(570,262472305868963647901279993884),(571,13245334262553636167702),(573,307041169597786374370585231388),(574,1966243),(577,1121499673590530100),(580,14093884496543895789647),(583,262472306053458114634320543810),(584,16644833365),(586,1153060604707446836),(587,1000352269977598010409483690016),(600,124834577955048838641868832),(609,1098976177224319028),(613,8276094662233603991441753449431069),(617,623994323798500117755466940549),(619,15436906723),(621,9445881510652964102334),(622,77380587633871627583398098),(623,314473646274736963223181254703),(624,51177428023221085793878941840464576518),(625,67128589915629615827394634609185783828),(626,76171329511625752029855796),(630,14093884491596093415511),(634,131951194325124),(636,1823994134176776196),(639,1711436585125814331),(641,2576106206327918440218564071989270),(643,38386973832963681350492185),(644,2096693380652512734807619436242222704152742674994162769942),(647,127008761315463),(650,9408979024651468054580),(653,134698496589876),(655,279808000370424893023302664236),(656,2576145825245948874594892160344089),(657,1148557009375043636),(659,14093884491596093177907),(660,1000352269977598010409147957277),(668,34894767858756870265132534910787480476180216758316),(669,435580207154399965940830382033066233430045),(674,1080994217999302828),(675,19647332181191590783664148),(679,108203030288100962167349295),(682,117112082309172),(685,21103786620222760761853058180589027350),(686,17114521735),(688,11363757328498918924313),(689,1148557009375387855),(690,84628017354219986402648089),(692,15089733919008555704326),(693,9372026984762030350542),(694,77380661434356521609183406),(695,38388006954214600514904086),(696,87971198967860),(700,881447464110555515214675484723),(701,96718235024267886302036000),(703,140202162446388),(704,279807698323392388059114111008),(705,108202919607636519708975187),(707,136904298168416),(709,1153060609606557748),(711,15369674915),(712,1085498366040080493),(713,9408924972110761820336),(714,945894393560867997995703713862),(719,124825649627337670323806215),(721,2535563667321644988465622114730013),(725,118211795263540),(726,8265109703064537825376),(727,141304224686144),(728,29318849481636657039179805),(732,1153060609002414132),(737,117108257243269),(742,76473819180403598176731188),(744,8264825944947502260245),(745,118209782366271),(748,17181942009),(751,9408979020803646701620),(759,1148555906574876724),(761,126035128867289459990233148),(764,136903627645111),(765,136354474926109),(773,4237311749177297981555786200275051154778791982),(782,16711688304),(783,1121512867729973332),(791,38386863053417298511839264),(795,14295392308),(808,1148557009844887648),(809,1769950938648330244),(810,1787965337157812228),(811,9445881522749135487159),(813,1751958533056086060),(817,12655038443398636167190),(819,11843318661460032880688),(820,117110606028852),(822,140754602959008),(823,262460819450183652363227676676),(825,3481873),(826,1769972931565568044),(828,14227914836),(829,7822077086474584432737),(833,3449113),(835,3514649),(836,3547417),(837,3219739),(841,16980549716),(843,614073270296196918405652258838),(844,16980549846),(846,11363757335096324431892),(847,3252519),(849,262470492258846274375257702404),(850,14228103265),(852,127001042673703),(853,15237402456538739040278),(854,1842030525603495980),(855,14942340130748496445506),(856,9408979020254428274903),(858,11252991316006586122306),(861,3121461),(864,1035945575193837702),(865,16913170556),(870,3547447),(871,1878068121400131634),(872,71116253667620108876413680918311673876),(873,247614304797877565876598923268),(874,34156213174254881670037540),(876,16644022369),(877,954843394345042004),(883,3547457),(884,20771337592410081520240228793716146205),(885,841829452995864751357164568580),(886,3252549),(887,34156213156237184156049425),(888,2039860),(890,3219805),(893,38387564223370526038982704),(895,111225344855152483302383633),(896,1896082519909613618),(898,14610298737421724516418),(899,14905446628856175190060),(901,38388006967746290789048373),(902,16913465556),(904,1134987379439861884),(906,1139543212245655716),(907,3416405),(908,37782510923150869070585881),(910,140752589668497),(912,29319919505397767626555414),(914,3449175),(915,1153060607929049303),(916,3514711),(918,307041169597786376019986890780),(919,1143994578694602878),(920,111225344864159682825822285),(921,1080990917517787268),(925,1445725307562344510),(930,3514721),(936,3416421),(938,96718751551107551914565649),(943,3449191),(948,1008886589873487968),(949,500914421643819640010504582637496452988972),(950,38388006967746293205008432),(951,1085491219013312672),(952,11806479192865823432752),(956,3481969),(961,1139527814585942150),(962,569521334739154296395780898948),(963,51177427936563469212387987540404125700),(965,136354073264332),(968,14056927951404959334448),(969,38388006882169101775986713),(971,1387137825576951828),(975,3383655),(982,279807698323500492044639010848),(984,38388006954230545581228102),(985,77380587633871627583520972),(1000,114859316620751259287593005),(1012,9482747966750479745108),(1013,2535563670948496234285804477055005),(1015,633893309312483261971052683365),(1019,124826092322162295106363431),(1032,138555176222816),(1033,16912449588),(1036,37783101291044111051563044),(1039,1144051203006505057),(1041,1153054010859307215),(1043,77078356133923176916361426),(1047,5152356030023180206816579912515638),(1049,11806479219254303629329),(1051,123709756727446),(1053,309517653216830649460676886550),(1057,21104030014093996422233764457689235500),(1058,38388006967746293205090369),(1060,13134644792563942072388),(1063,136903627808964),(1066,1491011),(1067,38388006967746293205024828),(1069,6510272597),(1070,16711950460),(1072,106115154362503),(1073,136905372770529),(1075,126035128889807458127020068),(1093,38387453493361538668937248),(1094,124826276857169123924820030),(1101,886458763716739102561779728391),(1111,15384967400829514850324),(1115,136349240836228),(1117,32039153918684608174850087),(1133,9408956502805040504967),(1141,314474553079777614144354091056),(1147,28317776302989068642130713966038496449290116964356),(1153,13245271212161739063376),(1154,139104865665236),(1161,1148557008100139191),(1163,123709488275639),(1171,140203907621017),(1172,12618036870511105556559),(1175,1540282755446382614),(1176,279807698323500494243930701892),(1177,1121518367436087458),(1181,3383639),(1182,3383607),(1184,3416445),(1186,1148557009375371469),(1187,14093884496544566927422),(1188,9445881522748867199138),(1190,9408979020803647119522),(1191,132505447014536),(1192,13023973324872827199510),(1195,140204713124076),(1196,1153061709319864533),(1197,140202162692249),(1198,3383679),(1201,3456787025699210412184038061023333265229160470),(1205,140203907621086),(1212,16980582625),(1213,136350247157824),(1214,37783433354935644885319712),(1216,11400231966485950660616),(1217,15101313169),(1219,314473646385412920766806753312),(1220,17181909205),(1221,17114833145),(1222,16712081633),(1223,1855536379099480096),(1226,141295700901952),(1229,140200014823574),(1230,17181360182),(1231,140200014921878),(1233,38385793119740276307787796),(1234,1720444885033402462),(1238,1720444885033402430),(1241,123314603042287727034376258),(1244,3137857),(1245,38386973832963681350451225),(1247,309521886228302928163606331430),(1250,140753663434912),(1251,130857387548838),(1255,6715303975492518330420),(1257,1116976830227316788),(1259,1153060608666992819),(1260,100617260679231),(1261,262470492037476332793191841836),(1262,16980549684),(1266,968383332164452484),(1267,16980582593),(1269,14093884491596093440062),(1271,13758939272),(1273,3416373),(1276,1135012665723887680),(1282,136903627808916),(1284,116010759012502),(1287,1148550411231821977),(1288,38388006967746293205024816),(1294,14020088513050473963580),(1296,1607853794636169276),(1297,2040021),(1298,1445688469291941908),(1301,9150670551779823460556),(1308,1396163717401862163),(1311,1387141674270367780),(1312,32040223973969267557703684),(1316,11806488200064608370720),(1328,1153054011731607725),(1331,77380587633871627583520977),(1332,11437553318590417354774),(1339,3547445),(1340,108312969494662),(1343,1157562001888608368),(1347,15237582613718174720022),(1349,37934560591878),(1352,1139543212245663908),(1355,1135007166018068534),(1356,105559626522688),(1358,19647258394216945212899348),(1361,123709957546129),(1362,2072825),(1367,1148555359906676919),(1368,1153054010859167904),(1370,18135842874288826065534996),(1374,9224471039422963835027),(1375,17114603713),(1381,14020088513050473570349),(1383,96718234826099057001496593),(1384,136902083248192),(1385,116556621946964),(1389,123709488234656),(1393,11806479192864883712025),(1394,123153691705429),(1398,38388006967746293205008422),(1399,14093884496544566927454),(1400,127008694296791),(1401,19647332235236435579535368),(1409,67964043233924354043150126101660057604),(1413,140752589529248),(1418,2040037),(1422,1148524020133937318),(1423,8855473099851636269140),(1427,1148541614467629206),(1431,13208364209916567396390),(1435,1139516821281816738),(1438,106115154362518),(1439,1135033556780195901),(1443,136354408882380),(1444,14942159953224739758086),(1445,13208440776058035019846),(1446,1026937272400904263),(1448,83571273015320),(1450,14899929223),(1452,14020097521898996146236),(1454,1117010918779699332),(1455,115464222261428487545389103),(1456,127008492937429),(1459,1153061709319749815),(1462,13134568226422474448964),(1464,139102651064468),(1466,140752589545625),(1470,124826276857169123925016614),(1471,968378385771675814),(1472,118207567093831),(1477,1139544861982556347),(1481,16644120592),(1487,38385793119740276307787798),(1490,1026937276561686660),(1491,13960265861),(1498,1144046262788145329),(1501,1144046262788169905),(1506,13208337187768711651407),(1508,14020088513050138124341),(1509,16712081601),(1514,140204444647649),(1518,134705275658393),(1525,16980582641),(1529,968361891083649159),(1538,13134590746619634556964),(1541,1387141674270367764),(1542,134154714497157),(1543,136903493566597),(1545,10330613566177009647636),(1551,123709957996689),(1555,14295441541),(1560,2924853),(1561,36875853429412795251048468),(1562,1544801748974714930),(1567,16711950529),(1570,1080994217999245484),(1579,115457101809195093984813111),(1581,139102516822221),(1582,139102651064525),(1585,11806479192865823236121),(1594,93696436884977388666396697),(1596,15369691349),(1609,96718677692073663508422681),(1621,15237433991081979469849),(1622,2150175607069896720337864199553028),(1623,1026937277165666436),(1628,72846082459332233862955144),(1630,1153061709319676092),(1631,130857387729111),(1632,4686022490505305563183),(1643,1148557009173881015),(1647,11363649242107861958661),(1649,9224471041622993944754),(1657,1013427027099984005),(1660,13577312602188096593959),(1664,15089828501747556081668),(1668,1585320401457225760),(1669,12876304794493026664514),(1674,2435051291319650533380),(1675,32038674285319895036256262),(1679,140204377366732),(1683,122060220588179),(1685,119687567288493311217205314),(1688,87971199082632),(1689,14093884498193834369086),(1692,959354691828908165),(1693,15237433991081509568537),(1694,1711436585125765173),(1698,123707340300424),(1703,11806353092076257017881),(1707,38387453493357689371549721),(1709,14905541226988472623148),(1723,14093884496544365289527),(1729,11363649248705133256724),(1731,14610384314611207356482),(1739,140200014921894),(1748,13134550211474074664996),(1753,16644022357),(1758,9445881522748867354829),(1762,1932095923027591238),(1764,11363649248705133297709),(1769,869294794445946934),(1772,136349710737540),(1784,9335137974922853712048),(1785,136351724003460),(1788,136349643087893),(1793,138555108794397),(1799,16643792981),(1805,136354475253845),(1815,8438495061204280295303905735229444),(1816,34155954870289456265691158),(1819,172884213794315999365151217887529065201710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b20ddc58f0689 0x8d61a284f5131a 0x255c11dc4610e21 0x1da40f0858d0112) (w 0xd1402084f5046a 0x224319823a8113 0xfe436d82350ed2 0xd9c1dc839d09ea)) (q (w 0xd144168a23116e 0x1da20ddc1bb0113 0x2a4438882350cf6 0x13d41a58a790112) (w 0x2fac45b40898376 0x20b20ddc71109ea 0x78638884f517d6 0x78209dc4010275))) (q (q (w 0x18a412141e1802e 0x60e0c1845c846b 0x28a11dc55909bd 0xcf435140a3814a) (w 0x90e1758502814b 0x54a015c33d0055 0x17745af4153857a 0xa661f4837084bb)) (q (w 0x84214dc5c509b9 0x8f400f42118a2e 0x906120801e847b 0x7a0ccc199003d) (w 0x91c00f4245848a 0x926124801e848f 0x7a11cc239003d 0x1ec00f4237846e)))) (q (q (q (w 0x1f603e801e80f7 0x7a038c071003d 0x6d400f406b80d6 0x6de0db801e836b) (w 0x7a0cfc19f003d 0x73400f407580ea 0x7e0e9801e839b 0x14420e9c51d0a71)) (q (w 0x1f41c7429f8286 0xae651188b68543 0xcdc04483470541 0xd1c2864089822a) (w 0xd2c27a855f030a 0x26343b441858e5e 0xb4612383388543 0x13d40dd84610541))) (q (q (w 0x6ee45b82b90db6 0x2f408e802304dd 0xa3c0cc82f8823b 0x44c0dd4199832e) (w 0x70405c832084df 0xa8615e87e3100e 0xae648880411201 0xb4e3d387630b29)) (q (w 0x125a093c07d024d 0xd8426942d7944a 0x1f41c8419f833e 0xbc60a18b1c85c3) (w 0xd61dd803509ed 0x34c409681010375 0x4b606681ba8203 0xf4c2878ba70375))))) (q (q (q (q (w 0xdec65f84d50ad6 0x3ec07a81ba85e7 0xdfc0df851281eb 0x79412f819881f7) (w 0x65c11e8131034e 0x22320ccc143003e 0xbe64ae89eb1702 0x29a2080cd390201)) (q (w 0x66c13a430981c6 0x62c0e5432781a2 0xcc6113832d8352 0x7260d081c9032d) (w 0xa5414981f9003d 0xcde0da81e483f3 0x9ba19cc2410341 0x9be4cf899b04c2))) (q (q (w 0xcc01d80fd0391 0x10421880090d82 0x1e145d2400980fa 0x10458a81131446) (w 0x288c5d2403380fa 0x72402b8b1500fa 0x1f402081970066 0x7c40d386f08067)) (q (w 0x32bc1c28057003e 0xcc03e8041174a 0x10c40048b151446 0xce2a580028013) (w 0xbd201dc00911dd 0x14bc3e88d3d0cea 0x69e15a81d680af 0x75e2188a230511)))) (q (q (q (w 0x44c03581f9032d 0xa3c0f981cc83e3 0x14057878683f3 0x110c1be82f6800b) (w 0x235420985ad140a 0x63c27440098012 0xb1c29b8a210a6e 0xb1e4ee8dbc8513)) (q (w 0x786006801303c1 0x1340f281b10341 0x1264411404d836e 0x7845ee894885eb) (w 0x85a0f0c49b0be2 0x85e2af859314c2 0xbde26d83a5060d 0x6400a800f0375))) (q (q (w 0x133405d84a1001f 0x1c40dd40158ede 0xb740b4401980ce 0xec46a416993ba) (w 0xc1e18e839a85bb 0x4cc2f082550545 0x8cc359868b0cea 0x3400981ba8267)) (q (w 0x17d43b5400d802e 0x2b6a009c45708ca 0x6c419c40178276 0x67e03a819e84ab) (w 0x7ce14681f30395 0x782146c2dd0fb1 0x14c1a441e18c46 0x5d459380db0836)))))) (q (q (q (q (q (w 0x185a029caf106f6 0x100410b8a61061e 0xa7a06dc62d0abe 0x7a0bac2f10b6a) (w 0x29c0074217847a 0x29e2b18621058e 0x61214fc25b04ed 0x365a0c2c06b00ea)) (q (w 0x87421f42a38286 0x11f42098c5d02f6 0x4e3bc801282f7 0x253a044c0d30111) (w 0x6d459b42c780fa 0x79c12f833685bb 0x29020f3c291052a 0x1b941e4425f805a))) (q (q (w 0xc3e340868713e6 0x22bc1398d8304bd 0x8745ae425f93e6 0x104c62e8c0d168e) (w 0x233c349800d043b 0x241c28b821e863b 0x201c231831c843f 0x135c051431d954a)) (q (w 0x317463c80a3801e 0x104c1f980d907aa 0xce618e81c6866f 0xb94117802911ed) (w 0xcac1428a3f0d3a 0x1b9c3668a771926 0x356a014c24f057a 0x79e00682e303ce)))) (q (q (q (w 0xce4142ca2302a9 0x129c007431d863a 0x281460783368673 0xcde2dd80410826) (w 0x8d424d813b0989 0x73c19242358c52 0xcf639d8324839f 0xc4a1a2cd310375)) (q (w 0x28a189c811066e 0x3641ea8c7906ae 0x281460785bf07e6 0x28e0208413109e) (w 0x44458a82111189 0x8d446980c710ea 0x1f540ad898d119a 0x19e446488c30ff2))) (q (q (w 0x5fa06cc0a30626 0x161c0bfc7fd08de 0x2c5410887fe846b 0x201438587f10222) (w 0x11bc400880b131a 0x3640bf814b046a 0x2206cc041063a 0x264618413181e)) (q (w 0x846260801917e5 0x28144c480cd0636 0x344c688cd1266 0x33410881ba846b) (w 0x24cc5028c0f1312 0x234a108c00d0826 0x19e430f88750e16 0x25e440882350422))))) (q (q (q (q (w 0x5fa004c0090296 0x36408a80090072 0x27c4674009863a 0x1c9c17a800e81b3) (w 0x3620a5c639075a 0x8d6491817f88de 0x23bc24e88070296 0x22120a5c009063a)) (q (w 0x2e40e0891700c2 0x23ea17ac8070fc6 0x1d45a5803d006a 0x27941ba890706b6) (w 0x27cc139818b06f6 0x62436e86df0f3e 0x16cc00b81730f82 0x110441b83690b52))) (q (q (w 0x22140888d27088a 0xaec17a80dd01be 0x201c3f180b90382 0xc74477800d093a) (w 0xd6004814b123a 0xd449280270469 0x201c18e88ef0296 0x41434b40278012)) (q (w 0x5bc00b403581c6 0x201c06c8035106e 0xc7400488ef004e 0x11bc4ad88ce802f) (w 0x5c49281e11246 0x244778807004e 0x28c1014009863a 0x27e4449401797d6)))) (q (q (q (w 0x2fac00b8bcb004f 0x2a6444940178012 0x152c0ca4035911e 0xcdc4f3803481b3) (w 0x19244c440358012 0x37e302800904e2 0x4165be88bb05a5 0x14d456587970f21)) (q (w 0xf044818b4a8223 0xad44ed8453078a 0x145c2978289018a 0x330458a88e509a2) (w 0x116c23585f910f2 0x1744476854b0bba 0x22ac47388c31022 0x37c511815511d2))) (q (q (w 0x5e0208017006a 0x242f889950bb1 0xad40098684806b 0xa12009c3210236) (w 0x175a01ac017006a 0x5c01a889303c6 0x171410e40178012 0x41201ac017001a)) (q (w 0x1d142f28533040e 0x1eb40d2888b0e7a 0x145c2a584bd130e 0x41670788ce81bf) (w 0x71c00b88ef006a 0x201a00bc01711de 0xbc491803582fe 0x52e00b8009113e))))))) (q (q (q (q (q (q (w 0x233a0aac5531085 0x30fc0a541739b66 0x11bc2c3417f802e 0x12d405187f3111e) (w 0x5c0a5800902fe 0x30340de812c802f 0x233c34984130852 0x2444f80171c1e)) (q (w 0x62051c92311de 0x5c097812901f2 0x23bc36c80a28033 0x6f4679812c8147) (w 0x248c0bc801902e6 0x227c00b80a30752 0x118c56840198012 0x2400c80b51126))) (q (q (w 0x6405a80090fe6 0x8444bc81dc8147 0x5c00c80a3016a 0x6ac0ed40098012) (w 0x1a144f9893d0f3e 0x5e12786810cfe 0x3414a82dd0669 0x2e44c08c0a8033)) (q (w 0x340f240a38592 0x4b600682fa81f3 0xc320a5c00d06a9 0x3459b4179801a) (w 0x65600682d482ff 0xd0a0d2c00d0f05 0x342e641ab801a 0x76e00685de837b)))) (q (q (q (w 0x11b20eec00d0615 0x3418b41e1801a 0x796006836c83c7 0x42101c00d1299) (w 0x341da4011801a 0x7ce00681f2840f 0x7e20ccc00d0331 0x3402641f9801a)) (q (w 0x14e0068052809b 0x192006c00d01b5 0x288c46140658576 0x84611188c681b7) (w 0xb242b086bb16b1 0x5660ac8118843b 0x5e05c80170ac9 0x1d3c08d81f51a01))) (q (q (w 0x5c44281710cfe 0x119c22c86af0736 0x244445a815d0172 0x134400488df090e) (w 0xecc1d88930802f 0x2cf20b8c47b0e5a 0x2cbc44280e30352 0x1c943af824f055e)) (q (w 0x13b43d087a30d9e 0x24942a585e30896 0x88e268800911be 0x244445a801702e1) (w 0x23bc00488df0246 0x13442a58923005e 0x16643948928802f 0x121c1b5809705a6))))) (q (q (q (q (w 0x8d41118016846b 0x2494491802f11de 0x447d800911be 0x87c0048923120a) (w 0x248c1598905120e 0x227c00488df0fc6 0x167c0d78504802f 0x1a7c305878f0f3e)) (q (w 0x4444ed41af8e0a 0x182c3cd8a77034e 0x17c417e81728223 0x2bb4102876c8447) (w 0x11d405c82c90222 0x145c297854b0bba 0xec41d789308223 0x22d46d98110840b))) (q (q (w 0x145c26882051222 0x446492854b0a5e 0x17741b5848d012d 0x1d442bc86ce84e3) (w 0x112c27683fb0f42 0x134413881110916 0x237c11188fb0a5e 0x44649285dd0012)) (q (w 0x16c5c980e302b1 0x50c34481990526 0x2d6412688850f36 0x2e4164821d01ee) (w 0x201c47d852f0bba 0x44448389250446 0x247400b889f0db2 0x342c23940178fc6)))) (q (q (q (w 0x4461d9820481ef 0x48c224848701ed 0xaec05c84e282b3 0x5c435780f702c2) (w 0x1bd438740f78222 0xc8c0b183eb0192 0x8ac1098cf91a9e 0x9445978d1705da)) (q (w 0x1b9c367875f0ef2 0x1e843d187a506de 0x112c27680970f52 0x56429080f70bc6) (w 0x1344088820d0246 0x16646e240c98a96 0x123404bc09705a6 0x447d80c906d6))) (q (q (w 0xacc4828907043e 0x237c48888b51246 0x32649287e30012 0x13442768111035d) (w 0x22d4483821f0a96 0x177400488df1222 0x2d643c7895d0a5e 0x70c47740f7924a)) (q (w 0x221407b8143029a 0x62463a825d0f82 0x1e3c37386cd12ba 0xbf447d8b590f36) (w 0x237c49282bd0be2 0x63471740f78012 0x94c4758d5b04be 0xab41368273060e)))))) (q (q (q (q (q (w 0x103405f82bd0066 0x11a0a6c39b0d5e 0x1f04391871d08fe 0x2fc488837702a6) (w 0x23bc00488df081a 0x11e3f188cf08c2 0xc1c0e989b90ee1 0x6046ad8c3304a2)) (q (w 0x534023852f0a6a 0x11ac22d8d870d5e 0x3dc46780bf081a 0x191c2ee8911116a) (w 0x249415e83190be2 0x3243f1800911be 0x1b4a023c91d002e 0x22bc1398437005a))) (q (q (w 0x233c05f840d125e 0x1c9450e88fb05fa 0x26943d087a31282 0xe542a8848d0006) (w 0x17c415e85dd008e 0x244445a80170192 0x237c492891d0fc6 0x260c47740178012)) (q (w 0x307a023c47f090e 0xb405240c9869e 0x3b4127896281ef 0x32ac105805682b3) (w 0x1dcc53b89411a76 0x7ba02bc77d0eea 0x2ac40382f70592 0x248c3f180e1080a)))) (q (q (q (w 0x18c400488df0566 0x248c0b9889f002e 0x128c00488df0566 0x5c44281c711de) (w 0x2446f89070566 0x9840c281988303 0xbf40c2c60505e2 0x241c159889f002e)) (q (w 0x63600488df0302 0x374130819f0e65 0x6341788175030a 0x237c48382b30302) (w 0x37644f80170012 0x19fc162893d02b1 0x2e40ae80b7156a 0x248c017880711de))) (q (q (w 0x93c44f86051222 0x56600488df01da 0x12dc1cd85690025 0x115c07684850972) (w 0x147a009c0f308ca 0x16642be80c5056a 0x1ca408d84390976 0x3b402b86d10d0e)) (q (w 0x4c23284570a5e 0x15344984013822e 0x15a454589b30736 0x11940798013015e) (w 0x4e268852f08ae 0x23bc318897b0cd9 0x87c47d801300af 0x247448888b505fa))))) (q (q (q (q (w 0x17c427d889f0c0a 0x2446f80dd02b2 0x5640b987e3002e 0x1f02009c7e3002e) (w 0x5743d683e9012a 0x89410d852d0776 0x201c477847f0a92 0x410f87b314ce)) (q (w 0x244c66b856d12b2 0x241434985e7005e 0x237c4918123132a 0x227c1818605123a) (w 0x92c0528848812b 0x14bc08d86810ea2 0x1b6404a40a59c62 0x37427d8013110a))) (q (q (w 0x4e00487e3002e 0xac1e7875716d9 0x38c429780a5015e 0x227c0098056812b) (w 0x2afc4774013802e 0xacc150892280af 0x1f8c44280ed0026 0x3452052c00911be)) (q (w 0x47408f86ff015e 0x1a2453b87751826 0xec45b687590ea2 0x31612781670766) (w 0x11342258c35052d 0x48c12780c508f6 0x3b41c184d101e6 0x241410f800111f6)))) (q (q (q (w 0x38c448888b51246 0x221407680a5120e 0x1f8c48e801302ce 0x6b2062c00911be) (w 0x2f4057821f1606 0x233c39587490eca 0xaf423080290642 0x3b40528907018a)) (q (w 0x247448888b5110a 0x4c0b3800911be 0xacc0e340298fc6 0x296483800911be) (w 0xc1a062c3c70235 0x2e455a8a9d04a2 0x152408881710576 0x22d423f8481155e))) (q (q (w 0x23ec268821f1222 0x420e89230bce 0x24740b38e3109f6 0xd8a06ec00911be) (w 0x301208ec1670576 0x9a413384bd0af6 0x1d44367873d0236 0x1c8c49d86e70d12)) (q (w 0x113422582970e56 0x59c71884d108f6 0x1bfc68a4171823a 0x1de408f80210822) (w 0x1d0c1b786891276 0x342439087490e7a 0x3740b8853107ca 0x237c0b38911116a)))))))) (q (q (q (q (q (q (q (w 0x247410f841d0012 0x37600088fb09f6 0x1dcc0fa87311959 0x1d743cf86890ea2) (w 0x2abc11f85490eca 0x38c268847f086a 0x5c618a80e701d6 0xb6c1398c310125)) (q (w 0xe6c15d8d010322 0x24e07380eb08f6 0x5d61c983e1131d 0x24e23d80b90125) (w 0x22d40498459100d 0x23ec268841d1222 0x13ec10f81750002 0x2446f891d02ce))) (q (q (w 0x347c0ff87ac8127 0x24c1d5853107ca 0x248c2f380dd02e2 0x2446f8911116a) (w 0x23ec48e821f02ce 0xeda049c4fb0002 0x82c53b859f000a 0x25f43cd878f0f32)) (q (w 0x176c2a48bc9137e 0x11fc18a86190c36 0x237c0b38911116a 0x64408b852f0012) (w 0x252002c2bd1032 0x244445a800508ca 0x59c00488df08ae 0xe4c232802a800b)))) (q (q (q (w 0x1cfc39e85f302a6 0x6440028d01035a 0x14bc40c864d08ae 0x23ec04985f1057a) (w 0x22d420e821f0002 0x12d418c891d1222 0x13ec0b3800911be 0x24e42d88ce800b)) (q (w 0x237c01480a5000a 0x4c00b87e30012 0x188c0f1829a800b 0x3b415040298bce) (w 0x22143f180291246 0x5c00488df0026 0x1942014c00511de 0xa600b8029000a))) (q (q (w 0x14bc1bb89830f81 0x407088fb0156 0x5c48e87e30946 0x248c00288ef0026) (w 0x199c19540058052 0x5e2518c1e8027 0x233c014cdb30245 0x2446f8005012b)) (q (w 0x25ec32282d0800b 0x16bc00c40a591de 0x337c0184019848e 0x1a0433f892513e6) (w 0x2e438c80b702b2 0x2446f8885049e 0x1f8c02788fb100e 0x237c42d88cf000a))))) (q (q (q (q (w 0x100400a40318012 0x23bc4bd80050c8a 0x74200ac89f0062 0x5fc6f981b500ea) (w 0x6644f83010032 0x64018c4691245 0x227c1238301066a 0x18ec0184019900e)) (q (w 0x227c00288070032 0x5418080a5002a 0x195a00ac89f000a 0x664928621128a) (w 0x1faa052c1670189 0x122c246825d07ae 0x1b9433f895d057a 0x27cc05c81a70d0e))) (q (q (w 0x11c438240b78d02 0x4ca062c48b091a 0x27cc4a080af0346 0x15bc362842d0412) (w 0x3b463a82eb173e 0x3762ee82bd049e 0x48402f86550189 0x39c07580b9016e)) (q (w 0x31406487c0818b 0x11bc15388cf129e 0x2dc090805b0802 0x121c47780551246) (w 0x22d4488800508fe 0x540e088070172 0x2de00488df0fc6 0x2d9c44280ed0705)))) (q (q (q (w 0x237c02a862111de 0x5400287e30012 0x2dc492880708fe 0x3264b58004818b) (w 0x314491846911de 0x11fc40380b7124a 0x1a0412f8d5a816f 0x31605f812115e6)) (q (w 0x108a090c2bd061d 0x46c6808023004a 0x2fc15e80c50242 0x11ac1cd86af081a) (w 0x12c422c83888047 0x1d1436f84bd1a12 0x138435b86bf13e6 0xaec04e82ed05ce))) (q (q (w 0x241402788fb0032 0x142b98911116a 0x221407580b90382 0x2dc08e82bb0682) (w 0x2446f8015100e 0x6640380310fc6 0x241402a81f7069d 0x6447780050012)) (q (w 0x15241138590804b 0x1e6c4d28ae31792 0x27cc53b895d0dbe 0x13c47d84e10d6e) (w 0x274176846f119e 0x244445a89250bba 0x1400c88ef0802 0xd4407580251246)))))) (q (q (q (q (q (w 0xaec05b81c10172 0x2446f8015100e 0x128c06440058fc6 0x1600c88ef000a) (w 0x376200ac37900b1 0x5b4182812f01a6 0x1444f807d0033 0x244918905004b)) (q (w 0x16611e80f8809f 0x233a00cc0190009 0x1403e801908c2 0x183200cc89f009e) (w 0x17944ae84f9041e 0x6440c780b3008a 0x18bc0a3833d0dba 0xaec03285b100c2))) (q (q (w 0x201c175824f02c2 0x248c482800111f6 0x121c00c8911116a 0x11600488df124a) (w 0x1a7413580f10135 0x1ea442d8a7703f6 0x11415e8c5708d2 0x640028115049e)) (q (w 0x11600488df124a 0x214027c0cd0111 0x52462d831e80c3 0xa54504806f029e) (w 0x22dc4918113002a 0x4ac40380cd08d2 0x216c46785c30202 0x3f403e800911be)))) (q (q (q (w 0x560228885000a 0x27cc0a38dc90e0d 0x34ac35786df01de 0x120412781610a76) (w 0x30416b4045890a 0xaec12780450d5e 0x22d423384850902 0x221400488df1222)) (q (w 0x2ac16b40458032 0x11641f081e10d5e 0xaec1278467097a 0xcac1988a3e80cb) (w 0x1d243738a7704ae 0x1f400488df1222 0x1be00c82bb000a 0x11a403286991245))) (q (q (w 0xa643e0816b00de 0x1448888b5008a 0x447d88850012 0x201c48e80190576) (w 0x347c10181c6808b 0x540228005058e 0x18c027812e808b 0x1140b0880680cb)) (q (w 0x241438640198032 0x9ba00cc0090032 0x5400280fd0b86 0x2446f80930032) (w 0x227c0178e02802b 0x94467801511de 0x2eec00f4019900e 0x2c2c3c540258722))))) (q (q (q (q (w 0x1160b780bb16ea 0x8c43e080850105 0x2ac02789a3044e 0x191c34981e1184e) (w 0xaec48e841d008a 0x1418c880702de 0x116492801511de 0x1f4022810d119d)) (q (w 0x64004800511be 0x1b7a022c807110a 0x49c41980ab02a6 0x309c5518dd90f82) (w 0x1cc47d852f02de 0x2474002801511de 0x5bc04c89230946 0x1144778019100e))) (q (q (w 0x233a027c005002a 0x264491804f08de 0x14403816f008a 0x271a022c01511de) (w 0x184094404f8ace 0x5bc12480771972 0x2ac405d8a2a80c3 0x1be0b7862d141e)) (q (w 0x32e40308151098d 0x1f04203824900ee 0x1bc49280c702be 0x24440b783111246) (w 0x23bc0228019110a 0x5cc4038005002a 0x5bc4e286391246 0x544778005008a)))) (q (q (q (w 0x6403e8d448033 0x1600a88ef000a 0x56491802f113d 0x19200cc15f018d) (w 0x2402e404580ee 0x2a940024061800a 0x19405a826480cb 0x262c0f44065800a)) (q (w 0x1962348065000a 0x48c037ca230ff1 0x1cc230806e80e7 0x19400487fb000a) (w 0x1be0eb881080cb 0x1ce002800911aa 0x1ff4039846f01b5 0xcea032c00500ca))) (q (q (w 0xdc3eb40739ba6 0x25741418d328107 0x25e400240858a96 0x1403284b51022) (w 0x2244086888e8113 0x140048a23187e 0x30c471409380ca 0x2401b82a510ee)) (q (w 0x21f4063890a806f 0x45400840999202 0x21ec38588fe8023 0x246433780a28137) (w 0x1c2c07682e51136 0x1e1a04ec15b049e 0x2224417803306de 0xc94109809d10fe))))))) (q (q (q (q (q (q (w 0x64436f86c50eba 0x206408b837702a6 0x26c26885170a5e 0x2e40ad80990022) (w 0x215418c82c90be2 0x16fc5ea80370072 0x22400280650082 0x11bc46040118126)) (q (w 0x4404480090067 0x1c2c0be88d2806f 0x26408688748133 0xe402083ed0442) (w 0x1940028011006e 0x1f82008c0930112 0x1efc0ab815b008a 0x2f544908019018e))) (q (q (w 0x220c1c0890d0b7e 0x24c04480650022 0x4344634011800a 0x1db40d380488033) (w 0x83400189bf108a 0x2c7c46488a5118a 0x2e4164810d0bba 0x234c48c80428007)) (q (w 0x6400188bd11fe 0x24019803902b6 0x2c54511827f0082 0xe0400285d70c52) (w 0x19400280111446 0x12001c0930112 0x288c0024011987e 0x11ac22d814c8033)))) (q (q (q (w 0x18a401c880b04e2 0x1fe458a85d70ffe 0x200400487fb0032 0x200c3fa80050082) (w 0x19400887f30112 0x6ea001c003100a 0x372008c07500d6 0x1e4c0e2848b02c6)) (q (w 0x844473403381da 0xe62eb8004806f 0x1401c864115a1 0x2f2c00140438006) (w 0x1440134045800a 0x2634021804500c2 0x202a013c003000a 0x10e07688f30706))) (q (q (w 0x11644385071021 0x21e2024c0ed0389 0x18fc02280490432 0x18400180390c66) (w 0x21e2024c027000a 0x59c0ad88e90066 0x9c2b980450092 0xc01c863f0c66)) (q (w 0x2222019c00500c2 0x189c01380330086 0xc00280390c7e 0x18cc0f4403380c2) (w 0x10e00280030072 0xde0208a23006d 0x1e9c195848903b1 0x10f439587290dce))))) (q (q (q (q (w 0x2f4057833f0e42 0x119422b85dd014a 0x121c11682e7057a 0x98400e81ba808b) (w 0x7c40f3829109f2 0x11407180e701d6 0xb8c00c88c9114a 0x15cc2308487045a)) (q (w 0xcc01b804300c2 0xc01c86330c7e 0x1ec200ec005004e 0x8c246855706d6) (w 0x288c461840d08b6 0xdc00e88ab11d2 0xe431f8633004e 0x10c0308003000a))) (q (q (w 0x18fc01381150142 0x7600280030072 0x7453f881f11e5 0x1401c86270c7e) (w 0x1fa200ec0030ae6 0x15cc00c85d715a6 0xa3200cc0050006 0x14001801d131a)) (q (w 0x48a00cc0190012 0x24041801916a2 0x118401d4023803a 0x20c00c81230046) (w 0x144c68009003a 0x4c402c40038006 0xe4420d8010800b 0x2bc409d849d087e)))) (q (q (q (w 0x7745bf400986f6 0x7625683388033 0x35da005c00b05e5 0x67438a40238a02) (w 0x288c00040278006 0xce0d489d88003 0xde0dd80710391 0x6dc0ca829f01f1)) (q (w 0x19c0d08197092a 0x6e40ca40398006 0xdc0388327032e 0xc0ea80390376) (w 0x10e5c580f88073 0x11658a80010209 0x172024c0030de1 0xc13b40518246))) (q (q (w 0x186001827a80b3 0x9d2032c00304f1 0xc06540678006 0x1d600180ce80e3) (w 0x35a041c00301a1 0xc0c940898006 0x26600183fc8127 0x106204dc00313b9)) (q (w 0xc20f409d8006 0x29600182588147 0xb62057c00304b5 0xc4e740b38006) (w 0x2de001843a816b 0x111a05cc00313a5 0xc24140bb8006 0x2fe0018186817b)))))) (q (q (q (q (q (w 0x130a060c0030295 0xc27240c38006 0x31e0018194818b 0x17ba064c00304f9) (w 0xc28a40cb8006 0x33e001851a819b 0x6aa068c0030a45 0xc2b840d38006)) (q (w 0x36e00183a081af 0x162a06ec0030afd 0xc05440e38006 0x39e00185aa8153) (w 0x16e2075c0030aa9 0xc0de40ef8006 0x3f600181da81e3 0x792080c0030599))) (q (q (w 0xc31b41178006 0x4860018668823b 0x98a003c003000d 0xc40941278006) (w 0x4c60018182825f 0x50206ac00301a9 0xc0ce41338006 0x1e600180788277)) (q (w 0x6a0a0c0030335 0xc0d8401b8006 0x52600181d4828f 0x5a209ec0030279) (w 0xc12a414b8006 0x53e00182ce829b 0x132036c00300d9 0xc053404d8006)))) (q (q (q (w 0x5241c580368007 0x23ba01bc13b0146 0x12448e40a3962a 0x6ec0388128814f) (w 0x1a603480d701ea 0x248a038c0450145 0x9e0388863004e 0x9c03888630445)) (q (w 0x225c020889e804f 0x9c58a891c8147 0xdc58a87e2804f 0x9c2b9800b00e2) (w 0xbe201bc0710c0a 0x35e175893d0612 0x227c3aa81df0f81 0xf340474129805e))) (q (q (w 0xf9c048408f87c6 0x1fe047848f00fe 0x8c403f805f0dd5 0x29a407481df0f82) (w 0x27ac2cd85990bc6 0x1c5c33980e5128e 0x1b7c371893d12ba 0x201c6fc81c10dba)) (q (w 0xbc44f82eb0252 0x244408a84311246 0x136446789071b66 0x9c02288550002) (w 0x2c01b8071162a 0x1c430280270ae6 0xbe40889228017 0xde4478c3f119d))))) (q (q (q (q (w 0x233a02fc07d029d 0x1f8a038c001162a 0x144482405f80be 0x2c6d9807f8d86) (w 0x2e02480710002 0xba047c22911bd 0x4358809182e6 0x14c02280270ae6)) (q (w 0x114477800b124a 0x4467802911be 0x2e0af8ace8003 0x2212000cb150001) (w 0x7e2000c001162a 0x29449180c7036a 0x2c54000813d0276 0x458a8db28003))) (q (q (w 0x62c05e400180e2 0x2d540dd40278556 0xd7c01e404581ce 0x5ac07a80810282) (w 0xb1c034812b029a 0x11201ec0d500fa 0x2dc462e8075003a 0x23bc46f88cf038e)) (q (w 0x48406d81ba803b 0x2240dd4045813a 0x504030407180ea 0x112030c09d0112) (w 0xa540da8113018e 0x116052814b03ba 0x12f4194808d023d 0x2a1c4a886dd0cfe)))) (q (q (q (w 0x7203ac16705d6 0x20c0dd401d8922 0x20e05285d28103 0x38c300863b0a89) (w 0x37c2046c0010166 0x19a05ec0b3048e 0x4840dd80890282 0x14fc4eb805880cf)) (q (w 0x18ec05e812d028e 0x7202cc0b30136 0x44c038401d8092 0x23ea044c0bf0526) (w 0xf43f140bd8002 0x1b6400e8123119e 0xf0c35a403d923a 0x12f41198d09055e))) (q (q (w 0x7ac10489510cc6 0xbac0b3824300ea 0x244444f89bb1aae 0x3b413f8855090e) (w 0x7a01ec01d007a 0x19c300806b0b12 0x19a03ac0c7022e 0x2fe0da8113018e)) (q (w 0x7421880451209 0x3e42f5807481c7 0x7c08e801080eb 0x38a008c0750472) (w 0x241405280611be6 0x1d6442801d0862 0x248a071c1dd051d 0xf636c803d00ea))))))))) (q (q (q (q (q (q (q (w 0x1d605f814b01c5 0xf2071c85b0fa9 0x16448e403d8092 0x187436c803d1246) (w 0x5046ec403d807a 0x33c03e812b0072 0x1f8c06a827f0246 0x181401e85730c96)) (q (w 0x355a01cc01d025e 0x59c07689bb0ab6 0xbac01e801d090e 0x233c44f803900b3) (w 0x248a01cc01d0246 0xe444280a500ea 0x1b6400e8123119e 0x25a03aca230073))) (q (q (w 0x175c01c40978a2e 0x2d2a067c5f10c92 0x65c3af8141169a 0x27ac03e81a90f46) (w 0xbac02c80e305be 0x19e4462888f090e 0x10c401e803900a2 0x1660008075003a)) (q (w 0x7a021c0c70085 0x311402181b5046e 0xda43da807b071a 0x37c04b86ef07be) (w 0x16443a814b0036 0x223c3618099090e 0x15cc0208b1f1192 0x14433c88c50a2e)))) (q (q (q (w 0x74218803d0072 0x15cc067800100ea 0x36a201cc605007a 0x1e8c3af8b2f065a) (w 0x152c243808b15de 0x10e0a2874f0a2e 0x10c01583530231 0x1c143e086ed048a)) (q (w 0x1cf4035846702ca 0x145c11a81450cfe 0x19c04e841d090e 0x116448888b50166) (w 0xae403815d01da 0x141ce85eb0119 0x3ec00f8217176a 0x241c0df860500d6))) (q (q (w 0x19c04e85730056 0x2fc43040058166 0x2cc0338005110a 0x743f180bd1246) (w 0x12401c8079007a 0x233a002ca230db2 0x7409186c313ce 0x1435280050072)) (q (w 0x7403788ee800b 0x8c145402b800a 0x3b449e895d0d56 0x742188005051a) (w 0x2bc026402385d6 0x16c0338065003e 0x47c11382ab0156 0x27452483250236))))) (q (q (q (q (w 0x74218828d01da 0x284002889305d6 0x19fc36e801d0076 0x224c02088e70046) (w 0x8e01585dd000a 0xbfc052809d0111 0x21e4052800500c2 0x8e00288ef0046)) (q (w 0x23ba01cc4711c6d 0x8e011861d000a 0x2cbc69984330fed 0x1e7c4ae8085070e) (w 0x152c268802b0bba 0x23bc02088e70a2e 0xa34076802311ca 0x400e8431000a))) (q (q (w 0x1ff422f86e88077 0x1dcc5ac81350222 0x8ec01d878f0e9e 0x9c42ee88e91156) (w 0x152c268802b003a 0x23bc02088e70a2e 0x4011800511ca 0x2cbc0198d328077)) (q (w 0x152c015879f12ba 0x239402088e70a2e 0xec43c80a50046 0xce000800511de) (w 0x1d3c5ac80271809 0xec43c80330f1e 0x14bc477804111ce 0x14472802b0046)))) (q (q (q (w 0x2b9409140238002 0x1400e80231186 0x80200ec09f000b 0x8e06a800502de) (w 0x23ec013c98d0009 0x152015c00111f2 0x50c6714033893a 0x106c08581fd01e2)) (q (w 0x1b40a580db0376 0xee000809b014a 0xec00c81b5018d 0x19a00cc0a50296) (w 0x1c40d2403b8182 0x12d4019802e807b 0xbc31c8359000a 0x12019c005096a))) (q (q (w 0x144c68033006a 0x11c422f83ca8067 0xb0c175829d067a 0x45400284b50382) (w 0x201c45a89110bba 0x9c46f4035910a 0x802013c0a70066 0x1f8a019c16f01aa)) (q (w 0x1a43f140438046 0x1363f1800502de 0xac44be80390679 0x9c40381c10586) (w 0x177417588b51222 0x1aa44d6402b8056 0x24f44ae86ab0516 0x1b7463188068073)))))) (q (q (q (q (q (w 0xa7201cc9070072 0x201c01582c30ab2 0x177401380ed022a 0xae17580ed0072) (w 0x45c01e81b70021 0x112008c63901de 0x241201cc0611be6 0x12d401780b70022)) (q (w 0xac008c431000a 0x201a015c027009a 0x4e405440458586 0x19c03881bb0186) (w 0x72a028c061013a 0x51c12080ab039e 0x49417181dd018a 0x1146f980510226))) (q (q (w 0x2214052801b00c2 0xc642f8809d0056 0x5cc013804d0022 0x227a008c0270022) (w 0x26340028011021e 0x7c40284011800a 0x9e05280611be6 0x4602480111239)) (q (w 0x2312015c0490099 0x14600087ff08de 0x12d401781290055 0x35a02ac011000a) (w 0x15436e895d0a4e 0x241a02ac2eb0022 0x1402a80098012 0x145c0044055910a)))) (q (q (q (w 0x23ec008800500aa 0xd401540098002 0xb0427f81548057 0x1b7c4ae8941135a) (w 0x4429785dd0dba 0x260158008806b 0x1425a802f0032 0x20c022897c8033)) (q (w 0x23ec29785dd0036 0x2400c80010022 0x17446f40098092 0x1a5404940098012) (w 0x5400240198cb6 0x6e002885d0012 0xae0048049113d 0x30fc00e8db3006d))) (q (q (w 0x6c0158009000a 0x6c32187ee803b 0x237c047801111ae 0x7400280091122) (w 0xb400c40098002 0x89c57187fe8033 0x1eec0d4807b003e 0x1f6c07687550516)) (q (w 0x1ea437386cd0046 0x23d44bc83991a66 0x23ec43d804105d6 0x40048011000a) (w 0x25e401987e28037 0x11c3e0401d800a 0x151c33f8231150e 0x11dc2a781b30236))))) (q (q (q (q (w 0x6c42a854b09a2 0x201c07682eb1222 0xfc08a80110382 0x5dc0048885007a) (w 0x221407680110a96 0x9407d401f8012 0x15cc30281bf06fe 0x7a011c06b0022)) (q (w 0xf40118907043e 0x4544bc88070382 0x760088005003a 0x13a4387802d0ca5) (w 0x1d441f58a391092 0x1e8411883af0d9a 0x35dc50880d90f52 0x177400284b505d6))) (q (q (w 0x13442a582710a5e 0x24008884506de 0x1f410a82e0803f 0x7c3e7899d016a) (w 0x2154008884506d2 0x74017801b083a 0x1f72012c005096a 0xae00280410066)) (q (w 0x10c01585170049 0x25f2012c01b0022 0xbac40381c10586 0xbc29785dd110a) (w 0x4400284b5003a 0xae01281150036 0x200459f815b1075 0x7e28b801e805b)))) (q (q (q (w 0x2417580ed005a 0x1425a802f0a5e 0x42442b402d8022 0x21f4576876d108a) (w 0x1040168a9710fe 0x7401780250056 0x240088005096a 0x233a00dc01b10aa)) (q (w 0x12d4091802f12f2 0x4200ec009000a 0x18c1a2401f803e 0x1f740b780770266) (w 0x2cfc01a800b0f7a 0x7c15c88c71002 0x17c4008800505d6 0x22ea005c041003a))) (q (q (w 0x2bb417682e7045e 0x2a5c42288570eda 0x144005887f10fa 0x742f8804d0082) (w 0x2e00d88550022 0x1425a89050121 0x6c00ec0090862 0x9642e8004803f)) (q (w 0xb443a810d0fe1 0x10401285f100a2 0x2154004800b003e 0x25e400a400b8036) (w 0x6e00284b5005e 0x152c37d80190da9 0xebc2d140198022 0x89c19982e301b2))))))) (q (q (q (q (q (q (w 0xadc165897b0032 0x215400284b50556 0x9c4297889f1222 0x23ec28b823b0012) (w 0x2c00d85dd0022 0x1c0200cc001110a 0x1e54140879f0b06 0x215c1fd8aed0f1e)) (q (w 0x134400c801f96b2 0x24008854b0a2e 0x6c47d88850bba 0x73200cc0010016) (w 0xcbc0dc80710262 0x21c01180670182 0x201c00c890712f6 0x2c44f8005096a))) (q (q (w 0x66005801b02e6 0x7c00440239446 0x4428b854b0bba 0x7b436a401f89a2) (w 0xbbc237810103d6 0x7c206854b0476 0x28c297851709a2 0x2444a8899111e)) (q (w 0x30fc00080110bba 0x1ca00fc01b000a 0x21bc43d887d0c86 0x640208023003e) (w 0x4400284b50036 0xe2005c0010016 0x12d4017800b014a 0x2409188cf000a)))) (q (q (q (w 0x17c418c8026800b 0xea002c00b000a 0xc046f981250192 0x2940308005113e) (w 0x16024801d0016 0x37640a0812701d5 0x107405c807d0256 0x41c04040098fc6)) (q (w 0x3fc081807d0256 0x1f8c03f8925095e 0x2e0028009119e 0x81c00784a901f9) (w 0x3e4a2862101a2 0x249446f80cd1245 0x4144774011800a 0x4406984fb0d62))) (q (q (w 0x1446f89251246 0x241400789248023 0x4da00cc0050862 0x6e0b385291692) (w 0x8423380ad000d 0x1b943418745054e 0x201c22c801b0dc2 0x21540b38e3101e6)) (q (w 0x145c07681231222 0x22144918019123a 0x1e05e80110016 0x1c47781e3104d) (w 0x10c448289250032 0x1400089230022 0x2e0388428800f 0x237c209855d013a))))) (q (q (q (q (w 0x1c0b98005124a 0x233c70d80068023 0x249c02f40198012 0x143f189250032) (w 0x2f1422f80f68033 0x1e7c43385f307ce 0x8c436e86df0026 0x145c16184d10312)) (q (w 0x100c00b40138a5e 0x25ac48e80130f82 0x70423488ef0946 0x1c05e841d100e) (w 0x6408a89251222 0x1e0088095000a 0x1c40dd80cb1579 0x7cc05d4011813a))) (q (q (w 0xa3c0258179028e 0x18400881130526 0x237a008c0a5013a 0x14003892501ba) (w 0x249400880948027 0xc6427d84d7000e 0x1e00080050026 0x27449288db0015)) (q (w 0x5cc46f80050826 0x241c2af80031246 0x1446f8925000e 0x14c2fd86788007) (w 0x2494003890702f6 0x14403800311be 0x2d840b940039246 0xc0028925095e)))) (q (q (q (w 0xe003890711be 0x2433c846100fd 0x2e0018431000e 0x14492800f038d) (w 0x3b4655813e801f 0x1a2449d85088023 0x1d2439e86e70d9a 0xaa4058401381da)) (q (w 0x14ec15f8a9d002f 0x132c1f086ad060e 0xba41728013097a 0x59c07684590022) (w 0x5c09b401188ce 0x119c00884850a76 0xc42f8816708b2 0x3c48e8911100e))) (q (q (w 0x215444280030016 0x3e01486788017 0x2e00380030016 0x2494003800d120d) (w 0x36002800b11de 0x8c429782c30b01 0x100c41387c11246 0xe442a4828707be)) (q (w 0x1ac07d804f13de 0x70403881bf06fe 0x249447d80e1100e 0x2c4778007120e) (w 0x3448e8009022a 0x1c00780050002 0xa8c48340018006 0x1c00080a5124a)))))) (q (q (w 0x2492000c049000a 0x2cc65e4003800a 0x227c00189951246 0x233c36c80050002) (w 0xc000889f00ae 0x52002c4910007 0x400180051b66 0x92)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h20 h28 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3954 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R u100 Z2054 100),(R Z3209 u110 110)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4060,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1352,Z2383,Z3433⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u79 Z1585 79),Z2613,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,(R Z2883 u64 64),Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u46 Z2135 46),Z3292⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1467 21),(R u79 Z2417 79),Z3505⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4164,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1620,(R u37 (R u21 Z2719 21) 37),Z3716⟩,⟨Z929,(R u101 Z1891 101),(R u57 Z2928 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4025 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1221,(R (R Z2219 u108 108) u123 123),Z3308⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,Z1515,Z2471,Z3570⟩,⟨(R u46 Z687 46),(R u37 (R u1 Z1677 1) 37),Z2796,Z3760⟩,⟨Z980,(R u37 Z1960 37),(R u121 Z2976 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4043,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u121 Z1277 121),(R u46 Z2341 46),Z3331⟩,⟨⟨(R Z511 u78 78),Z4131,(R Z511 u78 78),(R Z511 u78 78)⟩,(R Z1550 u78 78),Z2551,Z3616⟩,⟨Z793,(R u100 Z1754 100),Z2839,Z3789⟩,⟨(R u85 Z1065 85),Z2019,(R u57 Z3112 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3959 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2061,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2390,Z3439⟩,⟨⟨(R u79 Z551 79),Z4152,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1589 79),(R Z2619 u59 59),Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2900,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1190,(R (R Z2166 u108 108) u110 110),Z3296⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,Z1496,(R u79 Z2424 79),Z3522⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3722⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1227,(R u46 (R u37 Z2278 37) 46),Z3314⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,Z1519,(R (R Z2484 u108 108) u110 110),Z3577⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1703 65) 101),Z2806,Z3764⟩,⟨Z988,(R u37 Z1971 37),(R u121 Z2980 121),Z3921⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4047 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1296,(R u46 Z2345 46),Z3341⟩,⟨⟨Z520,Z4135,Z520,Z520⟩,Z1558,(R Z2563 u58 58),Z3620⟩,⟨Z797,Z1765,Z2850,Z3795⟩,⟨(R u21 Z1077 21),Z2031,(R u121 Z3137 121),(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3245⟩,⟨⟨Z379,Z4069,Z379,Z379⟩,(R (R Z1390 u92 92) u123 123),(R Z2406 u15 15),Z3454⟩,⟨⟨(R u79 Z557 79),(R Z4156 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u79 Z1596 79),(R (R Z2644 u116 116) u123 123),Z3694⟩,⟨Z903,(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2908 u116 116),Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1202,Z2170,Z3300⟩,⟨⟨Z463,Z4095,Z463,Z463⟩,Z1504,(R u79 Z2428 79),Z3543⟩,⟨Z618,Z1648,Z2765,Z3746⟩,⟨(R Z959 u20 20),(R u46 (R u37 Z1910 37) 46),(R u121 Z2941 121),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),(R u37 Z2296 37),Z3318⟩,⟨⟨Z499,Z4122,Z499,Z499⟩,Z1527,(R u57 Z2490 57),Z3598⟩,⟨(R u79 Z768 79),Z1732,Z2814,Z3776⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1986 101),(R (R (R Z3100 u92 92) u116 116) u123 123),Z3926⟩⟩,⟨⟨⟨Z181,Z4051,Z181,Z181⟩,(R Z1313 u58 58),(R u46 Z2349 46),Z3359⟩,⟨⟨Z532,Z4139,Z532,Z532⟩,Z1571,(R Z2589 u116 116),Z3639⟩,⟨(R u79 Z811 79),(R Z1787 u36 36),Z2858,Z3825⟩,⟨(R u85 Z1103 85),(R u100 Z2043 100),Z3158,(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,Z1447,Z2413,Z3495⟩,⟨⟨(R Z587 u44 44),Z4160,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1606,(R (R Z2669 u20 20) u60 60),Z3710⟩,⟨Z921,(R u37 Z1879 37),(R u57 Z2924 57),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,(R (R Z2193 u44 44) u59 59),Z3304⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,Z1511,(R u46 Z2439 46),Z3564⟩,⟨(R u79 Z656 79),(R Z1657 u92 92),Z2776,Z3754⟩,⟨Z969,(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123),Z3909⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u121 Z1265 121),(R u46 Z2333 46),Z3323⟩,⟨⟨(R Z506 u78 78),Z4126,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1539,Z2541,Z3610⟩,⟨Z788,(R u100 Z1750 100),Z2824,Z3783⟩,⟨(R u21 Z1052 21),(R u101 Z1997 101),(R (R (R Z3104 u92 92) u108 108) u116 116),Z3931⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4056,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1337 u92 92),(R u46 Z2353 46),Z3412⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,Z1580,(R Z2593 u116 116),Z3645⟩,⟨Z822,(R u100 Z1798 100),Z2869,Z3829⟩,⟨(R u85 Z1108 85),(R u100 Z2049 100),(R Z3205 u110 110),(R Z3950 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3955 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u100 Z2055 100),(R Z3210 u110 110)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4061,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1358,Z2385,Z3434⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,Z1586,(R Z2615 u59 59),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R Z2884 u64 64),Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),Z3293⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1470,(R u79 Z2418 79),Z3517⟩,⟨⟨Z593,(R Z4165 u60 60),Z593,Z593⟩,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3718⟩,⟨Z930,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4026 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,(R (R Z2220 u108 108) u123 123),Z3309⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1516,Z2481,Z3572⟩,⟨(R u46 Z690 46),(R u37 (R u1 Z1678 1) 37),Z2797,Z3761⟩,⟨Z982,(R u37 Z1961 37),(R u121 Z2977 121),Z3916⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1288,(R u46 Z2342 46),Z3333⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1553,Z2557,Z3617⟩,⟨Z794,Z1755,Z2840,Z3791⟩,⟨(R u85 Z1066 85),Z2021,(R u57 Z3117 57),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3960 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,(R (R Z1366 u28 28) u59 59),Z2394,Z3443⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R u79 Z1591 79),Z2639,Z3670⟩,⟨Z883,(R (R u100 Z1866 100) u108 108),Z2905,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4011 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1191,(R Z2167 u108 108),Z3297⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1500,Z2425,Z3524⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3724⟩,⟨Z954,Z1905,(R u121 Z2934 121),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4031 u20 20) u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1232,(R u46 (R u37 Z2281 37) 46),Z3315⟩,⟨⟨Z488,Z4119,Z488,Z488⟩,Z1520,(R Z2485 u110 110),Z3578⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1704 65) 101),Z2811,Z3767⟩,⟨(R Z1036 u92 92),(R u37 Z1972 37),(R u121 Z2981 121),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4048,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1310 u28 28) u58 58),(R u46 Z2346 46),Z3351⟩,⟨⟨Z521,Z4136,Z521,Z521⟩,Z1560,(R Z2565 u58 58),Z3632⟩,⟨(R u79 Z808 79),Z1782,Z2853,Z3816⟩,⟨(R u21 Z1078 21),(R Z2033 u36 36),(R u121 Z3138 121),(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),Z3246⟩,⟨⟨Z400,Z4070,Z400,Z400⟩,(R (R Z1391 u92 92) u123 123),Z2409,Z3456⟩,⟨⟨Z558,(R Z4157 u60 60),Z558,Z558⟩,Z1597,(R (R Z2645 u116 116) u123 123),Z3696⟩,⟨(R Z904 u20 20),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2910 u116 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u20 20),Z2181,Z3301⟩,⟨⟨Z465,Z4096,Z465,Z465⟩,Z1506,Z2429,Z3546⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1653 u92 92),Z2766,Z3747⟩,⟨(R Z960 u20 20),(R u46 (R u37 Z1913 37) 46),(R u121 Z2942 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3319⟩,⟨⟨Z500,Z4123,Z500,Z500⟩,Z1530,Z2511,Z3602⟩,⟨(R u79 Z775 79),(R Z1734 u36 36),Z2815,Z3778⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1987 101),(R (R (R Z3101 u92 92) u108 108) u123 123),Z3927⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4052,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2350 46),Z3395⟩,⟨⟨(R Z533 u15 15),Z4140,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1574 u15 15),(R Z2590 u116 116),Z3641⟩,⟨(R u79 Z812 79),(R Z1788 u36 36),Z2859,Z3826⟩,⟨(R u85 Z1104 85),Z2045,(R u46 Z3166 46),(R Z3946 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2414,Z3496⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4161,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1608,(R (R (R Z2671 u20 20) u36 36) u60 60),Z3712⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1217,(R (R Z2194 u44 44) u59 59),Z3305⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,Z1512,(R u46 Z2450 46),Z3566⟩,⟨(R u79 Z657 79),(R Z1658 u92 92),Z2790,Z3756⟩,⟨Z970,(R u101 Z1941 101),(R u121 Z2973 121),Z3910⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u121 Z1268 121),(R u46 Z2335 46),Z3325⟩,⟨⟨(R Z507 u78 78),Z4128,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1541,Z2542,Z3613⟩,⟨Z789,(R u100 Z1751 100),Z2829,Z3784⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3105,Z3932⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4057,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1338 u92 92),(R u46 Z2354 46),Z3417⟩,⟨⟨(R u79 Z543 79),(R Z4145 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u79 Z1582 79),Z2594,Z3647⟩,⟨(R Z829 u78 78),(R u100 Z1799 100),Z2875,Z3830⟩,⟨(R u85 Z1109 85),(R u100 Z2050 100),Z3206,(R Z3951 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3957 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u100 Z2056 100),Z3211⟩,⟨⟨(R u79 Z331 79),(R Z4062 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1363 u28 28) u59 59),Z2387,Z3436⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,(R u79 Z1587 79),(R Z2616 u59 59),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,(R Z2885 u64 64),Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R (R Z2164 u108 108) u110 110),Z3294⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1475 85),Z2420,Z3519⟩,⟨⟨(R Z612 u92 92),(R Z4166 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3719⟩,⟨Z932,(R u101 Z1895 101),(R u121 Z2931 121),Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4028 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1225,(R (R Z2221 u108 108) u123 123),Z3310⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,Z1517,(R (R Z2482 u108 108) u110 110),Z3574⟩,⟨Z692,(R u101 (R u65 Z1692 65) 101),Z2802,Z3762⟩,⟨Z983,(R u37 Z1969 37),(R u121 Z2978 121),Z3917⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4045,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1293,(R u46 Z2343 46),Z3337⟩,⟨⟨Z515,Z4133,Z515,Z515⟩,Z1554,Z2560,Z3618⟩,⟨Z795,Z1758,Z2841,Z3792⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2025,(R u57 Z3118 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1141 21),(R u57 Z2067 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z372,Z4066,Z372,Z372⟩,Z1384,Z2399,Z3449⟩,⟨⟨(R u79 Z555 79),Z4154,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1592,(R (R Z2641 u116 116) u123 123),Z3689⟩,⟨Z900,(R (R u100 Z1867 100) u116 116),(R Z2906 u116 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,(R Z2168 u110 110),Z3298⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,Z1501,(R u79 Z2426 79),Z3525⟩,⟨(R (R Z616 u92 92) u108 108),Z1635,Z2753,Z3742⟩,⟨Z956,(R u37 Z1906 37),(R u121 Z2939 121),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R u46 (R u37 Z2284 37) 46),Z3316⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,Z1521,(R Z2486 u108 108),Z3579⟩,⟨(R u79 Z757 79),Z1712,Z2812,Z3769⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1973 37),(R u121 Z2982 121),Z3923⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2347 46),Z3352⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,Z1562,(R Z2567 u58 58),Z3635⟩,⟨(R u79 Z809 79),Z1783,Z2855,Z3820⟩,⟨(R u21 Z1081 21),(R Z2034 u36 36),(R u121 Z3143 121),(R (R Z3943 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1154,(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R (R Z1392 u92 92) u123 123),Z2411,Z3488⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u79 Z1598 79),(R Z2646 u123 123),Z3707⟩,⟨(R Z906 u20 20),(R u37 Z1873 37),(R Z2911 u116 116),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4017 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1213,Z2188,Z3302⟩,⟨⟨Z469,(R Z4097 u60 60),Z469,Z469⟩,Z1507,Z2435,Z3551⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1654 u92 92),Z2768,Z3749⟩,⟨Z967,(R u101 Z1932 101),(R u121 Z2943 121),Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),(R Z2325 u110 110),Z3321⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,Z1533,(R u121 Z2516 121),Z3608⟩,⟨(R u79 Z776 79),(R Z1735 u36 36),Z2816,Z3780⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1995 101),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u123 123),Z3929⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4054,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1335 u92 92),(R u46 Z2351 46),Z3403⟩,⟨⟨(R u79 Z539 79),Z4141,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1577 u15 15),(R Z2591 u116 116),Z3642⟩,⟨(R u79 Z813 79),(R u100 Z1796 100),Z2863,Z3827⟩,⟨(R u85 Z1106 85),Z2046,(R u46 Z3178 46),(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,(R u85 Z1166 85),Z2117,(R Z3263 u123 123)⟩,⟨⟨Z429,Z4075,Z429,Z429⟩,(R u21 Z1452 21),(R u79 Z2415 79),Z3500⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4162 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1609,(R u37 (R u21 Z2710 21) 37),Z3713⟩,⟨Z924,(R u101 Z1889 101),(R u57 Z2926 57),Z3880⟩⟩,⟨⟨⟨Z87,(R Z4023 u20 20),Z87,Z87⟩,Z1219,(R (R Z2195 u44 44) u59 59),Z3306⟩,⟨⟨Z473,Z4101,Z473,Z473⟩,Z1513,(R (R Z2460 u44 44) u64 64),Z3568⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1666 1) 37),Z2793,Z3758⟩,⟨Z971,Z1958,(R u121 Z2974 121),Z3911⟩⟩,⟨⟨⟨Z146,Z4041,Z146,Z146⟩,(R u121 Z1271 121),(R u46 Z2336 46),Z3327⟩,⟨⟨(R Z508 u78 78),Z4129,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1544,Z2545,Z3614⟩,⟨Z790,(R u100 Z1752 100),Z2832,Z3786⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R u57 Z3106 57),Z3933⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4058,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1340 u92 92),(R u46 Z2355 46),Z3424⟩,⟨⟨(R u79 Z544 79),Z4146,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1583,Z2598,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1800 100),(R Z2880 u64 64),Z3832⟩,⟨(R u85 Z1110 85),Z2051,(R Z3207 u110 110),(R Z3952 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3958 u60 60) u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),Z2057,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4063,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1364 u28 28) u59 59),Z2388,Z3437⟩,⟨⟨(R u79 Z550 79),(R Z4151 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1588,(R Z2618 u59 59),Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1845 100),Z2893,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,(R (R Z2165 u108 108) u110 110),Z3295⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),(R u79 Z2421 79),Z3521⟩,⟨⟨(R Z613 u108 108),Z4167,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1630 u64 64),(R u101 (R u85 Z2742 85) 101),Z3721⟩,⟨Z934,(R u101 Z1898 101),(R u121 Z2932 121),Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4029 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1226,Z2276,Z3312⟩,⟨⟨Z481,Z4117,Z481,Z481⟩,Z1518,(R (R Z2483 u108 108) u110 110),Z3575⟩,⟨(R u79 Z751 79),(R u101 (R u65 Z1698 65) 101),Z2803,Z3763⟩,⟨Z985,(R u37 Z1970 37),(R u121 Z2979 121),(R Z3918 u78 78)⟩⟩,⟨⟨⟨Z175,Z4046,Z175,Z175⟩,Z1294,(R u46 Z2344 46),Z3339⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,Z1557,(R Z2562 u58 58),Z3619⟩,⟨Z796,Z1763,Z2849,Z3794⟩,⟨Z1076,Z2027,(R u121 Z3132 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨Z378,Z4068,Z378,Z378⟩,(R (R Z1389 u92 92) u123 123),(R Z2404 u15 15),Z3452⟩,⟨⟨(R u79 Z556 79),Z4155,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u79 Z1595 79),(R (R Z2642 u116 116) u123 123),Z3690⟩,⟨Z901,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2907 u116 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,(R (R Z2169 u108 108) u110 110),Z3299⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,Z1503,(R u79 Z2427 79),Z3540⟩,⟨(R (R Z617 u92 92) u108 108),Z1647,Z2764,Z3743⟩,⟨(R Z957 u20 20),(R u46 (R u37 Z1907 37) 46),(R u121 Z2940 121),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4033 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1239 57),(R u46 (R u37 Z2285 37) 46),Z3317⟩,⟨⟨Z495,(R Z4121 u60 60),Z495,Z495⟩,Z1524,(R (R Z2487 u108 108) u110 110),Z3591⟩,⟨(R u79 Z760 79),Z1729,Z2813,Z3775⟩,⟨(R Z1038 u116 116),(R u101 Z1985 101),(R (R (R Z3099 u108 108) u116 116) u123 123),Z3924⟩⟩,⟨⟨⟨Z179,Z4050,Z179,Z179⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2348 46),Z3353⟩,⟨⟨Z528,(R Z4138 u60 60),Z528,Z528⟩,Z1566,(R Z2588 u116 116),Z3637⟩,⟨(R u79 Z810 79),Z1785,Z2856,Z3823⟩,⟨(R u21 Z1083 21),(R u100 Z2042 100),(R u121 Z3144 121),(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R Z1393 u123 123),(R u79 Z2412 79),Z3491⟩,⟨⟨(R Z586 u28 28),Z4159,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u79 Z1599 79),Z2648,Z3708⟩,⟨Z920,(R u37 Z1875 37),(R u57 Z2923 57),Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4019 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1214,(R (R Z2191 u44 44) u59 59),Z3303⟩,⟨⟨Z470,(R Z4098 u60 60),Z470,Z470⟩,Z1510,(R u46 Z2437 46),Z3563⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1655 u92 92),Z2771,Z3752⟩,⟨Z968,(R u101 Z1934 101),(R u121 Z2944 121),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),(R u46 Z2332 46),Z3322⟩,⟨⟨Z505,Z4125,Z505,Z505⟩,Z1537,Z2537,Z3609⟩,⟨Z777,(R u100 Z1749 100),Z2823,Z3782⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),Z3930⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R Z1336 u92 92),(R u46 Z2352 46),Z3410⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,(R Z1579 u15 15),Z2592,Z3644⟩,⟨Z821,(R u100 Z1797 100),Z2866,Z3828⟩,⟨(R u85 Z1107 85),(R u100 Z2048 100),(R (R Z3180 u58 58) u64 64),(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1167 85),(R u46 Z2122 46),Z3291⟩,⟨⟨(R u65 Z434 65),(R Z4076 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1461 21),Z2416,Z3501⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4163,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1614,(R u37 (R u21 Z2716 21) 37),Z3715⟩,⟨Z925,(R u101 Z1890 101),(R u57 Z2927 57),Z3881⟩⟩,⟨⟨⟨Z88,(R Z4024 u20 20),Z88,Z88⟩,Z1220,(R (R Z2217 u108 108) u123 123),Z3307⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,Z1514,Z2469,Z3569⟩,⟨(R u46 Z684 46),(R u37 (R u1 Z1672 1) 37),Z2794,Z3759⟩,⟨Z972,(R u37 Z1959 37),(R u121 Z2975 121),Z3914⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,(R u121 Z1274 121),(R u46 Z2339 46),Z3328⟩,⟨⟨Z509,(R Z4130 u60 60),Z509,Z509⟩,(R Z1547 u78 78),Z2548,Z3615⟩,⟨Z791,(R u100 Z1753 100),Z2837,Z3787⟩,⟨(R u85 Z1061 85),Z2011,(R u57 Z3111 57),Z3935⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,Z1341,Z2382,Z3432⟩,⟨⟨(R u79 Z545 79),Z4147,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1584,Z2606,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1801 100),(R Z2881 u64 64),Z3833⟩,⟨(R u85 Z1111 85),Z2052,(R Z3208 u110 110),(R Z3953 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
