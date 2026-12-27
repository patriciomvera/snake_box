import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234829) (lf 1744981) (lf 3187075)) (node (lf 7379454317793297612932) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 1677910023) (lf 139100905971869) (lf 1612349146651181094) (lf 3457383)) (node (lf 10773348923201055662084) (lf 44535120453641) (lf 17114783975) (lf 123156577386536))) (node (node (lf 10000343173) (lf 7449600047) (lf 1540282755446259734) (lf 3211529)) (node (lf 7674638256168252850316) (lf 105015642742935) (lf 53332690001999) (lf 3227973)) (node (lf 963853893275631750) (lf 140200551866551) (lf 15638257833) (lf 3449251)) (node (lf 56628003282983) (lf 1794253) (lf 16980598971) (lf 117659958689846))) (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 1745097) (lf 3440925)) (node (lf 29139004465171) (lf 12416524441) (lf 53332690051153) (lf 3342667)) (node (lf 6107144219) (lf 55531042054213) (lf 130307430383788) (lf 92368640737296)) (node (lf 127005875298439) (lf 13758931085) (lf 139105067180253) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 12550824083) (lf 1810525) (lf 3506473)) (node (lf 99516071190675) (lf 8389107771) (lf 1876069) (lf 3277149)) (node (lf 6375563287) (lf 56630151028807) (lf 203417839222834) (lf 92369446043676)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 141304358887647) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 186922681532436) (lf 3260675)) (node (lf 9887797121271134814221) (lf 1499191) (lf 139103322218701) (lf 3506487)) (node (lf 47830433718279) (lf 4228341815) (lf 131407143526599) (lf 3244397)) (node (lf 99517145063557) (lf 1477220814650114056) (lf 16577781943) (lf 138549740404776))) (node (node (lf 11074117765) (lf 16040468655) (lf 14967038151) (lf 3326223)) (node (lf 1812111379) (lf 9076626847213796245654) (lf 6510338127) (lf 3342663)) (node (lf 1261021641035644936) (lf 139650796044462) (lf 15638012073) (lf 3391869)) (node (lf 56628540203047) (lf 5436448837) (lf 1144052860663316666) (lf 1490998))) (node (node (lf 11208302727) (lf 1466419) (lf 1843353) (lf 3490079)) (node (lf 29139004497941) (lf 12819341499) (lf 193520556818512) (lf 3424597)) (node (lf 1286173) (lf 11953940561512800755716) (lf 69826438291503) (lf 85772107743256)) (node (lf 1384489) (lf 6376005711) (lf 1153060609606910140) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 33538661720085) (lf 68725718605909) (lf 3244331)) (node (lf 99516339658901) (lf 8389107765) (lf 1603336999258325028) (lf 3440993)) (node (lf 123156108116120) (lf 56630687883271) (lf 2023603) (lf 116558702215196)) (node (lf 483373) (lf 53331750412305) (lf 140204578824383) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 117112149942421) (lf 3375365)) (node (lf 113261375774854) (lf 1396146124410372118) (lf 139103053652125) (lf 3350935)) (node (lf 5838659591) (lf 516151) (lf 9076870068535266394310) (lf 3285391)) (node (lf 125905692565637) (lf 110514274869385) (lf 2056315) (lf 117659824472116))) (node (node (lf 13221798021) (lf 12819226767) (lf 122609976533143) (lf 3408153)) (node (lf 10403111059) (lf 101717107974297) (lf 69825364418639) (lf 3457353)) (node (lf 153933305774088) (lf 175926021685296) (lf 68726792429613) (lf 3539325)) (node (lf 100617059377319) (lf 7315497029) (lf 1711436586065690716) (lf 117661166649416))) (node (node (lf 13355901063) (lf 3959873587) (lf 6376104027) (lf 3326245)) (node (lf 46732801155093) (lf 12819325083) (lf 15101321377) (lf 3359063)) (node (lf 10478164998020038557708) (lf 125907840311429) (lf 140203773452463) (lf 109961363914776)) (node (lf 1333088032240467976) (lf 7449731143) (lf 2089087) (lf 139652339056726))) (node (node (lf 79791760605864921497911300) (lf 1387141674136010772) (lf 53332555767837) (lf 3178801)) (node (lf 117110136348821) (lf 68723570810925) (lf 1062977070778040516) (lf 3228003)) (node (lf 55528357437477) (lf 127008023060679) (lf 1859795) (lf 126454307012636)) (node (lf 1532077) (lf 114912858284177) (lf 9445881518900173848766) (lf 1532077)))) (node (node (node (lf 2483200005) (lf 3288719375) (lf 1761367) (lf 3514795)) (node (lf 97317584773257) (lf 101717107957927) (lf 1826911) (lf 3506497)) (node (lf 100615582834823) (lf 1040447) (lf 9076870068535266164902) (lf 3359091)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 8523833435) (lf 138550545711156))) (node (node (lf 2617319431) (lf 3288719377) (lf 1843415) (lf 3522841)) (node (lf 1220629) (lf 12416639129) (lf 140202699612375) (lf 3195211)) (node (lf 10268876937) (lf 21475328048) (lf 139104127590605) (lf 3441023)) (node (lf 127005875314855) (lf 14832771277) (lf 1711436585126035516) (lf 1638472))) (node (node (lf 13745036271623) (lf 12550840499) (lf 14832853203) (lf 3375401)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 6913040483) (lf 3490135)) (node (lf 8117414157133615939732) (lf 1026932878649892996) (lf 139654017433774) (lf 126454038577176)) (node (lf 97318121808009) (lf 16040730831) (lf 1720444884831944766) (lf 138553498501216))) (node (node (lf 92919001325701) (lf 103916265447589) (lf 68725718556749) (lf 3375413)) (node (lf 1237015) (lf 139100906021045) (lf 1892455) (lf 3457381)) (node (lf 55528894341157) (lf 127008023044231) (lf 2089207) (lf 98967321215016)) (node (lf 3288703013) (lf 14698602707) (lf 17249067233) (lf 3288703013))))) (node (node (node (node (lf 141838207991812) (lf 11879686309) (lf 51132995510293) (lf 3195139)) (node (lf 15944059559941) (lf 828761849185206420) (lf 139103322218715) (lf 3359031)) (node (lf 3691192343) (lf 139100905906333) (lf 1612345298024710182) (lf 3506535)) (node (lf 99517413531813) (lf 44535120437257) (lf 17114783959) (lf 125355600674856))) (node (node (lf 11074084997) (lf 7449468943) (lf 14967038163) (lf 3178765)) (node (lf 7674638256168252850312) (lf 7010591510958326464662) (lf 69825498701911) (lf 3211591)) (node (lf 963870385950048390) (lf 140200551833775) (lf 128108608430249) (lf 3187075)) (node (lf 30239321546759) (lf 1794255) (lf 17114816731) (lf 123157516910646))) (node (node (lf 4764917767) (lf 97318390276241) (lf 14295834777) (lf 3522845)) (node (lf 46731190509587) (lf 833265998702641304) (lf 1585320401457348688) (lf 3211601)) (node (lf 10404369013426366930962) (lf 46734143692805) (lf 138554371571884) (lf 100065222246416)) (node (lf 819750800968704134) (lf 15906611405) (lf 139105067180221) (lf 1736788))) (node (node (lf 40133852209157) (lf 837769598330101906) (lf 53332555817045) (lf 3522857)) (node (lf 99516339626131) (lf 68723570860085) (lf 59930162274341) (lf 3318163)) (node (lf 1288081174635429910) (lf 56630687899719) (lf 2056439) (lf 98966515908636)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 141304358887615) (lf 139653278580836)))) (node (node (node (lf 9798992004) (lf 11611185293) (lf 1531274456545656852) (lf 3293443)) (node (lf 95118293049477) (lf 34638307581975) (lf 139103322218653) (lf 3522871)) (node (lf 47832447000599) (lf 516155) (lf 131407143526567) (lf 3309933)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 16577650871) (lf 139649252048936))) (node (node (lf 13221601413) (lf 12819226791) (lf 14967038103) (lf 3178773)) (node (lf 1812127763) (lf 9076653869361651826838) (lf 8523620447) (lf 3375433)) (node (lf 153933305790484) (lf 139650796011694) (lf 1049465172316979368) (lf 3416479)) (node (lf 56628540137479) (lf 6241787981) (lf 2072701) (lf 138550679928886))) (node (node (lf 13355786375) (lf 3691421747) (lf 1646745) (lf 3522847)) (node (lf 46731190542357) (lf 12685107355) (lf 193520556802128) (lf 3473749)) (node (lf 51129237069845) (lf 125907840344261) (lf 1648378493358686254) (lf 92369177608216)) (node (lf 22542605918217) (lf 7449747535) (lf 1153060609606779068) (lf 125358687682646))) (node (node (lf 40134926016521) (lf 1387141674136125476) (lf 51133398294557) (lf 3260715)) (node (lf 99516071190661) (lf 4094009373) (lf 1603340847750348836) (lf 3490145)) (node (lf 123156108116112) (lf 12027736546106405347334) (lf 2056419) (lf 117658213859356)) (node (lf 483375) (lf 53331750395977) (lf 9445881521099734106334) (lf 2064508)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 14832803989) (lf 3416479)) (node (lf 44531361898505) (lf 1396149973036613654) (lf 9298167940976811344076) (lf 3375425)) (node (lf 5838921751) (lf 8523341879) (lf 9076870068535266394278) (lf 3309935)) (node (lf 125906229436549) (lf 13490512009) (lf 8523849851) (lf 123157382692916))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 9076798001593970114710) (lf 3424537)) (node (lf 14161207443) (lf 12416639157) (lf 6376054863) (lf 3490121)) (node (lf 10805780631) (lf 21475344444) (lf 68726792233005) (lf 3359103)) (node (lf 96218610196615) (lf 7315628109) (lf 1711436586065690684) (lf 123158724870216))) (node (node (lf 13356032135) (lf 3691405331) (lf 6241869851) (lf 3211559)) (node (lf 29139004465157) (lf 16845889723) (lf 17248821469) (lf 3408215)) (node (lf 121508719730829) (lf 125908377182341) (lf 131407143362735) (lf 117657945423896)) (node (lf 1333091880732508168) (lf 7449862223) (lf 69827243532351) (lf 125359358771296))) (node (node (lf 92919001325703) (lf 101716973740197) (lf 68725987057741) (lf 3211569)) (node (lf 117110136283269) (lf 68723570810909) (lf 1062977070778040484) (lf 3375461)) (node (lf 29139809902597) (lf 127007083520135) (lf 1859763) (lf 1277980)) (node (lf 1532079) (lf 1008921229322191048) (lf 9408965512754617893054) (lf 1532079)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 188022797295686) (lf 3547567)) (node (lf 114910844690577) (lf 105015777091751) (lf 53332690034775) (lf 3522881)) (node (lf 118209782161559) (lf 69823216705591) (lf 15638257893) (lf 3391859)) (node (lf 1026919682631049348) (lf 647245) (lf 8523833403) (lf 139650057355316))) (node (node (lf 4764803079) (lf 3288703017) (lf 1761481) (lf 3244315)) (node (lf 15944596496403) (lf 101716973658265) (lf 140202699579599) (lf 3244363)) (node (lf 10805780617) (lf 1613893) (lf 139104127590573) (lf 3506559)) (node (lf 127004935774343) (lf 15906513101) (lf 141304224768237) (lf 138551887888456))) (node (node (lf 22541666164743) (lf 12148170899) (lf 14967070931) (lf 3408169)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 194620404039779) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1026937276964839556) (lf 1007715) (lf 1245208)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 1720444884026638398) (lf 139653010145376))) (node (node (lf 110512261111941) (lf 101716973625493) (lf 51132995575837) (lf 3391797)) (node (lf 1677910035) (lf 139100906021021) (lf 61029808365639) (lf 3506533)) (node (lf 55528357404677) (lf 963883583378350214) (lf 2023655) (lf 100066832859176)) (node (lf 4094042157) (lf 14430134419) (lf 17249050849) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 12685025453) (lf 186923151433796) (lf 3227907)) (node (lf 42333143965709) (lf 846776247694688404) (lf 139103053766869) (lf 3408183)) (node (lf 5838675991) (lf 1135011022429847708) (lf 1612349146650951718) (lf 3539303)) (node (lf 95119098552453) (lf 1477224663142154308) (lf 17114783927) (lf 126455112319016))) (node (node (lf 13221568645) (lf 11879702695) (lf 14430134471) (lf 3244301)) (node (lf 1204243) (lf 9076653869361651925158) (lf 6510338135) (lf 3227975)) (node (lf 1253401) (lf 105015844192430) (lf 15638241481) (lf 3219847)) (node (lf 56628540153895) (lf 14631420108) (lf 17114816699) (lf 125356540198966))) (node (node (lf 4765048839) (lf 97318457409704) (lf 1745049) (lf 3359007)) (node (lf 46732801122323) (lf 1531963) (lf 1585320401457348688) (lf 3375445)) (node (lf 102814874558611) (lf 55531042086981) (lf 1957999) (lf 109960827043856)) (node (lf 1035923583082487942) (lf 15906480269) (lf 141304224653501) (lf 138552693194836))) (node (node (lf 40134925950981) (lf 1482805) (lf 68725987057755) (lf 3162411)) (node (lf 117110136283283) (lf 4094074925) (lf 1603340847750594628) (lf 3375457)) (node (lf 1288081174635429902) (lf 47833655336967) (lf 2023651) (lf 100066027552796)) (node (lf 8560118009301034107016) (lf 1712209) (lf 141304358756543) (lf 1884262)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 1531274456545656852) (lf 3326211)) (node (lf 918828892453707908) (lf 1396149973036711974) (lf 139103053717709) (lf 3244349)) (node (lf 5838659603) (lf 8523341883) (lf 127008828350631) (lf 3342701)) (node (lf 125905424130181) (lf 1477224663142137864) (lf 2105529) (lf 100067638165556))) (node (node (lf 11074183301) (lf 11745419407) (lf 16577650887) (lf 3277077)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 69825364451415) (lf 3408201)) (node (lf 1261021641035644936) (lf 4228358193) (lf 1941613) (lf 3441021)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 68727732019293) (lf 139650191573046))) (node (node (lf 11208351879) (lf 3959857203) (lf 1008923978503880856) (lf 3178789)) (node (lf 29138736029701) (lf 16845873339) (lf 15101321437) (lf 3490133)) (node (lf 51131384569877) (lf 125907571875973) (lf 1648386740299874350) (lf 98966247473176)) (node (lf 26940786647049) (lf 5436465167) (lf 1139548160517701820) (lf 1753174))) (node (node (lf 40134926082057) (lf 1387141674136125460) (lf 53332555767885) (lf 3309867)) (node (lf 117110136316053) (lf 8389107757) (lf 130307766132901) (lf 3514795)) (node (lf 1351717) (lf 12027736550504854511622) (lf 2056403) (lf 123155772080156)) (node (lf 163831125229612) (lf 53331750363153) (lf 9445881521099734106302) (lf 2080894)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 14295802005) (lf 3449251)) (node (lf 97316510998665) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 3408193)) (node (lf 47832446984199) (lf 516143) (lf 8781695141208057757862) (lf 3342703)) (node (lf 810742502202318980) (lf 128106595147913) (lf 8389615707) (lf 125356405981236))) (node (node (lf 1105927) (lf 1450033) (lf 1761493) (lf 3473689)) (node (lf 14161240211) (lf 101717107875993) (lf 8523604055) (lf 3539273)) (node (lf 10268893321) (lf 175926021685296) (lf 1639370194458083372) (lf 3383707)) (node (lf 127005338443943) (lf 7315496973) (lf 1711436586065559612) (lf 125357748158536))) (node (node (lf 7305658333200028598407) (lf 11289668611578937106450) (lf 6376087579) (lf 3309863)) (node (lf 46731190509573) (lf 12550824091) (lf 17248821409) (lf 3424599)) (node (lf 6936696433977169445004) (lf 1026937276964864197) (lf 140203773255855) (lf 123155503644696)) (node (lf 1333091880732491784) (lf 7449731087) (lf 1720444884832075870) (lf 126458870415456))) (node (node (lf 110512261111943) (lf 103915996995749) (lf 53332555702301) (lf 3326257)) (node (lf 7822122132367603810436) (lf 95509714816837451367415836) (lf 1044961022799544484) (lf 3391845)) (node (lf 55528894308389) (lf 127008023109831) (lf 1728691) (lf 138548935098396)) (node (lf 12483674284) (lf 14698586323) (lf 17249067261) (lf 12483674284)))) (node (node (node (lf 78582687194285503361908741) (lf 4228243495) (lf 188022797295638) (lf 3383707)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 69825498701915) (lf 3547567)) (node (lf 118209782145171) (lf 8523341879) (lf 128108608659625) (lf 3506547)) (node (lf 1368103) (lf 181425459019852) (lf 17114833147) (lf 109963377180726))) (node (node (lf 1543626759) (lf 3288702993) (lf 1761433) (lf 3277083)) (node (lf 29138736029715) (lf 12416622761) (lf 1008928926708973774) (lf 3260747)) (node (lf 6789122479188201341064) (lf 46734412161093) (lf 130307497500845) (lf 3539327)) (node (lf 127005875364007) (lf 14832738501) (lf 141304224768221) (lf 139651399532616))) (node (node (lf 40133852209159) (lf 12550856883) (lf 14698569883) (lf 3424553)) (node (lf 83418980840616371454885892) (lf 4094124085) (lf 15504023779) (lf 3178845)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1007667) (lf 138548666662936)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 14093884496544365527102) (lf 126459138850916))) (node (node (lf 110512261177481) (lf 103915996881045) (lf 68725718556701) (lf 3473717)) (node (lf 30238247673875) (lf 103915996946589) (lf 61029808136231) (lf 3359079)) (node (lf 55528894275589) (lf 1646665) (lf 2023639) (lf 109962437656616)) (node (lf 7315267629) (lf 14698569875) (lf 141304291885280) (lf 7315267629))))) (node (node (node (node (lf 1204357) (lf 15906250925) (lf 186923151433748) (lf 3252619)) (node (lf 9887797121270329483268) (lf 846777897163456660) (lf 139103053766813) (lf 3473719)) (node (lf 30238247673863) (lf 1564735) (lf 128108608413863) (lf 3178861)) (node (lf 125905692598437) (lf 12101424440460528091144) (lf 16577781975) (lf 1376296))) (node (node (lf 10000375941) (lf 12819243183) (lf 14430134423) (lf 3293453)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 69825498701903) (lf 3293511)) (node (lf 1261021641035644936) (lf 139650796044470) (lf 15638241449) (lf 3375485)) (node (lf 56627600613383) (lf 1679437) (lf 16846119099) (lf 126456051843126))) (node (node (lf 10134560903) (lf 97318457409680) (lf 1843401) (lf 3440927)) (node (lf 15944596496389) (lf 4228341811) (lf 193520556818524) (lf 3391829)) (node (lf 119859250946194) (lf 55531042021381) (lf 69826438291535) (lf 1179664)) (node (lf 1035927981531652230) (lf 5436465223) (lf 1153060609606910172) (lf 139652204838996))) (node (node (lf 22541666230281) (lf 29140480991253) (lf 53332555816989) (lf 3195179)) (node (lf 86321931657349) (lf 4094074909) (lf 1603340847750594596) (lf 3408225)) (node (lf 1288081174635397134) (lf 56630687948871) (lf 2023635) (lf 109961632350236)) (node (lf 385069) (lf 53331750412361) (lf 140204578824415) (lf 138553901154406)))) (node (node (node (lf 872488965) (lf 15906349229) (lf 14832804051) (lf 3350935)) (node (lf 9961593105863934074886) (lf 1396149973036711958) (lf 139103053717661) (lf 3277117)) (node (lf 47832446984211) (lf 4228309039) (lf 131407143297191) (lf 3211631)) (node (lf 125906229502117) (lf 13490512069) (lf 140753999036600) (lf 109963242962996))) (node (node (lf 13221666949) (lf 16040452263) (lf 14430036119) (lf 3375385)) (node (lf 14161191059) (lf 101717107974313) (lf 6376087639) (lf 3424585)) (node (lf 153933305790472) (lf 175926021685296) (lf 68726792429645) (lf 3506557)) (node (lf 10847144907794660253702) (lf 6241755205) (lf 68727731888189) (lf 116561655005256))) (node (node (lf 11208417415) (lf 3557187603) (lf 1794139) (lf 3309861)) (node (lf 46730922074117) (lf 12819325107) (lf 15101321425) (lf 3539285)) (node (lf 10478164998020038606868) (lf 125908377247941) (lf 140203773452495) (lf 100065759117336)) (node (lf 10920688686960707141640) (lf 6375989319) (lf 1153060608667254972) (lf 138552827412566))) (node (node (lf 79790579942186610048679940) (lf 1387137825643986964) (lf 68725987057749) (lf 3326251)) (node (lf 99516339626117) (lf 8389107741) (lf 130307497435301) (lf 3539297)) (node (lf 29140078370853) (lf 127007486189767) (lf 2056371) (lf 125354795368476)) (node (lf 1433773) (lf 12396576851988690042896) (lf 9445881521099733975230) (lf 139654889193596)))) (node (node (node (lf 2483134469) (lf 4228259887) (lf 990909030104334484) (lf 3482023)) (node (lf 114910844559501) (lf 105015777091763) (lf 9298167940976811278492) (lf 3440961)) (node (lf 100615582834835) (lf 8523341871) (lf 9076843046387410583718) (lf 3482023)) (node (lf 1026919682631073957) (lf 13490495625) (lf 8389615675) (lf 1474612))) (node (node (lf 1006706695) (lf 3288719401) (lf 14430150809) (lf 3490073)) (node (lf 7748434236364146507923) (lf 12416639145) (lf 140202833862875) (lf 3162443)) (node (lf 10805780629) (lf 21475344432) (lf 1639378441399271468) (lf 3408255)) (node (lf 100616656707719) (lf 14027432133) (lf 14020088513050138345532) (lf 126457259802696))) (node (node (lf 1122313) (lf 12282405043) (lf 14967087323) (lf 3326247)) (node (lf 46732801187861) (lf 16845856923) (lf 1859683) (lf 3473751)) (node (lf 8117288054694580748428) (lf 954875284611965060) (lf 131407076245678) (lf 125354526933016)) (node (lf 101716168335525) (lf 14027448519) (lf 1720444884832075838) (lf 1835104))) (node (node (lf 84122371432581) (lf 99517816152213) (lf 68725987057693) (lf 3227955)) (node (lf 7822230218758660702340) (lf 103916399665309) (lf 1062977070777794724) (lf 3424613)) (node (lf 55528088969221) (lf 127007486173319) (lf 1126035161941164210) (lf 139648446742556)) (node (lf 1417261) (lf 14295916691) (lf 141304359002337) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 188022327394326) (lf 3178761)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 6510338139) (lf 3178821)) (node (lf 118209782145159) (lf 8523341871) (lf 15638257865) (lf 3252619)) (node (lf 30239724216359) (lf 1695949) (lf 16980599003) (lf 116560447045686))) (node (node (lf 2617368583) (lf 3288670225) (lf 1843413) (lf 3326235)) (node (lf 46730922074131) (lf 12416622745) (lf 1843297) (lf 3293515)) (node (lf 1946378259) (lf 55530505183301) (lf 139104127393965) (lf 83572547584016)) (node (lf 127005338427527) (lf 15906480325) (lf 141304224768189) (lf 117661971955796))) (node (node (lf 40134925950983) (lf 12282388627) (lf 16846119067) (lf 3457321)) (node (lf 86321931657363) (lf 4094124061) (lf 15436906723) (lf 3244381)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 811059) (lf 139648178307096)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 141304358985919) (lf 1867876))) (node (node (lf 7379382255801213173892) (lf 846777897163571364) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 47830433718291) (lf 139100905971885) (lf 1612349146651181126) (lf 3408231)) (node (lf 10773132750418941878276) (lf 40136939708425) (lf 2023607) (lf 117659019165736)) (node (lf 7315234853) (lf 981902380739747986) (lf 3162371) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106a3f8c3110665 0x128420d47f386c6 0x15a415547f586ce 0x1c8437442a38546) (w 0x131c3fbc6330557 0x1fee12b82a68ff3 0x1ff60778189050d 0xc743ffc5930bb1)) (q (w 0x200e29183989003 0x108237ac72b0de9 0x4bc317861d0da2 0x1082403c4a5100b) (w 0x3441364809894a 0x1b42406c24b1017 0x2046355880f8e6a 0x1a24281855f0521))) (q (q (w 0x1b6430b86190e02 0xd8c0d284210dae 0x205639a86829027 0x4ac14788178c5e) (w 0x1ca240cc0d10496 0x2076373881b8e56 0x207e02d80610005 0x20862b485730a25)) (q (w 0x51a411c10b0255 0xb2e0ab815f0596 0x1074412c80f0c5d 0x17642ae828e904f) (w 0x185430c87390d12 0xa3a414c6d50db2 0x171a415c1130496 0x3ac005482d8b3a)))) (q (q (q (w 0x1cca418c0e1105f 0x176439388338e6a 0x20d62c984b50b6a 0x107241bc113083d) (w 0x44c25a88399052 0x202608288089077 0x1eca41ec5f51059 0x1d5241fc44b0892)) (q (w 0x210641f8751088e 0x1b44421c7350d89 0x211e3958694908b 0x172a424c7250d71) (w 0x1cd4372484b8b3a 0x1324427c733109b 0x214e422840890a3 0x1c6630e87190ac1))) (q (q (w 0x215638087170dad 0x1b1a42bc8150cf1 0x216e37388598e56 0x1baa426c84d0da1) (w 0x217634c86eb8dda 0x1b2242fc8470cf5 0x102c32086c98e42 0x186439d464182a2)) (q (w 0x218e2ce85c890c3 0x1a4a432c3130bb1 0x205434948678e6a 0x21ae0c181f490d3) (w 0xa32436c5690501 0x92c137486f8d06 0x21ce2b785c890e3 0xe7433686e30d7d))))) (q (q (q (q (w 0x96c140487583da 0x2a43cc0e510ef 0xb6c2e5487b81ca 0x7b4307866e90fb) (w 0x21fe2c282a68cdf 0x172a440c55f09d1 0x80c0fa48838602 0x221e395867a910b)) (q (w 0x222636686ed0cfd 0x92c445c40904de 0x1be438b86ca911b 0x22462748409111f) (w 0x1462449c85b0995 0xa0244ac1b90b12 0xc840fa48978602 0x219e43387328643))) (q (q (w 0x1b32449c8930819 0x17d42c748998dda 0xaf42c7489b8af2 0x1bf639a86fc913b) (w 0xe9244fc5990bb1 0x19b40f648a1890e 0x148c0dd81e28cdb 0x229624588829147)) (q (w 0xaa2453c6130d09 0x95c44b48a98b16 0x46408b800a912f 0x98a456c7ad1157) (w 0xc4c149426383e6 0x22c64348332915f 0x21ea459c7210e59 0x17cc2fe487b81e6)))) (q (q (q (w 0x22de11a8338916b 0x22e63a682b30e9d 0x22e415c82bf0f19 0x22ee189828c9173) (w 0x37e07380df0015 0x39e18988b10519 0xccc45ec8470e51 0x2306395865a917f)) (q (w 0x230e32e87210d2d 0x15da462c3bf0a85 0xa6416145a78b4e 0xe74424870e918f) (w 0x1b6420d48498a96 0x128c14686890c32 0x1c8436a48c98626 0x106c466c7391197))) (q (q (w 0x23242ae8865119f 0xc6419b48c98946 0x1abe39086ae91a3 0x13241c588d38dd2) (w 0x235e2ce85ea91ab 0x1812035c06b0e7d 0xc334873f8e3e 0x13d4106854291b3)) (q (w 0x8340f248db89e2 0xa1a46ec543040e 0x13cc27a85c5082a 0xbfc0fa48df8316) (w 0x2386390865c85ff 0xa0417fc2f905fd 0xc39f86ba91c7 0xb4c2d4473f873a)))))) (q (q (q (q (q (w 0x239612f8577054e 0xa0a473c81d0b69 0xd4c46d48e990d6 0x23b638f86ba91d7) (w 0x106a477c2570505 0x1cac35648f18946 0x187443748f38d8e 0x23d612c81f490df)) (q (w 0xcda47bc53909e1 0x14e427948f98626 0x23f62d0857691f7 0x92c146426184c2) (w 0xbec18181f491ff 0x228624888a09203 0x1832481c22d0121 0x96c05b460d8c1e))) (q (q (w 0x188c39186b68c1f 0xb6c1434623873a 0x13d410388c4920b 0xaf40c584f303ca) (w 0x184c3638404920f 0x242e071800a9213 0x13c2486c25d0aed 0x1b9c263490f8676)) (q (w 0x1bb436c49118c26 0x131a48ac6891227 0x246623789178dca 0x246e30e86d10835) (w 0x9cc46349199232 0x21de0718876918f 0x7d248ec0e3112d 0x3bc44b491f84ba)))) (q (q (q (w 0x1b4430e89169243 0x23fa492c41b1247 0x35c20349278626 0x14fc0fa492988e2) (w 0x172c2cf85a1074a 0x24ae45089010b9e 0x2176263885d0665 0x1f32496c85b098d)) (q (w 0x1b9430e86d10836 0xd7424c8429098e 0x22fc2da492f88de 0x22fe237879705d2) (w 0x217e136885f0665 0x163c0e182bd117d 0x17c42c883070456 0x14c2bd892f0bd6))) (q (q (w 0x1ca245fc50f0a0e 0x239c26349119222 0x16443cb82e911cf 0xacc2f885ed0932) (w 0x1f32497c46f0536 0x248c40449319012 0x22fc497858e9267 0x22fe28785070af6)) (q (w 0x1694115829b0649 0xdec1ed85eb0be2 0x14c3df858f0882 0x24d621485f0925f) (w 0xb4c49bc4290bd5 0x24d4115829b064a 0x1082497c92f0b1e 0x168c25e4939922a))))) (q (q (q (q (w 0x24ee2f885ed07b6 0x15dc1ed845b0979 0xc9416982cf0bd6 0x163c49d822b0536) (w 0x12fc2bd892f0832 0xb3e286850f0a0e 0xb3a22dc4410f85 0x16940fa42cf917e)) (q (w 0x24be45e85b2917f 0x24ee12582e901cd 0x108449ec9150521 0x128c49fc10b0496) (w 0x250e46487a89283 0x414403494586ba 0x251e1b787b8900f 0x14c4a3845b06f5))) (q (q (w 0x25260368806928f 0x1b4449847798ef2 0x252e34989318c3a 0x251c4a6c9490f0d) (w 0x1aca4a3c7cd06ba 0x25143f6494f8dda 0x6743e689470372 0x18e630d8638928b)) (q (w 0x25144a3c4350f85 0x4ba4a2c2cf0eb6 0xd04202495181f2 0x2556065876292a7) (w 0x163c4abc2bd0f2d 0x1cb24acc5070af6 0x16c420686c98d92 0x13cc27a852d0676)))) (q (q (q (w 0x1864366840692b7 0x20344afc67f12bb 0x2564068846f05d2 0x16d44ae872e92c3) (w 0x164c4b1c2e912bb 0x6e423789610f5a 0xa4acc95901a2 0x1f8a4b0c6070c0a)) (q (w 0x15740b6817512b6 0xba44af826d04e2 0x1434283878b08de 0x1d6c06882cf12b2) (w 0x2114478495b928a 0x23043634965880e 0x23061a0840d03a2 0x4c24b3c6c7080d))) (q (q (w 0x11bc4b147f98ff2 0x164c4a2875b01a2 0x117c05b495b92b6 0x64c2bb800b0b52) (w 0x117e0f9827304f6 0x163c2d581c30586 0x25ae159879692d3 0x1b41c489090d59)) (q (w 0x1f7c1a0878712db 0x7c42d4496f88de 0xd5c2bb81950742 0x25a401882990566) (w 0x16c429684f309e2 0x10124b4c5ab0b26 0x70c22f84f50676 0x1ca44b4879b0566))))))) (q (q (q (q (q (q (w 0x11bc20085ab0d8e 0x13cc46284f488bf 0x25c625584c692d3 0x184c373846f0fda) (w 0x1134212842f08be 0xd744b784bf0802 0x1d6c4ac895b06fa 0x141c28682cf128a)) (q (w 0x15ec2c7857b00a6 0x248c478445f8a0e 0x128c48c49598946 0x1e3c1b887911233) (w 0x23243e6496f86ba 0x1ee24bac35d12e7 0x1ea44ba897786e2 0x163c4b782b3033a))) (q (q (w 0x25142bd895b08be 0xb3e16787ed0a0e 0x65222fc3f90b4d 0x1b41c445a78062) (w 0x256e0688962928b 0x180a4b1c66f0e29 0x152c001870f0e4a 0x175c08384a712df)) (q (w 0x16c2432c29310ca 0x247c15349758762 0xe844724979837a 0x13cc018800b06ae) (w 0xb4c0fa48e589e2 0x65c12b85770ff6 0x25f612b827e92f7 0xaae26582ab0cb9)))) (q (q (q (w 0x25e412e82d30aed 0x198a32ec1bd03ea 0x186c34546638c36 0x25fe12d800a8d17) (w 0x7d24c0c2810ffa 0x12fc2fe4983836a 0x26162e882cf0b56 0x2396217842511c9)) (q (w 0x1a02438c0d110e1 0x23640f6461b8c36 0x23661df83568d03 0x13cc27a8987804a) (w 0x23924c4c18b120e 0x16a40f981c30566 0xfec12d83a10aee 0x13cc018800b06ae))) (q (q (w 0x23ba472c05309e2 0x234c265498b8566 0xfb415581ce931b 0xaae0368747047e) (w 0x27c3c3898f8f72 0x264e11682251323 0x15dc47285a503ea 0xfec12d83b70782)) (q (w 0x63c00583570102 0x13cc018816d0316 0x2396029819d09e2 0x7d41e283bb1325) (w 0x1fb40ce85a50a86 0x2041fd825b0aee 0x5b40c781930016 0x150a4c9c5ab00a6))))) (q (q (q (q (w 0xbc4c581c303de 0x264c27a83bf06ae 0x16ac02988e51312 0x2626068896691cb) (w 0x15744afc95f04d9 0x256c17480d11327 0x1e5c4cac46f12b7 0x141c2bd898511ca)) (q (w 0xdc4200875b0a1a 0x256c3ad48e588de 0x19a40f6495b88de 0x6e408187a88cd3) (w 0x4c4095806d0f0e 0x103436386130c62 0x265e23787df0682 0x26663be81b90f39))) (q (q (w 0x265e1b889970f71 0x1d6a4cdc6bb0739 0x7d24cbc8e5132e 0x26044cec2fd05ee) (w 0x6244bf4981857a 0x1dca4cfc2870502 0xb3447449a1933a 0x26844cf48e98ade)) (q (w 0x268602981b5057a 0x824217842512f5 0x14c0e182b31316 0x132c1f2899092f7) (w 0x16d439486130dce 0x15dc01180290b22 0x6740b682750332 0x8b40f782db08de)))) (q (q (q (w 0x9d605c897b044a 0x1f8c3c5834112d9 0x10a42f947298f7a 0x2646036878692db) (w 0xa0a4d1c12f0f72 0x15b42b782750b1a 0x25ec115872912da 0x9d605c846f06ba)) (q (w 0x7440b6858d050d 0x251435986190cc2 0x1b40ce87df0682 0x132c46983848cc3) (w 0x1ee433087868d67 0x15ec1ae89a104ea 0x2e41b8850d0a1e 0x265c4c287970196))) (q (q (w 0x1d6c16788e512b6 0x19862fa87ea84eb 0x167449b47298fda 0x239639487ed0fd6) (w 0xc04441856f0509 0x143c2bd88e4926f 0x7d41fd826091cb 0x9860c681870016)) (q (w 0x19ee33d872b0c61 0x173c13c82090329 0x13c40188357077a 0x231e0eb88c6877b) (w 0x11841dc809f0555 0x1bd435642ab8b9e 0x1f7c1a0894509d6 0x8c01482ab0a5a)))))) (q (q (q (q (q (w 0xef2155c16d0332 0xaac3c343b98a72 0x170c0fa822d044a 0xaae2d0819d0a7e) (w 0x1dcc03680cb1181 0x118445087df0f0e 0x9e41048196877b 0xee415583bd0b9e)) (q (w 0x231c2bb859f074a 0x5b4200819d06ba 0x10943dc858f03ae 0xdc428685070af6) (w 0x7420cbc75b06ea 0x75e4a286b50cc6 0x184c155c6c70811 0x34409886310773))) (q (q (w 0x27a1dec06d0f2e 0xc41db83c10102 0x23062c681968a7f 0x1dca463c0cb0ecd) (w 0x1bd432d496d8196 0x25ee01682808cb7 0x75a4c2c2090501 0x75e03687df0682)) (q (w 0x16ec0e182630aed 0x64427881930cba 0x98e2bd80070062 0x6541de820d121d) (w 0x263a1dec16d03ae 0x38c29f877308e2 0xa041d2822d044a 0x16fc2cf81c309e2)))) (q (q (q (w 0x63c2bb865d0b76 0x98c00583bd04b6 0xd743dc878703ae 0x1d6c2868053033a) (w 0x65c0b6837506e2 0x15ec4608425085e 0x23f40fa41978a0e 0xaaa116c18304b6)) (q (w 0x1e5c06888ff114e 0xc4c3ef8341045a 0x6743dc87a904c2 0x22ea116c1b50372) (w 0x986125887110ae 0x14c2bd822d0015 0x1e5a116c3710a1a 0x624130c7a904c2))) (q (q (w 0x10940cb81b9045a 0x9d4472819d02da 0x34413741978eb6 0x9860ce8260845b) (w 0x604131c3410811 0xc2ff86010c9a 0x1b1409880130f72 0x41c07e861d0c5e)) (q (w 0x22ec40c82e50d06 0x724189824b01ce 0x9840ce87a901a2 0xdc413a88e50372) (w 0x9fa130c7970eb6 0x22ec199824905b6 0x187430a86830d2e 0xaae189862f0c66))))) (q (q (q (q (w 0x32c4cf83010ee5 0x9642bb43bd8172 0x1d1c12181f50b42 0x4c402b806903ca) (w 0x1ea421282ab077a 0x67413082bd0f72 0x23941b8850d00a6 0x6e40cb875b04ea)) (q (w 0x9862bd8507036a 0xef613f85bf0aed 0x255229fc7170d61 0x23cc204464d81a2) (w 0x2306159897c914f 0x1d02479c697066d 0x132a3a0c06d00d2 0xacc3fd48fd8fee))) (q (q (w 0x255629d84f2921f 0x1e5c3ef817503ad 0x167c1d288fb0f0e 0xd7415982990aee) (w 0x95c1de498f833a 0x1f7c0eb81750f2e 0x163c3c3865d12aa 0x6742bd835d131e)) (q (w 0x10bc1ba850d0a0e 0x205c09841d7884a 0x39a212c0d111fe 0x4c412480b9120a) (w 0x10943cb82ab077a 0x1ea43c3831300da 0x39e0ce857b0b1e 0x32c3b988a1126d)))) (q (q (q (w 0xd0c43242ab8172 0x22ec2ae82530812 0x184c34187330d8e 0x4c431786310c3a) (w 0x1ea416183130556 0x13e42c6878700da 0x70c1098375033a 0x25dc0eb80e700a6)) (q (w 0x9d4472819704c2 0x39e283850d0eb6 0x4ba155c55d0bb1 0x21921dec293102e) (w 0x1ccc45d855d04a6 0x2514355861d0d06 0x1ea43c383410626 0xe9400688fb0fbe))) (q (q (w 0x39c1fd83f90016 0x25dc0eb81c30426 0x13e41ae819704c2 0x14342838053033a) (w 0x1d6c13a88e506ea 0x65e42c863081cf 0xa0ebc46d0809 0x1faa130c6010bfe)) (q (w 0x259a073c27501ce 0x109631882758c26 0xa4a432c62f025d 0x186434488a18622) (w 0x22ee085841f0db2 0x23960ce835d0f56 0x32c140899d0ee9 0xb448549058172)))))))) (q (q (q (q (q (q (q (w 0xacc4ce88c10502 0x2594394493784ae 0x263e059857692ef 0x24dc3ba847112ed) (w 0xacc12b858f120a 0x14c2bd835d037a 0x39c3e7875b0a0e 0x39c3e7875b11ca)) (q (w 0x2416407867891cb 0x21c60858871083e 0x18d449bc7170cbd 0x1fbc39485f092ef) (w 0xd7420d88f10932 0x4aa4cbc50f0af6 0x187431789a1820a 0x1eac14d89970da2))) (q (q (w 0x21c6068835d10e2 0x208c4cbc825083d 0x1b4440449a58216 0xcec20486c50c3a) (w 0x1e240ba87e109ea 0xd744d287ab0372 0x5b4068850d0a0e 0x1f3c472879910e2)) (q (w 0x1752438c75b01ce 0x23c41e586d910c2 0x8b439484c90aba 0xd241ce81750942) (w 0x1804303869f0d76 0x3fc00185ff0c0a 0x4ac204805b00c2 0x19e436286e50262)))) (q (q (q (w 0x118c23680d10c5e 0x269e1ae880890c3 0x1874309886112cd 0x1e244d386d10da6) (w 0xdf44d287ab0372 0x344438858f089a 0x15ec1ae88e50f32 0x10043ad8507097e)) (q (w 0x131a309c0e70f9e 0x24f420f487188e2 0x24f6085824b11cb 0x24ca4b3c61b0459) (w 0xd742378933894a 0x101c0cb812a934f 0x184c4d387cc9353 0x70a309c75b01ce))) (q (q (w 0x41c09749819302 0xd744b287cc934f 0x24cc3e849ab81a2 0x26ae2fa835d1356) (w 0xe724d6c5ab0e51 0x1aec430807107d2 0x181430086070c3e 0x541c180030bfe)) (q (w 0x102426480ff0212 0x1b14372812b0262 0x23c4368861d0c5e 0x16ac1ae89ad0946) (w 0x26ac231846d01a2 0xe0e390863280e3 0xcdc09583e98d2e 0x1c603887cc8c3f))))) (q (q (q (q (w 0x1dcc48e89210015 0x1ea2319c0530566 0x1b6430c86891142 0x18cc30cc809020a) (w 0x1c43cb819d06ba 0x1c63ad80e70c26 0xd7403884711265 0x1c607387cd0eb6)) (q (w 0x1d6a319c59d0bd9 0x24b449448098206 0xaf43b2878d08e2 0x8ac24c81c31256) (w 0x1eb42ce85ed0bd6 0xd7440487a111e2 0xdbc2c7850f00a6 0x15ec3098071089a))) (q (q (w 0x12fc20080e70a0e 0x23c43f648098da2 0x211c36348618f9a 0x18cc1ae88608d8f) (w 0x163c28788090536 0x141c2bd861300e2 0x2622404c6d101ce 0x4ac23886310e56)) (q (w 0x24ac3c8864d0ed6 0x15ec2c781bd0566 0x211c45787a0908f 0x141c0ce835d11e2) (w 0x1e84183829290c3 0x15ec3e888470c66 0x2024430841f033a 0x143c1ae86830da2)))) (q (q (q (w 0x184c038844d06de 0x12fc20080e70a0e 0x24a43bb46838eb6 0xa6c319879b1256) (w 0x20262bd81bd0566 0x24ac26384710ec9 0x18cc46b822b0932 0x15ec2c788090f5a)) (q (w 0xd7430c87a09013 0x15742ea4619833a 0xe740ba83cb045a 0x1ce434f86bb0692) (w 0x181430a86010c0e 0x132423684630bfe 0x18440f84090daa 0x23c4251895901fe))) (q (q (w 0x19343b587630ec2 0x128c4948790845b 0x4c41168471098e 0xacc495864d0256) (w 0x202430c81b9037a 0xdf42c7850f06ba 0x184c038844d06de 0x100407385070af6)) (q (w 0x19e4317875b097e 0x1a0c30e86e50d8a 0x131c238876a845b 0x235c11584991256) (w 0xdbc45d87d10c66 0x100422689730dca 0x1874116850f097e 0x184c2bd80710d06)))))) (q (q (q (q (q (w 0xd740ce875b01ce 0x39e220837a80e3 0xdd43e6422d8f7e 0x152c18689628bff) (w 0x18062ea85d90442 0x116c302c94d0f71 0x181e3ad807106ba 0x235c309c4a30fd9)) (q (w 0x1e5c1bd83db127e 0x10641ae845b0f52 0x67430381b9057a 0x1c43ad850f00a6) (w 0x181e283857b0b1e 0x1f0c21a85ff0459 0x8b603880530c0e 0xe922ffc0710f85))) (q (q (w 0x1f32242c48d090a 0x16ec486448d886a 0x18143e6460783ea 0x17fc1ae84350882) (w 0x181230ac1b90eb6 0xc64199460586ba 0xd744b987a88c33 0x67430a84350d07)) (q (w 0x8b42d587290bfe 0xaf417f899e845b 0x95c4714615836a 0x9400546bb8386) (w 0x7942ba825b082e 0x267c0c182050506 0xfdc005476390f6 0x21ec14185770312)))) (q (q (q (w 0x260424b876311ea 0x11041bd839f0746 0xaf44cf88e9086a 0x141c2bd81b9036a) (w 0x125e029887b0a1a 0x1d8e25f822d0f0e 0x107a1a9c35309e9 0x1b43dc48098da2)) (q (w 0x1874317812f103f 0x1f3408588479012 0x11043b1875b06ba 0x1e744a487a090c3) (w 0x1d8c3ad835d10c2 0x1d8e21a8441037a 0x73a3d0c0310015 0xb2445a41cf9186))) (q (q (w 0xdec1ed81f5059a 0xa0410484350882 0xacc12b898b0b1e 0x21ec24b87630386) (w 0x141c02984bf0af6 0x1c43e1822d0a1e 0x125e066813080e3 0x17fa3b1c17503a1)) (q (w 0x25043d54861886a 0x8b4430893b0f9e 0x22be1ae819d0eb6 0x1ea245ac05301cd) (w 0x15742da48af915e 0x22d2471c26d1177 0x7943c348f5886a 0x5b40e68235123b))))) (q (q (q (q (w 0x4bc135833900ae 0x187431786790d26 0xba4125810b1012 0x141c1ae858d0f9a) (w 0x17fc47a83750eb6 0x73645787290f52 0x1322404c06d1009 0x1faa457c421109a)) (q (w 0x177c2d448f5845a 0x15b432e82a703e2 0x107c3e649298ade 0x4ac317861d0da2) (w 0xd742c6892901f2 0x22d41d1850d0af6 0x8b42ff81cd10c2 0xe143dc492b8eb6))) (q (q (w 0x1ac43e684210982 0x18d430e86170da2 0xcec07c835d0c5e 0x268c2b68461082e) (w 0x185e07c85910b6a 0xd7430b89310e4d 0x1634494461785d2 0xdbc49580b90c2e)) (q (w 0x14342bd88b50746 0x7340dc85ff045a 0x185e43088f50eb6 0x17cc183894b0665) (w 0x15ec30b84bf0bfa 0xf6c116850f06ba 0x23d4174875b06ea 0xfdc12f85768c2f)))) (q (q (q (w 0x1e443bc878e8c3b 0x1c43ad835d0c2e 0x1e5a30bc36f06ea 0x1c430b81b9039a) (w 0x67449e87aa839b 0x25243c446178f9e 0x1f3c3dd8617056e 0x734167858f0f32)) (q (w 0xd742bd837506de 0x1c4116875b0a0e 0x1c421a80e680e3 0x238a038c0530bfe) (w 0x1c2073c72f0cfe 0xafc3cb41cd888a 0x250c394422d80e2 0x1aec0de843d0f9a))) (q (q (w 0x20c41ae819d0c2a 0x1ca2167c07100a6 0xd740ce87ab1192 0x15dc08b83fe8bff) (w 0x7d416482cd0ff6 0x6f44c582810412 0xb3c3e785ff04ae 0xdec1d187971062)) (q (w 0x15ec116843d0896 0x734038850d00a6 0x235c464879a839b 0xdec3cc879107b6) (w 0x10f422588b9057e 0x15ec0ce81cd0b1e 0x143c283805306ba 0x25920e6c071024a))))))) (q (q (q (q (q (q (w 0x1dd406b822d88e2 0x1f3c24987ef02b2 0xb342d282d70f8a 0x13aa0acc4bf0b42) (w 0x1c2167c6ed0df6 0x1dc04e45ff887a 0x25541ff860680ef 0xd5c018800709e6)) (q (w 0xffc2bb403186aa 0x7d40ca825d000e 0x13c427a85bb0a76 0x35c11687ec86ab) (w 0x2564394422d8ee6 0x51c0ae85bb88c2 0x8243e68137045a 0x4dc09d80070066))) (q (q (w 0x8b43e6403383e2 0x1974019808b8116 0xe7c01885f50266 0x6f41ae82b90fd6) (w 0xdec1d1800707fe 0x143403881cd0bfe 0xce029857b0a0e 0x15dc0ac808b03e9)) (q (w 0x7c013813d053e 0x9740a340278572 0x5540af85bd0aee 0x8b4029890101be) (w 0xffc01980270f9a 0x1fac1cf85f5000e 0x14c1bd83a306ba 0x7340de80710bfe)))) (q (q (q (w 0xca2013c57b0a1a 0x16ec2e64033828a 0xca42b681f10a82 0x240406f8033016e) (w 0x97c15387cd045a 0xd5401388ab0016 0x9943f585f50062 0xdec1d1839f037a)) (q (w 0x6e428685ff00a6 0x141c2bd835d039a 0x163c3e180710572 0x1c415c85070af6) (w 0x9c2258070804f 0x13c2013c071088a 0x67434140318b4e 0x20ea019c5ff004e))) (q (q (w 0x235c3f6408b863a 0xdec1ed80330e52 0x143c029857b0bfe 0x2392019c0710896) (w 0x92c21e87cf0226 0xd740ce80330f56 0x9e01381cd00e2 0xce17980d712bd)) (q (w 0x129405bc9230841 0x4ee18c85d881bf 0x15da0a2c44b06f5 0x39a0acc2d705aa) (w 0x2492073c6cd0dda 0x11bc1ae815f894a 0x2a013c7cd004e 0x8fc19c41cd80f2))))) (q (q (q (q (w 0xa7e48a841e845b 0x11143e14295852a 0x10f4013807105ab 0x824182402780e2) (w 0xb5e05983fe80e3 0x24d42f883db0289 0xc7622487da828b 0x163c15c82c10385)) (q (w 0x14c18e81450456 0xc7622387d6828b 0x24d42f883db06f6 0x14c0e1822b06ab) (w 0x1ea449e87cc8a1b 0xd740ce875b0f2e 0x16ee42b826c8b4f 0x16f619b88690525))) (q (q (w 0x9c286889d0b4d 0x1436287857b0a0e 0x14342d3c4390fad 0xa6c1aa450d804e) (w 0x143c029857b0a1a 0x141c2bd858f004e 0x143c01381450fda 0x163a0a2c57b0a0e)) (q (w 0xefc27943558566 0x143606589a48a0f 0x16e4287c6c90809 0x18d409745f18682) (w 0x1f5a2ffc65f0e2e 0x9c0a287ed0bf2 0xce23e8032828b 0x4ea303c7350de5)))) (q (q (q (w 0x157c273413b896a 0x11f44ae426f84de 0x185e08183bc8c2b 0x19761ba836f0899) (w 0x177627f855b0bb9 0x101a32fc0cb0ec9 0x7c4194468388fa 0x137428b46b183de)) (q (w 0x4823bcc57b0a36 0x1bda3c4c007000a 0x25ec460478f9166 0x474005479984ae) (w 0x107442284068f37 0x1b403387448f57 0x20ee31c81288e8b 0x9fa42bc4250251))) (q (q (w 0x21860f882590332 0x21a602880530551 0x21d2459c3dd0ab1 0x144a45ac5470a92) (w 0x211420f48b989ba 0x2002464c363080e 0x1c0c28148e3896a 0xa5436c855f0dda)) (q (w 0x1b242db4295883e 0x1c8437b46d98816 0x23d637686fa8def 0x1cca447c88f09c9) (w 0x1c5c38047339086 0x1f3c25a87ee8e03 0xb3e16786cc8f9f 0x16de275878f0b6d)))))) (q (q (q (q (q (w 0x1b360ce80f90551 0x1c237cc7170df1 0x1c614182810592 0xa9238bc0e9050d) (w 0x233420e478f837a 0x8401182869087 0x248e1b187b8919b 0x181c36849298f9a)) (q (w 0xd8c1a0841f09d2 0x89c442460789b2 0x12d442188e2910b 0x15cc13f48e38226) (w 0x24b62b982829257 0xaa2306c60d0005 0x44c3d449318382 0x24d616483289267))) (q (q (w 0xc8241ac3191069 0x7cc18243218646 0x24f60c982829277 0x1024202814b02c5) (w 0x1cd439086c50c8e 0xd0420e86d10daa 0x1b4611782a48c8f 0x16142ce83230bda)) (q (w 0x1fec11582a88dab 0x219c2ed472184ae 0x168439081f4927f 0x136428049418ac6) (w 0x1e3e2c4878e9287 0x24d24a4c5890ff5 0xa0a49ac7fb0e42 0x14091494b930a)))) (q (q (q (w 0x229c1c44123800e 0x1b1e3638334914f 0x20d24a6c23f0e8d 0x1a6a41ac2ef08fa) (w 0x1cf419a869b8d3a 0x258e19087fa92bf 0x25ce1b184d90a05 0x210e25a88430275)) (q (w 0x80c122497b8b26 0x95c49a8280848b 0x258e2c28962926b 0xbfa4c0c5930b69) (w 0x18da4c2c2570daa 0x2bc2bb48f591ea 0x1d2432387569313 0x268e02782a4933f))) (q (q (w 0x192a4d5c0d70d05 0xb3c202464b8d3a 0x26be2c9813a859f 0xd241ce88ed0d41) (w 0x23b608987a68d43 0x26c63dd83410fc1 0x26ce014820b0331 0x243a481c04d1205)) (q (w 0x15fc1aa490f8afe 0x228e03a88a286ab 0x22823ccc2b30f31 0x16244bc49b58226) (w 0x182e305800292f3 0xa301c6030005 0x184400e40038c12 0x182633281ec803b))))) (q (q (q (q (w 0x7b2308c66703d9 0x19dc12a41ed8cd6 0x199635b839c84ab 0xe72333c6b90739) (w 0x1afc1ce466b8d7a 0xe76360839c8cef 0x158226dc6f109b5 0x1c742b046b78e36)) (q (w 0x191639a86448ac3 0x18da35bc72b0d6d 0x1bb432446378dda 0x190e34e86428c93) (w 0x1992304c7230c11 0x1c9430146658e46 0x184639286108c07 0x1a92333c7250ccd))) (q (q (w 0x1c7c12a469d8e3e 0x136e38f84da84ab 0x7b2001c7110005 0x1c4433541ed8e22) (w 0x189e37186268cd7 0x182a352c6e30d4d 0x1b8c33b460b8dc6 0x18a634886288cef)) (q (w 0x18fa328c6910ca1 0x1a4432b463f8d22 0x19d634886748caf 0x241a348c9790545) (w 0x5d413746a78a4e 0x5d4440826a84df 0x11f407389aa8d73 0x93434040e781ae)))) (q (q (q (w 0x9b40b986bd849e 0x8c0cc46bf84e2 0x1ae2360c2831296 0xa3a35cc8870dea) (w 0x145a371c3110226 0x1bc60dc86ed8b12 0xa92388c68b051d 0x83c2e5471b80e2)) (q (w 0x91a38fc5410e3b 0xc141404723844e 0x16962b785a51296 0x1c960c5825b0505) (w 0x21d2395c32110fd 0x139c27481fd0762 0x17bc11983248e6b 0x22062ce88d710ff))) (q (q (w 0x241e3f183410f79 0x2a4bcc24b0dc5 0x1c7c2e349b7836e 0x92c2dd882a8e3f) (w 0x118426345bb8622 0x964016827e9373 0x32c206402d90c2 0x26ee0cb840c90c3)) (q (w 0x26fe06589bd8262 0x26341c649c188e2 0x270e1068540931b 0x1a024aec99312b9) (w 0x17ba4c9c1a1034e 0xb414049c58b3a 0x3f44b0402d84b2 0x227e24e889e938f))))))))) (q (q (q (q (q (q (q (q (w 0x1a024e4c49f098d 0x118c1ce49cb84a2 0x2fc083860c939b 0x273e098812f019e) (w 0x274607e80bf0255 0x274e030805b0c19 0x131a4e8c9d1139e 0x127444f89d5909e)) (q (w 0x3f414749d788c6 0x67c337860d04a2 0x74c0bb81710346 0x94c14749d983aa) (w 0x27624eec0fd13b7 0x10124e9c9dd13a6 0x127426349d988c6 0x27124f0c46313bf))) (q (q (w 0x118c4e449e38b06 0x2fc07d812a9393 0x9d613a86e693cb 0x27a623089e7898e) (w 0x26a24f5c4b90749 0x16842e549ed8206 0xbd40f6868e93df 0x18b6001862c83db)) (q (w 0x232347c46713bd 0x274c1ce49df8782 0x1a2c33189d293e3 0xf0e1e185ca93a7) (w 0x27ce03683410719 0x27d602d8101025d 0x4ba4e3c107138d 0x20cc31749f780da)))) (q (q (q (w 0x27ee23784ca93f3 0x49a4fec5970b69 0x47c3cd412780ae 0x85c10d85d693ff) (w 0xfbc33386c29403 0x1994383853687df 0x14da383c1fd0d87 0x9543344a0383fa)) (q (w 0x40c0974255858e 0x28160bb81d0858f 0x2422503c1fb0b71 0xb844fe4a09868a) (w 0x37631680dc9417 0x250a316c0430a05 0x4c24a1c21b042a 0x13fa506c061019e))) (q (q (w 0x18b21e9c3cf07a6 0xeb450140418082 0x283e26c84e48c5b 0x266a508c14302c9) (w 0x15bc2e54a1387ce 0xecc3834a15850a 0x280c337870c8e0f 0xc342cd85d89407)) (q (w 0x28661d984e4942f 0x175250dc52d0b8d 0x287625384c90796 0xe2a50fc30d0665) (w 0xc2c199438b87ce 0x8645084a2185c2 0x16e02d89a69423 0xcda4d3c1fd140d))))) (q (q (q (q (w 0x25dc0ea4a07862a 0x156c50e49778262 0x288e1f3836c943b 0x175a512c3a91211) (w 0xea42024a278b36 0x27d44f2873e8753 0x14d2514ca0d1392 0x1a02385c6770e16)) (q (w 0x288450689f513ca 0x8ec11b869b0c72 0xea41e488749457 0x132c26389c91416) (w 0x28ac36786ef0e62 0x28ae237823b046e 0x279418a82ed0d01 0xce45108a0d13ea))) (q (q (w 0x1bbc34d8639066e 0x287a340c46f098e 0x8ec3364a1f85c2 0x234c1c64a2d846e) (w 0x20cc2ec48d38992 0x22f45104a2f8d26 0xbb418a88751416 0xe0c34b8339066e)) (q (w 0x230c0e948bd9452 0xcb43ff4a29866e 0x1b9434d883311a2 0x12ac26388e70dde) (w 0x28144b0432d8b26 0xc2407e828b0cd2 0x198c199805b025e 0x16d4398869b0c72)))) (q (q (q (w 0x67c1878a288cc7 0x28c634d8332940b 0x120416f8a2f0665 0x21d436e830d0b36) (w 0x285c43a4a2f8cca 0xe0c34b83329467 0x1cf431c89d0946b 0x8dc519839d145e)) (q (w 0x23844f84a2f8476 0xfa409849f1902a 0x28de41985da87d3 0xe3249fc93f066d) (w 0x74251cc6350a7e 0x13640d284e90cb6 0x28ee2a285d48cb7 0x12ac340ca2b0d01))) (q (q (w 0x2e44f485ce947b 0x1e641408199041a 0x27a6159825712fa 0x27724eac9d50ffd) (w 0x25844e88817902e 0x26f24e8c99b073a 0x5b4260898b0172 0x24dc29f81d113e6)) (q (w 0x3e40ce812f0c6a 0xacc12b87fb054a 0x12ac3f741d18682 0xc040cc897c8983) (w 0x28cc39447ef9242 0x8dc11d846308de 0x24dc37481d3098e 0x18bc31a83831066)))))) (q (q (q (q (q (w 0xa9407c819d025e 0xf9c15982570ff6 0x28fe1a088d307d6 0xacc4be87990331) (w 0x1a6437588bc9483 0xcdc24f84a907d6 0x11bc5158681131a 0x27945068960893f)) (q (w 0x14c42db48bd93ea 0x239a2dbc17105da 0x11840ad49f58b26 0x24be497833282b7) (w 0x28ae253849d0ced 0x266a502c2371409 0x4ba521c4a7093a 0x205e4e38961102e))) (q (q (w 0x274c4198a271459 0xdb44a286b50d56 0xe74389869d0a96 0x129c1898a2b1486) (w 0x32c4f3449d893a 0x16542db454b88e2 0x182c306866d073a 0xf9c1f580bf019e)) (q (w 0xd04237898d137a 0x1ad64e3812e8b6f 0xf9c1f589d90ced 0x14fc0e989f3145a) (w 0x18c431a8859126e 0x165c33147138682 0x281423785b705c2 0x139431689f28cc7)))) (q (q (q (w 0x1a1434386f50a7e 0x1c243348251051a 0x136432d8177102e 0x18b61de81070682) (w 0x74c128886f0cb1 0x205c0b8862d0cd2 0x41c1a0865b02ee 0x230c197462d877a)) (q (w 0x7ac11b82f503a6 0x5c440b868d0c5a 0x41c1a0865b02ee 0x5c40ea41eb877a) (w 0x1a8c3528611145a 0x27cc1c483e706da 0x4bc31a89370a7e 0x6941a083090516))) (q (q (w 0x198a0cfc1a3033e 0x28ba0f4c5b703d2 0x11b424e88d307ce 0x2742145c1e90682) (w 0x26f41f383eb019e 0x27c217ac9d7131a 0x234c349869707ce 0x11b4145849d066e)) (q (w 0xa2e1a089d705ea 0x19a217aca370dc9 0x185a197c7130d6a 0x17d4431449d8622) (w 0xe0c4a882a88b6f 0xcdc5148697033a 0x1fbc106897c8c2f 0x1ca43f5898510c6))))) (q (q (q (q (w 0x742316c2b30fda 0x18b424f8681060e 0x1ea41a089c10ee6 0x27a20e8c1c90fbe) (w 0x1fbc18086b1147e 0xacc4e087eb0ee6 0x1f7c3d48341147a 0x74425585d10392)) (q (w 0x207c2be89470f72 0x18b62fa89e283a3 0x1c4c3f5805b03d1 0xc1c184819f0c5a) (w 0x40d1832e833f 0x623781e91416 0x16742e584611211 0xb6c00087290fd6))) (q (q (w 0xe0c40d86970666 0xd0411d82c70c62 0x288a000c7ed140a 0x273c4f983890d52) (w 0x6940d183830d5e 0x419b8a290d2e 0x28141a087ed033e 0xa2c0d281ea8003)) (q (w 0xc4c1a089c103d2 0x41c0d183bc833f 0x4083c313033e 0x10d43e18265140a) (w 0x7443dc881f0fbe 0x1ba44dc88828003 0x1fac39483830b3a 0xc44081849f025e)))) (q (q (q (w 0x27043b984990fda 0xd041328a05020e 0x1ee440f87df128e 0x27b2000c00103a2) (w 0x11bc26341078196 0x41e2388106833f 0x74609887f70991 0x7a621985710a2d)) (q (w 0x7ae3498815051d 0x70a145c3330aba 0xcbe28b8511045e 0x1ea224fc38311e5) (w 0x8cc2ab462d8566 0xf0e1e185b68cb3 0x232dc5410b6d 0x213c2ea40018876))) (q (q (w 0x26145204663898e 0x267414046818566 0x1f32346c0f10d0f 0x83446040018002) (w 0x16744c286810b92 0x24fa2e4c2b30bea 0x15da340c4ab0632 0xf642ac445988b2)) (q (w 0xdb6354836c87b3 0x1392352c943066d 0xa3a35ac33f0a5e 0x1322389c1030622) (w 0x226420243d387a6 0xc440b347ef8df6 0x6a414647f78206 0xf1c27f428d861e))))))) (q (q (q (q (q (q (w 0x15321e9c3d30796 0x12a4264470f8e1e 0x205e318812a8953 0x2282437c1ff02fd) (w 0x51428948a18206 0x1744461c511028b 0x10c41bd48f38af2 0x2321edc05107b6)) (q (w 0x7e05080a3003e 0xcaa046c0e90501 0x18ca051c32703e6 0x162449843278b0a) (w 0x10c62ad86d88657 0x139437d88990815 0x213420e440b8862 0x26aa36cc4c70863))) (q (q (w 0x11bc26386e710b2 0x24c640787f2909b 0x10724a1c4a50db1 0x1a7c1a449518226) (w 0x252c0cc434984c2 0x15ec2c7469f8506 0xb3e1a082ce931b 0x26ae28880270a25)) (q (w 0x26e63f9884512a5 0x140a4e3c80f0839 0x206c38085b50ab6 0x11bc3f986d30dae) (w 0x137427849d186c6 0x278e29689d38a36 0x1de2368c2330da1 0x268c48749e98382)))) (q (q (q (w 0x13224d1c2570afe 0xd0443044318862 0x13e02781c490c3 0x15ec28d84dd1355) (w 0x15ec28d858e838b 0x27ce0ff86c293e3 0x281607f81090c19 0x13fa511c39d083a)) (q (w 0x140a514c42110aa 0x15e44e24a2f90aa 0x28fe1a08890947b 0x203c20f4a4589b2) (w 0x29264478408948f 0x139a525c3410819 0x126c36c44e789b2 0x269c19c4a4d88ca))) (q (q (w 0x272a527c2ed134f 0xa4c14789dd0352 0x277622884069397 0x15da528c10b083d) (w 0x83c1824a5389ba 0x26ee4dd812a860b 0x20a252ac0b91349 0x21c2414c4a30626)) (q (w 0x203c47848718946 0x2966089894294af 0x16042a7836f0a21 0xaec0c5828694b7) (w 0x297e174833294bb 0x652530c0d704d9 0x13bc20b4a63841a 0x299e24785cc94cb))))) (q (q (q (q (w 0x1b6a534c59d1149 0x17ec45247118e22 0x29ae412812a914b 0x28f2536c2bf0501) (w 0x7ac1994a3d8bea 0x21fe43f85ea83d7 0x1c0e381894f1289 0x1502537c3130bad)) (q (w 0x19243444a71877e 0x1c4c18881630c93 0x20445284a738206 0xc4c14748118712) (w 0x19642f74a758496 0x19662bc85eb8bd6 0x13d2108c2110a85 0x83c2a14a7789ba))) (q (q (w 0x29ee241871e94f3 0xa1a53ec2e90b71 0x23ec1ab85c5005e 0x62c21a84f509e6) (w 0x21442ed45c5857a 0x2a06183833294ff 0x131a541c30714bd 0x6ec0f04a85894a)) (q (w 0x13d453184f0950f 0x6e40f04a898ae2 0x13942308a1a9517 0x2a3613386b69437) (w 0xcca547c1b90551 0x384141414d829a 0xabc1404a918316 0xabc0c588ee9527)))) (q (q (q (w 0x105620a84f4952b 0x9fa54bc2290ab1 0x23c254cc18b04b2 0x16241524a9b86ce) (w 0xd8c0e58388953b 0x162448641cb92e6 0x140c10f81ac921b 0x13743784a9f89fe)) (q (w 0x11bc2c986629543 0x31406c860c8cc7 0x2a9623789089547 0x1072193c321064d) (w 0x7d2553c80f0216 0x172c2e3820f0592 0x1af635e826c9553 0x2a82555c0eb1295))) (q (q (w 0x7fc2dc4aa18a3a 0x206c44382f104d6 0x2ab61e3836a85e3 0x2abe34489130839) (w 0x1b62558c82b0226 0x21542104ab388de 0x239a55ac36312e6 0x262255bc47705de)) (q (w 0xf9404f498985a6 0x28d651a812a9573 0x201e0368363100d 0x2aee0c4802103c1) (w 0x255245cc1bd1171 0x14242194abd831e 0x1b4c5284abf8aee 0x17e42c74ac18d6e)))))) (q (q (q (q (q (w 0x128c2ea4ac38af2 0x11bc2034ac58b26 0x2b261f684ca958f 0x144c565c3dd06f5) (w 0x2b3e24585ca959b 0x22e2240c3ab0901 0xf1410848b98b12 0x268e15989a28423)) (q (w 0x294a4d5c57b1355 0xaec5484a538af6 0x16962ce85a49523 0xf0a504c4791411) (w 0xbcc07343c38b3a 0xbce2c38abe81cf 0x10c22e2c5270b89 0x159428c44318946))) (q (q (w 0x96c54845158a2a 0xf0e2fa83c28a33 0xea2512c3ab1449 0x273420243a988f2) (w 0xfac1f3805f1546 0xe724e6c3850712 0x2992548c46308da 0x172c2e78a150ada)) (q (w 0x29960788301091e 0x15b41068a71082d 0xc044418a150b9e 0x1d4255fc48f01e2) (w 0x1022035c74500d6 0x17dc46b4745951a 0x15fc15b858e95a3 0x2226444827095a7)))) (q (q (q (w 0x6640ae8007028d 0x121c44141479366 0x72c2744ad58b3e 0x1b2c37e853f0df2) (w 0x2b5e26c89530d8a 0x254c2048aa31521 0xd8c07f841e95b3 0x209e413812a95b7)) (q (w 0x13fa464c10b1191 0x2b7e26c8add86c6 0x15da570c10b0259 0x232571c59d0b0a) (w 0x6dc0f0408d8576 0xd9c39f42bb80e6 0x107420d80ff15cb 0x2ba61b1841e95cf))) (q (q (w 0xe74575c4690809 0x1012576c60d0692 0x206c42c847912ea 0x98431580da92eb) (w 0x12ac25287d081b7 0x18ae25a841c84c3 0x235a577c3ed0f71 0x45406d4af18bea)) (q (w 0x2a4a579c10b021e 0xbb42da4a9384ae 0x166425685d495eb 0x414257841c95ef) (w 0x1834354836a95f3 0x202e126880a8d53 0x131a57dc105025d 0x21d257ec4c90756))))) (q (q (q (q (w 0x149c3ee4aff87ce 0x1ac40cd4b018a42 0x2c1616a875a9607 0xc6425582ab10bd) (w 0x182c32a81ae8557 0x120433586e090bf 0x59401e860c960f 0x34c0a580c102c6)) (q (w 0x58c01e81648183 0x12040628aa30286 0x199431f86dd0182 0x132457e83cb073a) (w 0x1bac3498645098e 0x1ffc2ed83330d32 0x12ac2ec859b113e 0x6b201ec2ab0632))) (q (q (w 0x29c020860b0caa 0xf441b2896e8183 0x21d2069c7f311e2 0x1f920a5c3ef047a) (w 0x6b629085291252 0x144a11ec8210551 0xaae26e81b90a3a 0xf41e5ca310e79)) (q (w 0x182c327403d8632 0x18ec50841818302 0x120630589610cda 0x2b4c2c785790f59) (w 0x19962bc8af08c77 0x279a36ec4a313cd 0x1fa24b7c49b08c6 0x209a508c5790af6)))) (q (q (q (w 0x2c260658a318216 0x29c02183c70e7d 0x1074261801b068a 0x1bac20384050836) (w 0x1ce439d88591196 0x28b2021c4a30e6e 0x29e19983390612 0x2c2e1f3835f0709)) (q (w 0x233613f88cd12fd 0x7724bfc52f10e9 0x171a586c1e30046 0x3243b44b0f8ade) (w 0x2c4e4c185149623 0x9ac13680190301 0x6060c884f68033 0x209a0c8c26909d5))) (q (q (w 0xabc4be4269820a 0x6ec1bc851689d7 0x126c4cd4b158b0e 0x6c448f4b178942) (w 0x15fc15182a7123f 0x247c3954b19856e 0xac449e491f8546 0xc842f94b1b81d6)) (q (w 0x2c7e18881ea963b 0x1cfa530c2e714c1 0x16245474b21867a 0x92c085828e951f) (w 0x2c962c482aa9647 0xdaa593c04b06f5 0xaa21b5c99b0d3a 0x44c14a469d8236)))))))) (q (q (q (q (q (q (q (w 0x2ca60d288fe852b 0x4b247ac8f509c9 0x157c56e4b2b81a2 0xa9402782a6965b) (w 0x2cbe42a87f2809f 0x108256bc34115ad 0xbc1ab4b318216 0xc601884f29667)) (q (w 0x2cd625188290841 0x36c235847b1335 0x111c1bd4b3792c2 0x3441344b398872) (w 0xda408a841e9677 0x2cfe2b4827e967b 0x2c8a5a0c06d03a9 0x20a420e48b19162))) (q (q (w 0x2c8e251810b1053 0x2d0e54f860b0ca9 0x1fca414c4a31051 0x128c56287391196) (w 0xfa61f48338958b 0x2d16189810b1071 0x9aa364c6c912a5 0x128c5984b4782ea)) (q (w 0x2d2607e812a9663 0x21be274886f09c9 0x17525a5c24d04d5 0x131a5a6c4a70a8e) (w 0xd041dc4b4f8936 0xd045754b5181a2 0xd8c256841a95d7 0x2d564c9850296a7)))) (q (q (q (w 0x5c60b8823b03a9 0x2d5e07f80bf0259 0x258425684b11335 0xe341d784ca96b3) (w 0xcfc1c2438d87d6 0x2d7623684ca96b7 0x18325afc03b14a1 0xc343364b61808a)) (q (w 0x5bc35f4b63862e 0xe4427b46bf84e2 0x156c2804391872a 0x25462528950872b) (w 0x88610e82210a01 0x242a5b2c0d912c1 0xda420f490b81de 0x1fa25b3ca050c1a))) (q (q (w 0x1f543b887e714d2 0xd1450c840494d3 0x19ac370847e9433 0x1b8629885b28cd7) (w 0xf3c00a837f0d41 0x10744ee841f025a 0xdfe2038409075e 0x1fc2350c0d10f2d)) (q (w 0x25d41ce49dd85b6 0x25d625684b10b26 0x9c25b4c35f0739 0x1b825b5c2e502f2) (w 0x38400546e185da 0x2dbe25b83a496db 0x2dc607482b1112d 0x2dce1a1835f0e7d))))) (q (q (q (q (w 0x9c25bac1c10a2d 0xe725bbc16f05ca 0x176c2ec83d10b32 0x11e4234899a87a3) (w 0x1f4c245876e96f3 0x2d2e1718b4a96f7 0xc2e18583150cd1 0x2bb420283b10b71)) (q (w 0x271218ac96116f2 0x1ea429d85850642 0x1f5a576c59d0b8e 0x2dca576caed0bee) (w 0x2a8a5b9c33d06ca 0x2dcc1ce841f0222 0xe925bec0c5067a 0x44420f459f8b3e))) (q (q (w 0x16e41d8853496ff 0xd9402f83888763 0x2e060d2850480bf 0x1c625bfc36516fd) (w 0x154456845d38ba6 0x43c4ed4b838b02 0x174e12985d313b7 0x19b25c2c53b0329)) (q (w 0x1b4458e4b87861e 0x2e2e24483a49713 0xe125c6c85912a5 0x2ba25c7c3cf0792) (w 0x9644404b91908a 0x3443a74b938ad2 0x10454f478d8f1a 0x2e5601d841e8083)))) (q (q (q (w 0x107a5cbc55d04d5 0x44c4da89db16c2 0x12cc257839d0622 0x2d8628e8a7693b7) (w 0x9ac00c81f90661 0xb74172866c8033 0x1d5406887929733 0x2e5e5cb85b49737)) (q (w 0x15442a78b8b1551 0x16742c08ad1138a 0xd9420f4ad18bee 0x2e7626c84e89717) (w 0x2e225cfcb930505 0x1d6a5c4c59d0b0a 0x35c3a646a18d42 0x1d5a3a6c64d0e92))) (q (q (w 0x200a3cac79501a2 0x2e2a1b7c3f106de 0x240442543f1822a 0xbfa2fbc5f70916) (w 0x95c549894b1712 0x2e2e0c58b609713 0x4ba5d0c4a50f25 0xc8c554405980b2)) (q (w 0x13aa5d2c5ef1747 0xf8425e44eb8316 0x247a5d3c9c50c66 0x8242e7491f8642) (w 0x197e32f874e9753 0x76a5d5c90b0e91 0x97c5474bad808e 0x2ec612b8a8e975f)))))) (q (q (q (q (q (w 0xe7210ec21d035d 0x278457e8a05078e 0xf1e25180cf0992 0x7d2502c1b91539) (w 0x87c0d74bb385b2 0x2c861a18b20835f 0x2ed605f80cf0c19 0x2ede0dd851d03c1)) (q (w 0x28625dcc8710ee5 0x2eee37a885909b2 0xaaa53bc18b14ed 0xaae2c48aa11166) (w 0x2de25deca010661 0x101406280d912c2 0x8340fa4bbf8812 0x23fc0d785da9783))) (q (q (w 0x1c6e12b871a835f 0x23fe574885512e5 0x2b362908acd0a2d 0xe225e1c8b30a25) (w 0xc8c3f64bc58d5a 0xa044ce81b1054a 0x2b0a5e3c2570afe 0x2f1c3cb4bc98a4e)) (q (w 0xffc1d185569797 0x2a5e6c5770be6 0x2f3e26f85770166 0x2f463bb80cb0ebd) (w 0x2e41448935115a 0x137c4c78bcc915b 0x2c7438d86d10372 0x16945c489630642)))) (q (q (q (w 0x262c4a58189115a 0x100412b8a950afe 0x263e24c80b90832 0x263c5d084490e99) (w 0x263e05c84b51796 0x26c42238a850fb1 0x1f842ad84e90806 0xa9418387ff0bb2)) (q (w 0x2a5444b899d0362 0x5b412b82810afe 0x25ea5c4c0b91316 0x174449a8ba181f2) (w 0x26c42744bcb8afe 0xe8453d49b18fc2 0x148426f857705ae 0x156c4d885fb06aa))) (q (q (w 0x15fc12b84010b22 0x10642238bcb0276 0x1cec4c5816d152a 0x107436986f51226) (w 0x15fc2e8893501f2 0x32c3aa42d78172 0x22ac5dc89b18eda 0x1b9439d8b8905ae)) (q (w 0x1b4c40789130dea 0x24d40c480f9083a 0x263c05c857f1316 0x22ca16bc7970ba2) (w 0xf1c20d498f8466 0xf1e48986eb083a 0x268c15281b9179d 0x22b42d289630642))))) (q (q (q (q (w 0x15fc4c5894b0312 0x2e412b8a95178e 0x1b7216bc2d70f2e 0x4144bd46dd88de) (w 0x21c42388274915b 0xf542ad873484eb 0x164c177861494f7 0x2f2e3c480f49713)) (q (w 0x26740c488ab0e41 0x95c074808d1316 0x114c53d4bcd8afe 0x59c09d8a170bb6) (w 0x1bd439d833502c6 0x1b4c489869b0c96 0x1f3c3d5841d0db6 0xa94183897b0fc2))) (q (q (w 0xb6c4ce82130362 0x225c4c5828102da 0x15fc12b8419152a 0x2eb40904a7b8ba2) (w 0x26740d882a5044e 0x2eb613e857f04ae 0x18a42188093011d 0xf541d7839d0cd6)) (q (w 0x10242ed84530446 0x1cec094816302ce 0x244c31c864b10b2 0x1eac20e86db0da6) (w 0xd6c1b74093896a 0x11343918a97073e 0xebe0f185150bf6 0x268c18380930eb5)))) (q (q (q (w 0x38c5d08121006a 0xb5c20c80f914f6 0x24d2229cbcd0292 0x114c15481b71216) (w 0x114e2bf82570ba2 0x18ea53dc0e31759 0x1ef429484470bfa 0x111c4834ba1948a)) (q (w 0x145c26b85fd1122 0x2e843f485210c76 0x56c3d54ba18fc6 0x984168809b012e) (w 0x78c3ed88850e46 0xcec29484470732 0x136452288910f7a 0x18ea04bc16d0832))) (q (q (w 0x25c3f48521075e 0x11c19087e31742 0x4844d181b710d2 0x2304275816d0306) (w 0xa2420c840114f6 0x3bc071857f04ae 0x26dc154409781f2 0x38c07780970137)) (q (w 0xb5c5e68453178e 0x22aa04bc57f04ae 0x210a0adc98b0312 0x15fc26f85770b22) (w 0xdea1d7c257152a 0x14542fd865d0726 0x14841aa845383c6 0x100409080b3075e))))))) (q (q (q (q (q (q (w 0x1cfa1d7c0f90832 0x176c00a813f07aa 0x4a40b181670812 0x18e432588590e76) (w 0x11ac36d86d31226 0x24c3d5841d08f6 0x1b441d78035096a 0x25ec17f88850eb6)) (q (w 0xc1c15080710592 0x95c14080f90afe 0xb5c04b815b1316 0x6e44748bce8127) (w 0x268c15281298362 0x262c14081890126 0x24e2bf8257152a 0x2f2c0568119105d))) (q (q (w 0x10642008093015a 0x2e243b94093812e 0x15da0b1c7eb02b7 0x60c26f80af1282) (w 0x1e6446084eb01ea 0x24d4418816305fe 0x2ec439082a9036e 0xb5c20085d10126)) (q (w 0x24e04b857f04ae 0x1ef42df852906a9 0x1fa426f8a450aee 0x58e3f1857f04ae) (w 0x58c29084530c75 0x221400586d10166 0x1c6c164832105fe 0xa2420c8401054a)))) (q (q (q (w 0x95c4a58281152a 0x262c0c488ab02da 0x2a542bf81290afe 0x262c0c482570502) (w 0x1fa452287bc8253 0x1f8c0f185210a52 0x11c1648321110a 0x5b409489a3036e)) (q (w 0x2a544c582811296 0x2b4417412984ae 0x188a0b1c0ad0242 0x80420f808706be) (w 0x16d42dc83b50b2a 0x190c407872f02a2 0x1b3c362889900d2 0x1edc23e868310ae))) (q (q (w 0x11321d7c7590ee2 0x1d9c47f876f1792 0x58c09443d58832 0x106404b809305ae) (w 0x1408c80f482c7 0x10040948163015a 0x24e049809705ae 0x1c614082ff00e1)) (q (w 0x544294800f075d 0x1b3c02b864303ca 0x41423e868310ae 0x2aca007c7590ee2) (w 0x111c3b68129894a 0x10043a4810507aa 0x7941cb844c82c7 0xebe2938bc909ee))))) (q (q (q (q (w 0xf56007861502c5 0x1f843dd810511fd 0xf54229c75d0fce 0x16442ef83550a52) (w 0x1ac41d784df0aee 0x106420080e1015e 0x140a1d7c57f04ae 0x1a0c36286fd1246)) (q (w 0x3c1ea81630ab6 0x149c29486b108a6 0x26c075802103ca 0x7d4102820f075e) (w 0xb6c13e82c905fe 0xaa4038819d1762 0x95c487857f0e42 0x7d44c4800a801f))) (q (q (w 0x2304275818309be 0x6dc038800f0f32 0x2ec448787210552 0xb5c2bf80970126) (w 0x212a007c79704ae 0x17ec56740218bea 0x20844c786f080e3 0xaa42b982a30a42)) (q (w 0x1b9c54240938afe 0x26e2038859012f 0x3a0b1c5211319 0xfc45da400f856e) (w 0x21644ba89130812 0x208a16bc6850d12 0x276a1d7c409032e 0x20544078aa71412)))) (q (q (q (w 0x28d43498695019e 0xf56188810b0fe2 0xf42229ca2f14a1 0x183442c86f51432) (w 0x176406a86e70ab6 0x275c251804312b2 0x11c4189827510e2 0x177e5c889528b7f)) (q (w 0x216431b891306fd 0x4a230ac6850d12 0xc0438b465d8226 0x1c6e29d81f48e2f) (w 0x2a64495895503e9 0x7840f2822505fe 0x1cfe0878b208e43 0x16d23ccc3131469))) (q (q (w 0x181c3f246c98d92 0x165c298897e905f 0x1b242f882130b2a 0x3a414382db133a) (w 0x210e00787a89063 0x1544479484b91c6 0x1ab458548578a42 0x1f5c2378aa51062)) (q (w 0x1f92418c7b90682 0x9640fa87ed10ae 0x136436482db0502 0x1be4274855b09ae) (w 0x1f5c23789530d96 0x60c3dc80e90682 0x1124425883102da 0x16fe08a85be9063)))))) (q (q (q (q (q (w 0x794425c0730015 0x340098389035a 0x19440fa817f040a 0x13a443a839d0426) (w 0x16542cb85310a5e 0x96c36485f10ab6 0xa1c14182db04b2 0x1b2c37c81c90832)) (q (w 0x24243568b0b12a6 0x2a1a2f8c34108de 0x2c3f280730a42 0x9fc124871909b2) (w 0x254c36286c905b6 0x2c0dd87e48e33 0xd8c0d6813903c2 0x19440bf80130712))) (q (q (w 0x1ad4274839d0a62 0x1c642ad859509ca 0x10642f880e101d6 0x254c36586f90392) (w 0x11bc48486ad1616 0xbbc3b9417f8682 0x5b4274855b0d92 0x254c36586f902fe)) (q (w 0x5fe1a087d708de 0x1fd41ce8b3d0c19 0x20c40bf87b88be3 0x1e4425417f8892) (w 0x7d412c808c8ca3 0x5fc3f54719933a 0x1f7c293896882ff 0x3a4143892d05fa)))) (q (q (q (w 0x57e1b1815e85fb 0xbf4418c18b0fbd 0x96418242fd82fe 0x2974496828309e6) (w 0x1f7c182c18b0a4e 0x215e46c84f29097 0x1a9c1b184d70a05 0x78437e87d5033a)) (q (w 0x1a0c03986c5176e 0x149c3d9876d0016 0x277c1db809c8d07 0x91c29684f706ae) (w 0x13416d82050b72 0x784495800b0366 0x4e409b86a703ca 0x1cbc29380eb01c2))) (q (q (w 0x1a0c23784071132 0x38407584490fbe 0xbf4200884b0172 0x1360bf883102fe) (w 0x4de074899d050d 0x1bf428184d70d4d 0x1f6423884070d8a 0x2edc3f383630892)) (q (w 0xc1405c80eb0016 0x67411281370eea 0x146432881e503c2 0x1eec3f085270316) (w 0x136225817f009a 0x13a42728b0b13e5 0x1bd45dd853f13b2 0x1fcc36986d710b2))))) (q (q (w 0x128c1a087e509b2 0x1bca09bc7d70f72 0x196427284991236 0x1c7c2e3839f0a5a) (w 0x44c2ef417f8bea 0x13641b1817f08c2 0x1ecc3ea87db0682 0x1dda0d9c2830ade)) (q (w 0x5fe230847102fe 0x139424d83eb13e5 0x106c3fa838509d2 0x1b2c407853f0df2) (w 0xd8c0bf89530d8a 0x16ac1a087e509b2 0x2ff 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,220453289377796),(7,824251646380515380),(12,53175367061161308051770947012514693126),(14,124521868339641412000743429),(15,515044718053547161499015979150),(16,140204712886460),(19,127006949040225),(22,8412562077158187901096),(24,71335183677961894102401192),(25,562996686222671901),(30,69825498415157),(32,886453927976544622506294968343),(33,948300457214053257685785829461),(38,623977397066016478629557084212),(39,609136019573626447386241253544),(44,1261021641035620359),(45,1261038134985170951),(47,12101455965657785245703),(53,900803498021822473),(56,1139548159779242141),(59,62870046267194771252543621),(69,8523538487),(70,6936791021115223023769),(73,76775312770053954499559574),(75,228704928890967),(77,436899747228983316),(81,17047216310),(83,1819630175345106985),(91,3579091739247999762454),(96,59485042142216731330278984096908746756),(105,56827072960676825969641408073228763140),(109,15717068780756244143063044),(110,25389360799403214108672004),(111,436899747228860438),(115,68725181423645),(131,436895896790343705),(145,117659959222405),(147,1261083213888143380),(148,563003285574426646),(155,569520125296443000500377018453),(157,210015244730455),(162,74357719601440902302195838),(163,37887460549781589250162963966414004372),(165,222853690697250034379311685678),(166,1441203012210237461),(172,1108009767241474203),(173,702631369247465492),(175,463924094107836489),(177,140752992010409),(184,1333121018059104264),(191,344407298364376760296517676998812125274185),(192,8707908163811694452869),(200,107598382897322867665838101),(203,2793753),(207,1585335794821480533),(214,128107467317319),(215,520002970203373528736757681221962320642054),(217,1551057614617987899470366323772425594482913457471220260919),(226,130857387728993),(229,7261914757906635710466344683380773),(230,761192459464155270),(231,11843025890646184722440),(232,3579091732646768836616),(235,1531277205324800068),(244,609136625549340423124380074134),(245,279256165937201174),(246,37478951172067865758367772),(264,16913375373),(270,10847144917140509089798),(272,1612345298024652847),(278,175925887311889),(286,609138438975003848568770707606),(290,97318457376933),(298,19042574141505591390339090),(304,139652338819167),(305,1531279404348022804),(308,51682885181460),(311,107605761626495690282967060),(314,4685909891720541347860),(325,553976843054014486),(326,1396172513025081391),(330,3800421130838817038374),(335,170979897163798),(337,855785096552431766),(341,9371986446864738533545),(349,70124486763719268796407943),(355,153935319080968),(357,66498963579883003948712076),(359,3984951634066867298340),(362,1253460),(363,51676314511671993340956571867518787609),(376,15385147558008279416877),(377,619042261483807790925434208406),(378,1589840494832894014),(383,139100905971886),(389,26575626284),(394,517285692445196137545795377323264211730436),(398,1646688),(400,140200551833772),(403,9445881522748464226476),(405,8523224525002509566087),(406,69827377766492),(407,609136625549358428175966994566),(420,30225949719762040749342724),(425,8560320698775009263749),(426,140753059111093),(437,30830929165428868883472390),(438,15053002578593220976646),(439,69823103940122639177228424),(447,6937425968304082457275573987360788),(449,3449113),(453,12101501004952929615880),(454,12987985061900783788040),(456,8707894637619850805385),(458,1612356293946564646),(462,224306412503116),(468,1531292598487621709),(471,3210116312180875010068),(472,940944446718610369150523506732),(476,229253879201812),(478,2287643984011888607240),(481,140204712763580),(483,1062190940680720776838831611925),(485,25703202876),(488,123324527485173324740878398),(489,13209454080476299665487),(490,37782658497119951891390489),(492,139654017458350),(493,122608969900183),(500,270242367599181832),(503,3320778767723590647824),(504,1540278906215915527),(517,309517654545131344501353709588),(522,8560320698775009263765),(530,154487558414356),(536,572010484829126678),(553,31133455808766802500304921),(556,9224480046622755741874),(557,1646676),(559,9076816018191838306482),(576,389298648012074461388361259449365779496964),(578,139103053717710),(582,1744982),(587,1261037034399662085),(590,30239120105480),(591,18858098736),(596,193520556703823),(608,1144052852139499615),(621,218259904036963),(627,1603340847884836900),(629,1031427681043259561),(643,8560320698774472663204),(646,3210116313280386670617),(647,209463139803204),(650,1071984270166769830),(652,1031423831812808851),(671,3481929),(677,436900846605934617),(688,235303676428338),(719,139105066926284),(722,9408969982265559056532),(723,1761376),(731,140204713017532),(733,391846156621488148),(734,279253416688271382),(735,2576116112871359032616620327624722),(738,636377653200402804079133630633),(740,9408979013654204031144),(745,1022632168886658640546065997843),(750,945894393560854486646461612094),(751,31133566511758590756855830),(757,77380661420849021262217422),(760,6936839129416736004769567079546884),(763,1148557008301310109),(767,163279154626568),(768,115457101795687044351639596),(769,216055242866692),(770,7379593938175154380825),(771,31133566489239492302766102),(772,213858904293420),(773,222652312633348),(774,224851335888900),(775,7748447747163028619411),(776,216057927548972),(777,139644487065687),(778,93997672215712058747043860),(779,4989928379747691511741279964962824),(780,21475876924),(781,3547445),(782,9224480046622218576019),(783,279249566853939220),(785,147890354372684),(787,3318029),(788,3350799),(789,188025011888150),(790,12416622646),(793,9445881522749001547966),(795,3514649),(796,3547417),(797,9445777902019252568118),(799,3350811),(800,27808430103906763598364684),(801,3547421),(802,3383583),(803,250092300902524074245352562710),(804,2547999),(805,3547423),(806,810733700538114069),(808,92919001399433),(811,3350823),(812,9445881521098660233422),(813,9408979013655613374636),(814,563003285574426679),(815,6715317487940734992405),(816,17249067132),(817,4686036005155297280085),(818,140204713033950),(819,216060075294796),(820,217707194990636),(821,37480242601799905253621788),(822,222105241501740),(823,224854020571180),(826,3350833),(827,222657145061452),(829,2531609),(832,69826371133488),(835,6789217068525882155156),(837,3547447),(838,7859141737249454276765),(839,1585336894333083677),(840,8523251547150365327510),(845,3547457),(846,74356870835014338048475289),(847,68915560935102388437680260),(848,98966247743509),(850,13209309965288424849455),(851,9298190461721243885704),(852,30830486416546749686530052),(855,3449161),(856,17047216301),(857,3579082725450735730756),(858,13134644785966536564809),(859,229256362475570),(860,15385039458423552778281),(861,626453277144609765429198618758),(862,762589200042650530362150666244),(863,93089501958331363368271878),(864,68915560935102388437680265),(865,4575283472122610548780),(867,187470893776944),(868,37783433323425292444311612),(870,9076626847213795205143),(872,9076874545743393079471),(874,77380661434325732129390767),(876,436900847076171798),(878,4686035998007800537108),(880,1711436586065633325),(881,170430141227058),(885,3514721),(886,8560329705973257527462),(888,8560329705973257527465),(890,3416421),(891,3449189),(892,3481957),(894,3383655),(896,3481959),(897,13245091046183726817305),(899,4575283473772683313201),(901,4021840617514677665836),(903,1765480330611507246),(904,1544768760739938326),(905,170427993702425),(907,9334881263145278742681),(908,6678505075587362824345),(909,1139541013222080686),(910,9445872513899875238061),(911,9445872513899271258316),(912,626467786025377615198645682312),(913,105015240130704),(914,8449437547607555735699),(916,17248010364),(917,9408668240540568223894),(921,3137877),(922,7220787912409933663545093641322532),(927,1825632291588037682010163356295174),(928,756683907134595081),(930,1032544755960121346228140548133),(934,810733705034899477),(945,10920927384338228887560),(956,127008962560166),(964,117657945956485),(966,6715425574331791884309),(967,8523251547150365376687),(970,8412526029114077519893),(972,4685743240938116005908),(973,968374535333134468),(976,108312969494662),(981,3468402264857574031380),(999,1144052858179518559),(1015,196269000269892),(1016,21475328055),(1017,1540287703718486089),(1018,1540287703919812687),(1019,1288081174165659662),(1020,3579091739243838603272),(1021,9076653869361651949718),(1022,6936804533563372576901),(1023,1720444885033271358),(1024,1720444885033271351),(1025,69823140833611887920095368),(1026,3468379737509561810952),(1027,3800466176181677662233),(1028,28412966823213869524262934),(1029,11363577188362718978073),(1030,11363577188362450542617),(1031,3383639),(1032,26296830116542307146866696),(1033,31133308234815862091358230),(1034,3383607),(1035,228700096479252),(1036,3136225745947647483926),(1037,3416445),(1038,3121505),(1039,109953914445833),(1040,1071984270166614182),(1041,1261055728110739476),(1042,2810137),(1043,423386195406536724),(1044,572010484828921878),(1045,1396163717401862197),(1046,1153061709319864540),(1047,69516961262003968599687190),(1049,3383679),(1050,572025877991956509),(1051,188022327394359),(1052,4685896380920115945494),(1053,1950072384023330824),(1054,140204713017564),(1055,10268442696),(1056,6443040792),(1057,761156171486117940),(1058,2810197),(1059,7379089481137060519958),(1060,4095636601008770613294),(1062,4612122919273994035229),(1063,3137889),(1064,210562987049040),(1065,188571948974100),(1066,2941271),(1067,574473397570472579475550011524),(1068,3416405),(1069,2892117),(1070,436900847075967036),(1071,30829305680793252013326340),(1072,102762421323924269040902169),(1073,1153061709319864508),(1074,226501073223688),(1075,3137857),(1076,9076694401758298259591),(1077,837769048171552933),(1078,1112492474403037332),(1079,881501563282706316697627066372),(1080,12987079838376353505309),(1081,1153060608666992819),(1082,3320765255823988736044),(1083,846777897163399315),(1084,959370087072440467),(1085,117110136283270),(1086,1153060609606778941),(1087,77380661420849020725051574),(1088,77380661434359819607163062),(1089,9445872513898734067869),(1091,3416373),(1092,1535760461839237140),(1093,3136252766445698842644),(1094,3136252767545411797012),(1095,1535786853340037188),(1096,3726683702386619613204),(1097,3579082728199984545812),(1098,8781695141206178586793),(1099,9334881264245931221140),(1100,3514709),(1101,140204712984760),(1102,1153056760107802793),(1103,1720444883154198590),(1104,170427993604121),(1105,8523301086745796616327),(1106,1139548159779184797),(1107,3136275293790892359688),(1108,7932928714643804045462),(1109,100615582834820),(1110,69827377684505),(1111,3579091736498750930966),(1112,3210012724991399206937),(1113,139654017376430),(1114,38387490413869084560539692),(1115,21476286524),(1116,8781695141208258961583),(1117,1711436584052031539),(1118,1788082989398564889),(1119,140204578291884),(1120,103366375415972),(1121,9076870068535266394238),(1122,138554371514540),(1123,7379400237759766667285),(1124,255043456596755788029891911700),(1125,3449175),(1126,6936804533563036868742),(1127,210562785665094),(1128,21475876912),(1129,3579091732649990455304),(1130,3579091732649990471688),(1131,9445881522749001547998),(1132,1067469673342738564),(1133,9298203974172413624516),(1134,76171071437359852419358856),(1135,5213205735924504865738419768565929),(1136,3449129),(1138,3210048751039303434262),(1139,4612235510914550038588),(1141,76170886956420413016080517),(1142,1035927976699158551),(1143,828762948898160788),(1144,1540300898059345990),(1145,1148548762434330850),(1146,1265570875697807428),(1147,9335097462319832735940),(1148,175930383720496),(1149,9335097462319832735908),(1150,154487894016080),(1152,139100905914525),(1153,13825794191),(1154,2810165),(1155,9371972920119111884869),(1156,229254349103172),(1157,99516339626118),(1158,9224412492627606724791),(1159,104465887043734),(1160,209463475421276),(1161,3514711),(1162,2810167),(1163,226505905651804),(1164,4686035998007800537158),(1166,8560118009300698333224),(1167,9408668240540165546134),(1168,9334881264245931221125),(1170,436900847076171846),(1171,1396185707164639270),(1172,117661166788679),(1173,1022420481855627428),(1174,1022418282630906004),(1175,563017030878871612),(1176,1860043277261791305),(1177,12214525975),(1178,76775866172376166591283348),(1179,3481897),(1180,1400671166997774358),(1181,1135011021691650204),(1182,8449437547608159715461),(1183,572017632124321840),(1185,53332488675350),(1186,12101392913613734617113),(1187,1761364),(1188,8523251547150365401238),(1189,828761849185280148),(1190,9664077865),(1191,3514697),(1192,188022998622263),(1193,1531279404817883209),(1194,9335097462319832473764),(1195,12416524340),(1197,684615869347307573),(1198,4612100396326377136148),(1199,210560637960240),(1200,218254266122244),(1201,9408668240540769550486),(1202,38386973855493776128655380),(1203,15975263202941212065817),(1204,9298203974172413362340),(1205,12416639028),(1206,85767611424789),(1207,436899197473169428),(1208,193522570109020),(1209,13208332683068834390054),(1211,1771072098453726330888),(1212,170430141227061),(1213,69827377684502),(1214,846777897297813668),(1216,1711437685778513980),(1217,1040433780048076967),(1218,77380661434328480975610037),(1219,1067469673342738569),(1221,100617461989524),(1222,140753059504312),(1224,92363875885065),(1225,31131979875570177766735876),(1226,563003285439946777),(1227,154487222747158),(1228,8523296573793340145704),(1229,217709342736460),(1230,103915996954781),(1231,37886162312130456947977499274253631510),(1232,153937466564628),(1233,104465887043719),(1234,391851654179397652),(1235,14020966716625669029933),(1236,414377896640167956),(1237,1071984270166999137),(1238,17249050750),(1239,210015244755031),(1240,8264843990133075779605),(1241,125355601207437),(1242,170430141227046),(1244,31133566520768538924982345),(1245,3394583752915957235732),(1246,3394583752915957219336),(1247,3394583752916225695752),(1248,3579051193653321211912),(1249,130307430383781),(1250,9445881522749001416894),(1251,227055460081686),(1252,193520556793941),(1253,6287802011520490163807266352971780),(1254,56498842691394982334881363083191984149),(1255,15090697706923012333576),(1256,2535556245424471096730552237522982),(1257,129757876101316),(1258,4686035998008270356542),(1259,572010485097603134),(1260,1531277205727518788),(1262,21476384823),(1264,1585336894333083733),(1265,127008962543725),(1266,153937332346899),(1267,436900847076155412),(1268,1040457421293019271),(1269,1148540514956067020),(1270,414377898653458452),(1271,1153060607593251003),(1272,140752992379064),(1274,4686035998008270356540),(1275,1261048030589820950),(1276,3137817),(1277,1585335794821406800),(1278,1711436584052031547),(1279,118209782145156),(1280,1720444884831576111),(1281,37480722140567033904218156),(1282,8523251547150365376681),(1283,21475229743),(1284,1878069770868924493),(1285,208915598639163),(1286,1261054627659587589),(1287,1603340847884836932),(1288,16576921702),(1289,14610258205025279508553),(1290,77380587498732848476881044),(1291,210015244501051),(1293,881490688558824548731148017732),(1294,14094897809208564785231),(1295,175930384293947),(1296,21475860539),(1297,846779399948766841137961050116),(1298,229253879308365),(1299,1720444884026376251),(1300,33249260510085932839911446),(1301,1824027674583752780),(1302,222105241526313),(1304,423386197419827220),(1305,945824576877196547209141010476),(1306,279256163923705876),(1307,1860056472475123774),(1308,1265555480655724552),(1309,1720506457818873950),(1310,140204712902846),(1311,3726683702386955157524),(1312,8412562074958963245224),(1313,1783495277937418316),(1314,3800484189480675475476),(1315,227054990180374),(1316,3984951637365402140692),(1317,12544240884268099248148),(1318,563003285842878486),(1319,1711543788650594349),(1320,1540278906014588953),(1321,1126026915805282482),(1322,671084177932083225),(1323,1860056471602651206),(1324,53332488675383),(1325,9408884439714182586569),(1327,175930249560117),(1328,1387155418031472669),(1329,1067452079008948356),(1330,9445872502353392214173),(1331,9335178530960543547549),(1332,633894820027031418338370387996),(1333,188567922065428),(1334,846776247694598292),(1335,1720444884832075831),(1336,130307430326444),(1337,423368604898246681),(1338,1396185707164639254),(1339,8560329707622390735017),(1340,138554371571901),(1342,1711436585126035509),(1343,4685968444013859700798),(1344,21476401212),(1345,175934679261237),(1346,193520556802135),(1347,70126220762165797121491079),(1348,70126147096801536703266948),(1349,70126220762173494038659208),(1350,15385134050507932082197),(1351,8523224525002509721750),(1352,1837521980522930254),(1353,846777347407683732),(1355,139654017433777),(1357,12618144960201368461391),(1358,8523251547150365376678),(1359,886453927976544622506294968326),(1360,1040457421293019305),(1361,1842018980395655174),(1362,1878069770600489028),(1363,1860038328989442073),(1364,9445872513898734149806),(1365,6789217068525815013509),(1366,12027736547755672788998),(1367,170980367065110),(1368,423386197889835061),(1370,31133566520765789206003734),(1371,563017030140936221),(1372,6493907013966452818001),(1373,70124486754712069675851909),(1374,9335097462319832539309),(1375,9445872501803636400285),(1376,36875853451936291080257561),(1377,140203303641272),(1378,38388006954235494054682697),(1379,1531292599292960788),(1380,1585320401322975249),(1381,1076477972109123718),(1382,609136323133382041684688552070),(1384,9408979015306290381018),(1385,140753059111081),(1386,1153060607526084765),(1387,31133566511758590756855849),(1388,6896269358449091014425790843887622),(1389,12618036865012607426579),(1390,13208364209366475923529),(1391,13208364209366677250121),(1392,10330568524683177787400),(1393,9408979012556504359090),(1394,255042852133805447216663412740),(1395,6936839128510041640058593185153028),(1396,1540287703248609302),(1397,12544348975607361216585),(1398,77078356084380282143899702),(1399,109957673000977),(1400,1148557009711120606),(1401,26296165952668867930267652),(1402,1711436586065559597),(1403,1720444884026613847),(1404,188022595969049),(1405,153937466564616),(1406,193520556818509),(1407,240187571441019956135555612716),(1408,128104446869604),(1409,9371972915174934093956),(1410,688152),(1411,307037240588872628475169177628),(1412,3468379745757912342553),(1413,12101501009351378804804),(1414,8560118009301034123397),(1415,1153060608667254963),(1416,7822122094977765023765),(1417,71939646596761015184359593),(1418,8560329705974398263431),(1419,1783478785128718412),(1420,855784546058444950),(1421,8449433044008532385925),(1422,77078245480485829779841196),(1423,32989040230422),(1424,27203967239142594794635270),(1425,572010484828921881),(1426,1071983720276615337),(1427,963883583378350217),(1428,11437445230550093045801),(1429,10330559516384411435016),(1430,13208364209365737611315),(1431,1616848897383784521),(1432,103367843486942513972305945),(1433,954875284611965077),(1434,4685909891719534927894),(1435,1886474566522255916040699057848324),(1436,123708884181126),(1437,423386199433322521),(1439,1112492474403037348),(1440,10920801280799883427865),(1441,7261357683376656168054850616082436),(1442,572008835561480217),(1443,11363649245956354228265),(1444,1261038133911388179),(1445,1387177408666705956),(1446,14093884496543895789647),(1447,1585320401323122775),(1448,15385039467770274029593),(1449,12618144960200965808201),(1450,7261357683376656186071449692422148),(1451,10330568541175852195848),(1452,38386900045993431342825476),(1453,12101519019901463371846),(1454,1585320400853270605),(1455,12617964789823162097671),(1456,1040457421158686884),(1457,222109872152620),(1458,14647097629632178044934),(1459,123625283092460842499850244),(1460,15052948535947314143303),(1461,1387164214124453908),(1462,815235655193903236),(1463,1148541615004565708),(1464,1139511323186667673),(1465,27204041057644087159070738),(1466,74357498236005667501957255),(1467,1387137825308483604),(1468,1783494178157273166),(1469,9335079443514820132892),(1470,6936806939953215527871064696070165),(1471,188022327418887),(1472,13208364209364596613161),(1473,9408979015306290380975),(1474,76473302878739515617616004),(1475,1819488887966720044),(1476,572025877857280020),(1477,1040457421158785193),(1478,1878056576125411401),(1479,1477232909882040388),(1481,77380661434346622783234227),(1482,1540278902792986631),(1483,114859316620739711664037924),(1484,222105442885678),(1485,8264952076524132671509),(1486,1603338098971279396),(1487,5192928284427612446227116366004372),(1489,77380661434362018496241847),(1490,633902378470293669816945049783),(1491,633902378470275643323539177662),(1492,9445872506202152607909),(1493,6678405983748827086872),(1495,8523224525001905586323),(1497,75564874335436931207626906),(1498,1842018978516606982),(1500,12987210459258892771413),(1501,1878057676241018957),(1502,115464222261428487344062511),(1503,102763306736110761081741318),(1504,130304611565733),(1505,628947897455209185316324098214),(1506,1873537581858717704),(1508,1148543814161858729),(1512,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c24c81130db1 0x1d9c3de84710bea 0x4dc3d481b302fe 0x15bc38b85ab0a42) (w 0x2b320f2c2830892 0xbf60da81e100e6 0x4dc0d9817f0f79 0x163c3d485f505fa)) (q (w 0x15a42b7844903ca 0xa1c496828305fe 0x6ce38b85ab0832 0x4e40f081bb0015) (w 0x16ac09b81398a42 0x1fb209bc0eb01c2 0x106c2a2849915e2 0x1bf43f2836315be))) (q (q (w 0xd0420486c5101e 0x1ecc238809a83cb 0x4e405c81e50ece 0x26e07580e10e2e) (w 0x15ec3de817f0fb5 0x4dc04d85630af2 0x26e38b81b30892 0x2ba41c2849b0e7d)) (q (w 0xfc41b187f30fea 0x2c0454387dc826f 0x26e04d87de8273 0x2b34114807303c5) (w 0x2340da85730a26 0x2cda039c3010e32 0xe244a98b8f0022 0x203c4a788990836)))) (q (q (q (w 0x43c08a86f30df6 0xd8c522860709d2 0x1f94046c34109b2 0x6ce0b6812502ff) (w 0x13a20f2c3c30cb5 0x6cc3dc42fd8fde 0x3c026809b0f52 0x14840c180728367)) (q (w 0x175c2a2851280e7 0xe2622487d6860b 0x21c42ebc85b12a5 0xe24394877308e2) (w 0x1cc290858f0b56 0x30c2df465b8832 0x11c413a84a30db2 0x196c3b387b30f7a))) (q (q (w 0x14842c785f500e6 0x106422487a90366 0x1ce007804d0136 0x1bcc37e80c112e5) (w 0x291430384e901aa 0xd043d3876509b2 0x49400781c902fe 0x84c180857b02da)) (q (w 0x1ee4026886d05fe 0x3c026809b00e6 0xc4c0dd830480e7 0x28ea060c7db0016) (w 0x30439489ab0946 0x20cc3f285210b1e 0x10242ad84d70d8a 0x16ac1a08a451122))))) (q (q (q (q (w 0x1d9c13a87b28183 0x79406080c38f7a 0x1f52060c4490f52 0x2914508877104ea) (w 0x3042bc80c30af6 0x3a4070827d0892 0x60c0b680730172 0x3c026809b0312)) (q (w 0x62c39040738fbe 0x149c28c86510137 0x136225804d00e6 0x1fac3ad85931581) (w 0x9243f2892909b2 0x1d6a039c4190506 0x1b1440780c194a2 0x1ee41a083630812))) (q (q (w 0x1cc05c80c38fca 0x30c3d440738f52 0x13400780728187 0xb5c14740738fbe) (w 0x1d6c189810b168a 0x1ee41a080d58fd6 0x7820bfc2830492 0x4b41498057033a)) (q (w 0x1a2c3ad83130216 0xd0420486cf0c72 0x2e43dc8521009a 0x13400787a902fe) (w 0x100c2da417f80e6 0x1a1430a82d71036 0xa0c16d8249051e 0x6ce0858593050e)))) (q (q (q (w 0x12c4ce82290a29 0x67409c827f03ba 0xa3c149890b0492 0x2e45c486150ede) (w 0x42c1898b450366 0x1ed43d287e10eae 0x1cc27c852102fe 0x1d6a025c04d001e)) (q (w 0x1ce14382db07aa 0x30209cc8230eb1 0x18e4407813906c6 0x2e420486cf0d8a) (w 0x1ce3f5834100e6 0x30614382db07a9 0x1ada09cc49910fd 0x10743d586d30b5e))) (q (q (w 0x9242b782590272 0x2e41ea82db04fe 0x1edc26c810b0182 0x17e403987510f76) (w 0x1fb2039c7a90fda 0x1cc060c5211586 0x29544ee828680e7 0x2ba41b186db0d36)) (q (w 0x1d5c561810b1602 0x1cc3da87a50fc6 0x1134026800f0096 0x12e02684190802) (w 0x1ce05c82db0f31 0x15ec026800f0185 0x12c2b482830172 0xcc40fe89ca8187)))))) (q (q (q (q (q (w 0x242c1a180350626 0x206c3b784090b66 0x11f434d868b10b2 0x2ba446486db0da6) (w 0x1d5c3ee85930216 0x1ed43d287e10fc6 0xa0c06180b905b6 0x15a42bc857b167e)) (q (w 0x12e026800f0096 0x2582046c08d0eb1 0x1bcc5bc880f07e2 0x2d1427482fd0962) (w 0x2fc1a080d50abe 0x352061c75b019e 0x13406188910abe 0x42c41740c38682))) (q (q (w 0x13406180c1011a 0x5b400787a90fd6 0x114354404b8096 0x12e02587b8811b) (w 0x1f7a060c83b0db5 0x100420c844d0096 0x32c1d7404b809a 0x17ec0b187e48187)) (q (w 0x4e6026875a81ab 0x2e42968b0f0505 0x216437a840909ca 0x177c369816d08c2) (w 0x4e40858a510c0e 0x17ec06a84d906c6 0x10043d4844d0682 0x12c026800f0832)))) (q (q (q (w 0x20542e9860c8097 0x12c43178369073a 0x208c4d289a908a2 0x3561a3810b1462) (w 0x12e3ef804b0f71 0x29dc353898709e5 0x5fe0c5852709ba 0x13d4279820f1189)) (q (w 0x62c293892d050e 0x13cc01788d88367 0x49c0f0427d89ea 0x18e43808503033a) (w 0x42c52886db0dae 0x1d6c3f283630f52 0x135c3dc80b90316 0x62c29381b304fa))) (q (q (w 0xa0a093c40102fe 0x5fe2b2856904fa 0x227422685fb024d 0x12c293818b02fe) (w 0x13400784190802 0x200a093c4470097 0x2a5c1ec839f06b6 0x228c1b985150452)) (q (w 0x22720bfc0750376 0x21aa0d9c5790bea 0xb5e140828704b2 0x2d7c0974305933a) (w 0x210c0858128875f 0x1fac09c81270fae 0x11462528a3087ab 0x1f543428bbb0739))))) (q (q (q (q (w 0xd40bf828f176a 0x2c25884ad0492 0x1ff443b88390502 0x26c408583130602) (w 0x14a420087a30fa6 0x1ea2272c0b90ba2 0x2a272c4e51646 0xc043fe887702fe)) (q (w 0xec02283bc8a33 0x1db4286847b06d6 0xdf420087d50a32 0x292201dc10b0a52) (w 0x30a1b5c3450766 0x13641b5866b01aa 0xc4c2e885ab0076 0x12c425689a90fa6))) (q (q (w 0x1e8c08583131072 0x30e294817e8077 0xe6432b835d153d 0xf4c19d83e51522) (w 0x1c0437284090992 0x1b4c36b880f10b2 0x29240bd86c281ab 0x2a6c57383471122)) (q (w 0x25bc251846d01aa 0x30c3d389e709b2 0x21dc005803500ea 0x9d43b283010ffa) (w 0x14a40e484010f4a 0x28c425185d10b56 0xd6272803b0946 0xc0443687291139)))) (q (q (q (w 0x16ac05c80cb0eee 0x1f6c22885290366 0x14a40d980350f5a 0x3c093813907aa) (w 0x29e201ac04b009a 0x1a9a01dc4f30696 0x11c442e40c3872e 0x2eac18987550946)) (q (w 0x2c466872505b6 0x3560c5874f0ebe 0x96c392807304fd 0x1e8c3ed800b0216) (w 0x1c9400540738316 0x2c0718764824f 0x2c07187768273 0x4e609c810b1052))) (q (q (w 0x103404280830691 0x424321885902a2 0x21c436c86ef0dce 0x11c43d687430946) (w 0x96c13f82db14b2 0x52423880f5014a 0x49c05c84010272 0x1f422380d500e6)) (q (w 0x26c0d9807500f6 0xd4270818b07aa 0x3c025837d0a52 0x1012007c797009a) (w 0x286c2024035911e 0x3e15e800e8097 0x1364a9884507e1 0x22642ad872f0b61))))))) (q (q (q (q (q (q (w 0x14bc1a28405006a 0x1ce24f812e806b 0x4ba007c00f0f2d 0xd5c46d407b9472) (w 0x1c0439d85dc8107 0x151c20d86d71226 0x254a042c3670962 0x2f243ee409b9132)) (q (w 0x2cb414740a58fd2 0x1b6c36b868b0e02 0x11c44d440d595d2 0xc1c2a280d481eb) (w 0x3562bc8a3d15e2 0x181c36988590e89 0x49e26c834115d2 0x1adc204826709d1))) (q (q (w 0x2efa09cc8590dea 0x12c442c891307e2 0xa3c41c86850d12 0x20020bdc24b0626) (w 0x5fe258835f119e 0x5f435e83171779 0x1b3c30d827116d6 0x10241dc86950e6e)) (q (w 0x42402e812c84cf 0xd045a882670c62 0xd2622387b884cf 0x34420c87cf04d1) (w 0xe660dc809286d7 0x136a1b5c36b0eb9 0x1adc489899b15d2 0x1a2419e84b1095a)))) (q (q (q (w 0xa3c0bd88390d0a 0x5ee18985930496 0x621d9c4b11641 0x221c489869316fe) (w 0x3143428689102a 0x92c2dd86e30622 0x1a6c30d801887ab 0x26042348b208033)) (q (w 0x643678731177e 0x5ec08a810f02fe 0x5ee12582e90626 0x203c31b889906fd) (w 0x2b320bfc6790cfe 0x22b43ad437f8372 0xf962fc84490fda 0xf94007844906d5))) (q (q (w 0x2c2c1ce436b8bf2 0x2a942ca8aa30d5a 0xd41a086c9009a 0x138c53e404d88de) (w 0x221c40d8aa504d6 0xf96125846f05d2 0x3640628b4f0be1 0xa441e7808c88f7)) (q (w 0x130a046c41f083a 0xf3e58b841b155a 0x3e424fc1290fad 0x236125808c8987) (w 0xf2261c36b0985 0xdac2fe44db85d2 0xa8c2f1882089cb 0x1f92274c1b9151e))))) (q (q (q (q (w 0x72429081ad0082 0x1f944948040835b 0xe7432b81ad09d2 0x165435686ff1616) (w 0xd043648aa50ab6 0xa240e4841906fa 0x1ee20d6c46f006a 0x127c0d6850d8896)) (q (w 0x1f5c160800f05d2 0x127e0af8b00835b 0x127c274815f0fb9 0x112c3da415f8582) (w 0x1f5c23781ad02be 0x4a6499812882bf 0x1f5a0d6ca590f49 0x130c272815f0252))) (q (q (w 0xdac3eb412986d6 0x57c4ad800e82bf 0x21a400541298252 0x130e06b8274893f) (w 0x139228cc52109d1 0x4a609484e58cc2 0x14be1a088530fe5 0x250a2b2c4a504d1)) (q (w 0x23722b4c46f01f2 0x13cc00583bf00f2 0xaec2b9825f09ea 0x101c00d848080f3) (w 0x192c42c8aa5066a 0x4442ca85970d36 0x239c37786e7021a 0x12940cf8943109a)))) (q (q (q (w 0x61c03c82a7060e 0x149c2fe891f03ee 0x11bc15b857f05d2 0x57c1b581290ad2) (w 0x6c18a4079801e 0x216440d8aa5080e 0x1b9c086811106ce 0x12940cf8943124a)) (q (w 0x1d7c1be85190eb2 0x100426d8079089a 0xadc17484e10832 0x57c2b4899508de) (w 0x1e6007836b0252 0x72422583d50f65 0x57e00782e909c2 0x1d54136810b02fd))) (q (q (w 0x1e8c125815f1736 0x4a4270836b04ca 0x4a603c800f05d2 0x294a0afc4db0f59) (w 0x2dcc552417f87fe 0x2494373810d0b2a 0x12940cf894311ce 0x112c23782e90f3a)) (q (w 0x1d3a0fbc65d001e 0x11bc4ca81f714b2 0x139400780790252 0x4a61888ab080f3) (w 0x2a4420241f7894a 0xa3444f866f1642 0x216439d82e505ba 0x1b4c48980190d16)))))) (q (q (q (q (q (w 0x21408781150db6 0x7241898b3511e2 0x661b1800f0496 0x1b2c407853f026d) (w 0x147454541378d8a 0x11e42348874851b 0xcd619d89e2862b 0x244c5be8b7f177d)) (q (w 0x1a2425984af10b2 0xc444158ab10d0a 0xf3a1b5c2e90b76 0x45430189610d46) (w 0x1b4c373847b011a 0x3141f280350d0a 0xba4237895d01b2 0x2362bf837e806b))) (q (q (w 0xdfe33f86371341 0xf3e0688b51102d 0x2941eaca6b15d1 0xadc08280d1079e) (w 0xd1c1278b66814b 0xee4407839d04da 0x11e423484b3110e 0x26a441386310c5e)) (q (w 0x1ed43db81050256 0x3c06882e9014a 0xd1e2938ad2814b 0x1b8a1f2c4490eb5) (w 0x99a23cc837122a 0x3443f687df0b26 0x292133c00f05d2 0x111c1a381630ba2)))) (q (q (q (w 0xd1c1338079056e 0x111c3dc83e500f2 0x3442dd87a8814b 0xf94052800f05d2) (w 0x99e15b8162814b 0x1faa23dc3111031 0x12944dc40a5814a 0x1ee43f287d708de)) (q (w 0x1d6a240c07904ce 0xd1c3ef84810896 0x1132240c0a500f2 0x49420c840106fa) (w 0x12ce2948ad2895f 0x265403c84af0f66 0x12060528481001e 0x3c3d9836b0f45))) (q (q (w 0xba4026895c86d7 0x13600787a908de 0xdac02680350f39 0xd43a7404d801e) (w 0x1341be844b0eaa 0x5ec3ed4035801e 0x112c2c787b30af2 0x1d543d185270582)) (q (w 0x163a026c1c90fa6 0x1e9416085790a4e 0x11bc52c874f02be 0xd40078079009a) (w 0x1361608162806b 0x26543d1837f1019 0x3c174803501a2 0xd63f58481014a))))) (q (q (q (q (w 0x78a03cc5210fc9 0x2960dc86f10726 0x28ca0afc36915c9 0x59c2ed83cd0446) (w 0x1b6c489864b0e76 0x10c44a1841d0756 0x5ee18c89d70946 0x44c2528aaf0dc5)) (q (w 0x1b1427e8a5686d7 0x10c20285db035e 0x14dc0c8833086ff 0x79c10a869b0dea) (w 0x6bc42f873d0e6e 0xdfc2368a91010a 0xd42d581c9124e 0x194c551870d0626))) (q (q (w 0x36441481150c06 0xf420c8c00f018a 0x1cf420288f108da 0x1a2434588591226) (w 0x1ccc4ec43318d0a 0xc4c1988191113e 0x3c41481151546 0x6bc48a88f08323)) (q (w 0xe74021808507a2 0x1072021c00f0392 0x13f40d740858e22 0x203c41988f10bb6) (w 0x1a2c30189270ca6 0x223436786c502fa 0x43c08a83130812 0x2e5409641af9052)))) (q (q (q (w 0x4b608486310da6 0xcc60d5836911c9 0x5ee01e82e502f5 0x50c349864502c9) (w 0x100c4eb804286d3 0x2a8c1898191068a 0x31406c860b0caa 0xc245c34043801e)) (q (w 0xd161b184788323 0x14ec2438321174d 0x9a21bfc8630b96 0x34451843cd896a) (w 0x10c6085847a87a3 0x11e601a85fb0fad 0xd423c85f50c25 0x3c0bd84788903))) (q (q (w 0xb9445a85dc890f 0xc644e48a1715fa 0x1c04372873b007a 0x12be36b880f1226) (w 0x1f9422589290836 0x1d6c3d482c10732 0x11e401a85f50832 0x121c07c800f0902)) (q (w 0x7dc01a85ab0e52 0x120459d8479001e 0xe243ad4399801e 0x120600780d108f3) (w 0x121e03c8ad30f4d 0x121c1b184af0fe5 0x23b2257c2c102c6 0x20a408a80430032)))))))) (q (q (q (q (q (q (q (w 0xb040b184af0512 0x120425a800f0732 0x143400780d10eb6 0x10e00780d10eb6) (w 0x11e21a3c3470fbd 0x121a240c043079a 0x1ea413383470a5e 0x120425180430732)) (q (w 0x128c1a081ae890f 0x1f94026875a835f 0x121c1e881af0032 0x10c1cc800f0392) (w 0x1d6a00cc4810946 0x12cc3d440438a1a 0x6600c83990f72 0x6400781f70901))) (q (q (w 0x216437a804a8033 0x2ba409386d30b22 0x12a093c4d90682 0x216437a81390b22) (w 0x1e456987a88097 0x1bfc32a80408273 0x12c07f81090c16 0xd0426c812702fa)) (q (w 0x1061b180d1148a 0x72402083470f51 0xd41cc813908f2 0x1e45694041801e) (w 0x1d3c02687a680f3 0x494226404d80f2 0xdf420c8401009a 0x12943f9404d897e)))) (q (q (q (w 0xd0426c804b0da6 0x1043d4804d068e 0x1061cc8035001e 0x11845d2404d8086) (w 0x41413489a90932 0x2b4c29487bd0b3a 0x111c3ce40798afe 0x1e603c81278f46)) (q (w 0x196209cc9010b95 0x1e20becaf10aaa 0x10402680d10aca 0x641cc8035001e) (w 0x1f6c224875e8083 0x2e6c2fb874c809b 0x11240b187d480f3 0x126409441af8582))) (q (q (w 0x9945cd80791706 0x2e0c2418aa88253 0x16741a3c9c515a2 0x172c16d85ba87a3) (w 0x4a43aa83d1099a 0x1342ce81af0eb2 0xd14420404d9422 0xd41b5824b009a)) (q (w 0x10412580190732 0x3c0208431001e 0x13641a0804a8033 0x10608a8330806b) (w 0x12e0ba83411115 0x17b4026c3e11389 0x13b443941298b3a 0x19620d7c28714da))))) (q (q (q (q (w 0x3a424a83a308ae 0xafc1e185cb035e 0x2e02198c51b0b3a 0x27142a28499165e) (w 0xd161b1859d0bda 0x22421b5cacb065d 0x1de2025c04b0abe 0x12a1e8c35d033a)) (q (w 0x2ba2025c1750682 0x147c22640c18182 0x10c61a08a4887c3 0x115e3a5844b0ef9) (w 0x12062788b8509e9 0x121e1a6819309e9 0x2d82257c5510a25 0x17321a6c34d031a))) (q (q (w 0x19ec13844b38a82 0x7d44c184ae89cb 0xd2c47b44af8b02 0x8f62c4823c89fb) (w 0x1a04468822306d1 0xc516866d0c7a 0xb744eb81110c16 0xc6401e817b05ca)) (q (w 0x31406c84c30946 0x1ef422387da8007 0xda61e687568447 0x1132273c6f909cd) (w 0x14362bf858f0572 0x157c127824d16a9 0x22d22aac26d049b 0x15a62ec85d5061a)))) (q (q (q (w 0x156c2cd88b515b9 0x1c0439d8b770ad2 0x244c23684630c36 0x1fcc4b286db0dae) (w 0x5d4167455b86c6 0xbf42af826a859f 0x18343678a910c36 0x1ab4585805f15b2)) (q (w 0x3640ba83410d72 0x106a17ec04b018a 0x203c0968b5716b2 0x1b3c36288590c72) (w 0x106c08483b2825b 0x9b41278b73083e 0x18c43178887101e 0xb3a127c46b0262))) (q (q (w 0x16dc2e5852d08c2 0x118c51942cf8b3a 0x128c4b28b7708da 0x9b42ae8b4c8767) (w 0x344021426d8766 0x1f5c2b280428767 0x154419343b38766 0xece1a483b288d7)) (q (w 0x1f5a2abc5570c65 0x168438d40038006 0xdfe2ce837e8abb 0x124629c84910b8d) (w 0xc22cbc67716c5 0x21022cdc5c70ad6 0xecc3cb45af879a 0x14340fb87a88767)))))) (q (q (q (q (q (w 0xdf420c84010a36 0x1552286c4bf03ef 0x11841a185cb05b6 0x1c045bb84070812) (w 0x1b4c36b861b10b2 0x1f941b187f30db6 0x1f7c3f6859d0a1a 0x1b40e845558096)) (q (w 0x16ce002836a83a3 0x1f7c16782db05f9 0x2ca2167c7ed0a1a 0x2c8217ec345060e) (w 0x15142278505034e 0xc8c19383e7174e 0xdfc4808303098a 0x273420182fd0f52))) (q (q (w 0x14fc38086e50fbe 0x203c3458859006a 0x1fcc36d86d30dae 0x15e416787e506c6) (w 0x12fc20c87ed0ee6 0x12942aa80c501ae 0x9a43ad41a78f0e 0x1a8217ec449059f)) (q (w 0x12641a3437f8892 0x1f5c2ce837f05fa 0xbf62bd81a70fda 0x24042e5855d0b9d) (w 0x112424c82ce868f 0x1c416d85bb15da 0x16743eb87df0916 0xd0c12642cf8096)))) (q (q (q (w 0xee43808b7714c2 0x1b6c36986d70c36 0xe8c24a8aa8849b 0x28f432c8233073e) (w 0x93420d849915e2 0x10043b687d506c6 0x1d6a1bfc5790b3a 0x1b3c22486391342)) (q (w 0x8cc5548461080e 0x106c24c8af1147a 0x1f943b98363049a 0x155a126c5790b3a) (w 0x9341bf44038252 0x4a45b7424d859e 0x1e32167c579147a 0xb3c18383211562))) (q (q (w 0x1b4c01a87950922 0x167403883030fe6 0xd424c817c806b 0x15e42ce80790eb2) (w 0x1f5c22487d701a2 0x11243b64035849a 0x93406b80350e9a 0x1e1c0d382fd0fda)) (q (w 0x1c602587de806b 0x164443e407983ee 0x2ddc109856904da 0x118c30d873b068e) (w 0x1b6c489846108da 0x1f941b187f312ca 0x1dcc02587df0946 0xd43eb84c300f2))))) (q (q (q (q (w 0x5f6025836880f3 0xdec00283570901 0x166c3bc85530a72 0xd1c0f781bd1172) (w 0x146c26e898d0586 0xdf420c840102fa 0x112403c848b006a 0x1b41f4417d80f2)) (q (w 0xee41278406834f 0x1b4098863110b2 0x7de3b9875b05ce 0x93629d8ba912a9) (w 0x5f40fbc44903ed 0x24c20bec079006a 0x1afc23f8679095a 0x4b45cc86df080e))) (q (q (w 0xcf41a1860b12c2 0x304453810901fe 0xd1c1b1806d0426 0x1c42d587e50eb6) (w 0x112425f848b0292 0xd403c817d03ee 0xd601a800300e3 0xd422486a100e1)) (q (w 0xd0c00e40358f0e 0x182c044806502e6 0x19b423688330c4e 0x279c11f82370bb6) (w 0x44408682e505ba 0xf40bd86810632 0x130c25181c50a8a 0x763eb804b0fbe)))) (q (q (q (w 0x128c00e855b0fc9 0x26b42fd80030fae 0xecc3cb8787006a 0x7624583468007) (w 0xffa01ac5511171 0xb64025c0b508ba 0x2c6a032c25d121a 0xad415d407184ae)) (q (w 0x1f603e836e80f3 0x2c72044c1fd1405 0x161c0f440c18b0a 0x44615b8518821b) (w 0x292096c2571725 0x40c23d40a58a46 0x5ee180887682e7 0x105c277820d14e1))) (q (q (w 0xa042b785cd0aea 0xc040788287091e 0x7a65328abe82fb 0x2c0f783291345) (w 0x248401685c91482 0x7de159830102f6 0x7dc005886913d1 0xacc2bd892102f6)) (q (w 0x17243f641f784ae 0x146c394835483fb 0x93e00185ab03fa 0x26a2136c4611351) (w 0x11843d480430216 0xaee2fa859d1106 0x1f5c3b9810b01e9 0xaec3d4804301eb))))))) (q (q (q (q (q (q (w 0x8340f242bb8692 0xb0e18087170b6e 0x11844e28b831551 0x42c58489a90932) (w 0xaec3f642cf8b3a 0x96422c83a48577 0xbfc0fa83c30b96 0x15442fa859d0af6)) (q (w 0x2aa216cc8f30a9e 0x1b4570426d84da 0xd0403689bc85fb 0x220c23087df0eb6) (w 0x1ea407a875a8607 0x1d6c167877281eb 0x15ec18180f50f52 0x254207ac5f50b3a))) (q (q (w 0xc0e36282cf901e 0x1ea43eb83410812 0x3d607a84490fbe 0x146c26e8abd05b1) (w 0x1e1c15d87ed01ea 0x16da07ac003049e 0x17244c283210a76 0xacc2fa86d5009e)) (q (w 0x1fb4027c2570afe 0x2962127c0f50006 0x159409342bb88e2 0x2714119826c85b3) (w 0x15e451884990cca 0x9b608585f50b3a 0x118423888830e91 0xca418184068653)))) (q (q (q (w 0x1d3a181c59d0bea 0xc0c42042d985b2 0x93c3f682d904da 0x1a2c4da426d8006) (w 0x1d9a16cc1a50d9e 0xc0e23084711106 0xc0c3db82d9080d 0x20fc22584570f3a)) (q (w 0x17d42ce826d024a 0xc07a824f0fda 0xd14183829484db 0x6941b185f50af2) (w 0xa563f687a90fca 0x128424d83eb0d85 0x14bc09b843103fe 0x4de13184d9148a))) (q (q (w 0xcc418082bb0ec1 0x226c3c081370f06 0x26943a582bf0892 0xa543c2877b06c6) (w 0x93c3f685f504da 0xc20085ab01ea 0x4de1f0835481eb 0x2dc40ffc2750ee5)) (q (w 0xc2d785650eb6 0x44c414424f81ea 0x7fe0ff87d684db 0x3d4127808b0f51) (w 0x11345b881fe849f 0x1ea41be84190802 0x7fc1e683e483ff 0xc07a824f0116))))) (q (q (q (q (w 0x1a409840f58032 0x7fe273867c80d3 0x9fc431802d1781 0x95c15886d5130a) (w 0x2e444b896c849f 0x128c23886d884eb 0x225c13a875f0e92 0x225c07c89b10172)) (q (w 0x2e42bf82b3126a 0x114c2af88e484eb 0x20a43f642958216 0x1d7a15dc7a90216) (w 0xaec3a782d98116 0x19e03380728577 0x1ce3ed808b0f45 0x9d403982750575))) (q (q (w 0x112c13ac0f50006 0x203c3728bb88577 0x106413087ed083a 0x15fc49a80f916e2) (w 0x1f4a181c2b90172 0x1c425a83190c8e 0x1ecc3ed876d0016 0x3e408b81190606)) (q (w 0x2e40018b71126a 0xae42bf82bb01ea 0x24cc41c427584ea 0x1fb43d484a30626) (w 0x1d6a039c27500e6 0x7dc027427592da 0x4dc02741f78f52 0x7dc32f404f8bea)))) (q (q (q (w 0x296209bc00301ea 0x17d42ce888308c2 0x25b41948a5883ef 0x1064027813703ee) (w 0xc2ce80f50802 0xb2027c0730bea 0x834143402d85f2 0x4de17f81f510c6)) (q (w 0x11c40b58ab90989 0x3409180db027a 0xa4c4d981990346 0x1a2c37282830d82) (w 0x1b6c407824904a6 0x89c118841d010a 0x17b424c8933060e 0x4dc0f785511102))) (q (q (w 0xb4161852b0f52 0x9942ce8419049e 0x17d42bc858f024a 0x3615f844b0172) (w 0xb62fa85791101 0x1ee449988130fc9 0x261401684990f52 0x340d7851b05f2)) (q (w 0x13c15f858f0896 0x15e400180f50172 0x363c380730bea 0x137428d854f11e5) (w 0x3600687d6809f 0x24d44a587890331 0x15fc15982571316 0xc07a80b90832)))))) (q (q (q (q (q (w 0x1684106814680e7 0xc0456a85cf142a 0x2162fd848b114a 0xc04280730cbd) (w 0x1ce07a80b9001a 0x267a06dc8c70ea1 0x36c25a811312da 0x2142248313088e)) (q (w 0x11240398bd10172 0x3407a80b9010a 0x18b414040738006 0x9d445283010ade) (w 0x154c46140858172 0xa5206dc08b074a 0x29a4089c1a506c6 0x16ac06d808b0446))) (q (q (w 0x15ac56a8149097e 0x36e2fd88a50ac6 0xb6406d808b0f15 0x173c29c84ed003a) (w 0x17ec2458301142a 0x740458bd0803b 0x3407a80b9010a 0x3422480730006)) (q (w 0x1ce24c8664803b 0x1d6c2ce88a512d9 0x3d4001801d0892 0xe0c1d74003801a) (w 0x363498697101e 0xb5a001c0190005 0x27bc0fa401985fe 0x974257401d85fe)))) (q (q (q (w 0x6e41908a9d0ae6 0x36e11982aa810b 0x9bc1c682dd0111 0x1bd429f86ef04e2) (w 0x18d431c8237110e 0x5d409889770c62 0xc3e1408980da 0x209a091c44101eb)) (q (w 0x2243dc413781fe 0x1e5c3c385ab0fbe 0x111c3e040898246 0x51e21f87d6827b) (w 0x224001816b8f86 0xf9c2cb40898eb6 0x2bdc0e885db15fa 0x1bbc31788330946))) (q (q (w 0x66603681310c72 0x69c162823710e9 0x1dcc16d81f508ce 0x11841a385cb049a) (w 0x7442638afd07ce 0x1fb42ce8035094a 0x1bbc5bb81990e52 0x4c43188639110e)) (q (w 0x16ac3dc87a900da 0x7142a2851b09ba 0x224001816b0246 0x2263ad87970f0e) (w 0x20b2091c4410279 0x24a09ec59d0e3a 0x5ae0dc82b70222 0x148404680510de1))))) (q (q (q (q (w 0x2c34106819a811b 0x128c20e419983ba 0x69e11381f48347 0x8142b98a9d0592) (w 0x5ac22081dd011a 0x6be0dc8521056e 0xcdc53382350331 0x18dc17386990eda)) (q (w 0x66c0d7812b146a 0xa9418387890d62 0x3e42b5857309ba 0x226c2208093011a) (w 0x159429082b704ce 0x6e42c4841901ea 0x24e3d487970112 0x1e7a0ccc5fb04cd))) (q (q (w 0xc0498199087e 0x36c59240898112 0xb7c175866c8127 0x666407862a81b7) (w 0x1b8a044c0890eb5 0x92c4d0862f102a 0x18bc40a8978835f 0x2260d7808883ef)) (q (w 0x22c20d7c4a3154d 0x2243cb42238622 0x48e09187b28113 0x4e2044c0890eb5) (w 0xd3c1d24139891e 0x1741b288048463 0x227c18b80d2849b 0x128c1f38a2315ee)))) (q (q (q (w 0x936084824c81a7 0x29d434489130c55 0x5ac569424f8216 0x4140cc416b8a42) (w 0x2a2c3c48b028333 0x15cc26e8057153a 0x5ac220808d025e 0x174420c82b70372)) (q (w 0x1ea40b580f90a42 0x245a0ccc1990c5e 0x6643e1426f8946 0x203c0d141998006) (w 0xe3406984c88347 0x34e251894f0dd6 0x1ee2155c1050345 0x4bc4c882bb8882))) (q (q (w 0x66408282ab0c5e 0x66612780f5028e 0x2192127cb750015 0xc3451642ab938e) (w 0x1e5a15fc3390666 0x11ac09c41998332 0xb0e2ce848f027a 0x1dca0ccc1990fd9)) (q (w 0xb0e2fa80c90586 0x12f2111c2230f45 0x4e2162c39f0742 0x16742fa81c50aa2) (w 0x220411182c50e3e 0x123c2e582db05f6 0x16742fa82c30ee6 0x32420c843f0332))))))))) (q (q (q (q (q (q (q (q (w 0x22607a857b0112 0x284a07ac75b0f2e 0x66657e84c90d1e 0x2eba111c2c51101) (w 0x1c8a161c2b5022e 0x15d415242c58d62 0xfac5ad42d98ace 0xbee1fa857685bf)) (q (w 0x2a612980a914e5 0x2ad2129c0c904d1 0xa94153819d01f2 0xca627281308607) (w 0x352173c2e70192 0x2bea06ac8130932 0x69414a433180da 0x3240fb812a852b))) (q (q (w 0x5d417341f78216 0x153c0398aa685cf 0x35409787d50c5e 0x1e4c2e487a30216) (w 0x1f4c3c0806d05ce 0xa3c24c893880e7 0xd8c2bb8249025a 0x58c20787d509be)) (q (w 0x42c0fb8793057a 0x4a418380730b3a 0x1214247876d0af2 0x203c1ae8a5080e7) (w 0x4bc0ce862f0a2a 0xe7206ac10b077a 0x29a094c3eb07ce 0x11d426540a781b6)))) (q (q (q (w 0x8dc19b412d87d6 0x29e053830f02c7 0x58a0fbc6e51509 0x18424b4163862e) (w 0xbac11d833880c3 0xbae18f85da85cf 0x25cc333821f0e1d 0x2f4306431f95be)) (q (w 0xe042104343819a 0xd160968b170992 0xfcc1dd83b709e1 0xda6221875a868f) (w 0xdbe1b18adb1685 0x78a1bfc81f15f5 0xdba0efc1df04f2 0x1b941b7c80f0dfa))) (q (q (w 0x2354264805d00c6 0x201c3ad438d86c6 0x1f5c22287e50f0e 0x1d6a1d7c43f0f72) (w 0xf9c51943b3888a 0xc361868874876f 0x18ba155c1050555 0x28ca0d1c12f0346)) (q (w 0x20cc0b186010b32 0xcfc1af83b98d36 0x234c46a86ef0dca 0x1b9219fc4a30992) (w 0xcca1dcc6ef0772 0xeda1ddc16301b6 0x4b4264868f046e 0x238437581d502e2))))) (q (q (q (q (w 0x1a4c34b86991066 0x19dc5b183ba82e3 0xf9c1f583b90d1e 0xb9c19fc4a3067e) (w 0x20cc0bb80d2876f 0x1a4c34c8171101e 0xedc069c06d0946 0x3fc08587a50eca)) (q (w 0xb3c317417180da 0x5de036810b025e 0x3d43ad81fd0f52 0x172c17c822283fb) (w 0x7f43c342238e3e 0x88e2ce822283fb 0x7f61d781fd0f71 0x172411180730f45))) (q (q (w 0x7f409187550fb6 0x15ec001841901ea 0x68a039c445075e 0x1ee43ad806d02e2) (w 0x1d6c03682aa8247 0x111425187870f72 0x1aea039c7d700e6 0x268c15281bd10f6)) (q (w 0x3d42bd82b304ae 0x7f609187ec82e3 0x88e3c583130ef5 0x88a155c58d02f9) (w 0x13e4183817103fa 0x42c0d14171875e 0x26440fe878b0ef6 0x48c3de41fd8eb6)))) (q (q (q (w 0xcfa091c1fd0efa 0x3fc3ef877301a6 0x1b430b81a30476 0x1ee43c387290eb6) (w 0x5c409182570566 0x13e42d580f50556 0x11142fa83af0af6 0x1ce21f80730fae)) (q (w 0x148415b81110c75 0xa8c2f1898c81a7 0x5d451f41119042 0x5c6079893c8247) (w 0x16dc1e184ed1385 0x68e1aa89851182 0x21a0fec3190bb5 0x14c0e14223876a))) (q (q (w 0x752029c5130a22 0x5d40368763042a 0x2c3403f81e28387 0xcfe1a08a0e83ab) (w 0x82e279820b0061 0x33c09880150819 0x1b9c42c86ef0c72 0x4bc008812a802b)) (q (w 0x1fdc32489b48023 0x37401bc0370072 0x2a4008812f033e 0xb3c518862f0dca) (w 0x14421d7c10b094a 0xed62bd84dd0a36 0x13d211cc23907dd 0x8cc11e43b78a36)))))) (q (q (q (q (q (w 0xee60f781bd0d22 0xeee252847710b9 0x4bc317880f15d1 0xf360568120877b) (w 0xf8615b85211515 0x7321f4c02511b9 0xad40dc81e100f2 0x3241ea40798586)) (q (w 0xf5623e89a8839b 0x1e5a1f9c94b0f2d 0x43bf43f58d1a 0x106e25d89ea881b) (w 0x100e2bc85f50805 0x2d92218c3090665 0xc6c5134443818a 0x113e06882628637))) (q (q (w 0x16d2229c90514a1 0x33c305445788d2 0x8bc2ac4459817e 0x2caa117c5170a22) (w 0x149446d445d80da 0x1194250887488d3 0x65c131446b88e6 0x168c17d42fd85fa)) (q (w 0x28b40c8833685f7 0x136411086a488eb 0x114e229880c8443 0x186c23dc81b172d) (w 0x2d1a23fc6ef0dce 0x1206443881b1176 0x11aa23dc88708f5 0x132c26482170612)))) (q (q (q (w 0xdba235c3390666 0x17f21b7c06300ba 0xd7c402448b8032 0x11cc26544978942) (w 0xba419444ad87d6 0x12841f388ae8653 0x1b42ff8762895f 0x2b40588154896b)) (q (w 0x42402c82408163 0x19b4308860b0ce6 0x16619c8333042e 0xed2084c4dd076d) (w 0x51626e8a11028a 0x19dc43a8a2d140d 0x132c4e483eb07ce 0x1a643778a0b149e))) (q (q (w 0x18c431b86391036 0x2bd429a415588de 0x266c57585950b62 0x1c2423783eb07ce) (w 0xcda1dac81b10b2 0x1bbc34d8a4f0616 0x282c51683b50996 0x4a2185c46f1036)) (q (w 0xc2c37384cb1392 0x27dc080860b0c1a 0x55445e89e5141a 0x4144a1412988de) (w 0x58c515866c82ab 0xed625189f48617 0xede39686f7067d 0x7da145c28b125d))))) (q (q (q (q (w 0x1bac37d41f7954e 0xfb447e80688977 0xee4459823c80d3 0x1c0c28143b9885e) (w 0xefc1f443ed89b2 0xfa60c684f309ea 0x1ffa25ec46f13cd 0x1744b044c392be)) (q (w 0x80c04244c580c6 0x7f625581fc89cb 0x5520ebc33d03ad 0x168c2f5415588de) (w 0x2aa411988d689cf 0x12a2276c59d0bde 0x13144cd44a987ce 0x10b42f944ef8176))) (q (q (w 0x8cc2ac44298852 0xac1e08356885b 0xb2410281a68057 0x148455d898a834f) (w 0x140e0c481b9055e 0x1e443a980c90ed5 0x3ec08089608193 0x16241b98b7481f7)) (q (w 0xc8421685128a0b 0x162403282810536 0xa74307450d84ae 0xab214ec2570502) (w 0x16240de88b90466 0xf74164850c8a33 0x13742c486ed055a 0xfdc2b681f104ae)))) (q (q (q (w 0x143605980af07f6 0x95c164829b0501 0xbe413c89688a47 0x7c426e80651292) (w 0x2cc1fd83f70ada 0x148c286851280cb 0x13742c480af00ca 0x22fc5e186ec80cb)) (q (w 0x137412b80650aee 0xfde0f881f30b12 0x2b44a4827b12d1 0xb3416983f7053a) (w 0x1942bb81590b42 0x95c26e858903e2 0xe8c52d85a880cb 0x168c1c7822e82b3))) (q (q (w 0x9f42bb8159074a 0x83c14280e5015e 0x2af427a84f3077e 0x16240de81f5031e) (w 0x566032825709ba 0xab42bb85e90859 0xf7412b80ad015e 0x13740ac85130dda)) (q (w 0x83c142427b8b12 0x167a14ec18f09e6 0xe3c46d42cd89fa 0xb342d483a105a7) (w 0x474059837b0aee 0xa740fa80350a32 0x1bb428983dd04f6 0x1624004806502b2))))))) (q (q (q (q (q (q (w 0x24f2032c25709ba 0x4760c9848704fa 0x162408e849f049d 0x476032825709ba) (w 0x1441bb85190ab1 0x16240e086ed0a26 0x19400584dd04ae 0x146417f828482b3)) (q (w 0x64c243878904fa 0xac412b84dd02b2 0x20d43b3411d823a 0xbe40fa41598f7a) (w 0xd4414e82850a86 0x121c27a84f304fa 0x22e40e0800b0326 0x95c26e85890a26))) (q (q (w 0xbfc5d9424f80ca 0x16742a883210096 0x137455e811d15c6 0xd5a08ec24f04ae) (w 0x13cc0c987a10a0a 0xffc1d0854311b6 0x13742c488bf0aee 0x9ee08e806504ae)) (q (w 0xbc13e85050015 0x13740c7829d09ea 0x1bb2166c06504ae 0x93c26e81c11166) (w 0xb3413d80650016 0x13cc1a8854284f7 0x137413d819309ea 0xdea08ec2cd023a)))) (q (q (q (w 0x1bb4028800b090e 0x4740de85530a32 0x93c032825709ba 0x64c1a9800a823b) (w 0x144c0e0824f8016 0x162408e806509ba 0xd4e0c9800a84f7 0x63c14e841109e9)) (q (w 0x22cc2f483210aee 0x1bb40288519055a 0x95c26e824f0382 0x9ec2c4811d00ca) (w 0x1374032824e823b 0x16241bc8b74849f 0x13cc17c854284f7 0xbc3d08351050a))) (q (q (w 0x13d2017c4dd0016 0xb340fa802f06a6 0x95c2c48517037a 0x47413d824f00ca) (w 0x170c2a1402f89ba 0xa141d283f90aee 0x13d4279827d06a2 0x1624166800b0326)) (q (w 0x9ec127806504ae 0xbc1ba837109ba 0xe8c2ac402f823a 0xdfc3c340658b52) (w 0xbec1d2411d8f9a 0x464195424f8a9e 0x252c3958934850b 0xc3e6429d84ae))))) (q (q (q (q (w 0xbe28d802e859b 0xab62bb85e90559 0x1e5a17cc9e90015 0xbee3e1874d1116) (w 0x1f0c3f580330ee5 0xcec0b682fa8067 0x13c4279820b0596 0x17bc29e84d1099a)) (q (w 0x15bc12e829703ea 0x27c401a82ad0492 0x146c47983ff01ee 0x162421f85f904ce) (w 0xe940e0802f09ba 0x2c17c805106f2 0x42453189d281ef 0x11340b582318462))) (q (q (w 0xdcc1bc802f01ee 0x3de00582f900a2 0xae428d811110d1 0x44602881c10b12) (w 0x3de00582f901ee 0x274a0e0c0f50f99 0x16a214bc3c50782 0x21d217cc8b303e6)) (q (w 0xccc2dc8217075a 0x85e5278a0b0672 0x2bfa0a2c51b0289 0x2bf426384c908ca) (w 0xa3c10e829085f7 0x2fc0678960843b 0x2224204428f96f2 0x42c14f82928657)))) (q (q (q (w 0x88e1008222853f 0x68a0a2c4f90289 0xd7c25741a38bea 0x19e11f806686a7) (w 0xeea11fc3ab160d 0x12940fb437185de 0xdd606583d483ef 0x52a1b7c06d06dd)) (q (w 0xd34005414b8472 0x62c42b423984be 0x24ea1a6c4dd1716 0x219c30c437783de) (w 0x13144e7437f935e 0xe3e2538a43073a 0x2d221d5c3eb16b9 0x18c02e860d176a))) (q (q (w 0x64442e405d939e 0x182c174824b05e2 0x2164202801b15e6 0x1b643738115021e) (w 0x6e237819f13ce 0x20600380090101 0x43e18983cb14dd 0x22fa08ac85315d1)) (q (w 0x209422e41918aa2 0x259a1ddc10515d2 0x113c09186cf0abe 0x8ba091c0d102ea) (w 0xe841ff43c186f6 0x15c45448469000e 0x1404143c58a4a 0x1374117832f073e)))))) (q (q (q (q (q (w 0xf2e31c88bc865f 0x1fe21eac2571151 0xd7c1c543f780da 0xb8412881ea8717) (w 0x36085800c83d7 0xeaa128c4590cd9 0x1741ce43f98dce 0x34c2178aa0880b)) (q (w 0x2352069c5d10512 0xfe2208c3e706be 0xd8435943f99412 0x126c492436187ce) (w 0x14740c38078889f 0x1fc012818088bb 0xa3412182070722 0x2140c3845d03ba))) (q (q (w 0x6e4550851d00a2 0x60623b84ca804b 0xa360fa88bf1219 0x4c409781011769) (w 0x27941ce899b098a 0xe461f384c88203 0x27241d584a90201 0xbbc10b84ca8203)) (q (w 0x1240e3421788ee 0x11761d184e6838f 0x11a62c085a30bdd 0x10564958415050d) (w 0xd62243c4710f89 0x24a254c4170882 0x6e454e8a8f004a 0x24e2d28796804b)))) (q (q (q (w 0x1172257cb6d0d3d 0x1934588445d8972 0x11c15144b98f2e 0x11dc3b440498092) (w 0xd3c2a144c988de 0x146c26e810909e6 0x64c01844cb832a 0x236c2a1835709e6)) (q (w 0x7bc0df837b073e 0x137402985130a22 0x2e2c061834c80a7 0x742061c51b09ba) (w 0x58c185887507ce 0x64c16e880a8327 0x1bbc5bb83ab13c2 0x18dc31c88870d32))) (q (q (w 0x1b406881310c62 0x58c5cc82be8327 0x111426d875e837f 0x9ec3e641d18f2e) (w 0x1f0a15fc51b09ba 0x17f44f8434d932a 0xecc22682b90222 0x17f2088c4bf13d2)) (q (w 0x45c4f882a70bc6 0x26ac25f857b0572 0x45e12f851b09ba 0x8c62d1804f0461) (w 0x45c226861d03a2 0xbc2bd81110016 0x5aa088c4dd097e 0x4443f5408d811a))))) (q (q (q (q (w 0x192088c4dd011a 0x13742bd861d0462 0xbc26581f103de 0x27a430282be822f) (w 0x49422681170016 0x26ac25f808d0222 0x294a088c51b09ba 0x2c6208bc5a307fa)) (q (w 0xc8414681950166 0xd2c4e981090a7a 0x13c01a8117074a 0x97c017851b09ba) (w 0x45e2a180308167 0x574264891114f9 0x7462968211041e 0x574264847f098d))) (q (q (w 0x13cc105816d0412 0x124c130811703a2 0x2d41e280af0696 0x1fac174851b09ba) (w 0x12fc2fe82670882 0x45a05ac02f0f2e 0xbe40f8822f073e 0x15ec05a85770b52)) (q (w 0x146c26e89ab005e 0x12fc2fe826704be 0xe84169822e816b 0x2c05980b50746) (w 0x13742bd81110a0a 0x9c21940b38a36 0xe7c2ac82ad0bce 0xfec28c85770106)))) (q (q (q (w 0x9ec4ff800b04be 0x15ec059843b086a 0x9e28d84dd1356 0x108c153858d0bdd) (w 0x22fc1908575084e 0x13742bd8035051a 0xd343f540b38a36 0x10f421a80b58eb6)) (q (w 0x8b2088c02f0f2e 0xba4035894d039e 0x5b43f587870e8e 0xbc3cb8109031a) (w 0xa341ff8445033a 0xd444e9853d045e 0xe7c1bd8517037a 0x137428d857b000a))) (q (q (w 0x9c00381110742 0x73c481809e839f 0xdec28b81bd048a 0x4240c680230222) (w 0xe7c14b8351068e 0x12fc28d84dd0af6 0x29f2011c027000a 0x1fac3e1846f0a1e)) (q (w 0xcec3d084f30a5a 0x1e5c01188db11d6 0x1c28d84dd005e 0x2d2011c027000a) (w 0x1e5c011844b0882 0x34c1dc4023805e 0xadc0dc8aa1011a 0x16da013c51b09ba)))))))) (q (q (q (q (q (q (w 0x2cc4aa853b0412 0x1e1a04fc51b09ba 0x1e5c01387b90326 0x27c3f6843b005e) (w 0x3d43e6875b0f86 0x27e3d48023005e 0x10f4059c2cd0f85 0x27e3d48023013e)) (q (w 0x10d401781c10045 0x8e3d4809f088a 0x1ae3a0806b1331 0x6541cf80050781) (w 0x274c08488db041a 0x27e28d84dd0af6 0xca2069c0230b4d 0xdfa088c7970972))) (q (q (w 0xbc3cb819385d2 0xf7459c4145828a 0x134c1658032832b 0x92414c89f109aa) (w 0x1c03283ff14a6 0x45c0418b3303e2 0x8bc0de839f0746 0x146c26e857b0a2e)) (q (w 0xbc04f802b0f2e 0x45a015c447087e 0x22cc0f78031077e 0x1374223809f0056) (w 0x5143eb802f0a36 0xe8407b402b8fd6 0x65400480050106 0x146c26e88f3009e)))) (q (q (q (w 0x11a2018c447087e 0xba41954033896e 0x5b43cb87c30d42 0x14f427884f30676) (w 0x17e421f85ef117e 0x1f0c073874880cb 0x27c0358110813f 0x55c1df84f302da)) (q (w 0x2040578a89013a 0x24402583ff000e 0x13342f384d10aee 0xe9414b8065099e) (w 0x27a414c829b0066 0x2b0c2fc80310a2e 0xd43eb843f088e 0x15ec015804f11e6))) (q (q (w 0x1fac069851b09ba 0x1ea401787970046 0x8c1c480d30f9a 0x1f0c00187c8800f) (w 0x1c0e08449088a 0x1ea4011802f01a6 0x942828238800f 0x1ea400382b7004e)) (q (w 0xf82003c4dd0a36 0xf741c98a9709ca 0x15ec3788513014a 0x8e0dc82b70a42) (w 0x962b986b11409 0x91c3c4835b00f9 0x178c2ac839f004a 0x962b986d1140a))))) (q (q (q (q (w 0x1ac4013c48b0335 0x774451800b015a 0x1b442f18025161a 0x112c2bd84410372) (w 0x10ec0b58ad3088e 0x14840118573140a 0x2140134025856e 0x78c0568203044e)) (q (w 0xe4c3c4800b07c2 0x2814012889506e6 0x10ec0b580230ae6 0x1484569844b088e) (w 0x232011c1b9056e 0x962b986f1085e 0x15ec27485e3054a 0x148456981b9056e))) (q (q (w 0xa9401282a2804f 0x14840dc82b70af6 0x2e6c1a089ba804b 0x2dec3aa87c10f66) (w 0x34430f402b88c2 0x1a043e3403181f2 0x524015875b0062 0x17f42a085cd092a)) (q (w 0x1e5c11a81a70d62 0x10e44ff8503161a 0x2b4c0dc843d086a 0xe8c1cf8545060e) (w 0x2a3c07c856b085a 0x8cc45986f10ae6 0x1c0118027004a 0x17f2015c2b70a42)))) (q (q (q (w 0x80c25940318382 0xc400c827f0826 0x1f8a00cc44d0bfa 0x1ef2018c7cb115a) (w 0xc451f87b1115a 0xcc1cc87528067 0xb5c13f80b902da 0x1fac21f84d70f86)) (q (w 0xac0d380190bf6 0x22cc378856b0ae6 0x9c119842d073e 0x8c56982b7004a) (w 0x98a019c521000e 0x2c43a681590d8e 0xf8402380950016 0x1e2416286b10336))) (q (q (w 0x940d38235060e 0x1fac3cb82e909aa 0x14840118ad30bf6 0x1f0c15b8573151e) (w 0x1d5a01ac7cd087e 0x17ec3f580350062 0xcc018c52115a6 0x2b4c15b81a70032)) (q (w 0x15cc2b5842d073e 0x9411988b30de2 0x14840038023004e 0xb2416b40198056) (w 0x2b435881f50336 0x7740f180470016 0x2a3c0dc8019161a 0x8cc45986f10ae6)))))) (q (q (q (q (q (w 0x1c0118027004a 0x1da00cc2b70a42 0x78c00582c50052 0xb0c09981350232) (w 0x15cc547801900f2 0x22cc1ec83e30de2 0xadc0138233085a 0x8c01285210372)) (q (w 0x2741624019800e 0x4d424f81e30052 0x6e403c82c30266 0x1d4c064861e804f) (w 0xc1c01885fd01ea 0x8c5698235004a 0x26404a80b10a42 0x2b4549819b07c2))) (q (q (w 0x1e2409082c50d62 0x8c01281a701f2 0xdec1eb83df004e 0x8c0128051085e) (w 0xa62bd8521056e 0x12a43e683990f85 0x7e00f80a102a6 0x13540b4817b0bf9)) (q (w 0x1ac40cd8281003e 0x7740ea800b015a 0x15ec0138029161a 0x9456981b9056e) (w 0xf7c1eb839f0ae2 0x8c290842f06f6 0x90c03f401f80a2 0xadc29083e103ba)))) (q (q (q (w 0x11ec31840258372 0x1d543f582e9025e 0xa606f87cc804f 0x15c014816d004d) (w 0x1184012820303c6 0xd64161844d082e 0x14840dc82b70016 0x8c1bd839f06ba)) (q (w 0x1e240c28078804b 0x252c0128796804f 0x2b0c013800b015a 0x3e400f80c11136) (w 0x144217856b0ae2 0x144c11e882107b6 0x6e40118019112a 0x1484003857b056e))) (q (q (w 0xbb433740198f52 0x8e23e89be803f 0x2514012cbb516d1 0x14fc575840900be) (w 0x18d442c8a09004f 0xc3f5811d0c62 0x1f7c1a084390f9a 0x1f0c22387b90f0e)) (q (w 0x6400383e5087e 0xae4b189348053 0x1fac369846f1719 0x1f7c5828003083a) (w 0x129422587b901f2 0xac3eb811b0f9a 0xa1425780eb1556 0x1d6c2bd82b304ae))))) (w 0x57 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,16979255381),(3,15504023606),(6,1445703312832929799),(7,92914571714612),(8,153933305790469),(10,1589821251701121029),(12,15503532086),(13,37782510954693660795920412),(14,9445872497403442348204),(15,1842040971165384750),(16,140204712886460),(17,4612068861781056102408),(18,1825632291587963895034966016434182),(19,578536518490967537454002559667427499909145),(20,15503990838),(21,69823878806949380387831832),(22,1148557008100081846),(23,127008962437301),(27,3468379729263224496135),(29,623991905946996016830192525476),(30,69825498415157),(32,463918594066366471),(33,589848),(36,855785096552194183),(38,77380661434359820748185790),(39,140203236565199),(41,343045504444964317005415029122800704471208),(44,53174799121505360246841867837464788996),(45,1261038134985170951),(46,15090697706924220538905),(48,1261037035473543173),(51,279245718563242001),(52,3579082721599223398417),(56,1031424932129742981),(57,9335079439123485098071),(61,2951807851951399550984),(65,623991905946996022877976330372),(68,76473081297118850762317849),(69,8523538487),(73,9408969982263881269300),(75,228704928890967),(77,1932099771653857353),(81,17047216310),(83,1819630175009447965),(84,423368603220484115),(89,16980295892),(90,1135023664531251253),(91,3579091739247999762454),(97,76170850062924566867812484),(106,589329584920166268654061821960),(109,222105442828317),(110,25389360799403214108672004),(122,1139537711398584407),(125,218254736023556),(128,12987768889119206875161),(131,436895896790343705),(132,127008962543780),(134,70126220933327874010955926),(135,572024230267813943),(137,3800421132487614603289),(138,31133049971391631775154196),(142,1261125556831059993),(145,3726625148993387438105),(147,100062001168438),(148,4612122914325386305561),(150,1585320400316342301),(155,423386195406520339),(156,9445872513898264248477),(157,210015244730455),(158,1153061709319733421),(163,1744992),(165,27203819665191654587318321),(166,1441203012210237461),(170,563003285574426649),(173,702631369247465492),(175,31133160660864922755940356),(177,175930383654953),(184,8449568153646822473861),(185,46732935602201),(187,3579060203603099983897),(189,1139511872942481555),(190,1139527816062607517),(191,619039843558363570424115511442),(192,1585335794821365789),(200,1148555909729673388),(201,69827377684533),(202,131406740643974),(203,2793753),(204,119696643221686665119080477),(207,1585335794821480533),(209,1148557005549920437),(211,12819341489),(214,8412535007725828669527),(215,15237582615368918556697),(217,1148557008771129513),(223,1819630179841384489),(225,89464237222577361268318233),(226,130857387728993),(227,1035927981531652233),(229,7261914757906635710466344683380773),(230,31133049917337438513209366),(235,1531277205324800073),(239,70124671222156655263531144),(242,1148557008502751404),(244,1153060607123431581),(245,562984042241646614),(246,37478951172067865758367772),(251,436899747228737561),(254,210015244632161),(255,1391671665398423588),(267,940940827135494306750597283869),(270,767611684168060962188527058950),(272,1612464595372122159),(273,1207024624592855044),(287,37480131907821365780660252),(294,423386198627786759),(295,631423777792034362898995839154),(296,25691813696313194063241222),(297,423386197285642265),(298,19042574141505591390339090),(305,1531279404348022804),(308,51682885181460),(310,69825498636343),(311,1855552871975321687),(314,85772108210197),(318,70126147164364328548991125),(325,4612172441276031361046),(327,37782363340203722644037638),(330,3800421130838347161625),(331,127008962617485),(334,9076626847213997441172),(335,3210048754887929675801),(337,855785096552431766),(341,1157564206750802077),(349,1744968),(355,153935319080968),(357,66498963579883003948712076),(358,16980295765),(359,227055661408311),(362,1253460),(364,950363987329343654),(367,12101519029247312207942),(371,175924880678941),(373,1720444884026638383),(376,15385147558008279416877),(377,619042261483807790925434208406),(378,1589840494832894014),(380,9372081034555299676359),(381,871547570167862399491385966636),(382,250090185208498719256916205588),(383,139100905971886),(385,40877614983828106289944744062851145801),(386,6789217066326523355284),(389,792320012116512374461324165161),(390,38386715538020300621201452),(394,37782363340203724858834988),(397,1720444884026351671),(398,1646688),(399,7261414630130764430353781572075593),(400,140200551833772),(403,9445881522748464226476),(406,69827377766492),(407,345768760463587940229240058215331611984040),(408,1261055729318830105),(410,127008961830981),(415,13134568225872584286281),(417,1842001386330562566),(418,8032705816200455032851036285091849),(420,1843272),(425,436896997912944662),(426,140753059111093),(432,3800466178930859647044),(436,14295834648),(437,40878608940755437874414784485063458950),(438,15053002578593220976646),(439,1022569605905532875518377140233),(440,563003285574238237),(442,562996684611854358),(443,138551150108828),(447,69827377684540),(449,3449113),(452,1253472),(453,12101501009351378804744),(454,17115798362060730315556576779221401625),(455,381137354413513131984105391771171156074514),(456,1585320401457242185),(458,1612356293946564646),(462,224306412503116),(468,1531292598487621709),(469,1585320400853246025),(471,37782510923150869003468825),(472,940944446718610369150523506732),(473,1744920),(474,4686035998008136097852),(475,14056905429558061867081),(477,31133049971391630768676889),(478,3800421132485601181704),(481,140204712763580),(483,1062190940680720776838831611925),(485,1950276897414127641),(486,963853893275656326),(487,3726625148993387307030),(488,127008961519655),(489,13209454080476299665487),(490,7932928714644005372054),(498,1843224),(500,76170886956420411069636741),(502,255046176163273530137538510873),(503,3320778767723590647824),(504,1540278906215915527),(505,828760199582089268),(506,7859141735599918260276),(507,29319919527911915526496276),(508,4612140935321771155529),(513,1148557008636985518),(514,693273625967052098187840380953),(517,309517654545131344501353709588),(518,68916667739741308687400985),(520,3579091736498683846664),(522,70126147105804338180038820),(525,140202699579596),(530,154487558414356),(532,9408965508355027689662),(536,175925887459383),(545,1787975784867209222),(551,436899747497435206),(552,436896996301938708),(553,26297272838395678129823769),(555,14020088513048997437500),(556,1824004580007124998),(557,1646676),(558,9445881518899636953303),(559,9076816018191838306482),(565,7140200499893041555769981328089132),(570,14906410395327604817961),(572,786456),(573,15385147558008749203492),(576,126035128835757662777286697),(578,139103053717710),(579,9298113844446847803421),(582,1744982),(584,9445872513899338244253),(587,29319661214948087363190792),(590,30239120105480),(598,1585335794821341257),(602,30528070408617471045214230),(605,2924897),(606,563003286044188692),(608,1144052852139499615),(609,4686035996356855169072),(610,1787969185918369801),(612,954848891298914397),(629,1031427681043259561),(630,9445881522749001416924),(631,222852783929084812671995518985),(643,8560320698774472663204),(650,1071984270166769830),(671,3481929),(677,436900846605934617),(688,235303676428338),(719,139105066926284),(723,1761376),(729,40878608940755437874414784485063458949),(731,140204713017532),(734,279253416688271382),(738,636377653200402804079133630633),(740,9408979013654204031144),(747,1589826199973699657),(751,31133566511758590756855830),(769,216055242866692),(772,213858904293420),(773,222652312633348),(780,21475876924),(782,9224480046622218576019),(783,279249566853939220),(785,147890354372684),(788,3350799),(795,3514649),(796,3547417),(799,3350811),(800,27808430103906763598364684),(801,3547421),(805,3547423),(816,17249067132),(817,4686036005155297280085),(820,217707194990636),(826,3350833),(827,222657145061452),(832,69826371133488),(835,6789217068525882155156),(837,3547447),(838,7859141737249454276765),(839,1585336894333083677),(845,3547457),(846,74356870835014338048475289),(855,3449161),(858,13134644785966536564809),(870,9076626847213795205143),(876,436900847076171798),(878,4686035998007800537108),(880,1711436586065633325),(885,3514721),(890,3416421),(892,3481957),(894,3383655),(896,3481959),(899,4575283473772683313201),(901,4021840617514677665836),(905,170427993702425),(916,17248010364),(917,9408668240540568223894),(922,7220787912409933663545093641322532),(967,8523251547150365376687),(973,968374535333134468),(1016,21475328055),(1017,1540287703718486089),(1018,1540287703919812687),(1021,9076653869361651949718),(1026,3468379737509561810952),(1027,3800466176181677662233),(1028,28412966823213869524262934),(1031,3383639),(1032,26296830116542307146866696),(1033,31133308234815862091358230),(1034,3383607),(1037,3416445),(1038,3121505),(1041,1261055728110739476),(1049,3383679),(1054,140204713017564),(1059,7379089481137060519958),(1060,4095636601008770613294),(1063,3137889),(1064,210562987049040),(1066,2941271),(1068,3416405),(1071,30829305680793252013326340),(1072,102762421323924269040902169),(1079,881501563282706316697627066372),(1082,3320765255823988736044),(1083,846777897163399315),(1084,959370087072440467),(1085,117110136283270),(1088,77380661434359819607163062),(1091,3416373),(1097,3579082728199984545812),(1100,3514709),(1101,140204712984760),(1102,1153056760107802793),(1104,170427993604121),(1109,100615582834820),(1110,69827377684505),(1111,3579091736498750930966),(1112,3210012724991399206937),(1114,38387490413869084560539692),(1115,21476286524),(1120,103366375415972),(1125,3449175),(1128,21475876912),(1130,3579091732649990471688),(1135,5213205735924504865738419768565929),(1136,3449129),(1139,4612235510914550038588),(1143,828762948898160788),(1146,1265570875697807428),(1148,175930383720496),(1149,9335097462319832735908),(1152,139100905914525),(1155,9371972920119111884869),(1156,229254349103172),(1157,99516339626118),(1159,104465887043734),(1161,3514711),(1164,4686035998007800537158),(1166,8560118009300698333224),(1170,436900847076171846),(1172,117661166788679),(1173,1022420481855627428),(1174,1022418282630906004),(1176,1860043277261791305),(1177,12214525975),(1178,76775866172376166591283348),(1179,3481897),(1182,8449437547608159715461),(1183,572017632124321840),(1186,12101392913613734617113),(1187,1761364),(1189,828761849185280148),(1193,1531279404817883209),(1195,12416524340),(1198,4612100396326377136148),(1200,218254266122244),(1205,12416639028),(1208,193522570109020),(1213,69827377684502),(1214,846777897297813668),(1221,100617461989524),(1224,92363875885065),(1225,31131979875570177766735876),(1226,563003285439946777),(1227,154487222747158),(1229,217709342736460),(1230,103915996954781),(1233,104465887043719),(1234,391851654179397652),(1235,14020966716625669029933),(1236,414377896640167956),(1237,1071984270166999137),(1240,8264843990133075779605),(1242,170430141227046),(1244,31133566520768538924982345),(1245,3394583752915957235732),(1246,3394583752915957219336),(1248,3579051193653321211912),(1252,193520556793941),(1256,2535556245424471096730552237522982),(1257,129757876101316),(1258,4686035998008270356542),(1259,572010485097603134),(1264,1585336894333083733),(1266,153937332346899),(1267,436900847076155412),(1270,414377898653458452),(1272,140752992379064),(1275,1261048030589820950),(1276,3137817),(1277,1585335794821406800),(1278,1711436584052031547),(1279,118209782145156),(1280,1720444884831576111),(1284,1878069770868924493),(1285,208915598639163),(1291,210015244501051),(1294,14094897809208564785231),(1295,175930384293947),(1296,21475860539),(1298,229253879308365),(1300,33249260510085932839911446),(1301,1824027674583752780),(1304,423386197419827220),(1306,279256163923705876),(1307,1860056472475123774),(1312,8412562074958963245224),(1313,1783495277937418316),(1315,227054990180374),(1317,12544240884268099248148),(1318,563003285842878486),(1319,1711543788650594349),(1320,1540278906014588953),(1321,1126026915805282482),(1324,53332488675383),(1327,175930249560117),(1335,1720444884832075831),(1336,130307430326444),(1340,138554371571901),(1342,1711436585126035509),(1343,4685968444013859700798),(1344,21476401212),(1345,175934679261237),(1350,15385134050507932082197),(1352,1837521980522930254),(1355,139654017433777),(1361,1842018980395655174),(1362,1878069770600489028),(1364,9445872513898734149806),(1370,31133566520765789206003734),(1371,563017030140936221),(1374,9335097462319832539309),(1377,140203303641272),(1378,38388006954235494054682697),(1379,1531292599292960788),(1380,1585320401322975249),(1386,1153060607526084765),(1387,31133566511758590756855849),(1389,12618036865012607426579),(1396,1540287703248609302),(1397,12544348975607361216585),(1399,109957673000977),(1404,188022595969049),(1410,688152),(1414,8560118009301034123397),(1417,71939646596761015184359593),(1418,8560329705974398263431),(1419,1783478785128718412),(1423,32989040230422),(1424,27203967239142594794635270),(1425,572010484828921881),(1427,963883583378350217),(1432,103367843486942513972305945),(1440,10920801280799883427865),(1442,572008835561480217),(1443,11363649245956354228265),(1444,1261038133911388179),(1445,1387177408666705956),(1446,14093884496543895789647),(1448,15385039467770274029593),(1449,12618144960200965808201),(1468,1783494178157273166),(1486,1603338098971279396),(1489,77380661434362018496241847),(1498,1842018978516606982),(1506,1873537581858717704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dca018c3230f1d 0x28d43e182ef0d1a 0xc844a580b902aa 0xce12b8105060e) (w 0x206c34c86ef042d 0x27dc31886370c72 0x1f0c25084410f72 0x293423b83750db2)) (q (w 0x1a1a01ac7d70fd6 0x268c01a87731216 0x1f5c01887eb0066 0x41598257020a) (w 0xac3c387d70b92 0x1e1c00087d68063 0x1a3422640338056 0x2adc1aa87730a3e))) (q (q (w 0x1f5c2d585930bfa 0xd63f682570566 0xc3e1844100e5 0x290416d837e8097) (w 0x12c3f5803503de 0x1fb401984190946 0x1f5c01581250062 0x1a6454182a48057)) (q (w 0x27dc25a8637033a 0x2d422087b9020a 0x4943f587df0af6 0xa401587970fae) (w 0x6402587870f52 0x12043734031800e 0x1294174846f033e 0x8ec11b82fa8067)))) (q (q (q (w 0x2c1201aca210672 0x1f5c3ef80310066 0xa401587970f0e 0x6402587eb0f52) (w 0x129401a4031800e 0x221c37586950067 0x1e1c174826b0cfe 0x5d422087b90fd6)) (q (w 0x92402587870fbe 0x1ee404d867e806b 0x2d4174844b168e 0x92401a87c308de) (w 0x1f7c02587eb0062 0xac3cb87870fae 0x1c00c87a90052 0xd621e875a8063))) (q (q (w 0x251c21d87b90246 0xac3cb87870fbe 0x1c00c87a90052 0x1f32018c0310f9a) (w 0x1463dc804b8876 0x1f0c05a812301ea 0xae43ad87970fbe 0x2d042af873480bf)) (q (w 0x2d1c232838b0386 0x120435788e11696 0x1a5434b88870dea 0x472032c06d02ea) (w 0x1ba4019406b8706 0x11043dc806500d6 0x1f3404487eb05d2 0xae43ad805f086a))))) (q (q (q (q (w 0x1e1c01587970062 0x6400387df0fae 0x1e5a003c0290f52 0x2b1c3f540198002) (w 0x5cc00340298006 0xc60fc80588057 0x105202fc49b0839 0x13cc084834f14f2)) (q (w 0xc419c406589ba 0x221c31b869304d6 0x2f43428689102a 0x4ba018c2e9019a) (w 0x217c01c8045132e 0xc3c18480310522 0x92c08582e91162 0x7243f580cd017a))) (q (q (w 0x99404484f9000e 0x11440034031824a 0x902018c0310073 0x1824235867115de) (w 0xc2418786390dde 0x110431b86990666 0x269a022c1c9000e 0x18c431b881b0d32)) (q (w 0x2074096406b85da 0x13144cd85330b72 0x11dc05d806b025e 0x1ee41a983af05da) (w 0x1c0858a4d0882 0x1ce0aa87c280d7 0xc240f5406b80d6 0x1ce220807280ef)))) (q (q (q (w 0x72419c804500b1 0x116003810b00ee 0x1bac4b08345025d 0x1a64006880f0706) (w 0x2ec02286930d2e 0x1c08582ef018e 0x1cc22687b9075e 0x106425f803900d6)) (q (w 0x6cc3f58007024a 0x1fb429080310f2e 0x11bc52c8006801b 0x13741f480c28063) (w 0xb343f540398a42 0x242419a85b8808b 0xc4400340599036 0x1ce283810880d7))) (q (q (w 0xb5203cc46f0659 0x129418883710036 0x1c3e6875b08f2 0x17d4276401b806a) (w 0x1fac0018b0480fb 0x10f43e6801b00ff 0xbbc087401b8eb6 0x2160d7826e8103)) (q (w 0x1daa046c0010f0d 0x1452040c5930102 0x1064046409186f2 0x254c0cb812e811b) (w 0xd7c1b2896116f2 0x25606780bf1022 0x137402985b30105 0xe741f38a7e8107)))))) (q (q (q (q (q (w 0x2664eb805d071e 0x176c19b823b0615 0x18dc41986990636 0x26204dc3130c5e) (w 0xc4c04d89f701fa 0xa4c1e88a508133 0x1cf439c868b1196 0x6c085831314de)) (q (w 0x1ca040c081000e 0xcba039c51b09ba 0x9cc529819105f2 0xe841ff8073031e) (w 0xaf41b580090106 0x1c144851b09ba 0x9e42e7409b8af6 0x27647d85390912))) (q (q (w 0x742e585530b3d 0x120c2e0817e803b 0x274c1398279003a 0x2af404e83570212) (w 0xdac00480050136 0x15ec26e80070512 0x14a002c2bd0a36 0xaf42c680050166)) (q (w 0x1e5c00382890af6 0x6c092844d0a36 0x9dc1658080800b 0x2417c83ff14a6) (w 0x15141d0829700e6 0xcbc0298083032a 0x1fb43f580390b26 0x2b0c2fd84d509a6)))) (q (q (q (w 0x15ec226800513e2 0x6c09280070512 0x169c18e851b0f2e 0x1b404a82fc800b) (w 0x92004c3410216 0x2bac1318a5107e2 0x18bc42c8a09101e 0xa3c4a9401d8c62)) (q (w 0x961b2835f04c6 0x2410e855f10dd 0x33c22c864f0caa 0xd941a0810b09f2) (w 0x1b2c37c86cf0d16 0x208c003801b004a 0x1c00d8349003a 0x12c44248a6e8013))) (q (q (w 0x84c3f68593168a 0x148415e83051586 0x1c27c878704ea 0x2e43cb801b024a) (w 0x1cec5758263128a 0x244c42c8a090a7e 0x2420f86d30dae 0x6c1a483410216)) (q (w 0x1f7c02287cd000e 0x1f0c2d380050fae 0x137446f4005828e 0x761d787ea8013) (w 0x11340f480070292 0x12fc00d81250832 0x963cb837d000a 0x6c0038149075d))))) (q (q (q (q (w 0x16340be87eb000a 0x10642268797004a 0x1425f801b024a 0x16340f4402586fa) (w 0xdb41c3405382fa 0x18e4357805d00b6 0xfac19e86ef0dd2 0x1f0c04c839b0756)) (q (w 0x403681c50a8a 0x6c3cb84f90f0e 0x1e5c0298005000e 0xeac4278a6e80e7) (w 0x1fac3e180990b26 0x1f340e284350a8a 0x1400387970002 0x9403987870036))) (q (q (w 0xf0c56a83a480e7 0x4a43f540818bea 0x10d4040c7c30102 0x13c2a8899d0f9a) (w 0x1e5c3c38001038a 0x1fb400d8025000a 0x164318407380e6 0x2c0dd809080b3)) (q (w 0x126451b40838a42 0x11c098810d0c5e 0x6ec1bc81e300ae 0x242c58a844c8123) (w 0xc042fe409581e2 0xde40bd800a8137 0x145c0f18b270bfa 0x8a42a98551161a)))) (q (q (q (w 0x25604a8305036a 0xc1414085510135 0x8d4188861e8137 0xbcc07c804703c6) (w 0x27625f85fd0bc2 0x187c1f180f900a9 0x24411a81d9152e 0xc043f6827f0626)) (q (w 0x242c226809d0bea 0x142404d80b901e2 0x15ac2b985710a16 0x4940038545012a) (w 0x227415e837d097e 0x1cc290857b0f2e 0x113202ac01b000a 0x3c407780e30106))) (q (q (w 0x12fc3cb801b024a 0x10a43e64083800a 0x7cc58983010bfa 0x20c182894b0502) (w 0x1544d5856b0ae6 0x941be8005097e 0x15ec3cb889d057a 0x28a012c0730a42)) (q (w 0xe0c16340558bc6 0x77c19980570d2e 0xa040da822705b6 0x26ac0418573060a) (w 0x148415e889d00aa 0x6c00382890af6 0xc1c1be80050f2e 0x2342264055804a))))))) (q (q (q (q (q (q (w 0x1425f8797024a 0x15e00d805506fa 0x10d4206899101a9 0x143cb81c500ae) (w 0x6c02a8025060e 0x742064073800e 0x1402b843500a6 0x1c00d80550292)) (q (w 0xa5c0ae401d8f2e 0xb44529824f081e 0x15ec078832504b2 0x8cc4ce80070512) (w 0x17a400e84dd0f2e 0x1e1a029c073004a 0x8cc4ce80550102 0x1e5c03980250a9e))) (q (q (w 0x28c002801b00a6 0x960038289004a 0x76012851b0039 0x29c096805f0ced) (w 0x203c34c86ef0ee6 0x125c31786370c72 0x1400e806d13ee 0x96003801b0216)) (q (w 0x14e24d84670db1 0x963e680250f0d 0x11bc17780590261 0x1f0c3b987eb04ea) (w 0x6c036801d024a 0x9cc22f4055800a 0x13c44d802d074a 0x274c04c85390fda)))) (q (q (q (w 0xcec19e84990212 0x9d423889c107ee 0x15ec02a87c30ee6 0x10d400e81250512) (w 0x151428d84dd00da 0x9420c8001038a 0x1400387970036 0x290c26340018f0e)) (q (w 0x3f41f586e7098a 0x26ec4de889310b2 0x4aa012c3411496 0x214349862f029a) (w 0x1f34189810b035e 0x11c4012402d8ee6 0x1dcc3ef87c304ea 0x1fb40168435024a))) (q (q (w 0x1c00d8005003a 0x242e2844c804b 0x4942fe802509ba 0xdf400284bf0036) (w 0x15ec3cb889d057a 0xe2004c0010a42 0x1e5c15e818b00ca 0x21c32040258a42)) (q (w 0x1a54312872f149e 0x3f403184c51132 0x26f40348a4b154a 0xd0417783f91376) (w 0x1f0c330827508e2 0x227409280070fbe 0x943e684350af6 0x6cc00d85d1001a))))) (q (q (q (q (w 0x1e5c00085210012 0x743b98005003a 0x2622d87b88003 0xc028400d8002) (w 0x1faa00ec00d0002 0x14006801d0062 0x1ec2000c00100a2 0x131a002c441086a)) (q (w 0x2243e6400d85ea 0x6c092800104ca 0x4015801a803b 0x1fac00e84350f86) (w 0x92c389801a803b 0x1a4c40a80070002 0x74035800114be 0x1e262812e8003))) (q (q (w 0x6e0d481ab04a1 0x113a00ec0f10f2d 0x3a43cb402588ca 0xb6174895c8057) (w 0x1e5a018c90f0f2d 0x1194473403984b6 0x21640eb404f8b2a 0x156367840680a3)) (q (w 0x11f402a864302a1 0x1660c1879680af 0x1e5a02fc27f0f2d 0x1fec3cb40638506) (w 0x1a6140879680cb 0x1e5a035c0ed0f2d 0x3843cb4073850e 0x20e07287968103)))) (q (q (q (w 0x1e5a042c0f30f2d 0xabc3cb40878312 0x23615887968113 0x1e5a048c2570f2d) (w 0xbdc3cb409584b2 0x26e0c587968133 0x1e5a04ec3010f2d 0x23043cb409f92fa)) (q (w 0x28e4ce87968143 0x1e5a052c98b0f2d 0xbfc3cb40a786aa 0x2be49a8796815b) (w 0x1e5a058c93d0f2d 0x24b43cb40b39256 0x30643d8796817b 0x1e5a061c9a30f2d))) (q (q (w 0x7a43cb40c791de 0x1c603887968193 0x1e5a066c4eb0f2d 0x5f43cb40cf90ee) (w 0x3560d1879681a7 0x1e5a06fc2ab0f2d 0xa743cb40e190f2 0x396485879681c7)) (q (w 0x1e5a073c1710f2d 0xf543cb402f805e 0x3ae20a879681d3 0x7a076c0bd09e9) (w 0x234032401f85c2 0x2ee05d813680cb 0x2e72077c0030fd5 0xb9c18640f18df2)))))) (q (q (q (q (q (w 0x2e8a079c33302c6 0x35207ac59d0bca 0x12ac50b40d592d6 0x1f62bc807c81ef) (w 0x3f619e83eb0709 0x42650082150729 0x29f455284e308f5 0x43640d846f05d2)) (q (w 0x32c37d889904c5 0x1614190804c821f 0x3c4365404d864e 0x6fa078ca4b0682) (w 0x1e1a030c0610c16 0x165422b40cd819a 0x132424387748223 0x30c1e68030822f))) (q (q (w 0x26e04d87868063 0x206040803900c5 0x26ea08cc1e10f0d 0x121420b411d88c2) (w 0x246407741218172 0x4ce00084028247 0x3ba09ac58308b9 0x37c06441378dba)) (q (w 0x37e25e80ee8193 0x10420a2c15501dd 0x86c08441538942 0x5564e880ee8213) (w 0x1e1a0abc4a3078d 0x16b454641598582 0x3c26c85df067e 0x1c0429f81cb0f0e)))) (q (q (q (w 0x1bd45ce81150dae 0xd040778ae90da6 0x16602c8786801f 0x1e1a08ac5270f0d) (w 0xadc3c3415d8a52 0x1d603a878682d3 0x1e1a043c0870f0d 0x2243c3416b856a)) (q (w 0x5b60d887868113 0x1e1a0b8c1870f0d 0x6dc3c3417b831a 0x5fe4ab878682fb) (w 0x1e1a0c1c1dd0f0d 0x724295418583b6 0x3f607e831e830f 0x626362836f1789))) (q (q (w 0x3a0c5c6cd07d9 0x5ac34e418d8216 0x11bc53e416b8b16 0x11f41a0840a831f) (w 0xfe01f808e8323 0x1f4a047c2db00e5 0x57408a87b3067e 0xa8c0b681f4832b)) (q (w 0x65e395832104ba 0x30a063c09b018d 0x21c02c800b0642 0xa940d381828187) (w 0x67656d84c48337 0x50400b86230445 0x247200bc14f02a2 0x3a20a0c207041a))))) (q (q (q (q (w 0x3a6044817d023e 0x61208fc859158d 0x1ea20a8c2a1034e 0x25402f418582e6) (w 0x256059827c80bf 0x2a92032c11b00c9 0x46e237881b0762 0x2d220d1c2e313f9)) (q (w 0x1d6a0d7c60b08b2 0x2ac0a141b1886e 0x21d2055c16702ca 0x4ca0a1c8b505d6) (w 0x4020b2c19703de 0x1a5c34c83830dd6 0x3d421581648367 0x1fb4230807d02d2))) (q (q (w 0x59623787eb0f52 0x18e437581010069 0x22d40fe873d0e76 0x1f9401e82e505ba) (w 0x59423684630002 0x10ec3dc41018512 0x5cc01a41018202 0x2aa080c1010f52)) (q (w 0x24fc39e82190c96 0x12ac0f385490286 0xf9c2a38a7e8157 0x28741e94143894e) (w 0x59637787050e7a 0x40621a81010f85 0x1f0a0b9c103163d 0x6de21a81b588de)))) (q (q (q (w 0x5ca0dcc1150b1d 0x18fc05541738496 0xb740a18a9110ea 0x118c01e831905ca) (w 0x18e403040ab88da 0xf2c33440618d36 0x1a040fe82370e7a 0xf417282dd116a)) (q (w 0x17d4248841a8377 0x1f920dec59d00fa 0x34401a41bf8002 0x5d40ff82708383) (w 0x6f429682db0fbe 0x1fac3f6883d0042 0x6ea0bac1c108c2 0x1ee20ddc46d08c6))) (q (q (w 0x1d6c238844b0156 0x11c43b981750376 0x6fc0db8101128e 0x6143ad40ab8b4e) (w 0x5d60da87ea8203 0x6161f388511699 0x1b9c2a4805110e9 0x3417282dd0286)) (q (w 0xf418c89d7098e 0x251c3f287b90956 0x10e43eb80010156 0x4240e9400d8fda) (w 0x1094098403d8342 0x406144810080a3 0x16dc1d389010929 0x14b429b81331552)))))))) (q (q (q (q (q (q (q (w 0x65c384833f03de 0x5e407c80fb0df2 0xf3c4de86cb0026 0x1f7c1a08a4b01e2) (w 0x4043d481690372 0x16742d587c30afa 0x43f285f5026a 0x3421c84350156)) (q (w 0x1f0a006c435016a 0x1d6c21a800d01a2 0x142006c5a70f72 0x1d6c3e180d100da) (w 0x2ac00687b9086a 0x190c00b400d887a 0x3621d800c8027 0x5e0c181c71239))) (q (q (w 0xd4c1ce834304d1 0xd0c1fb40ab849a 0x3ee1f5823f073a 0x3ec5a980610db5) (w 0x93440288d501fe 0x54c1b180ef0946 0x11dc492406180da 0x3fe08281cc81f7)) (q (w 0x1f3400087e50eb6 0x94a080c773001a 0x4043a88767094a 0xc16a800d0f9a) (w 0xe3eb800d0f9a 0x3ea080c00d0f99 0x1f943f58929094a 0xc000800d0202)))) (q (q (q (w 0x37a001c7d70ee6 0x11043e180d7094a 0x1f5c3b981010006 0x407f87e48007) (w 0xf9400687cd0f72 0x1dcc00184470006 0x8416d81728007 0x863f58b230fda)) (q (w 0x244c2cc873b0275 0x2dc4578421047e 0xd4c07781490946 0xb6409040b78f72) (w 0x134538816d04d2 0x6e409c849901ea 0x167403e883d027a 0x15fc05b87ed0e52))) (q (q (w 0x843d4844102d2 0x3bc3e187eb091e 0x1f942208929020a 0xc07787c30002) (w 0x8600687cd0fae 0x1f940a480610575 0x13607787c30002 0x110449488090f71)) (q (w 0x1343f6807d0932 0x1fac24780010fca 0x1f3400180ef0f86 0x41401087d7001a) (w 0x3bc582800d0f9a 0x1f0c21f800d0f9a 0xe00687cd01de 0x8600684a50f99))))) (q (q (q (q (w 0x249423981050155 0x24a43dc80250042 0x1f3400087e50006 0x2c1422087d7001a) (w 0xe1a010c43f0802 0x2c5c590806f07d6 0x1fcc3fa8ac90936 0x188435686d30dce)) (q (w 0xbc408d404d8c06 0x110c386804d021a 0xba412580411546 0x10606c80c5132a) (w 0x5ec0b888ab032d 0x254c3ef811509ee 0x2a940c7833b0a5a 0x1ea404b88591036))) (q (q (w 0x48c3f6802d0082 0x43f289290f72 0x343e687c302ea 0x16ac3eb80b502b2) (w 0x2d422580210006 0x8400185ab0fae 0x264c25081548083 0x68c088816f0e16)) (q (w 0x206c23d81d7031e 0x36406282e910b2 0xca016cad7005a 0x1ee401686950dce) (w 0x1f0c0ba80010fca 0x1f5c174800d0f9a 0x10401080030b56 0x16ac3eb80b50896)))) (q (q (q (w 0x1f32016c0210006 0xce001800d0326 0xd045a8818904c5 0x5a40dc87df09b2) (w 0x24a43dc84530f52 0xba406880010fca 0x343e680210f86 0x1fb42fc85790006)) (q (w 0xb4223802d0066 0x111c1dd87b88007 0x843e1802d0006 0x343e680010fca) (w 0x13a001c02d07ca 0x128418f400d8936 0x14fc07e40218936 0xb624d84a10dfa))) (q (q (w 0x662019c16d0549 0xe4433b4041898a 0x136096868f1456 0x3ca027c0ef0f85) (w 0x1a3c096804d01b6 0x1a643778165007a 0x18e437e8833126e 0xf631786350c6e)) (q (w 0xc4056822b0335 0x15fc04880cd018e 0xc08a817f0136 0x1ecc591879c8063) (w 0x20143728040809b 0x1ea4598810b101e 0x1f9425180bb06c6 0xc402687d70ee6)))))) (q (q (q (q (q (w 0x11140bf80d30882 0x10d43e683b30002 0x10600187eb087e 0x4026c8070fc9) (w 0x10415d87d700c3 0x10fc21a87cd0766 0x45444d87ec8083 0x1be001811302fe)) (q (w 0x45444d80310f59 0x1bc403800302fe 0xecc02082bb088a 0xc621a87cd0fd6) (w 0x44c037c17f0371 0x15e42fa80d50f46 0xaec21f80310fb6 0x1f343f583b30082))) (q (q (w 0x1ba018c003086a 0xc43f240418006 0x6c43e640318002 0x1f605984f280df) (w 0x18a04bc2ef06fd 0xe600180390106 0x60c08c81a70091 0x126001817d0112)) (q (w 0x20e03681a50939 0x2f4279834f14f1 0xc01885ab01da 0x5c34c88b68113) (w 0x7409583770c6e 0x16ac08580890172 0xb6c24680010062 0x45404d80eb0766)))) (q (q (q (w 0x5e3d4800302fe 0x1ee449984a51025 0x11e4246801706d2 0xaea00ec0010fca) (w 0x123400e80170226 0x5e3d480010fca 0x33401c80490015 0x25ac04880e70136)) (q (w 0x1d6a00ec1150006 0x7400087b9009a 0x5c2228441091a 0x50403e4017828e) (w 0xc04d891d040a 0xc64f08404803b 0x52c5da81ab0b79 0x272403b89ed073a))) (q (q (w 0x27ec1e481030622 0x21641d44039898e 0x22844e4868507de 0x293c23a404d93f6) (w 0x206c02d81af1416 0x1b9c00a869b0c72 0x10f402240158dde 0x16e00b875b0f86)) (q (w 0x1f3203ec0170f85 0x16ac0ba843d14b2 0x5c3d4875b00b6 0x22621e87cc80b7) (w 0x17e001809900bd 0x25616d809500e5 0x40c18880670099 0x540cf89fb0792))))) (q (q (q (q (w 0x9542b0401588de 0x55c17684fb062e 0x48c4ea8663017e 0x164c2518137076a) (w 0x2e4047404d8006 0xc0d989ed0fe2 0x1f0c077804a80cf 0xec076404b802e)) (q (w 0x26a405c8073017a 0x5fc21d87cd0216 0x149400b87c30136 0x69400a403b8006) (w 0x12c2d5846f0076 0x1f0c00087e506fa 0xeac0184015802e 0x1a641c186eb0063))) (q (q (w 0x254199403b8d2e 0x1ca418981430076 0x26c0bf81150082 0x3bc3e6857d002e) (w 0x43f280830006 0x5c3e180150f72 0x26c0bf80668097 0x1f0c23780150f72)) (q (w 0x16c3d4804b002e 0x543dc81290006 0x1f0c02d87a90096 0x3940764015802e) (w 0xc04d8075072e 0x46411281f48097 0x17c025891d003a 0x18a00ec0030136)))) (q (q (q (w 0xc034404b8006 0x17e001807280b7 0x242031c0030109 0xc04e40678006) (w 0x1ce001809e80d3 0x28a03ac0030141 0xc05240838006 0x23e00180a6810b)) (q (w 0x2b2048c00307e5 0xc05840958006 0x24e00180928133 0x37204ec00303d9) (w 0xc00c409f8006 0x28600183f48033 0x2ba038c00300e1 0xc06740a38006))) (q (q (w 0x29e00180d4814b 0x382055c0030191 0xc07140ad8006 0x2c600180c0815f) (w 0x34a017c003005d 0xc04640b38006 0x2d6001896a811b 0x1aa015c0030055)) (q (w 0xc072406b8006 0x2ee001817e816f 0x21a04dc0030135 0xc02c40878006) (w 0x206001808080b3 0x31a05ec0030199 0xc06140bf8006 0x30e00180e88183))))))) (q (q (q (q (q (q (w 0xe22001c00300c9 0x1f5a032c75b002a 0xc544d44015802a 0x52062c1a90036) (w 0x42c4bd40c78872 0x32600b87c301de 0x10422381130f71 0x3243f685790bf2)) (q (w 0x31c3e680010fca 0x563d48065002a 0x2692020c0170899 0x3bc00d80c506ce) (w 0x5ac3ad40658216 0x5b403e80ef0f9a 0x2f403387eb012a 0x13042a540c5802a))) (q (q (w 0x25404187d90eea 0x23c0cd866102da 0x19c2c58439022a 0x5405e81690136) (w 0x3bc3e6807d018a 0x20400540c580fa 0x540b4809b00e2 0x26c08a80490eb6)) (q (w 0x266a038c015017a 0x11540b0813f000e 0x67c25683e7029e 0x1b9c3dc86430302) (w 0x10ec3b980550c62 0x1f5c05b8175023e 0x2e405e82db002e 0x1c42d58169017e)))) (q (q (q (w 0x5406180c500fa 0x80438540078872 0x1dcc2dc8057075a 0x7425089fb0e5e) (w 0x10406f86e71132 0x47c014800d022a 0x13843eb87cd02ea 0x2e405e82db002e)) (q (w 0x16ac00a8169017e 0x31403e8071024a 0x2dc0ad4007800e 0x45456180490fda) (w 0x26c062807d000e 0x5a405f80b9017a 0x27fc0574007802a 0x542c580670132))) (q (q (w 0x20cc07b809c801b 0x2344317803d0476 0x1fb409881630c32 0x29c05c806d0366) (w 0x1fac3eb800d0f72 0x2d421d802f0fca 0x1c01a807d002a 0x1f5c09487b8801b)) (q (w 0x10ec03e8007001a 0x1b62006c439006a 0x279c05c80af01f2 0x2d43e180ef08de) (w 0x5c3eb84a50afe 0x5e00a800d0f9a 0x7616d802b00b5 0x211a00bc3e5002d))))) (q (q (q (q (w 0x5143eb84471252 0x1f3400b8105000e 0xbc3f2807d001a 0x11bc0264007802a) (w 0x18c043804a801b 0x5e2eb8970802b 0xa623885d71591 0x21d402e89f91401)) (q (w 0x164c1fc8a1f073a 0xec199833703f6 0x21c02f402b8626 0xbe056800b00c6) (w 0xd635a84bb0959 0x21405180870f35 0x15f405d80c3016e 0x18c43738030807b))) (q (q (w 0x45c19640319212 0x12600387de8083 0x2754253802b0f71 0x1243e1846f13ae) (w 0x1ea43f5875b0626 0xf421a843d0876 0x1faa015c7cd0ba2 0x1f3401584350082)) (q (w 0x23d402e402b8fae 0xc41a08a910e0e 0x50c4eb803b11f2 0x13643dc87c30682) (w 0x10f43ad85ab0626 0x1f3421d848d0092 0x174401e87a90056 0xae00087e50f9a)))) (q (q (q (w 0x1f0c3b98471002d 0x1234024843b0f72 0x5e3eb802b0f9a 0x5c015c0190eb5) (w 0x1f343eb8007087a 0x5f404a802e802f 0x5a017c16902da 0xc600b8b2300fe)) (q (w 0x192c314803f02cd 0xfac10f86db073a 0x28a4210805315de 0x3e41c68143156a) (w 0x24a415282a9060e 0x110401787730f72 0x2ac26c80670afe 0x1f7c3f287eb0f52))) (q (q (w 0x2c1405d80010946 0x5c20c80450062 0x106402287c3000e 0x9b400b402f802e) (w 0x130c37082408063 0x24c433a801f0e4e 0xc1c2a48aef073a 0xe3401a8185004a)) (q (w 0x24a43ad8303158a 0x15fc22082d50f72 0x1f943d484d900ce 0x128c20c84010fbe) (w 0x164c05d8001002e 0x7e0038031005e 0x10a01dc0790f85 0x1f0c0ba89b9001a)))))) (q (q (q (q (q (w 0xc400f87df0fca 0x128c000802f0b56 0x1ee2006c007002e 0x5c1d9844100c2) (w 0xec027400d801a 0x363eb8017001a 0xedc2d840178872 0x5e00b87cc803f)) (q (w 0x10fc006402f8116 0xdfc00e8772801b 0x343e180ef012e 0x1ea405a8067002e) (w 0x22b4077401d805e 0x1d6c00b800d0f86 0x1a4c0a6400d803a 0x12940fb82cf1462))) (q (q (w 0x4404f40178622 0xb3c518862f0152 0x5e08584a5002e 0x1a2450486eb0071) (w 0xa2a00ec46f0d0a 0x6c017c53105da 0x27b403b801d1142 0x7623781030622)) (q (w 0x57a018c2e10861 0x244c00889e515f2 0x1a143448a090c6e 0xbc03289b5053e) (w 0x46188810b00ee 0x2c400580930c39 0x19c19180328017 0x1fb2017c58502d2)))) (q (q (q (w 0x16140054033801a 0x1640a880728017 0xaa415280470642 0x54050800b02fa) (w 0xbc2c2816900ce 0x18bc01b82c68017 0x562528017059e 0x4e0c8801300a9)) (q (w 0x1c077846f0359 0x11bc52c879c802f 0xb44dc403781de 0x1f9449486c50d96) (w 0x11bc00b803712a6 0x22420c87d701de 0x112c224800105aa 0x1200bc75b001a))) (q (q (w 0x1e7421f87b3002a 0x13ba002c441002e 0x1aac095812f05be 0x291c1a980530c5e) (w 0x1dcc3e689290216 0x10fc05984350fae 0x1f7c3d487e50fd6 0x110400280070002)) (q (w 0x2202016c0bb002e 0x7941e181f10836 0xb43e1403780d2 0x1f0400a87be805b) (w 0x1e7c3d784470876 0x672002c017000a 0xef44cd831f10aa 0x24a4085802506a6))))) (q (q (q (q (w 0x136401a84350f9a 0xdf400087df0fca 0x5c0168007001a 0x1f0c0a387a9000a) (w 0x17d42be8036800b 0x41c3b94015800e 0x1402287eb002a 0x963d480170066)) (q (w 0xe04298801b00a1 0x165427f8501003e 0x88438a839d0a9a 0x1bfc018805d13f6) (w 0x2a9434a86310dce 0x1f7c00e87e48037 0x5c00280250002 0x6a00ec7a9000e))) (q (q (w 0xd043f284d906c2 0x34237804907f2 0x4012801d0f52 0x20f200dc005002e) (w 0x6542968103023a 0xd043b689b1021e 0x1f543e9889b002a 0x10e43ed87b30f46)) (q (w 0x402287eb0876 0x1400b81250176 0x5600680070036 0x1c3f18ac30fa5) (w 0x443e8401d801a 0x5400280010fd2 0x57400e843b002e 0x7e00680bb0036)))) (q (q (q (w 0x2b0c3ea80110f91 0x10ec0ae801d003e 0x6c00280bb0002 0x1ec200fc017002a) (w 0x1ed43db84390022 0x14000801f0f66 0x1c00a801b002e 0x1f32008c01b024e)) (q (w 0x1f943eb8439031a 0x443d480490002 0x1600b80050036 0x343e384410f79) (w 0x2e00587c28023 0x1400084df0022 0x5143ad4011800e 0x10ec22580158f9a))) (q (q (w 0x302008c0110f72 0x2ec0418075014a 0xca00bc005005e 0x1400084df0016) (w 0x2a04001400b800e 0x1dcc177857f0eb6 0x131c01087cd0d2a 0x242437386ff07f2)) (q (w 0x5c3f581170682 0x1f9400280a70802 0x2c01980490002 0x3c2001c00d0022) (w 0xd8400180cb0026 0xd041fc82ef0052 0x402487e50ee6 0x4400b87eb022e))))))))) (q (q (q (q (w 0xcc053800b0802 0x1ee418e8003800a 0x1b141b780228023 0x1d6c23e88610f9a) (w 0x1dcc1a0843909b2 0x1243eb87e50712 0x1fac00b82890002 0xc0028033014e)) (q (w 0x62001c0110016 0x1f5c0048b0502ee 0x6fa002c0070006 0x24425283210606) (w 0x1d6c037806b011a 0x1ea42c280670fbe 0x2e003800d0fda 0x1400580610031))) (q (q (w 0xc00487d70f86 0x10fc3e14005800e 0x21640134005800a 0x1ec3188635144a) (w 0xc20c802a8013 0x10e421e87d7000e 0x1f5c00280150017 0x2b5c3dc40118896)) (q (w 0xc002846f0092 0x2c02287cd0fae 0x43f280050022 0x4e00587cc8023) (w 0x4200ac4490021 0x111c494401787ca 0x440058017052a 0x43f280030026)))) (q (q (q (w 0x3c1b1818a802f 0x241c033857f016a 0x1400187ad0f7a 0x42007c007001a) (w 0x2d400e4019888e 0x1c00884bf0f4a 0x34007875e8037 0x17e404787a8801b)) (q (w 0x61c00d8015001a 0x4c00880010032 0x360038003002e 0x1b408280090661) (w 0x1d6422387b70682 0x4c00687dd0892 0x4400580450002 0x38003000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h41 h44 h52 h56 h58 h59 h64 h79 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1086 21),Z2117,Z3318⟩,⟨Z191,(R Z1337 u122 122),Z2354,Z3570⟩,⟨(R u15 Z517 15),Z1545,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R Z906 u17 17),Z1825,(R u121 Z3036 121),Z4025⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨Z403,Z1384,Z2387,Z3635⟩,⟨(R Z560 u79 79),Z1592,(R u124 Z2682 124),Z3861⟩,⟨Z943,(R u101 Z1891 101),(R u121 Z3138 121),Z4055⟩⟩,⟨⟨(R u1 Z102 1),(R Z1205 u56 56),(R u124 (R u108 Z2263 108) 124),Z3454⟩,⟨Z465,(R u124 Z1440 124),Z2437,Z3670⟩,⟨(R u15 Z622 15),Z1726,(R (R Z2802 u117 117) u120 120),Z3900⟩,⟨Z982,(R u101 Z1938 101),Z3192,Z4115⟩⟩,⟨⟨Z155,(R u121 Z1280 121),Z2329,Z3514⟩,⟨Z488,(R u32 Z1504 32),Z2541,Z3746⟩,⟨(R u15 Z737 15),Z1771,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3943⟩,⟨Z1039,(R u101 Z1998 101),Z3245,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3323⟩,⟨(R Z271 u5 5),Z1341,Z2369,Z3578⟩,⟨Z521,(R u32 Z1554 32),Z2632,Z3813⟩,⟨Z923,(R (R Z1842 u44 44) u52 52),(R u121 Z3040 121),Z4032⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),(R u108 Z2201 108),Z3390⟩,⟨(R u1 Z411 1),Z1391,(R u15 Z2391 15),Z3651⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1603 u79 79) u96 96),(R u124 Z2693 124),Z3874⟩,⟨Z954,(R u37 Z1906 37),(R Z3155 u117 117),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u124 (R u108 Z2268 108) 124),Z3465⟩,⟨Z471,(R u85 Z1475 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨Z671,(R Z1735 u33 33),Z2824,Z3918⟩,⟨Z989,(R u37 Z1960 37),(R Z3206 u122 122),Z4124⟩⟩,⟨⟨Z159,Z1305,Z2335,Z3521⟩,⟨Z497,(R u32 Z1513 32),(R (R Z2565 u52 52) u58 58),Z3760⟩,⟨(R (R Z826 u79 79) u96 96),Z1785,(R u121 Z2938 121),Z3950⟩,⟨(R u21 Z1046 21),Z2020,Z3252,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),Z2152,Z3329⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1365 u28 28) u59 59),Z2375,Z3613⟩,⟨(R u15 Z530 15),(R u32 (R u15 Z1559 15) 32),Z2641,Z3823⟩,⟨Z928,Z1848,Z3105,Z4040⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2214,Z3433⟩,⟨(R u65 Z443 65),Z1423,Z2399,Z3656⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2771,Z3879⟩,⟨Z967,(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),(R u37 Z2278 37),Z3496⟩,⟨Z475,(R u85 Z1487 85),(R u108 Z2468 108),Z3716⟩,⟨(R Z697 u16 16),Z1757,Z2850,Z3928⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1970 37),Z3211,Z4132⟩⟩,⟨⟨Z164,(R (R Z1314 u28 28) u58 58),Z2342,Z3545⟩,⟨Z504,Z1518,(R Z2588 u122 122),Z3769⟩,⟨Z896,Z1799,(R u121 Z2942 121),Z3954⟩,⟨(R u85 Z1062 85),Z2044,Z3262,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1132 21),Z2170,Z3337⟩,⟨Z396,Z1369,Z2382,Z3618⟩,⟨Z546,(R u32 (R u15 Z1563 15) 32),Z2645,Z3833⟩,⟨(R Z932 u81 81),Z1867,(R u57 Z3117 57),Z4048⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1190 32),(R u124 (R u108 Z2255 108) 124),Z3439⟩,⟨Z459,(R u124 Z1430 124),Z2420,Z3663⟩,⟨(R u108 Z606 108),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2796,Z3883⟩,⟨Z971,(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z146,(R u121 Z1268 121),(R u101 Z2307 101),Z3508⟩,⟨Z479,Z1496,(R u57 Z2490 57),Z3722⟩,⟨Z720,(R Z1761 u97 97),(R (R Z2856 u117 117) u120 120),Z3933⟩,⟨Z1027,(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64),Z4139⟩⟩,⟨⟨Z181,Z1325,Z2346,Z3563⟩,⟨Z512,Z1533,Z2594,Z3780⟩,⟨Z901,Z1811,(R u124 (R u121 Z3026 121) 124),Z4017⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u124 Z3296 124),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1103 85),Z2135,Z3319⟩,⟨Z258,(R Z1338 u122 122),Z2358,Z3572⟩,⟨(R u15 Z518 15),Z1546,(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨Z920,Z1831,(R u121 Z3037 121),Z4026⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1145 21),(R u108 Z2197 108),Z3372⟩,⟨Z404,Z1388,Z2388,Z3644⟩,⟨(R Z564 u79 79),Z1597,Z2683,Z3866⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z3143 121),Z4056⟩⟩,⟨⟨(R u1 Z103 1),Z1220,(R u108 Z2264 108),Z3458⟩,⟨Z466,(R Z1441 u96 96),(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨(R Z643 u5 5),Z1727,(R (R Z2803 u117 117) u120 120),Z3902⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),Z3193,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z156,(R Z1282 u81 81),Z2330,Z3515⟩,⟨Z491,Z1507,Z2560,Z3756⟩,⟨(R (R u15 Z747 15) u16 16),Z1773,(R u121 Z2935 121),Z3944⟩,⟨Z1040,(R u101 Z2000 101),Z3246,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1108 85),(R (R Z2142 u41 41) u58 58),Z3325⟩,⟨Z290,Z1358,Z2371,Z3579⟩,⟨Z522,(R u32 (R u15 Z1556 15) 32),Z2633,Z3816⟩,⟨Z924,(R (R Z1843 u44 44) u52 52),(R u121 Z3041 121),Z4033⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u108 Z2203 108),Z3412⟩,⟨(R u1 Z417 1),Z1392,(R u15 Z2392 15),Z3652⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1604 u79 79) u96 96),(R Z2696 u120 120),Z3875⟩,⟨Z956,(R u37 Z1907 37),Z3158,Z4063⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),(R u124 (R u108 Z2269 108) 124),Z3467⟩,⟨Z472,(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3712⟩,⟨Z678,Z1750,(R (R Z2829 u53 53) u56 56),Z3922⟩,⟨Z992,(R u37 Z1961 37),(R Z3207 u122 122),Z4125⟩⟩,⟨⟨Z160,(R (R Z1310 u28 28) u58 58),Z2336,Z3522⟩,⟨Z499,(R u32 Z1514 32),(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1788 u33 33),(R u121 Z2939 121),Z3951⟩,⟨(R u21 Z1050 21),Z2022,Z3258,(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R u108 Z2156 108),Z3331⟩,⟨Z360,(R (R Z1366 u28 28) u59 59),Z2376,Z3614⟩,⟨(R u15 Z531 15),(R u32 Z1560 32),Z2642,Z3824⟩,⟨Z929,(R u108 Z1853 108),(R u57 Z3106 57),Z4041⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2222,Z3434⟩,⟨(R u65 Z447 65),(R u124 Z1424 124),(R u15 Z2400 15),Z3658⟩,⟨(R u108 Z598 108),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2773,Z3880⟩,⟨Z968,(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),(R u37 Z2285 37),Z3500⟩,⟨Z476,(R u85 Z1488 85),(R u108 Z2473 108),Z3718⟩,⟨Z717,Z1758,Z2851,Z3930⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1972 37),Z3227,Z4133⟩⟩,⟨⟨Z175,Z1316,Z2343,Z3546⟩,⟨Z505,Z1519,(R Z2589 u122 122),Z3775⟩,⟨Z897,Z1801,(R u121 Z2943 121),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u85 Z1066 85),(R Z2058 u120 120),Z3263,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3339⟩,⟨Z399,Z1372,Z2383,Z3619⟩,⟨Z548,Z1566,(R u124 Z2675 124),Z3835⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),(R u57 Z3118 57),Z4049⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1193 32),(R u124 (R u108 Z2257 108) 124),Z3445⟩,⟨Z460,Z1434,Z2425,Z3665⟩,⟨(R u108 Z609 108),Z1712,Z2797,Z3885⟩,⟨Z972,(R u101 Z1934 101),Z3186,Z4112⟩⟩,⟨⟨Z149,(R u121 Z1271 121),(R u101 Z2313 101),Z3509⟩,⟨Z480,Z1500,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3724⟩,⟨Z721,(R Z1763 u97 97),(R u57 Z2923 57),(R (R Z3936 u56 56) u120 120)⟩,⟨Z1036,(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64),Z4140⟩⟩,⟨⟨Z183,Z1328,Z2347,Z3564⟩,⟨(R u15 Z513 15),Z1536,Z2606,Z3782⟩,⟨Z902,(R Z1813 u97 97),(R u124 (R u121 Z3027 121) 124),Z4018⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),(R u124 Z3302 124),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1104 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321⟩,⟨Z262,(R Z1339 u122 122),Z2361,Z3574⟩,⟨(R u15 Z519 15),(R Z1550 u96 96),(R (R Z2619 u52 52) u59 59),Z3792⟩,⟨Z921,(R (R Z1839 u44 44) u52 52),(R u121 Z3038 121),Z4027⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R u108 Z2198 108),Z3375⟩,⟨Z406,Z1389,(R u15 Z2389 15),Z3645⟩,⟨Z565,(R (R Z1600 u79 79) u96 96),(R u124 Z2687 124),Z3868⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3144 121),Z4057⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1230 u96 96) u120 120),(R u124 (R u108 Z2265 108) 124),Z3460⟩,⟨Z469,Z1447,(R (R Z2457 u16 16) u44 44),Z3707⟩,⟨Z650,Z1729,Z2806,Z3906⟩,⟨(R Z985 u81 81),(R u101 Z1941 101),Z3199,Z4122⟩⟩,⟨⟨Z157,Z1288,Z2332,Z3517⟩,⟨Z495,(R u32 Z1511 32),(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨(R (R u15 Z748 15) u16 16),Z1774,(R u121 Z2936 121),Z3945⟩,⟨Z1041,Z2011,Z3247,(R (R Z4150 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨(R Z298 u69 69),(R (R Z1363 u28 28) u59 59),Z2372,Z3601⟩,⟨(R u15 Z525 15),(R u32 Z1557 32),Z2636,Z3817⟩,⟨Z925,(R (R Z1844 u44 44) u52 52),(R u124 (R u108 Z3097 108) 124),Z4034⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u108 Z2204 108),Z3417⟩,⟨(R u65 Z434 65),Z1393,Z2394,Z3653⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1608 32),Z2753,Z3876⟩,⟨(R Z957 u17 17),(R u37 Z1908 37),Z3166,Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),(R u108 Z2271 108),Z3488⟩,⟨Z473,(R u85 Z1482 85),(R u108 Z2462 108),Z3713⟩,⟨Z690,Z1754,(R (R Z2830 u53 53) u56 56),Z3923⟩,⟨Z1001,(R u37 Z1962 37),(R Z3209 u122 122),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R (R Z1311 u28 28) u58 58),Z2340,Z3524⟩,⟨Z501,(R u32 Z1515 32),Z2580,Z3763⟩,⟨Z883,(R Z1791 u33 33),(R u121 Z2940 121),Z3952⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2029,Z3259,(R (R Z4164 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R u108 Z2158 108),Z3333⟩,⟨Z391,(R Z1367 u59 59),Z2377,Z3615⟩,⟨Z532,(R u32 (R u15 Z1561 15) 32),Z2643,Z3825⟩,⟨(R Z930 u81 81),Z1854,(R u57 Z3111 57),Z4042⟩⟩,⟨⟨Z88,Z1182,(R u124 (R u108 Z2252 108) 124),Z3436⟩,⟨(R u65 Z450 65),Z1428,(R u15 Z2401 15),Z3660⟩,⟨(R u108 Z600 108),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2776 u53 53) u56 56),Z3881⟩,⟨Z969,(R u37 Z1915 37),(R (R Z3181 u58 58) u64 64),Z4106⟩⟩,⟨⟨Z139,(R Z1256 u17 17),(R u37 Z2291 37),Z3505⟩,⟨Z477,(R u85 Z1490 85),(R u108 Z2480 108),Z3719⟩,⟨Z718,(R Z1759 u97 97),Z2852,Z3931⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),Z4134⟩⟩,⟨⟨Z177,Z1319,Z2344,Z3551⟩,⟨Z507,Z1525,(R Z2591 u122 122),Z3776⟩,⟨Z898,Z1808,(R u121 Z2944 121),Z3959⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2096 121),(R u124 Z3291 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1140 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3341⟩,⟨Z401,Z1375,Z2385,Z3620⟩,⟨Z554,(R u15 Z1572 15),Z2677,Z3840⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3132 121),Z4053⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1196 32),(R u124 (R u108 Z2259 108) 124),Z3446⟩,⟨Z462,(R u124 Z1435 124),(R Z2430 u79 79),Z3666⟩,⟨Z612,Z1723,Z2798,Z3886⟩,⟨Z980,(R u101 Z1936 101),Z3187,Z4113⟩⟩,⟨⟨Z150,(R u121 Z1274 121),(R u101 Z2320 101),Z3510⟩,⟨Z484,(R u32 Z1501 32),(R u121 Z2516 121),Z3742⟩,⟨Z722,Z1765,(R u57 Z2925 57),Z3938⟩,⟨Z1037,(R u101 Z1996 101),(R Z3237 u59 59),Z4141⟩⟩,⟨⟨Z186,Z1331,Z2348,Z3568⟩,⟨Z515,Z1543,Z2613,Z3784⟩,⟨Z903,Z1818,(R u124 (R u121 Z3028 121) 124),Z4022⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R (R Z3314 u96 96) u120 120),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1106 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322⟩,⟨(R Z270 u5 5),(R Z1340 u122 122),Z2365,Z3577⟩,⟨Z520,Z1553,Z2630,Z3810⟩,⟨Z922,(R Z1840 u44 44),(R u121 Z3039 121),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1157 85),(R u108 Z2200 108),Z3378⟩,⟨(R u1 Z408 1),Z1390,Z2390,Z3649⟩,⟨(R (R Z586 u16 16) u28 28),(R (R Z1602 u79 79) u96 96),(R u124 Z2688 124),Z3873⟩,⟨Z946,Z1905,(R u121 Z3150 121),Z4058⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1232 u96 96) u120 120),(R u124 (R u108 Z2266 108) 124),Z3463⟩,⟨Z470,(R u21 Z1458 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨(R (R Z670 u69 69) u79 79),Z1732,Z2823,(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z988 u81 81),(R u37 Z1959 37),(R Z3205 u122 122),Z4123⟩⟩,⟨⟨Z158,Z1296,Z2333,Z3519⟩,⟨Z496,(R u32 Z1512 32),(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨(R (R u15 Z749 15) u16 16),Z1782,(R u121 Z2937 121),Z3949⟩,⟨(R u21 Z1044 21),Z2016,Z3251,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1111 85),(R u108 Z2144 108),Z3328⟩,⟨(R Z323 u5 5),(R (R Z1364 u28 28) u59 59),Z2374,Z3602⟩,⟨Z528,(R u32 Z1558 32),Z2639,Z3820⟩,⟨Z927,(R u108 Z1846 108),(R u124 (R Z3100 u122 122) 124),Z4038⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u108 Z2205 108),Z3432⟩,⟨(R u65 Z441 65),Z1422,(R u15 Z2395 15),Z3654⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2770,Z3878⟩,⟨(R Z959 u17 17),(R u37 Z1910 37),Z3168,Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2276,Z3495⟩,⟨Z474,(R u85 Z1484 85),(R u108 Z2466 108),Z3715⟩,⟨(R Z694 u16 16),Z1755,Z2849,Z3924⟩,⟨(R Z1010 u28 28),(R u37 Z1969 37),(R Z3210 u122 122),Z4131⟩⟩,⟨⟨Z162,(R (R Z1312 u28 28) u58 58),Z2341,Z3525⟩,⟨Z502,(R u32 Z1516 32),Z2586,Z3764⟩,⟨Z894,Z1797,(R u121 Z2941 121),Z3953⟩,⟨(R u85 Z1060 85),(R Z2034 u56 56),Z3260,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1131 21),(R Z2168 u122 122),Z3335⟩,⟨Z395,Z1368,Z2379,Z3616⟩,⟨Z541,(R u32 Z1562 32),Z2644,Z3830⟩,⟨(R Z931 u81 81),(R u108 Z1859 108),(R u57 Z3112 57),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z89 1),(R u32 Z1187 32),(R u108 Z2253 108),Z3437⟩,⟨Z455,(R u124 Z1429 124),Z2411,Z3661⟩,⟨(R u108 Z604 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2777 u53 53) u56 56),Z3882⟩,⟨Z970,(R u101 Z1932 101),(R Z3183 u58 58),Z4107⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u101 Z2304 101),Z3506⟩,⟨Z478,(R u85 Z1493 85),Z2488,Z3721⟩,⟨Z719,(R Z1760 u97 97),(R (R Z2855 u117 117) u120 120),Z3932⟩,⟨Z1017,(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z178,Z1322,Z2345,Z3557⟩,⟨Z509,Z1532,(R Z2593 u122 122),Z3778⟩,⟨Z899,Z1810,(R (R u121 Z2945 121) u122 122),Z3960⟩,⟨Z1076,(R u121 Z2100 121),Z3293,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3351⟩,⟨Z402,Z1381,(R u15 Z2386 15),Z3632⟩,⟨Z558,(R u15 Z1573 15),(R u124 Z2681 124),Z3854⟩,⟨Z941,(R u101 Z1889 101),(R u121 Z3137 121),Z4054⟩⟩,⟨⟨(R u1 Z100 1),(R u32 Z1199 32),(R u124 (R u108 Z2261 108) 124),Z3449⟩,⟨Z463,(R u124 Z1436 124),Z2435,Z3668⟩,⟨(R u15 Z619 15),Z1724,Z2799,Z3895⟩,⟨Z981,(R u101 Z1937 101),Z3188,Z4114⟩⟩,⟨⟨Z151,(R u121 Z1277 121),(R u101 Z2322 101),Z3512⟩,⟨Z486,(R u32 Z1503 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3745⟩,⟨Z723,Z1770,(R u57 Z2927 57),Z3939⟩,⟨Z1038,(R u101 Z1997 101),Z3241,(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨Z189,(R Z1336 u122 122),Z2353,Z3569⟩,⟨Z516,Z1544,(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨(R Z904 u17 17),Z1822,(R u124 (R u121 Z3029 121) 124),Z4024⟩,⟨(R u21 Z1083 21),(R Z2112 u97 97),Z3317,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
