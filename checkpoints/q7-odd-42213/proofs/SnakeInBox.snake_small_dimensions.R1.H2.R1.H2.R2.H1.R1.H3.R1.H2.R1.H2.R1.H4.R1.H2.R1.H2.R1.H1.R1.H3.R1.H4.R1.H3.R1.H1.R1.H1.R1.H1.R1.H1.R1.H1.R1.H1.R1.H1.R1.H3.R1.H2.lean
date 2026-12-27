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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 127007486189767) (lf 60480052314150)) (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 16040845519) (lf 16712130775)) (node (lf 86321931657363) (lf 101717107957927) (lf 14295834777) (lf 141304359002361)) (node (lf 1286173) (lf 139100905971885) (lf 69825498701903) (lf 3211591))) (node (node (node (lf 2508919334607006007301) (lf 109962437656616) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 22542538801160) (lf 43985364615176) (lf 128108608659625)) (node (node (lf 918828892453707908) (lf 1884262) (lf 918828892453707908) (lf 918828892453707908)) (lf 11215841098488869093392) (lf 1008921229322158224) (lf 8523833403)) (node (lf 1237015) (lf 136901614297257) (lf 8255168603) (lf 3350935)) (node (lf 6375858199) (lf 69823216705591) (lf 1008928926708973774) (lf 3195229))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 6241787981) (lf 139104127590573)) (node (lf 1204243) (lf 12282388627) (lf 117112149942421) (lf 563017030879117372)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 68725987057749) (lf 3195173)) (node (lf 55528088969221) (lf 507952) (lf 17248821409) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 125357748158536) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 5436465223) (lf 1007667)) (node (lf 46730922074131) (lf 103915996881045) (lf 122609976533143) (lf 69827176546366)) (node (lf 10805780631) (lf 68723570860061) (lf 139103322218701) (lf 3211569)) (node (lf 1026915284316102788) (lf 117111747289221) (lf 130307497681093) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 127007486173319) (lf 131407143526599)) (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 53331750412361) (lf 17114783927)) (node (lf 86321931657349) (lf 100617327796375) (lf 16711950489) (lf 141304291885304)) (node (lf 51129237020685) (lf 1135011022429847708) (lf 6376087639) (lf 3162443))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 128106595147913) (lf 136904835899561)) (node (node (lf 113261375783055) (lf 2031736) (lf 113261375783055) (lf 113261375783055)) (lf 1466419) (lf 14295916691) (lf 16980599003)) (node (lf 1677910023) (lf 136901614280857) (lf 14967070931) (lf 3326217)) (node (lf 51681207468046) (lf 8523341871) (lf 6510329948) (lf 3342685))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 5167947789) (lf 138554371571884)) (node (lf 3422740499) (lf 33538661834789) (lf 1761367) (lf 139105067180253)) (node (lf 118209782161559) (lf 12819325107) (lf 68725987057693) (lf 3326245)) (node (lf 10773348927599370608644) (lf 55530505183301) (lf 194620404039779) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 138551887888456) (lf 40134925950981) (lf 40134925950981)) (lf 15906218125) (lf 6375989319) (lf 2023651)) (node (lf 29139004497941) (lf 846776247694688404) (lf 16711868629) (lf 141304358887647)) (node (lf 12416458905) (lf 4094009373) (lf 121510330736797) (lf 3178813)) (node (lf 25841275035655) (lf 1026932878649892996) (lf 1062977070778040516) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 7379454317793297612932) (lf 136354475212896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 53331750363153) (lf 2039929)) (node (lf 117110136316053) (lf 9076653869361651925142) (lf 1117015867253227672) (lf 3162371)) (node (lf 103914654638235) (lf 8523341883) (lf 8523604055) (lf 3293515))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 745551) (lf 1049465172316979368)) (node (node (lf 114909770817679) (lf 139654620758136) (lf 114909770817679) (lf 114909770817679)) (lf 3959873587) (lf 981902380739747986) (lf 1144052860663316666)) (node (lf 47830433718279) (lf 1116994424494424216) (lf 9224371956933029675162) (lf 3178773)) (node (lf 123705863905425) (lf 139650796044470) (lf 15101321425) (lf 3228003))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 15906513101) (lf 1648378493358686254)) (node (lf 14161191059) (lf 32988906012708) (lf 5839044630) (lf 139104127525053)) (node (lf 1253401) (lf 16845856923) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 99517145063557) (lf 55531042086981) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 125358553464916) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 6375989263) (lf 2056403)) (node (lf 46732801155093) (lf 34638307680279) (lf 15101255833) (lf 140204578824383)) (node (lf 3959660571) (lf 68723570810925) (lf 9298167940976811278492) (lf 3350935)) (node (lf 56627600613383) (lf 56630151028807) (lf 1062977070777794724) (lf 116558433779736)))) (node (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 44535120437257) (lf 9076870068535266164902)) (node (node (lf 95117487743109) (lf 1867876) (lf 95117487743109) (lf 95117487743109)) (lf 3288703017) (lf 114912724066449) (lf 8523849851)) (node (lf 117110136283269) (lf 101717107974313) (lf 1794139) (lf 3252619)) (node (lf 8117414157133615939724) (lf 516143) (lf 140202833862871) (lf 3244369))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 385069) (lf 1794255) (lf 68726792429613)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 6174711828) (lf 68726792364093)) (node (lf 47832446984211) (lf 4094124059) (lf 53332555816989) (lf 3293461)) (node (lf 29140078370853) (lf 4161241136) (lf 17248821469) (lf 3195245))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 15906611405) (lf 131407143362735)) (node (lf 7748434236364146507923) (lf 101716973740197) (lf 14967038103) (lf 1139548160517701820)) (node (lf 1677901832) (lf 4094124061) (lf 139103053766813) (lf 3244331)) (node (lf 125906229502117) (lf 11953940565911115702276) (lf 59380406698052) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 138552693194836) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 14027448463) (lf 1728691)) (node (lf 46732801122309) (lf 34088551858198) (lf 15101239497) (lf 9445881521099733975230)) (node (lf 102265051635858) (lf 103916399665309) (lf 6510338139) (lf 3260741)) (node (lf 10847144907794660253702) (lf 56630687883271) (lf 61029808136231) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 92369446043676) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 127008023060679) (lf 131407277777095)) (node (node (lf 110510650499205) (lf 1753174) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 14966972559) (lf 16712130743)) (node (lf 99516071190675) (lf 105015777091751) (lf 16711852185) (lf 141304359002337)) (node (lf 33537051025429) (lf 139100905971869) (lf 6510338127) (lf 3227975))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 26391030841352) (lf 13490512069) (lf 136904835915945)) (node (node (lf 3154255887) (lf 136354877866086) (lf 3154255887) (lf 3154255887)) (lf 97318390276241) (lf 1008921229187940496) (lf 8255135803)) (node (lf 1677910035) (lf 136901614297241) (lf 549490837760466970) (lf 3178761)) (node (lf 34086605471758) (lf 4228309039) (lf 1843297) (lf 3244381))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 7315529805) (lf 130307497500845)) (node (lf 1543675923) (lf 12550824083) (lf 14832803989) (lf 68726725247036)) (node (lf 100615582834835) (lf 12819341499) (lf 53332555767837) (lf 3227941)) (node (lf 55528894341157) (lf 491568) (lf 9445746397716005126304) (lf 3244399))) (node (node (node (lf 13745036271621) (lf 126457259802696) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 6376005711) (lf 811059)) (node (lf 46731190509587) (lf 846777897163571364) (lf 9076798001593970114710) (lf 69827176415294)) (node (lf 10268893321) (lf 4094074925) (lf 123709890863261) (lf 3244337)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 130307766132901) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 127008023044231) (lf 131407143526567)) (node (node (lf 110512261177481) (lf 125359358771296) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 53331750412305) (lf 16577781975)) (node (lf 99516339658901) (lf 105015642742935) (lf 16711753881) (lf 141304291885280)) (node (lf 51131384569877) (lf 1564735) (lf 8523604059) (lf 3195211))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 128104447402121) (lf 13490495625) (lf 128108474212521)) (node (node (lf 113261375774854) (lf 2064508) (lf 113261375774854) (lf 113261375774854)) (lf 3691421747) (lf 14698602707) (lf 16980598971)) (node (lf 3691192343) (lf 136901614182553) (lf 16846151899) (lf 3244303)) (node (lf 88521223381137) (lf 140200551866551) (lf 6510329936) (lf 3318163))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 7315628109) (lf 1957999)) (node (lf 225194276496244755) (lf 33538661834773) (lf 52232641372183) (lf 139105067180221)) (node (lf 118209782145171) (lf 12819325083) (lf 68725718556749) (lf 3162407)) (node (lf 99517413531813) (lf 55531042054213) (lf 15504023779) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 139651399532616) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 7449731143) (lf 2023635)) (node (lf 46731190542357) (lf 846777897163456660) (lf 14430150809) (lf 141304358887615)) (node (lf 12416393353) (lf 8389107757) (lf 139103053717661) (lf 3195197)) (node (lf 56628003282983) (lf 1026937276964839556) (lf 1062977070778040484) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 7379454317793767399558) (lf 138553498501216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3288719401) (lf 12396576851988690042896) (lf 17249018041)) (node (lf 99516339626117) (lf 9076626847213796245654) (lf 1117010369560772760) (lf 3187075)) (node (lf 121508719730829) (lf 4228309039) (lf 8523604047) (lf 3342667))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 181425459019852) (lf 1117020815994978472)) (node (node (lf 97316510998665) (lf 139654889193596) (lf 97316510998665) (lf 97316510998665)) (lf 3691405331) (lf 1744981) (lf 2072701)) (node (lf 47832447000599) (lf 1531963) (lf 1810525) (lf 3195157)) (node (lf 123156108116120) (lf 139650796044462) (lf 17248821471) (lf 3309923))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 14832738501) (lf 1648386740299874350)) (node (lf 10403111059) (lf 32988906012692) (lf 51682885550102) (lf 1153060609606910172)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 125906229469349) (lf 55531042021381) (lf 59930162520101) (lf 3309947))) (node (node (node (lf 79790579942186610048679940) (lf 126458065109076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 14027448519) (lf 2056371)) (node (lf 29139004465157) (lf 30239992635415) (lf 16711868617) (lf 140203773386943)) (node (lf 6107144219) (lf 68723570810909) (lf 1826911) (lf 3178821)) (node (lf 56628540203047) (lf 56630687899719) (lf 1892455) (lf 117657945423896)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 43985364631620) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 123709085556881) (lf 8389615707)) (node (lf 6641530511650192507012) (lf 101717107974297) (lf 6376104027) (lf 3260675)) (node (lf 8117414155484147122316) (lf 8523341871) (lf 140202833862863) (lf 3293521))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 14631420108) (lf 1639370194458083372)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 5704810516) (lf 68727664902236)) (node (lf 3691175943) (lf 8254890043) (lf 68725718605909) (lf 3326229)) (node (lf 55528357437477) (lf 4161241136) (lf 15101304993) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 116561655005256) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 15906480269) (lf 131407076245678)) (node (lf 1220629) (lf 103916265447589) (lf 16577650887) (lf 1153060608667254972)) (node (lf 1677885448) (lf 8389107771) (lf 123709890928845) (lf 3260715)) (node (lf 125905692565637) (lf 125907840344261) (lf 59380406698020) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 14966972615) (lf 1126035161941164210)) (node (lf 83417800140907063963435012) (lf 30239925518358) (lf 16711950549) (lf 9445881521099197104318)) (node (lf 119857237680274) (lf 139100906021045) (lf 53332690001999) (lf 3293509)) (node (lf 10847144912193109417990) (lf 12027664488512367419398) (lf 60480052543558) (lf 1245208))))) (node (node (node (node (node (lf 155655) (lf 98966515908636) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 127007083520135) (lf 131407277777063)) (node (node (lf 92919001325701) (lf 136353804124246) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 16040714383) (lf 17114783975)) (node (lf 99516339626131) (lf 105015777091735) (lf 16711950537) (lf 141304358969569)) (node (lf 51129237069845) (lf 139100905906333) (lf 8523620447) (lf 3293511))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 26391030824968) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 9961593105863934074886) (lf 138553901154406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318457409704) (lf 14430150867) (lf 13946306041455445753914)) (node (lf 30238247673875) (lf 101716973658265) (lf 14832853203) (lf 3211529)) (node (lf 51678791516174) (lf 69823216672815) (lf 53332690051153) (lf 3277149))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 6241755205) (lf 139104127393965)) (node (lf 1812111379) (lf 837769598330101906) (lf 14295802005) (lf 141304224768237)) (node (lf 118207768879251) (lf 12685107355) (lf 68725987057741) (lf 3260709)) (node (lf 55528894275589) (lf 1613893) (lf 1859683) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 1638472) (lf 22541666164741) (lf 22541666164741)) (lf 12684992653) (lf 7449747535) (lf 8188084274)) (node (lf 46732801122323) (lf 846777897163571348) (lf 15101255893) (lf 69826371108926)) (node (lf 10805780629) (lf 4094074909) (lf 139103322218653) (lf 3227955)) (node (lf 1368103) (lf 125908377182341) (lf 128108474179749) (lf 1179664)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 963883583378350214) (lf 127008828350631)) (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 53331750395977) (lf 16577781943)) (node (lf 117108525703317) (lf 7010591510958326464662) (lf 1117015867253227720) (lf 141304291852512)) (node (lf 51131384569869) (lf 4228341815) (lf 69825364418639) (lf 3244363))) (node (node (node (lf 11074117765) (lf 1376296) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 44533509398543) (lf 2080894) (lf 44533509398543) (lf 44533509398543)) (lf 3959857203) (lf 14430134419) (lf 17114816731)) (node (lf 5838675991) (lf 833265998702641304) (lf 14698569883) (lf 3293455)) (node (lf 123705863938201) (lf 140200551833775) (lf 6510313552) (lf 3162467))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 6241755149) (lf 69826438291535)) (node (lf 10134659219) (lf 29140480991253) (lf 6308945990) (lf 141304224653501)) (node (lf 118209782145159) (lf 16845889723) (lf 51132995575837) (lf 3211559)) (node (lf 95119098552453) (lf 46734143692805) (lf 15436906723) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 117661971955796) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 5302181903) (lf 2023603)) (node (lf 29138736029701) (lf 1499191) (lf 15101255881) (lf 141304358756543)) (node (lf 6789122479188201341064) (lf 8389107741) (lf 139103053652125) (lf 3277117)) (node (lf 30239321546759) (lf 1630279) (lf 1044961022799544484) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 1277980) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 40136939708425) (lf 8781695141208057757862)) (node (node (lf 7379454317793767399556) (lf 139653010145376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 26941189333009) (lf 12396644407632502292496) (lf 1153058410315186360)) (node (lf 117108525670533) (lf 9076653869361651826838) (lf 1117015867253129368) (lf 3195139)) (node (lf 6936696433977169445004) (lf 516151) (lf 140202833862875) (lf 3178833))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 1695949) (lf 1941613)) (node (lf 6493974569610265067656) (lf 3959840787) (lf 51132995510293) (lf 68727732019293)) (node (lf 3691175955) (lf 4228358203) (lf 53332555817045) (lf 3227925)) (node (lf 123156108116112) (lf 139650796011694) (lf 15101321377) (lf 3342691))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 15906480325) (lf 140203773452495)) (node (lf 14161207443) (lf 29140413874196) (lf 14430134471) (lf 1153060609606910140)) (node (lf 1677901844) (lf 1548349) (lf 139103322218715) (lf 3162411)) (node (lf 125905424130181) (lf 11953868503918762827780) (lf 55531981545509) (lf 3342715))) (node (node (node (lf 79791760533807327459983364) (lf 1736788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 14966989007) (lf 1859795)) (node (lf 46731190509573) (lf 34638307581975) (lf 14430052505) (lf 9445881521099734106334)) (node (lf 10404369013426366930962) (lf 68723570745373) (lf 53332690034775) (lf 3195205)) (node (lf 56628540137479) (lf 47833655336967) (lf 61029808365639) (lf 123155503644696)))) (node (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 216195324652584968) (lf 40136872591368) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 123709085524113) (lf 8389615675)) (node (lf 7822122132367603810436) (lf 136901614297269) (lf 8255152219) (lf 3293443)) (node (lf 8117414157133615890572) (lf 1040447) (lf 140202699612375) (lf 3342673))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 1679437) (lf 1639378441399271468)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 50583239688212) (lf 68727664902204)) (node (lf 5838659591) (lf 4228341811) (lf 51133398294557) (lf 3326235)) (node (lf 29139809902597) (lf 507964) (lf 123709890896033) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 117661166649416) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 8707854109071898083468) (lf 139654017433774)) (node (lf 15944596496403) (lf 103916265447573) (lf 14430036119) (lf 2089087)) (node (lf 88520954929301) (lf 33539064504349) (lf 139103322218709) (lf 3309867)) (node (lf 125906229436549) (lf 125907571875973) (lf 55531914428452) (lf 98965710602256))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 4058562945784431820814) (lf 16040714439) (lf 17114800375)) (node (lf 83418980732527781374738436) (lf 34088551759894) (lf 15101239449) (lf 9445881518900173848766)) (node (lf 119859250954395) (lf 139100906021021) (lf 69825498701911) (lf 3342661)) (node (lf 100617059377319) (lf 12027736546106405347334) (lf 60480052543526) (lf 136349643374616))))) (node (node (node (node (node (lf 141838207991812) (lf 100066027552796) (lf 141838207991812) (lf 141838207991812)) (lf 127004935774343) (lf 127008023109831) (lf 128108608413863)) (node (node (lf 110512261111941) (lf 138552827412566) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 1712209) (lf 17114783959)) (node (lf 117110136283283) (lf 101717107859607) (lf 15101141145) (lf 141304224751841)) (node (lf 51131384569883) (lf 851282596235411612) (lf 69825364451415) (lf 3342663))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 13490512009) (lf 136904835899593)) (node (node (lf 113809185431687) (lf 139653412798566) (lf 113809185431687) (lf 113809185431687)) (lf 97318457409680) (lf 14698586323) (lf 17114833147)) (node (lf 47830433718291) (lf 136901614280873) (lf 16846135515) (lf 3227913)) (node (lf 51681207468054) (lf 8523341879) (lf 53332622934096) (lf 3293533))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (lf 12483674284) (lf 7315497029) (lf 130307430383788)) (node (lf 3422724115) (lf 1482805) (lf 990909030104334484) (lf 141304224768189)) (node (lf 100615582834823) (lf 16845873339) (lf 53332555702301) (lf 3309861)) (node (lf 10773348923201055662084) (lf 46734412161093) (lf 6913040483) (lf 3309935))) (node (node (node (lf 40133852209157) (lf 136352864600136) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 5436465167) (lf 2056439)) (node (lf 15944596496389) (lf 828761849185206420) (lf 14430150857) (lf 141304358985919)) (node (lf 10805780617) (lf 8389107765) (lf 139103053717709) (lf 3309875)) (node (lf 30239724216359) (lf 954875284611965060) (lf 130307497435301) (lf 138548129792016)))) (node (node (node (node (lf 9798992004) (lf 123155772080156) (lf 9798992004) (lf 9798992004)) (lf 819750800968704134) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 7379382255801213173892) (lf 1835104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452239) (lf 53331750395921) (lf 16577650871)) (node (lf 99516071190661) (lf 9076653869361651925158) (lf 1008923978503880856) (lf 141304157634784)) (node (lf 270231922305826828) (lf 516155) (lf 6376054863) (lf 3260747))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 647245) (lf 1117020816129425608)) (node (node (lf 360314359609671692) (lf 138555109113976) (lf 360314359609671692) (lf 360314359609671692)) (lf 3557187603) (lf 14698569875) (lf 17114816699)) (node (lf 30238247673863) (lf 1116994424628641944) (lf 16846119067) (lf 3326223)) (node (lf 123705863938193) (lf 105015844192430) (lf 15101321437) (lf 3195235))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 14027432133) (lf 69826438291503)) (node (lf 10403094675) (lf 33538661720085) (lf 6308945942) (lf 141304224522429)) (node (lf 963853893275631750) (lf 12550824091) (lf 68725718556701) (lf 3227943)) (node (lf 125905692598437) (lf 55530236715013) (lf 1876069) (lf 3195259))) (node (node (node (lf 40134926016521) (lf 123159530176596) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 7449862223) (lf 2056419)) (node (lf 46730922074117) (lf 34638307680295) (lf 16711950551) (lf 140204578824415)) (node (lf 1946378259) (lf 33538661785629) (lf 9298167940976811344076) (lf 3309885)) (node (lf 56628540153895) (lf 47834058006599) (lf 1062975421309026468) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 44535120453641) (lf 9076843046387410583718)) (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 114912858284177) (lf 2056315)) (node (lf 117110136348821) (lf 9076653868811560468630) (lf 1117015867118911640) (lf 3227907)) (node (lf 8117288054694580748428) (lf 8523341879) (lf 123710025162959) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 1794253) (lf 68726792429645)) (node (lf 7674566190327676371080) (lf 11289668611578937106450) (lf 6174711876) (lf 68727731888189)) (node (lf 5838659603) (lf 4094124083) (lf 68725987057755) (lf 3277077)) (node (lf 1351717) (lf 4228358193) (lf 15101305041) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3984766962290204639244) (lf 13758931085) (lf 140203773452463)) (node (lf 14161240211) (lf 32988905898004) (lf 14967038151) (lf 1153060609606779068)) (node (lf 13745371906056) (lf 4094124085) (lf 139103053766869) (lf 3195179)) (node (lf 99517413499013) (lf 11953940561512800755716) (lf 59930162274341) (lf 83572547584016))) (node (node (node (lf 79791760605864921497911300) (lf 136353669906516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154436111) (lf 16040730831) (lf 1859763)) (node (lf 46732801187861) (lf 34088551858214) (lf 16711868569) (lf 9445881521099734106302)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 69825498701915) (lf 3227973)) (node (lf 10846928735012546469894) (lf 56630687948871) (lf 56631493189671) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 26391030841380) (lf 43985364631560) (lf 128108608659657)) (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 3288670225) (lf 1008921229322191048) (lf 8523833435)) (node (lf 7822230218758660702340) (lf 101717107875993) (lf 6241869851) (lf 3326211)) (node (lf 4228079639) (lf 4228341815) (lf 140202699579599) (lf 3178845))) (node (node (node (lf 4764803079) (lf 1474612) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 5436448837) (lf 139104127590605)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 14832804051) (lf 68727664771132)) (node (lf 5838921751) (lf 8254906427) (lf 53332555767885) (lf 3178789)) (node (lf 55528894308389) (lf 4161241136) (lf 15101206689) (lf 3342701))) (node (node (node (lf 40133852209159) (lf 123158724870216) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 1695823) (lf 1007715)) (node (lf 29138736029715) (lf 101716973625493) (lf 118211661586583) (lf 69827176546398)) (node (lf 88520954929289) (lf 68723570860085) (lf 123709890928797) (lf 3326251)) (node (lf 810742502202318980) (lf 125908377247941) (lf 59380406452260) (lf 109960827043856))) (node (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 13893165199) (lf 16712130791)) (node (lf 83418980840616371454885892) (lf 105015777091763) (lf 16711852233) (lf 9408965512754617893054)) (node (lf 119859250946194) (lf 103915996946589) (lf 6510338135) (lf 3162439)) (node (lf 96218610196615) (lf 12027736550504854511622) (lf 56631426072614) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133245ac3950779 0x15ec26648b787e6 0x19b418a48b987ee 0xdfc175430d861a) (w 0xc420ebc11303ae 0x74417543158572 0x1a6437148bb8226 0x22fe312842c917b)) (q (w 0xb4a460c57f09a5 0x231615588c381e2 0x552463c3f309a5 0x19400348c981e2) (w 0x79c17b48cb80ba 0x1d640e3823f074a 0x1c5c38987190e7e 0x184a1d2c0070e22))) (q (q (w 0x552466c66d0cee 0x72c32348cf8266 0x130422a82e903a6 0x1a241d748d18cf2) (w 0x5fa469c6f50df6 0xd160cb819d068a 0x1b8c46ac66105f1 0x236615582f891af)) (q (w 0x1a9c36948db827e 0x237e087800e91bb 0x1a6435f48e18206 0x239609f84d091c7) (w 0x4fc473c591099d 0x23ae09688c091d3 0x17ea476c70111b9 0x142c42d48ef8b8e)))) (q (q (q (w 0x140443b48f18a06 0x1fc2478c8f110ce 0x23c43fe87ef09fe 0x142c284885e91e3) (w 0x2244283886691e7 0x14143fa48f391e6 0x23d647987fd0fde 0x1b5a47bc7d10f15)) (q (w 0xe0436b48f98d4e 0x216a47dc7030d4e 0x225247ec50709fa 0x1b5247fc86b0a0e) (w 0x140442449018d4e 0xe5c3714903908e 0x241e38188f8920b 0x91a484c6ab06a5))) (q (q (w 0x19b4172490b8396 0x2024283880e921b 0x244615582d4921f 0x21d2489c6730da9) (w 0x1e4248ac83f0222 0x8fc219875d0f56 0x246615e82e4922f 0x41c007491b820e)) (q (w 0x247e0e582ea923b 0x1d7e11f87210ebd 0x1772490c6890621 0xe0c36b49238cc6) (w 0x249e1c583c0924b 0x24a640e831f1065 0x24a4192831b103d 0x24ae12c82469253))))) (q (q (q (q (w 0x1862496c2c1001d 0xb92497c2050d1a 0xeac12349318706 0x19f438086949267) (w 0x24de1938694926b 0x1b8a49cc6350db5 0x19e4189493b8d3e 0x1a24189493d8cd6)) (q (w 0x25062ac843a927f 0x8d23aec75d047d 0x24924a1c625040e 0x24b418949458aca) (w 0x25263478312928f 0x3a498c2b91261 0x21644a5c1470286 0xb1612282c4929b))) (q (q (w 0x10ea48ec1191239 0x1bfc385494f88b2 0x254e1cb82f692a3 0xcb24aac4550c91) (w 0x23dc3e049578602 0x256632888f78866 0x24124adc36d0785 0x25762be89530cc2)) (q (w 0x1bd24afc39d0781 0x1bc3eb49618d4e 0x25963e5871692c7 0x19224b3c0070eb2) (w 0x25a62f485ed04c6 0x192412e8263046d 0x1b3426282ea92d7 0x25b60e985eb0bda)))) (q (q (q (w 0x25be1bd8381048d 0x10cc00389650f19 0x25c600f822092cb 0x19ec188834d0d61) (w 0x242c17349738582 0x25de1f2896892eb 0x1e324bcc2ab05a1 0xae4173497b8f96)) (q (w 0x25fe2be84cc92fb 0x17a24c0c2bb048d 0x18fc2f549838c7e 0x261e355867a930b) (w 0xbda4c4c35505c9 0xaac17b498b8cc6 0xdf41c28246931b 0x25062b6894086fb))) (q (q (w 0x17724c7c2890155 0x1c8438f4991837e 0x1c8615e80d88e3f 0x8dc2f6825d12a9) (w 0x264e19381d30bd6 0x19ea4cac105001d 0xb644ab4997857e 0x2466082891892af)) (q (w 0x91a4ccc1051261 0x44c498499b857e 0x267e34c86ba933b 0x19ea4d0c3971319) (w 0x3dc25c49a38d52 0x15cc2d449a58a86 0x1afa4d4c541134f 0x150441f89ab86ce)))))) (q (q (q (q (q (w 0xa1c34a820f064e 0x26a437a86fd0d2e 0x183c30380550cfe 0xc0c4d386fc9353) (w 0x19fc4d486950a82 0xeba4d4c60f0c0e 0x1bf435782870606 0x13fc206847b0dea)) (q (w 0x26b602a886d0d2a 0x1bd24d7c4d70df9 0xebc1a689b189ae 0x1a544d782870606) (w 0x1ab42d049ad935a 0x26ce37e86f708f6 0x19ec23d85290b41 0xebc1a683490dea))) (q (q (w 0x1a544d982870606 0x168c33f89ad0992 0xd26306860f0c0e 0xd22294c4ff10e9) (w 0x1abc12343499352 0x26b609984d29353 0x257442949b38afa 0x26de0968158936b)) (q (w 0x10324dcc40110c9 0x26e602a89b90a52 0x20744ddc071136d 0x26fe4dd882c937b) (w 0x22b24dcc8831372 0x220c4dc8205136a 0x13a443a49b583ca 0xd243fd89b51373)))) (q (q (q (w 0x2706038841e936b 0x12da4e1c12102b1 0x3ac40249c58796 0x2726193883e938f) (w 0x272e303867f0d2a 0x27362f586350d75 0x273e4e583671189 0x273c42c86991355)) (q (w 0x272e4e582050a82 0x273e38c8717000d 0x6dc0df89cd113d 0xd9c16982d70cc2) (w 0x183430388310a82 0x1fec07883491396 0xf2c25e49cd936a 0x26d42a089aa93a3))) (q (q (w 0x3624e6c9cd0d32 0x19ec00786b10a5e 0x91416c82df03ba 0x1acc107832d13a7) (w 0xc7441f49d58d2a 0x2766038815a93af 0x20b44edc0710839 0x1ac24eec8990796)) (q (w 0x19ec0ef84370486 0xd4180831d07ce 0x18d42f585e913aa 0x275635986990d76) (w 0x277e2f683c5096d 0x211418e820f13a6 0x150425986b313aa 0x17ac4aa85ec93a7))))) (q (q (q (q (w 0x27562c285a892ab 0x143c26a84dd13a5 0xfb44ee85a30966 0x1fec4e589cd0822) (w 0x181c3068349136a 0x19fc34a867f00aa 0x25fc41b49b58c0e 0x272e1f688350806)) (q (w 0x21924aec95d1105 0x214c4ae89d38806 0x1a544e5831d03ca 0x181c33f89cd136a) (w 0x5621a4c349115a 0xd40ef49b580d6 0x20d41e5883a9397 0x27863af87c8939b))) (q (q (w 0x278e42783cb108d 0xc424f2c4470d75 0x25ca4f3c2091336 0xd400783e7086e) (w 0xb8a4b9c5e90bd6 0xd3433d49e98572 0x82412389e7057e 0x27b615e800e93d7)) (q (w 0x91a4f7c2e51176 0x168c38549f18402 0x27ce36e83490d66 0x25ce26e84d512e5) (w 0x8fa4fac0f11221 0x7644f4496792ce 0x27e622a83e693ef 0x17ac2f689fb8052)))) (q (q (q (w 0x25ca4fec1d31326 0x1ac4122820f063a 0x12b415e84370cf6 0x17ac01a800f07ce) (w 0x25f24b9c0550bd2 0xa7c10e49ff863a 0x87643280710fca 0xa2413f80b9105a)) (q (w 0x25cc35782471403 0xaf422784570cf6 0x3c1f38091095a 0xd40db81d303b2) (w 0x1540f285e90bd6 0x116c2288a0092e7 0x7943578649048e 0x12b415e867b115a))) (q (q (w 0x7640ee800f0122 0x28063598055036e 0x27fc10782410c91 0x17b422a83e70066) (w 0x1544b989fd1402 0x198416949738d66 0x26ac1b380f113fb 0x20fc501c5411403)) (q (w 0x181c33f89f312e6 0x100c25987fb0c1a 0x150450087fa92e7 0x1d663ac823e93e7) (w 0x1504502c9d11131 0x20841028846940f 0x100c50388649413 0x282e32f85d8940f))))))) (q (q (q (q (q (q (w 0x281a3c6c78d0865 0xde41234a0792e6 0xc9c4f7837986fe 0xb940e889ec93df) (w 0xde440a49ed85d6 0x19cc1a38974941b 0xc9c50689ec92eb 0x276a506c0550402)) (q (w 0x1c44164a0f8796 0x284e0ac88651423 0x2192507ca0f1131 0x100c1f68a0d13ba) (w 0x281c41f80eb01b6 0x25ce3fd897313e6 0x22b44f9c7011155 0x22ac35389b0940f))) (q (q (w 0xba24d8ca07115a 0x28361c189250ce6 0x26c6307867f1361 0xb6c50ac25f03bd) (w 0xd41f384530db6 0x89c4ab4a178bd2 0x285e31f8a1692af 0x277250cc0eb13a1)) (q (w 0x19ec354843b142e 0x89c25983ed12ae 0x19fc26a88650d2a 0x101c201860d0c0e) (w 0x3c40ad42278ff6 0x285e038883f12af 0x113c22b80910171 0x1a4c1134a1b806a)))) (q (q (q (w 0x287e0758814943b 0xb92510c03105c9 0xb1433d4a2384be 0x7744f586c5041e) (w 0x2c01a81db0bd2 0x286c10e42c58cfe 0x17a421d828904fe 0x27ac36286a9041e)) (q (w 0x285c15e81d90cf6 0x20b450782c5001e 0x1540f283ed10ca 0x101c20187fb0c1a) (w 0x135426e8227036e 0x876303867f143a 0x72c15e8987048d 0x89c4c6883e844f))) (q (q (w 0x8140f28853072e 0x15433f800f0402 0x27d441f42278c1a 0x81411381d110a6) (w 0x26c40db84d5043a 0x12ea10ec7fb12e6 0x268442942278796 0x25cc4d8820503ca)) (q (w 0xe0c40a42c5907e 0x1b1606d80eb13da 0x91c35582bb0cf5 0x1b411b87e50546) (w 0x1354362815b00b2 0x154162832710ca 0x8743fd84030c1a 0xb1633f86070402))))) (q (q (q (q (w 0x1b1617186c70cf5 0x9aa4c3c0f1138d 0x2ac05c49c78136 0x286e18e89e8942f) (w 0x1f6e038806d0fb5 0x1c5e38c87171195 0x17aa38cc31d0629 0x4ac17e48cb8c82)) (q (w 0x10ec4c289dc943b 0xc0433d86a913bb 0x232c5074a2587da 0xfb4512882d13d6) (w 0x101c30686070cfe 0x254a26ac4d509ba 0x263441f86c50552 0x19fc34a8853072e))) (q (q (w 0x250450646c583ca 0x56c06d80eb102a 0x1a4c4168071065a 0x274c26a86c5080e) (w 0x25cc4d8821d058a 0xcb6303860d0ff6 0x254c26ac6610dc5 0xcb425589dc8d8b)) (q (w 0xfb410e82c513a6 0x1fec203860d0c0e 0xb1629f84b6843b 0xcb63898711000d) (w 0x8764b9821d1155 0xbf2388c5430971 0x4cc2684713872a 0x19ea4b9c8571283)))) (q (q (q (w 0x4b40aa49b181aa 0x27761f688ea93a7 0x220a506c5430b51 0x8763fd821d13ba) (w 0x5624eec9ef041d 0x3c425c49ef825e 0x28963598a06941f 0x1032513c6a70ded)) (q (w 0x28ae4368a2989fe 0x2782516c4071105 0x1b8c13d86510722 0x26fc43249e18dbe) (w 0x1fec10e8529137f 0x28c62be88ac945f 0x103423d89ad12c2 0x13241f6852910a6))) (q (q (w 0x183c02a8a2f040a 0x14a633f821d0ff6 0x21d42748a2d1455 0x14a610e80550a52) (w 0x21d24d6c2ab05f5 0x155c21d4a2b843a 0x26fc44145578ace 0x28ac27484ff145b)) (q (w 0xef2517c2050ff6 0x25744294a33873a 0x28ac0f28a2f09d2 0x14a629486b3140e) (w 0xaf42638029001d 0x96c17382370cf2 0x257648e89ed0396 0x19ec0e884a9001d)))))) (q (q (q (q (q (w 0x25744c0891d05ce 0x10d421c89dd0ae2 0x25d427484ff081a 0x814100832713da) (w 0x247430686070cfe 0x14a4416857180aa 0xf942f6495d8b46 0x277603888649303)) (q (w 0xfb44f6c9411105 0x26ec4254a2f8ff6 0x25743fd8a2f108e 0x257627484ff0412) (w 0x254201ac035001d 0x11ec12383470686 0x97c27484ff081a 0xae44ff869505ca))) (q (q (w 0x15c44ae820f063a 0x1542d1867f123a 0x15c6294860f0c0e 0x254613383470711) (w 0x87610e857110e9 0x56a2b8c3670d79 0x13a4515495d81da 0x28de02a8a28946b)) (q (w 0x8dc4164a3989d2 0x28e42038a2e9477 0x562517c8531456 0xaa41884a3980e2) (w 0x28fe29488aa947b 0x1ac2520c1a10779 0x27ac18882430dce 0x284a4f5c6730ce2)))) (q (q (q (w 0x1a4c4f54a138242 0x28dc21c84011426 0x28ac294860d0cfe 0x28d43fd8a2f040a) (w 0x27ae1c583bc8c1b 0x18342d1870b0dfe 0x11ec294860f0cfe 0x19ea306ca3f06ce)) (q (w 0x20d2509c4a90582 0x1fec3068837137a 0x8762008407043a 0x87610e8205145d) (w 0x20ba306c973110d 0x21a430683211376 0x8741a48695110e 0xfb433f84070802))) (q (q (w 0x87629487fb0c0e 0x28ac10e84e91451 0x27424f421d80aa 0xd260d580b5017a) (w 0x17a203fc07f016d 0x12ac21d45299396 0x20de1ca898c8c1b 0xdcc4b9c0f705a5)) (q (w 0x26f61b382d086e7 0x10324e5c39d0dc5 0xd3c33d4a298a16 0x15fc266434f86a2) (w 0x28ae44183ed06a3 0xf0a517c085001d 0x140c43a4a35853e 0x87427b8a2a946f))))) (q (q (q (q (w 0x28ae12f8388843b 0x26bc37e847b1451 0x28fe28488949453 0x1a54191832b041d) (w 0x15451f8a29050e 0x28fe282888e9453 0x26bc37e847b081a 0x1fec4f68852935f)) (q (w 0x13bc44749ed87da 0x27b610e89ed1487 0x19fc4f68303135d 0x1a5410e860f00aa) (w 0x28a445686070cfe 0x19fc303860f043a 0x26be18e86948c1f 0xf0a4f6c4550bd5))) (q (q (w 0x1c144474a2986ce 0x183e10e860f115a 0x176a4e5c5911395 0x1afa522c2d50cc6) (w 0x10042874a478a9e 0x1c41114a49880e 0x293607588069497 0x245a527c54f0971)) (q (w 0xeca0b9c17102e6 0x185a528c2410486 0x294e33f861d0b96 0x29560058009029d) (w 0xe2252bc657048d 0xc408989e90686 0xae45108a1a94b3 0x296e0a5800e9443)))) (q (q (q (w 0x2976038806b0fbd 0x1e5c3bac7d10ee9 0xaec0f082e294bf 0x1541894a618486) (w 0x11f432e4a6380a6 0x1934327891694cb 0x29a62e5861294cf 0x29ae0f281210625)) (q (w 0xb9c17283431455 0x29b608582ea9457 0x2192537c209061d 0x1342538c88307e6) (w 0xa044954a7387e6 0x29d602586169257 0xb8a53bc1790a61 0x1a1430b4a798cee))) (q (q (w 0x29f633b82e694f7 0x17ba38fc71f000d 0x8341894a7f84ba 0x2a0e09f88529503) (w 0x24ca542c3430765 0x7741734933875a 0x2a2632586f6950f 0x1bdc545c28b061d)) (q (w 0x2a3634486a7075a 0xae418a82870625 0x199c3558247151f 0x2a4e2e385fc9523) (w 0xc52537c68d14dd 0x2a3c5424a958d1a 0x288c1734a97862a 0x2a6614f87e49447)))))))) (q (q (q (q (q (q (q (w 0x2a6e1b6854f11c5 0xc5254ec38b061d 0x171c2ff4a9f9266 0x272a551c3f31543) (w 0x9641524aa58d32 0xae454b82e4954f 0x2a7e3448a9e952f 0x2aa615c8a8d12dd)) (q (w 0xc3a555c0d10cf5 0x3dc5274aad80a2 0x21a41b68808955f 0x10cc4bd87769563) (w 0x199c37e497b87ae 0xf2c44e46fb8df6 0x9840f046fd90d2 0x1344c74ab3805a))) (q (q (w 0x1c663418718809b 0x25424c7c683135d 0x1f44a149518d96 0x26be18e8a209287) (w 0x279a389c13f0e25 0x1c7400349e78d1a 0x1c5638a80068e3b 0x8fa003c71b000d)) (q (w 0x1d5c11f471b8eaa 0x8fe3ad823e8eab 0xada3abc765056d 0x1e2421942b78ece) (w 0x1d963c584328eb7 0x10ca3b3c78f0865 0x1e4c21947898f22 0x1e2e3d885c88867)))) (q (q (q (w 0x17223c7c7b50b91 0x1ecc2e447918f5e 0x17263d685c88f27 0x1a923d6c7d50d49) (w 0x1f4c35247af8f9e 0x1d2e3e6874a8d4b 0x1c6a3bfc7cd0efd 0x1f343ad471b8f9a)) (q (w 0x17263e685c88eb7 0x1d02399c7d10e65 0x1f443b547418fa2 0x1e863e887a08ed7) (w 0x1c523d8c7d10f71 0x1f443aa47158fa2 0x1d963e887648eab 0x1eba3c8c7d10f21))) (q (q (w 0x1f2c39347af8fa2 0x1cd63e587348e4f 0x1d3a3a1c7cb0e85 0x1f2c3bb474f8f96) (w 0x1e0e3e587828eef 0x1e2a3abc7cb0ead 0x1f143a2478b8f96 0x1de63e287788e8b)) (q (w 0x8fa003c7c5000d 0x1f143b3423f8f8a 0x1cb63d5872c8ecf 0x1dea39cc7ab0e71) (w 0x1eac3c2477b8f56 0x1e6e3d5879a8f0b 0x1c723d3c7ab0f4d 0x1eac3c4471d8f56))))) (q (q (q (q (w 0x1cbe3b8872e8f13 0x1cf23a4c7710e91 0x1dc43a9473d8ee2 0x1ca63b887288ea7) (w 0xc3239dc7710e75 0x18a44c9477193ce 0x1ece33182d48f57 0x17ba3dac1bf1489)) (q (w 0x177a3dcc6c30c6a 0x248c16847c5837e 0xd9c40c47cb837e 0xab44b347cd86ca) (w 0xb4c0de87cf855e 0x4fc17c47d185ae 0x185a3eac3950fa7 0x279e10289938d1a))) (q (q (w 0x10ea510ca2b061d 0x1b5a522c5950b36 0x2ade3238ab584ce 0x236a55cc281054d) (w 0xe2417243a7874e 0x2aee33986af1446 0x2af60e982bd05cd 0xf0a55fc9331241)) (q (w 0x51c4904ac186ca 0x2b161b28a329587 0x2b1e41a83f31079 0x2b2637c828d075d) (w 0x1e22565c6a712c2 0x21aa566c58f0b12 0x1f52567c89f0796 0x2b4e4298ad18556)))) (q (q (q (w 0x51c0074ad5907e 0x2b660e882e695af 0x80c0074adb8572 0x2ade55b86d295bb) (w 0x131a56fc36d1169 0xc41714ae1878a 0x298653082bb15c7 0x2b961758ab30339)) (q (w 0x191a573c0eb02b5 0x27f435f4ae984c6 0x7ac0f8896693fb 0x2bb635386f895d7) (w 0x298615d8a6105c9 0x24ea577c125139d 0x39c0ad4af18aee 0x2bd60f78a9295e7))) (q (q (w 0x88a57bc5790b51 0x259a57cc15905ea 0x4bc38f4afb8562 0x56c0ac80ef01c2) (w 0x494070815495fb 0x2c0615982f895ff 0x14d425b4b03824a 0x2c1e2bb85a8960b)) (q (w 0x1a1c5764b098a6a 0x2c3629989389617 0x552587c53515ed 0x2c4e0708b118246) (w 0x16a258ac4590c8d 0x167421d4b178a66 0x2c6e35586d69633 0x8fe1bb823f0ed9)))))) (q (q (q (q (q (w 0x2c1a58ec0070e6d 0x7041ea4b078a72 0x55258fc5d90bb6 0x1d62590c12501ba) (w 0xe341c98af90e2e 0x2c841e183690782 0x2be612a823e8e2f 0xf02590c1ef0bfd)) (q (w 0x116436b4b23872a 0x2c9e06e871c964b 0x1082594c3550785 0x562595c0710796) (w 0x2bba596c05d0252 0x5fc0cc4aef825e 0x2cc62a085ac965f 0x8942ef806507a9))) (q (q (w 0x2cd634e86be9667 0x1a1c37f4b3786c2 0x296e0a68a5a9673 0x2cee13882730dc1) (w 0x2cf613882730dc9 0x56a59fc12912c9 0x1d943cb4b4181b6 0x2d1614f84929687)) (q (w 0xae41974b479686 0x882197c2eb05d2 0x2d2602e81590082 0x2d1a5a5cb430925) (w 0x16b42d48463161e 0x1edc31e4b4787a2 0x93c2218b4d8eb6 0x12dc1e58b46969f)))) (q (q (q (w 0x2d460328220968f 0x177a5a9c24f1699 0x93c31e4b55803a 0xf5438f877c96af) (w 0x15e45a54b59803a 0x2d76208846316b7 0x36c17483551481 0x214c0ad81590572)) (q (w 0x110c2ef81b70436 0xbea520cb5d087e 0x56a5aec1590432 0x1942ef8b5f803a) (w 0x49409787150382 0x2d5c58f866316ba 0x124c3cb87750f62 0x198c0958b5c963f))) (q (q (w 0x2c7c21f84430bb2 0xa7c20884631482 0x29062d485ad168e 0x2d325a3c3cf12c9) (w 0x177a5b0c24f0af2 0xd5419781b7168e 0x5440d08129077a 0x36c0618b610af2)) (q (w 0x1c4246815b02b2 0x2d1e231821310ca 0x2d1a5b0c12b02b1 0x29062d685a91482) (w 0xbf25a3c6630bfd 0x1b0a5b1c27104de 0x2d9e31c8b65849a 0x2cd25b4c3d1096d))))) (q (q (q (q (w 0x282c35d4b3586b6 0x245a5b5c637087e 0x2dac2318b6d8af2 0x124a5b7cb350b5a) (w 0xa4c5b74a5f94be 0x2c7407f4b6796ce 0x29065b38a40963b 0x16a25b3c1b7065d)) (q (w 0x10c2ff4a419482 0x9cc1378a9296df 0x194077815a96e3 0x2dd62e385da96e7) (w 0x2dde234846f0bf5 0x1df40ad807107a9 0x2d7a5bcc71f163a 0x30c38f4b5f80ca))) (q (q (w 0x86c0e0815b02b2 0x2dbe0208b6e96f7 0xf523b1c9cf0ec5 0xe2c17b4b7d887e) (w 0x2e062e385d896ff 0x2d425aac1c116a9 0x1edc3df832d16f6 0x2dee5968b7a96a3)) (q (w 0x2e0e222844b0bbd 0x2e1607080dd0aa5 0x1e343b389cf0f4a 0xba433986d6970f) (w 0x2e2e2258b529713 0x2e365ab875f0f7d 0x2e3e29a853901fd 0x2e461c886a10dc5)))) (q (q (q (w 0x151c5c9c1291639 0x2cfa5cac0c30a7e 0x30c28d8b8b16aa 0x2d6625a8b58967f) (w 0x10cc5c38b110e3d 0x112c2ec4b8b8a36 0x1ddc3d18552972f 0x12d45ac83d501ba)) (q (w 0x1c45ac85dc9733 0x5640aa86630566 0x2d665c18b4916ba 0x2cfe0ac8b3f02b5) (w 0x2cfa5aec5c716dd 0x2cfe10d8a410b06 0x1e5c3998b8f0ec9 0x129426347338926))) (q (q (w 0x1cdc5c784329737 0xb1c5968b7b000e 0x5640ad80c30382 0xce40d44b7b8436) (w 0x273c3ac838f077a 0x2dec2338b8f965a 0xa4c5208b3f0b56 0x56c06181c10532)) (q (w 0x56c5ca821b02b2 0xb1c10d81c102b2 0x2e0c5c54b3f9482 0xf545ab85de96f7) (w 0x3843cb87750f62 0x2dec2d587330926 0x1c40aa8b831692 0x2e12399c15900ca))))))) (q (q (q (q (q (q (w 0x2d5c3de8b510f4e 0x1ccc2188b990bbe 0x55403880650432 0x1cce5c18b4902b2) (w 0x177c5be85350ec9 0x1e5c3ba87b116ae 0x7ea3bacb830926 0x1efc3a68b5716ea)) (q (w 0x56c061871f0e2a 0x1dd42d54b518442 0xd640c7477596f6 0x2dee1aa83bc831f) (w 0x119c5c2c123171d 0x1c43ba85830b56 0x2e0c5a4829916a2 0xb1c14f82930e66))) (q (q (w 0x1edc3a581fa8eeb 0x177c2ee8b570b8e 0x1dd40328b5f0442 0x290459f8b491706) (w 0x86c5b047758526 0x2de425a815a967f 0xef417b83590432 0x176c331875d071a)) (q (w 0x1c743df8b570bbe 0x2e0c14c82930e3e 0x16ac4ed8b1e96a3 0x154c218851b07fe) (w 0x1edc3de877f0f4e 0x177c0f780e716ae 0x2dcc5af822102b6 0x1ccc0928b5100ca)))) (q (q (q (w 0x1dd459f8b491706 0x1cce14f8a41058e 0x177a3bac6350da5 0x119436f4b1f8c72) (w 0xef259fc5810b56 0x174c3324b518722 0x282c35e4b8b8d6a 0x56c0618b929417)) (q (w 0xb1c10d81c102b2 0x2c725c9c5410a92 0x119c2d54b958186 0x1c7c2198583171e) (w 0x2e662e38664971f 0x14dc2a28123171d 0xe3c3aa4b8f9692 0x1ae40fd83bd0e9a))) (q (q (w 0x8842ee85df0b8e 0x2d245c7806516be 0xd6c1c783bc971f 0x16ac23381a4973b) (w 0x6965ce89170b06 0x5540328b1d018a 0x15141638b8f02b2 0x2d242a085490a6e)) (q (w 0x198c1c682f6971f 0x56c2ee875d0432 0xa4c5ca8b790e3a 0xef25bcc1250532) (w 0x8842ef82f50d72 0x2d645bc806516be 0xa4c14c8b49171e 0x15042a48545058e))))) (q (q (q (q (w 0x1cce52087331726 0x27ba520c4910841 0x1ccc44c49ef80ba 0x2d6600d82208e67) (w 0x2e125afc24f16c9 0x12242338b330382 0x1c6c3b981a10b56 0xf0c1e08335122e)) (q (w 0x692233c3c10732 0x17458e80c50732 0x119c0ac815500ca 0xf0c1b583c1058e) (w 0x151429b85490d72 0x1d4c3be41a58786 0x892233cb3303f6 0x2c42599c1c100ca))) (q (q (w 0x1da438e837701ba 0x119a3b4c71b0eba 0x8945c18b7500e2 0x1da40dd8255043e) (w 0xf0c1e08335165a 0xe641e044679666 0xb1c0d284670ed3 0x1c520d2c3c1072a)) (q (w 0x2d240fd874d0246 0x177c5ba84b502aa 0x8fc0dd8255043e 0x150c2a08b33066a) (w 0xf0c1e08399058e 0x55211fc733034a 0x87c2ef82f5096a 0x1db41bb81bb04aa)))) (q (q (q (w 0x8fc57f89ef000e 0x2ccc0d285410a86 0xb1c1e183c1066a 0x36c5b340078e66) (w 0x16a20d2c15b044a 0x8fe1e081590342 0x5440d2446780e2 0x273c3cc41a58426)) (q (w 0x1ac25c849301c2 0x10fc25b476d80ba 0x1db459481a48f33 0x16a4231879916e6) (w 0x175c361476d8b5a 0x118c0358b5a95ff 0x1c2d68b6b0b52 0x1c399823f00e2))) (q (q (w 0x2df421f8a5e847f 0x177c13a8af894bf 0x7ea57cc335043e 0x1d642e3874f0e2e) (w 0xf0410f85dd04ea 0x6dc2ef8af904aa 0x1ac06d8a5f065e 0xd540d081a502aa)) (q (w 0x5441e183c1071e 0x118c5998213058e 0x16a42d68733165a 0x1c233823f000e) (w 0x1a8437041a58e66 0x1ccc4e2876c847f 0x1e44c81a5000e 0x6963c487bd0c75)))))) (q (q (q (q (q (w 0x138a233c7c90ca1 0x259a38bc6ff0616 0x1cce5b98b2d1626 0x1db614c8293173a) (w 0x16a252fc36b12cd 0xd6c5a84af98a82 0xa4c14c875c9623 0x45c1c1832e9653)) (q (w 0x2d461c983c09693 0x148a5adc4a509c5 0x171c2ee4b658306 0x2bd423585fe96d7) (w 0x2be25bcc1ef0b8e 0x270c18a4b7d8b0a 0x7844f44b85863a 0x7825c7c99d0706))) (q (q (w 0x2e4e18e89e9135e 0x273a3b6c76d0781 0x2cb65968b1316e6 0x88a58fc1bb163d) (w 0xdb435f4b9f83d2 0x15dc3c44ba18a92 0xa4c5a84ba38b02 0x16042bb878c96a3)) (q (w 0x2e9658287888aef 0x28725d3c2b105ed 0x1c044804ba9872a 0x2e3c13189e89757) (w 0x281c4558aa91202 0x2e125d6c31d115a 0x20545d6876d0716 0x1c109885315ce)))) (q (q (q (w 0x2e3c5288b848edb 0xc7457388ab102a 0x1b74109885316fa 0x277434089b90eda) (w 0x27745b0476d800e 0x3ac25c476d8eda 0x123e24785ac93bb 0x2772573c5490b51)) (q (w 0xfb427149dd8a86 0x185a5bec12116c3 0x235a5c2c4e30cea 0xa2c10748d7872e) (w 0x214a5c7c6170c22 0x2b8c1724bad863a 0x2ebe146865a95c7 0x2eaa585cb0b12c2))) (q (q (w 0x44c1744b25964a 0x2ece3238baa9763 0x1e00384f30ed9 0x1b7a3b6c5270d61) (w 0x2aa45c94bb58d32 0xde41724b93863a 0x220a5dcc117176f 0x98c50d4007800e)) (q (w 0x1a9c5548b930daa 0x19ea5c9c31d0e02 0x11dc32e45258a4a 0x29060368a409777) (w 0xf0a5dec2970ed1 0x2dc41e04bbf86d6 0xf2431b85d89783 0x4ac1ca82f89787))))) (q (q (q (q (w 0x2f1e22a83e8978b 0xbda5bbcb770b55 0xbea5e4c39303e6 0x1d6438e8aef03ea) (w 0x11842fd4bcb8eba 0x2dde5bb8bcd88ca 0xb9a5e7c7c10ca5 0x160c2d54bd1836e)) (q (w 0x2f560fe830e97a7 0x12f61e980ef0979 0x1844307c60f0c25 0x2f6633e86dd17af) (w 0x14c23d84e10819 0x1386069817e88f7 0x1c6c5edc7b70c75 0x2f7e24885aa97bb))) (q (q (w 0x2ec05e80230141 0x2f86090830c8047 0xed25f1c10b05c9 0x289a1d8c3b1048a) (w 0x1a3454043b58d12 0x2f961e5841c9503 0x16a253ac04914e9 0x4fc2674be78afe)) (q (w 0x2fae53e85ec97d3 0x2fb6196877307ad 0xb9c5f7ca2303c1 0x26e04d80be97e3) (w 0x1a525f9c46b07f9 0x8743094bf58cfe 0x15fc2d54bf78c22 0x18742e585e897f3)))) (q (q (q (w 0x2a2e1468a8a97f7 0x1c625fec20d14a5 0x2ab615c8683155a 0x2fda028c0510421) (w 0x84633f861d0b96 0x2ffe33f861d0d29 0x300609381310e3d 0x26a2601c433099e)) (q (w 0x24cc37d86f91516 0x301e1e585dc980b 0x36c5114c098b8e 0x27de1bf89f69817) (w 0x303629b85750b51 0x2d7e1b58b5f0785 0x2bea607c6990dc1 0xbf417c8b0303e6))) (q (q (w 0x304628d84b895f7 0xb4a609c5cb0cf5 0x99c1c44c158556 0x30662be8a0c982f) (w 0x1a1432a84010c21 0xc940e982ea9837 0x307e1b383bc983b 0x131a610c26303bd)) (q (w 0x15ac36c45e78bce 0x309635389449847 0xb92613c7071289 0x2240b64c298652) (w 0x30b61ca8c1e9857 0x1bd2617c29f0781 0xe5c3704ac99592 0x30ce22a86469863))))))))) (q (q (q (q (q (q (q (q (w 0xbe261ac0a50351 0x1be261bc2ab072e 0x1c4a37ac6f5175e 0x12b406c4baf83de) (w 0x30e60a28103057a 0x17b261dc2690c91 0xe5c1dd4c3d8b96 0x16543568530987f)) (q (w 0x11d423b86fa9883 0x311613386489887 0xbaa623c3670d85 0x26141f386cd0066) (w 0x74c27485ed0bd6 0x81c1194c49864e 0x17b461085e89897 0x8141194c4d8cea))) (q (q (w 0x31463478316989f 0x1dd62ec85330ee9 0x314e2ae870311b9 0xb9a62ac2050625) (w 0x14cc36c4c578222 0x74c08182e698b3 0x317614883c098b7 0x7ea62fc33f0775)) (q (w 0x9840ef4c618e9e 0x12543cd875098c7 0x319e18c82e498cb 0x31a618c81d312f9) (w 0x65a262c4c50bd9 0x19722b1c563013a 0xaec1714c6b850a 0x1a341874c6d83a6)))) (q (q (q (w 0x31c6342861098df 0x31ce225851b0865 0x7da4cbc68d132d 0x31d62fd85ff04f2) (w 0x1c7a63bc5cb13cd 0x12da63cc0e501f2 0x41c3904c7b8a82 0x24cc1da4c7d8952)) (q (w 0x31fe09984ce876b 0x1b4c1338343048d 0x15ac43a4c818dae 0x320e07480f1102a) (w 0x288a3e7c7cf05a5 0x4b42674c85821e 0x322632185ee990f 0x26a421d81db07c6))) (q (q (w 0x188463b4c8b8d5a 0x323612986c298ef 0x323e14784850cb5 0xdc61b88c8d05a1) (w 0x50417d804509a1 0x324623083fc991b 0x2aaa649c7890d49 0x96c1164aab869a)) (q (w 0x302e60584b8992b 0x325e18c810f15b5 0x29a264cc12d11cd 0xd545194a698412) (w 0x327606d81549937 0x232a64fc06b02b5 0x18242714ca183b2 0x19c427146098cf6))))) (q (q (q (q (w 0x1c1434a4ca38dfe 0x15f436f4ca58cfa 0x150425c4ca78d32 0x32ae31d86bc9953) (w 0x1032656c4130b4d 0x32c63098caf88fa 0x32ce0a3807b02d9 0x24e265ac3ed18ed)) (q (w 0x9a4323493986aa 0x2342864cb788b6 0x11042a94cb982da 0x32f6230897e9977) (w 0x2c32534c68d14d1 0x116c61d4b0d86aa 0x2ab618e8aac9877 0x2fda56dc31915b5))) (q (q (w 0x19fc6094bf78cfe 0x158e0d785629827 0x32ca62dc32518b5 0x1a9c55d4cb3863e) (w 0x32fe2a58b689577 0x2c2a592c6a71649 0x19bc6454b0b8d0e 0x1c5e34787169917)) (q (w 0x1822602c6891809 0x18a462446098d16 0x24c00480949893 0x128c21a84a08127) (w 0x18543348618812b 0x128e15e8c5a8943 0x1e6230ac7011649 0x152c3cc46198882)))) (q (q (q (w 0x14d429f84328f33 0x26462e38990964b 0x179a593c0e7164d 0x1b5c36d8b890ce2) (w 0x179e08b83830ad6 0x19c41318c33098d 0xe0c4928b890db6 0x1fba62dc56b022e)) (q (w 0x6724b1ca5d12c6 0x1f0c3294a5d996e 0x1c7c3c78664996f 0xfd41f9813905e2) (w 0x330626684cf117a 0xb52661c75f08cd 0x1741104cc5838a 0x1c0c4b04cc783e2))) (q (q (w 0x1a0c19086949993 0x66c005817e9997 0x2492559cab303c2 0x19ea2acc6a90ab2) (w 0x115436d4ccd8b9a 0x12ec63c8b24999f 0x1342669c9c519a3 0x335e1f98cd5824e)) (q (w 0xbde19a833705ed 0x9cc138898b0bf9 0x171c1f985fa9317 0x336e099815699b3) (w 0x337635386890cf5 0x133a5f1c32517c5 0x80c1194cdf824e 0xfdc4b24ce180f6)))))) (q (q (q (q (q (w 0x133c266812719c7 0x1a1c25584e299cb 0x33a629d84b699cf 0x33ae09c82b305f5) (w 0x33b62a589e5096d 0x12dc35f801d14bd 0x1cc407d4a5f8972 0x118c20f4cef865a)) (q (w 0x722678c3ef099a 0x2fbc62b4cf38496 0x15fc4444bef8222 0x295c30d4cf58b0a) (w 0x12444324a578d0a 0x4e40a08cee99ef 0x16642714cf98266 0xae46334cfb8d0e))) (q (q (w 0x33f61b586be98cf 0x1b7e34f85870dbd 0x33fe0968589099d 0xff2680c8d50dc1) (w 0x3bc681c71f0f0e 0x2c4c0ac8155007e 0x230a682c12d1282 0x11042d448c3855a)) (q (w 0x122448b4d078b56 0x1ec10182349a13 0x188c31488969a17 0x343e32688a09a1b) (w 0x133a688ca370ff5 0x1d9c3d24d138242 0x7da65dccbb1a2b 0x69a68bc71d0ea2)))) (q (q (q (w 0x245a0d3c0c3018a 0x341c68ccb4b053a 0x23341894d1b8b56 0x81431086129a3b) (w 0x33c2984d1f8b96 0x176c223863c819f 0x26460df85c71322 0x1dc690c32d0e45)) (q (w 0x71c38e87469a47 0x1a5433e88589a4b 0x1d3c0fb4d279996 0x16343724d298eb2) (w 0x12e428e8c929a57 0x14d42d44c938cca 0x19fc4534d2d8aea 0x11844b24d2f8cfa))) (q (q (w 0xf0c1c68b289a63 0x198c2fe4d33877a 0x114c6674d3585f6 0x8d4013822e999f) (w 0x34e6074880a9a6f 0x34ee13482670339 0x2a3a69ec9f10941 0x6c6924d3f8636)) (q (w 0x17c26a0c2d105a6 0xfbc26641db83b6 0x31e43c74d438b1a 0xe1a6a2c3f307ea) (w 0x27a26a3c241048a 0x102c30b4d498632 0x33ba6a5c68b040e 0x15d43c64d4d8186))))) (q (q (q (q (w 0x9cc3284d4f8af6 0x266e0fe899a9aa3 0xc84341830d0622 0xc344cd8abe9aa7) (w 0x43c18d8a869337 0x355e49986fe9aab 0x25924b9c36512e5 0x1a3462a4d59878e)) (q (w 0x356e09982f898ab 0x1a3468f4d5d8556 0x3586025840c9abf 0x358e30980550c21) (w 0x35963c6878307f9 0x28726b3c1490625 0x3c40ab4a1d83de 0x35ae0f782229ad3))) (q (q (w 0x14618780510621 0xf9a6b6c3ed0941 0x14a42f54d6f8066 0x35c609c84ce8a53) (w 0xb9a6b9c5330b59 0x2fba6bac2b90636 0x170a5f7c2b90636 0x14142064d778abe)) (q (w 0xae41874d7989de 0x35f626582fc9af7 0x9542ed4d7f9542 0x3c44e94d8184a2) (w 0xd5c1b1875e9b07 0x7bc5a389529b0b 0xe2c0908316968f 0x348669080749b0f)))) (q (q (q (w 0x36261fc814109a1 0x1d626c5c2510785 0x14ec35d4d8d8e86 0x35fc63f4d8f8d36) (w 0x2bac10f4d7f83de 0x2f861c58be09b23 0xe5c5a38d7d0d89 0x1a6435e46c583de)) (q (w 0x35f608882e4968f 0x133a6c9c57d18fd 0x3c425d4d958afa 0x36660df82d09b2f) (w 0x77a6cdc04f081d 0x15044e240318062 0x367e15682d09b3b 0x33a26d0c0f1044d))) (q (q (w 0x17e41104da38796 0x369e5948a4a9b4b 0x17725a1cb430929 0x2a826d4c1c107a6) (w 0x17726d5c1f107f2 0x17c3b14dad8036 0x8fa3b1c2a100ce 0x1c4210423f8722)) (q (w 0x1a6c28d86ba9b5f 0x36ce2eb82d09b63 0x1bda6dac3190629 0xfc4a04db78e1e) (w 0x36ee022871e9b73 0x36f60fc87550e99 0xe461cd83910eb9 0x17c26dfc46b0865))))))) (q (q (q (q (q (q (w 0xbf2212c429084a 0x197c2fe442983ca 0x119623289169b83 0x2fa26e1c1ed19dd) (w 0x15142474dc58afe 0x9d413d85fc891f 0x17409881569b8f 0x372e02282229b93)) (q (w 0x26526e6c3fd007e 0xda41c849958226 0x10c6a64dcf8786 0x374e26784cd1ba3) (w 0x375600981c10449 0x2bb26ebc1410e3d 0x9443ae4dd98e06 0x89438e8275066a))) (q (q (w 0x4c41e083c30446 0x362c0e44ddb82a6 0xfe42684d8b843e 0x13426eecc010e3e) (w 0xfe46efc2230076 0xe4469541f183e2 0x37861eb897b0ef6 0xadc19e83370775)) (q (w 0x12dc63985d89bc7 0x11a4290878d07a2 0x3bc6ed84cf09a2 0x273c6f1866501c2) (w 0x3840778ddd0e3a 0x229a0f8c5c703e2 0x223440988a5184a 0xf445cb84b69bcb)))) (q (q (q (w 0x2a842358652972f 0x2dd410a8de79526 0x2dc43df87c916ae 0x10cc2c38b908f93) (w 0x854549864d0eba 0x1efc3e48b5716ea 0xa4c14c8ddd0e3a 0xcf41de45879b56)) (q (w 0x1d7434e835b0cca 0x2d5e07080ef0e3a 0x299a6f4c51d0cc9 0x37ae549821f0376) (w 0x37b63b387a50aa1 0x161a6f7c4310aa1 0x7c414c829316ae 0xb1c2e38dab172e))) (q (q (w 0x7c64e980e101de 0x1c7c268805d1b95 0xddc1dc45879802 0x37326f8c2751b97) (w 0x376c26784d108d2 0x38407785870f0e 0x37d602e81589be7 0xd6c35e4df78262)) (q (w 0x1d64110865f0ba6 0x1c543a681fb16ae 0x3bc0a98131139e 0x174e149829901c2) (w 0x1e343ac853b1669 0x14ec34d86be96af 0x186428d8b869bf3 0x3bc59589c507ea))))) (q (q (q (q (w 0xe0c5b34dfb88d2 0x11440a88ab0442 0x11a46fd8d0300ba 0x544348812d09a2) (w 0x321c07080ef01b6 0x2d9e4e981f101d6 0x38407785d31bb5 0x161c6d184328ba7)) (q (w 0x32fc07080ef1be6 0x37ce6fa89ce9bb7 0x376c14c829316ae 0x32fc2e984d108d2) (w 0x321c07080ef16ce 0x1e320f8c9d303e2 0x341c2d484610a6a 0x16b22e9c5ab099a))) (q (q (w 0x15ec6a78b250c32 0x4c460089cf0ba6 0xfdc67f843296af 0x37745cb812d09a2) (w 0x368c1fe4b678b8e 0x20c26edc7870866 0xe0c2b289071932 0x376e38f8dda9beb)) (q (w 0x26da6fec6390d79 0x20bc65f8ddb007e 0x133c26884691bea 0x3bc4138b67025a) (w 0x274c075880301c2 0x2da421941f183e2 0x15ec2ba871f164a 0x56426784d1007e)))) (q (q (q (w 0x3bc07081f116ae 0x33ac4b241f193a6 0x36e46b28b5783de 0x304422283cb07a6) (w 0x11a425c84bb19b6 0x2d9e09984cf1282 0x273c1c98397196d 0x2bd66d58d7f15ea)) (q (w 0x2cac6fd86191bb5 0x38407784691a06 0x3bc0708af513de 0x133c4a0846916ce) (w 0xe4c57d4af58266 0x20bc52f8cfd15f7 0x209c3328df50562 0x10cc6a7851b0a42))) (q (q (w 0xfe46ee8b97139e 0x133c4a084690b8e 0x200c07080ef0266 0x7c457a88cf01d6) (w 0x32fc6fa882e96cf 0x146c5928433104e 0x11a438f8d03138a 0x3bc09984cf1282)) (q (w 0x233c075880301c2 0x2bd65b381f115ea 0x2d9c57a83f51a09 0x4cc4a084cf08d2) (w 0xcf415b41f183e2 0x89413781fa867b 0x1141104af58442 0x4c402e84d116cf)))))) (q (q (q (q (q (w 0x32de3cf855096d3 0x8ee0e4823b056d 0x1edc655c69d1955 0x336e29d875b122e) (w 0x7ea6bfc69d0d79 0x33cc0e482230472 0x1d4c57a4ddb95ea 0x270423184329beb)) (q (w 0x132c0938c0117da 0x1d6c66d8cb68997 0x11145b984ca9383 0x321c6088dc90972) (w 0x132e0aa84bb03e2 0x2da2655c35b1955 0x1d242c3871f19e6 0xef419c81a28b0f))) (q (q (w 0xa4c59480a5071e 0x2da635286648673 0x362c6f183350bee 0x1d1c19c83c30782) (w 0x1ac395871d1a06 0x36bc4db8b2d00ba 0x1344219854b0882 0xb1c07780e10b0e)) (q (w 0x28746814dc9896a 0x26dc1ca89ef00e2 0x11a428d85911b92 0x3840968c8709a2) (w 0x28760f884cb01de 0x1c743a687471bb5 0x2d7c3d64dc98e2a 0xcd42fb8aeb0cca)))) (q (q (q (w 0xf0c1e08d8b1bc6 0x1cac0358cff0672 0x1c743a38587165a 0x3bc268805d1a06) (w 0x26dc03882c701c2 0x1c402e8d03175e 0x7c450e8591136e 0x11a426580e101de)) (q (w 0x7c6643812d09a2 0x132e1108cf30445 0x161e00b841517d9 0x229a0f8c1f11059) (w 0x1cae189868d0d12 0x28765948dcf0781 0xd9416b4baf9722 0x373e2c3815a9b17))) (q (q (w 0x245a6fdc5f90dc9 0x245a6ffcbb508d6 0x3c441f4e0187ee 0x38161aa88b49c07) (w 0x7c64e981f11c05 0x16aa703c9cf0ba5 0x382e5928e0988c2 0x38361b181c305ad)) (q (w 0x1b8c372851d1b7d 0x30046dfc71d0722 0x111407883d31c1a 0x37fa707c131024e) (w 0x37fe5da88bd04f6 0x2eba708c51d1395 0xdac6fe4e138f12 0x1d6c7098cb69bfb))))) (q (q (q (q (w 0x11ac1ce8d2a996f 0x2e641fe4cb7996e 0x1e3438f87830192 0x2ed434c846b0866) (w 0x11147088cb70086 0xf4c26784cd0972 0x30925ccc4bb0796 0x20043f487ff0e06)) (q (w 0x378a612c7eb0fea 0x32438e871f0f92 0x37c23e4c5c70cca 0x87c0fd823d0472) (w 0x175457a8075053e 0x19943b587530e52 0xff406487810f0e 0x8e602187c91a06))) (q (q (w 0x372a394c445099a 0xac4594821f0376 0x171c0f7866505e2 0x4e438e8d030ede) (w 0x14ec26680430e52 0x7c4218851d0a7a 0xbc61e583d3099e 0x1ca621981370e3d)) (q (w 0x2a4a3b5c1f10ff5 0x2d4c3298b75042a 0xd6419f83bb0f93 0x171c3328c93047a) (w 0x1f0406483fd0aa2 0x1d9438f87830f3e 0x1114219878d0eb6 0xf2c1e980430972)))) (q (q (q (w 0xc6c54f423d8976 0x22b447d8853067f 0x34ae59483b8996f 0x15440d48171030e) (w 0x1c74196838b0f3e 0x1a1418d8137062a 0x32dc45288b310ae 0x10c22285330242)) (q (w 0xbc41e984cf099a 0x8f41fb846d17d2 0x12e425d82f10ed6 0x32de26684cf1732) (w 0x8346e5c103001d 0xcfc3958c851446 0x223444a831b0572 0x378c5f4884c9bc7))) (q (q (w 0x8f41fb8cb71bc7 0xbc426684cf0242 0x1dac25c84bb1732 0xfdc394423d907e) (w 0xdfc57247298086 0xcfc0d6810b15cb 0x141c42388090636 0x173c2998121115a)) (q (w 0x20fc2678be90796 0x20e43948de2996f 0x1dac11e8a4f196e 0x11140908b9905e2) (w 0xf4c26784cd0972 0x17d4332423d8976 0x10c428e86df07fa 0xbc45d7855085e3)))))))) (q (q (q (q (q (q (q (w 0x1dec3bb877f0f46 0x2fb41eb80c90ee6 0x17d62668043088a 0x1e3439f874f1bb5) (w 0xfcc70886df8eb6 0x11142fa83ef082a 0x1e322fac4cd0086 0x161c5f6851d19e2)) (q (w 0x17d409c8905139e 0x133c2668043088a 0x1ca609b8bec8beb 0x376a3bfc5950875) (w 0x25ec20a83f31982 0x10cc3a987490d32 0x7c6d28d648f47 0x11ac3d183cd002e))) (q (q (w 0x24c23d1c53b176a 0x132a482c10b0636 0x376a5ccc66505e6 0x17243c7873f0ea6) (w 0x7ec1788e00996f 0x1d543a687590eae 0x1b145f986e485e3 0x2ca43c282f1072e)) (q (w 0x8841378b910532 0xf3400b801f044a 0x10c22285f50006 0x11143d184cf099a) (w 0xbc626784cd0086 0x17d602184450e51 0x32dc332851d0dbd 0x2e62362cdc90192)))) (q (q (q (w 0x1b7e3c787470a3a 0x4e438f871d0866 0xfbc20a83f30d8a 0x1ca602184450bea) (w 0x214c3abc31b127d 0x147433282a9115a 0x5cc1c781a88f47 0x1e7c3978551014a)) (q (w 0x24fe3ad8433122e 0x8842fb8df50f1d 0xe3c0b881a89733 0x1d343d087550aa2) (w 0x24fc23683f715ea 0x10c0908b990f46 0xa7c11081e504de 0x20fc5f482250532))) (q (q (w 0x133c3948017003e 0x5c617884cd088a 0x14ec48b835b1381 0x1ca61ad8d7e85e3) (w 0x1d343d88cab0ea9 0xa6417883f715ea 0x7c112822104de 0x1b123d0c445002e)) (q (w 0x17d41f7841507e6 0x17d602184450f42 0xfcc0f7897117d9 0xfbc4b247a18b0e) (w 0x2fa42fa47a3879a 0x12e425d8171149e 0x8f43fd84cf099a 0x1c7436f417183e2))))) (q (q (q (q (w 0x161c1e687a30e3e 0x111402181390f42 0x187c2e58a7a847b 0x1b7e38f8dbe8beb) (w 0x2e441498e09122d 0xfdc0f589168f43 0x24fe63087588f63 0xf0a3d0c2990f41)) (q (w 0x171c6f587b11b02 0x38246b249718a6a 0x2e443d089711383 0x14d426784cd0086) (w 0x1f223d0c3cb088a 0xa4c3c48d650f8e 0x206c48288588f8f 0x25c62308bf88f93))) (q (q (w 0xcec62f47c78f8e 0x25c43c482390d4a 0x199211cc0430f8e 0x4e470347c78676) (w 0x133402184450472 0x150c2a08535099e 0x7c43d083cb07a6 0x105411e86c48473)) (q (w 0x111445b83cd07de 0x2d14112423d8086 0x1e5400b801f17f2 0x14d4222875b12f6) (w 0x22823d0c9710d8b 0x17d644c88650bea 0x133411c823d0f41 0x12e425d8171099e)))) (q (q (q (w 0x8e6106861682e3 0x3d429e854d12c9 0x1e860098b58847b 0x25c6009801b0449) (w 0x29ee3ff831b10ad 0x1d3c57a839d1bf5 0x88414982990eb2 0x10c009801b12e2)) (q (w 0x201c3818944968b 0x1d5a5acc6a7109a 0x1f245ac8b998572 0x22ca5f9c6b3184a) (w 0xbc262fc8571732 0x1cac1fb85f71b52 0x152c0f2831b0572 0xfbc5a1842098c3))) (q (q (w 0x317c63088529957 0xa640f28bf30ff6 0x6c4b882210526 0x133c0908dd30026) (w 0x2bc03a4bf3899a 0xe3c0fd8b290446 0xfbc1fb81a90732 0x1d3411e846108da)) (q (w 0x61438a871d0e4a 0x30c5f980f50312 0x2be26784cd0086 0x214a0c2c7c91001) (w 0x4840c287fb1732 0x62462f87fe8313 0xf1c21941898242 0xa5614a875888db)))))) (q (q (q (q (q (w 0x2fce0dc836305ad 0xb5c11283b709a9 0x135600b801f05aa 0xd8c10f82790eb1) (w 0xe741dd86e5059e 0x3944e7871d1652 0x135436f4c6181f2 0x135625d8bf3088a)) (q (w 0x1d645948363187d 0x2eba36fc9cf0e3a 0x10c5a28d4d0e3a 0x5c45f48b910186) (w 0x2d1626784cd03e2 0x2ebe0dc824d05ad 0x2ebe5d78b3d0eb1 0x1b8c235869f0865))) (q (q (w 0x36042c34cb78dca 0xb5416b82250cc6 0x32dc1d487590372 0x32da1d4cb91175e) (w 0x161e14983b70ebe 0x1b9434f846b1bd9 0x7ec1114baf8dc6 0x1d3c1eb841507e6)) (q (w 0xe6c1c887590ef6 0x161e4b98587175e 0xe943d183a11275 0x24440df81b917da) (w 0x133402182ab0272 0x12e425d8445099e 0xe965c88c608743 0x1e8c6a2869f0cc9)))) (q (q (q (w 0x24ee07283cb078e 0x2e444d081e70dbd 0x3e426784cd0086 0x372236fcb4501ca) (w 0x18f24d0c01d0796 0x6fc3da82d704aa 0x24440de83a098c3 0x12ec22283a88743)) (q (w 0x10c38f89cf0972 0x1f2a1d4c4cf099a 0x2c3625b87c5161a 0x330620a83f315e9) (w 0xf4c16a82af0751 0x161a678c4bb037e 0x133c26680431722 0xb4c25c84bb088a))) (q (q (w 0x14ec1af8dfe8b0f 0xea415782d30b0e 0x13340de81bf0372 0x161e25c84bb088a) (w 0x135616a82af09a9 0x133c26680430b0e 0x10c1d245878972 0xe9626784cd0b0e)) (q (w 0x2d141d286df0741 0x1ec43a78af48743 0x25ea1d2c2210eb2 0x1b8a2c3c8b9116e) (w 0x1b92350c6a1066a 0x2cf4111839104f2 0x35943c48917082a 0x1a86350853f0a6a))))) (q (q (q (q (w 0x1a8423583ef1bc1 0xea415782d30b0e 0x133402181bd0372 0x14fc29a84bb099e) (w 0x12e426a84b919e2 0xea626784cd0086 0xea463c8e0b0b51 0x2d1426784cd0086)) (q (w 0xe641dd43a18742 0xb241d4c7591652 0x1e4c28e8665055a 0x1c745f683f30f46) (w 0x11140de81bf139e 0x348411242c98086 0x1d345948bbd1982 0x273c38a871d0eb2))) (q (q (w 0x147c61a44d58086 0xedc1d2872d0862 0x8941378b29053e 0xab426a80170442) (w 0x2fcc16482d505ae 0x12e425d8043088a 0xf5a164c4cf099a 0x1e943ad877907de)) (q (w 0xe9622285510f3e 0xfbc1f987890f25 0x1dcc1fb85c88863 0x199421883d712f6) (w 0xe9622283a50d6e 0xfbc218878916d1 0x133c09b82c88b0f 0xea2164c1f102e2)))) (q (q (q (w 0xd021d4c71d139e 0x147428f83a9071e 0xb340dc80f901ca 0x14743d645c9859e) (w 0x1a86168866506ae 0x1e3236fc689062d 0xa52371c54b0a76 0x159440842958536)) (q (w 0x159440a429b9116 0x95c1d44779911e 0x1c7415682cb1652 0x9bc690822084af) (w 0xa564e78759052a 0x1d621d4c35f1b3d 0x88a45cc38f0732 0x6a405182771a42))) (q (q (w 0xee41ac81830eb2 0x2682051c9cf1172 0x1b020c1c3f3082a 0xb9213bc69d06c2) (w 0x86c21043619552 0x22e42a883bb0882 0x3dc0dc82cf0b92 0x86e25a8c790f52)) (q (w 0x87c1dd839903f5 0x172615682cb1652 0xfcc63c821b0d42 0x22e41de421b9a8a) (w 0x273c0dc82cf0d43 0x10c06180f91343 0x2da62178dee968b 0x17dc33282cb0785))))))) (q (q (q (q (q (q (w 0xab41a04c35843e 0xa6459488b906ae 0x273c28e851f186a 0x2ca46c843418e3a) (w 0x95c168836306ae 0xd042a8844d0896 0x2d145b48d030e3a 0x1c744e780f70436)) (q (w 0x1c543a68c790f52 0x86e061804301f2 0x18ec1dd8d7f1651 0x172416843419172) (w 0x10cc1fb83410372 0x86c1b38df90a96 0x31e43df871d139e 0x10c07c87150e9a))) (q (q (w 0xd8c31e421b8186 0x1f143e58b8306ce 0x1efc25a821b037e 0x34aa10dc04318f2) (w 0x19943d188b90d46 0x33040dc82cd059e 0x1c744e78d45078e 0xd0607c87150e9a)) (q (w 0x1352226c0c31341 0xb4426ac36306ae 0x111c224844d04ae 0x30c07c834117da) (w 0x2ca461a42578086 0xb4433082ad0b92 0x12dc12b81bf09aa 0x1c543a6871d0436)))) (q (q (q (w 0x7c4061804301f2 0x133c26682c90742 0xa7c2208c648437 0x6c4b8842115ea) (w 0x12dc11e8dd30026 0x60e1f783f30306 0x22e459483590779 0x28e38e89cf0146)) (q (w 0x95e14c83690785 0x10c0618dd30146 0x20d2051c4cf099a 0x20e43f583418a0e) (w 0x28c00e84b7015e 0x30c1d081f10306 0x133c26680430592 0x1d4c0fd40a38436))) (q (q (w 0x2be1f783f30866 0x12e425d844517d9 0x147419d87ac8307 0x86e36885ee83f7) (w 0x12da164c4150449 0x111c361444988da 0x28e5f480a2889b 0x153c6fc869b16c9)) (q (w 0x334420985aa88db 0x12da26ac3ef0086 0xb4a26ac4d5195a 0x1e8c15785870f8e) (w 0x2c9463c84bb0862 0x147e1f785350a7e 0x135626784d50999 0x13542668e090d89))))) (q (q (q (q (w 0x30c07c8e068b93 0x133c351c4cd0086 0x1724368c4bb0d8b 0x2fb421f85a68b93) (w 0x12e425b80c301f2 0x133c26680430b92 0x34ca26ac0a309aa 0x10c43c486650676)) (q (w 0x7bc4e083ef0b0e 0x79441f818905e6 0x4c00d8221099a 0x7c42678dd30002) (w 0x150429f85350742 0x13540b880a30a86 0x133400e8dd08313 0x16a219dc4cf096e))) (q (q (w 0x31820c4c0a30312 0xf4c157871f0f7e 0x12ec16a853f0a82 0x10c36281bf0972) (w 0x62405184cd099e 0x2d547048b528743 0x14fc2a18dd31baa 0x62405181f10a6a)) (q (w 0x10c626683a102e2 0x10c621885a90145 0x169c1e9846d1a61 0x150465f84b70676) (w 0x30c26680430862 0x62405181f1099e 0x1542051c3a102e2 0x1c7c3d281bd1b16)))) (q (q (q (w 0x4dc09e84330ece 0x24cc57641718b1e 0x1b4c42986410d12 0x1c0c44741898d4e) (w 0x2ca2218c1890743 0xd944b983b9055a 0x1e9457685510716 0x1c0c3c487670d12)) (q (w 0x14cc218888b109e 0x5c426884691156 0x12e42228c110ae6 0xf5a0b8c57f0976) (w 0x5c445643b9883e 0xf1c1fa87a282e3 0x22643bc81888863 0x15fc07b85730742))) (q (q (w 0x134409e8c7888db 0x3941e384310866 0x22aa26ac58f0b12 0x5c6051817108da) (w 0x22b2236c6a90875 0x1e9c5b4417182e2 0x2d341b287bd0af6 0x2fcc16b8b830c7a)) (q (w 0x6fc25c87b51822 0x134401f8b668aa3 0x10cc63c85c9827a 0xf4431ec58f0b12) (w 0x15fc0df83a1161a 0x22b405185511156 0x1644051417182e2 0xb4631417182e2)))))) (q (q (q (q (q (w 0x1b1609e84d08aa3 0xb5a3b3c061083d 0x1c7a3bcc1b906de 0xf4c63987a5855e) (w 0x12e425d87b505aa 0x32a3d3c58f037e 0x2b440b847a98272 0x2fcc1968bda82e3)) (q (w 0xb4c15782d7037a 0x1845948b9e9343 0x2c364bd8789122e 0x88c3db82930e35) (w 0x134401d80410c76 0x2684586cb0d08d2 0x6f433082ad0d7a 0xd9c5f982d705a6))) (q (q (w 0x12e425d8c110a96 0x1b04223863c9343 0xb341658661096a 0x2d162a5863c8597) (w 0x268416682cb096e 0x2d96223863a8597 0x1efc1b383710d86 0x268425a82cb18f2)) (q (w 0x1b0c2238b0c8597 0x25ea586cb351bf2 0x2c325b3c0f909aa 0xb2c2e481b9059e) (w 0x5c44d080f9096a 0x163c21942cb8146 0x18420e4b0d98f2 0xa4c66d4b9f87ea)))) (q (q (q (w 0x163c5edc3c30a96 0x12dc5a281b9059e 0x5c405189a10596 0x172431e87a68597) (w 0x28c16581bf197e 0x7bc300417182e2 0x29cc20a8dda8597 0x1c7c064863d89a2)) (q (w 0xcdc1de40c987ae 0x32400182b7067a 0x10cc3a387510ee6 0x111460887890eb6) (w 0xe2c784b90976 0x1d9a11dc7470475 0x1e241eb846908c6 0x42e4823b0ef6))) (q (q (w 0x30442228003000a 0x5c405184b90976 0x5bc09b80ca8007 0x2ca40b9818e8197) (w 0x88411281eb0532 0x7c00b801915ea 0x37b43a880cb0e3e 0x163c22287890866)) (q (w 0x12ec0518c110006 0xfd436240038972 0x32e000897b0033 0x132c1eb877b0e8d) (w 0x134401d8041083e 0x5be000846908c6 0x184265804109a1 0x1e244bd874707ea))))) (q (q (q (q (w 0xc030c00102de 0x12e425d8c11088a 0x28c2bf81710146 0x13441fc8dcc8007) (w 0x17245cf813d19e6 0x1e0407180f5047a 0x1e243b28ded0e8e 0x252c54f416f896a)) (q (w 0xae45438a2302e7 0x227442b88b314f6 0x25920c7c8430ffe 0x7ae2c4858f00c2) (w 0x30c3a387510c79 0x7ac566806112f6 0x8ee2c4858f003a 0xae43fd831b06c1))) (q (q (w 0x63c45688530742 0x172215bc83f01b6 0x38c11e433d836e 0xf5e5e885c886c3) (w 0x28c0f88591056d 0x16b2001c00302e2 0x15fc00142b7887e 0x1e8c6b240038146)) (q (w 0x1f5426881ef0566 0xace09f858f0e26 0x1114608871303da 0x332231ec4b90976) (w 0x2c02362c6850cae 0x5c11047678272 0x1dce675871f003e 0x1e8e00e84311a05)))) (q (q (q (w 0x17d43d3c0130841 0xd8422088ad19de 0x7bc3d184b702de 0x1c4c3b381e503da) (w 0x4fc26883ed072a 0x16242c785910c7a 0x7c405181710006 0x17d622087a682df)) (q (w 0x5ba3d1c2b10cc9 0x3ea0b7c2130d66 0x10ca3d3cceb0f42 0x259600e871f056e) (w 0x5c44b282b700c1 0x84c05185750af6 0x199215bc4b502de 0x161a3c8c7910f5e))) (q (q (w 0x1e443c083fd078e 0x31c3b384d1071a 0xc15b80050272 0x15d42be857b0d66) (w 0xade10980a302de 0x19922c3c2b10f8d 0x2ca435283c105de 0x34cc3d382ef8b0e)) (q (w 0x2c943c4873b0f26 0xadc25b85430a7e 0x15d42bd81f102e2 0x1acc001816f0afa) (w 0x15bc2130146 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,415985334364858299505430675497),(3,8412530502476195242009),(12,5839069191),(17,515044718053547161499015979150),(24,810742502202318997),(26,108312969494662),(38,13825794191),(40,609136019573626447386241253544),(48,2028476196176672281756446176387079),(63,62870046267194771252543621),(73,900812294652559497),(74,123159329702032),(77,62870636653085369849487496),(81,6198650996004206845993),(87,1825632288867770111421064421892102),(100,306079733556952679684970821133097747805247985093230596),(101,30226466296155050722500615),(103,75566055071195379098886291),(183,76469022653103878146007081),(184,6198650992155781668905),(185,77075810226509984157606020),(193,30226281761128429486391300),(194,76776124413251055037677592),(196,77380661434350473758605366),(199,623966514704295407736429379608),(210,4021840617514677665836),(211,51681207427091),(235,828761848849604741),(237,8707908163811694452869),(245,2028476195269572057141308706406404),(248,756671263690891289),(253,15053110685878018875453),(264,1121527164602982497),(269,76473007717346079250292900),(270,1121523314164293729),(275,55531042054164),(284,74357498236005667501957255),(285,2028476195269572057142408956420117),(286,28110661603829374198628358),(287,8523726907),(299,3020234781),(315,563009333223710749),(330,11964228463152678199797037170249744388),(333,9335079443514820132892),(345,1927051767851252924146694410805254),(347,626434233648031960465437696021),(354,53332018831428),(356,2693544428271510560804),(357,495452588557656105),(375,8194405478245491142353420846178343),(376,20771215912812273885561248037040652316),(379,33539064520742),(390,855785096552431766),(394,9076653869361651949718),(406,213856219611140),(407,74960337607122626161082516),(412,1000337157113324024009681141766),(413,232760535889618931535023636501),(414,90715548098567),(415,9408663735841026416790),(416,1013408882473107508),(418,66498963579883003948712076),(420,4543769842966944693432111093366920),(423,1108009767241474203),(424,6510272582),(432,3431477246561202905094),(440,563000534513369133),(441,562996686222671901),(444,103915996954781),(446,139100905914525),(456,222109872152620),(464,141304359002208),(466,136128899390811753019257731592570915749892),(467,69824827285557),(468,68723436593188),(472,17047216310),(474,9445881522748464226476),(476,802215371554238147716746117124),(491,55617266225349728265379847),(530,8707894637619850805385),(532,91813382119446),(536,27204041057644087159070738),(537,224306412503116),(548,15052957544796440346697),(550,563000536124137532),(562,33551012273072582468943916),(563,1837529677708247086),(566,139105066926284),(573,122608969900183),(583,68725986926609),(592,1071984270166769830),(593,1031423831812808851),(606,454914145603756037),(610,8560320698775009263765),(613,88255274414892394825711620),(618,28715198332162373493104661),(624,119859250946199),(655,171522917990568800625094639678160122585094),(658,9224480046622755741874),(660,71335183677961894102401192),(680,98967322140813),(683,139103053717710),(684,1153060607526084765),(689,8301958157414907936913),(696,68727664902197),(699,1783495277937418316),(740,47831507566599),(745,1783478785061609557),(755,9445872502353392214173),(762,3431441215018022117381),(772,619042261483807790925434208406),(774,118211661643980),(775,616568497283720817802066059390),(778,1148557009912176828),(780,5704917069),(798,3505273233905331544084),(848,26575601708),(849,29319919505400515264700437),(866,9408979015306290380975),(872,3579091736499086458933),(879,9408695262138332397718),(881,1783494178157273166),(890,77380661420849021262217422),(893,1153061708313116862),(894,9298185943824139460677),(904,53332018438164),(905,5838921766),(906,216055242866692),(907,5172633490890096238072543470608551),(908,1121500773102297238),(909,213858904293420),(910,222652312633348),(911,224851335888900),(912,7748447747163028619411),(915,3252489),(916,8389492795),(917,55617340012335922936791142),(918,3318031),(919,3350799),(921,3136207726600731828249),(922,3252501),(924,3318037),(925,3350805),(926,3350811),(928,3219749),(929,3252517),(930,3285285),(932,3350821),(933,3186983),(935,3252519),(937,3350823),(938,216057927548972),(939,77075773324012987813666966),(940,217707194990636),(941,213861052039244),(942,222105241501740),(943,224854020571180),(945,1480737233094692327419541605974025),(946,216060075294796),(947,47832917008403),(948,393263),(949,756688308402839637),(950,1144052860663341242),(952,8523251547150365327510),(953,123615875099843272185790470),(954,77380587633793002971570244),(955,3252549),(956,238715522013962260),(957,3318085),(959,1148541615004565708),(961,3252551),(962,3318087),(964,222657145061452),(965,218259904036963),(966,217709342736460),(967,224307217989731),(969,222108194734179),(972,68725181653069),(973,3318097),(976,22542538678277),(977,67076786446391),(978,1842001388075270148),(980,3209981194294503047187),(981,76171514145718916993065096),(982,15053110685878018850874),(984,2089311044680134223620899460161575),(985,54429382639636),(986,486444288650321940),(988,69219341984054532276715580),(994,486444289657053225),(996,76776124413265903276703772),(997,454900949786730537),(998,138548934582325),(999,18135842856281024290144260),(1000,18135842856281025699545094),(1001,47832917008434),(1002,5838921778),(1005,756683907134595081),(1051,3691421734),(1114,491575),(1115,56631157776457),(1116,26575626284),(1117,6936804533563372576901),(1118,69827377741886),(1119,69823140833611887920095368),(1120,53332152991766),(1121,382838957635182617),(1122,382838957366747161),(1123,463922444504735766),(1124,46732801155094),(1125,9335097462319832473764),(1126,1071984270166614182),(1127,47832447000596),(1128,71636714075510014758789289),(1129,77380661420844622678540462),(1130,67624126308374),(1131,69825297047574),(1132,34088551882774),(1133,47832917008437),(1134,1153061709319864540),(1135,815235655194001542),(1136,99516071190662),(1137,69827377725500),(1138,5839044663),(1139,8523538454),(1140,8523538487),(1141,53332152991769),(1142,1148557009912430812),(1143,60480052568134),(1144,65976335400984),(1145,84120693375048),(1146,65977140707352),(1147,201766424133708),(1148,1153061709319733436),(1149,9408979012007419617453),(1150,123705326469192),(1151,1143998426448134216),(1152,1153061709319864508),(1153,819739250458689590),(1154,1139511323186667673),(1155,1148557008301686972),(1156,9334908288592877338778),(1157,837769048171552933),(1158,1112492474403037332),(1159,702645660952363036),(1160,30240126828564),(1161,1153060608666992819),(1162,84122639433780),(1163,3320765255823988736044),(1164,846777897163399315),(1165,959370087072440467),(1166,117110136283270),(1167,6936804533563641110676),(1168,9408695262688423854230),(1169,55529901023268),(1170,9445872513898734067869),(1171,1564720),(1172,833250047327371304),(1173,105015844151461),(1174,100617327526020),(1175,8781695141206178586793),(1176,9334881264245931221140),(1177,140200551833772),(1178,1148557009912398008),(1179,9445854497302006636713),(1180,1153060607592603709),(1181,21103259213192929372145870189560504326),(1182,950360688727212182),(1183,30829748465705265861550086),(1184,47833453879321),(1185,8523301086745796616327),(1186,9445872513899069612189),(1187,74355727132368820700758148),(1188,7932928714643804045462),(1189,100615582834820),(1190,9371635123209427206198),(1191,130306960736462),(1192,138004615635100),(1193,69822679760934),(1194,9298203974172413362340),(1195,46732801155080),(1196,4095636601008770613294),(1197,8389001245),(1198,29138735923205),(1199,1040432),(1200,9445881522749001547998),(1201,900803498021822473),(1203,2140029502323630850052),(1204,9298203974172413624516),(1205,76171071437359852419358856),(1206,5213205735924504865738419768565929),(1207,139100905971886),(1208,26391030702085),(1209,46732801359901),(1210,75867068878839691840135316),(1211,76170886956420413016080517),(1212,32989040255012),(1213,30226466255621554296102916),(1214,828762948898160788),(1215,69825498636358),(1216,8560320698775009263749),(1217,9335097462319832735940),(1218,9335097462319832735908),(1219,810733700538114069),(1220,828761849185075261),(1221,463901001477644326),(1222,34088551882790),(1223,1153058409375260853),(1224,110016824841387825380556841),(1225,8560329705973257527462),(1226,99516339626118),(1227,9224412492627606724791),(1228,9334881264245931221139),(1229,77076031591943567811354774),(1230,9334881264245931221125),(1231,69827377856604),(1233,9335160511064878760114),(1234,53332018634781),(1235,14966071388),(1236,140204578291884),(1237,68727664771125),(1238,30240126844950),(1239,1121499673590669445),(1240,9224480046619869503635),(1241,4685909891719534927897),(1242,22541666271249),(1243,5838675976),(1244,16711868500),(1245,47833655091225),(1246,68723033915428),(1247,109962437779481),(1248,252569087933736482447041290246),(1249,10133643272),(1250,55531511914569),(1251,71333560125763489279221905),(1252,136901614182452),(1253,8523825239),(1254,8412616116498780954676),(1255,218254266122244),(1256,454914145604149268),(1257,5838675988),(1258,8523620444),(1259,136901614297140),(1260,40134926082068),(1261,328801260268757017),(1262,53332018438169),(1263,8560320698771720339541),(1264,4686022489958167199788),(1265,8412616117598292582454),(1266,563017029805252677),(1267,8560329705973257527465),(1268,846777897297813668),(1269,1564732),(1270,8560320698774472663204),(1271,30239321432071),(1272,1040433780048076967),(1273,141304358969468),(1274,382836208453320729),(1275,8449437548707872874653),(1276,1067469673342738564),(1277,1067469673342738569),(1278,563000534983155732),(1279,1121496924677243028),(1280,563000536660877337),(1281,563003285439946777),(1282,1026871298280202260),(1283,141303955308668),(1284,8523296573793340145704),(1285,563009333827764284),(1286,53332622876701),(1287,50583239565337),(1288,92363875885065),(1289,9224480046622218576019),(1290,851279296895164548),(1291,515045322516465967765447049350),(1292,3726656680789190877209),(1293,1121499673590669476),(1294,1819524072338694173),(1295,85767611424789),(1296,5111776342236889379783277655851156),(1297,828761849185280148),(1298,141304224751742),(1299,9445881522749001547966),(1300,8389042224),(1301,76169374120719644240347284),(1302,117661167321113),(1303,761192459464155270),(1304,139644487065687),(1305,1040444),(1306,4026867729),(1307,16711360596),(1308,40134926082070),(1309,8560118009300698333224),(1310,9076653869361651695667),(1311,16711753824),(1312,436889300592959505),(1313,16711868512),(1314,140202833862860),(1315,563017029335351325),(1316,8523404684932469547160),(1317,328789163828887577),(1318,6715317451105014849557),(1319,68725181227028),(1320,17047216301),(1321,1121523316177813670),(1322,117657945956485),(1323,77077544414117043620905126),(1324,623979512796944334466520883333),(1325,118209782145156),(1326,71637267518359673010102420),(1327,309521885453427062334417944582),(1328,8412562077158187901096),(1329,9076694401758298259591),(1330,139654017376430),(1331,38387490413869084560539692),(1332,8781695141208258961583),(1333,9076626847213795205143),(1334,6936804533563037032601),(1335,8523251547150365376687),(1336,117661166788679),(1337,56630687899670),(1338,9076843046387410083975),(1339,619037123143232545580559597714),(1340,1022420481855627428),(1342,1022418282630906004),(1343,8449626707038779580580),(1344,8523224525002509566087),(1345,12214525975),(1346,139650796069038),(1347,8449437547608159715461),(1348,9445881521099733713007),(1349,9076874545743393079471),(1350,77380661434325732129390767),(1351,9076626847213997645974),(1352,76473819184913246393303190),(1353,60480052568102),(1354,8523251547150365401238),(1355,76775866172376166591283348),(1356,9664077865),(1357,69827377668125),(1358,9076626847213796245567),(1359,9408668240540769550486),(1360,56631627399206),(1361,463926292795432998),(1362,8523849815),(1363,97318457376933),(1364,77380661434328480975610037),(1365,74357276694911356073320595),(1366,1121500773102297223),(1367,68725181423645),(1368,1135017067729715261),(1369,37887460549781589250162963966414004372),(1370,9445872513899875238061),(1371,9445872513899271258316),(1372,105015240130704),(1373,9408969982265559056532),(1374,8449437547607555735699),(1375,9408668240540568223894),(1376,3557163037),(1377,77076031591943568213876871),(1378,8523259933),(1379,8486403092793753395252),(1380,77380661420849020725051574),(1381,77380661434359819607163062),(1382,222657480679500),(1383,9371972920119111884869),(1384,5838921781),(1385,12214526005),(1386,12215287895),(1387,824242854582960260),(1388,6789217068525546537093),(1389,824258248953725061),(1390,824251651749724292),(1391,8389058589),(1392,990909030103941189),(1393,846777897163571333),(1394,4624934138867132626823659052572820),(1395,68725987065885),(1396,130307430383781),(1397,31131979875570177766735876),(1398,9445881522749001416894),(1399,1787959290313760772),(1400,69825498669118),(1401,15944596389893),(1402,88859811120683203371794438),(1403,6510313563),(1404,68725987065941),(1405,255032272557000152838045745156),(1406,1842018980529905672),(1407,4612140932571918204965),(1409,34088551653395),(1410,53332421550148),(1411,69825498669085),(1412,69825498669141),(1413,77380661434351023514378446),(1414,235235811505279897966051762182),(1415,6510305365),(1416,8523849787),(1417,5704458259),(1418,130307430523052),(1419,14831853662),(1420,1148540514956067020),(1421,1153060607593251003),(1422,25389360799403214108672004),(1423,563005483322286121),(1424,463924642386993193),(1425,450608),(1426,1837521980522930254),(1427,1823973793681547270),(1428,222105241526313),(1429,3726625152843020312601),(1430,218258762702873),(1431,544759510679549847462585974924),(1432,68725986992208),(1433,454889953395154949),(1434,8389361723),(1435,68725651234845),(1436,9408965508355497582782),(1437,69827176046639),(1438,69825296998447),(1439,69827176439887),(1440,9999425544),(1441,3542180230654153293840),(1443,69827377856572),(1444,626472621138346745410595561624),(1445,3320778767723590647824),(1446,4575283472122610548780),(1447,4575283472122811891761),(1448,3691372585),(1449,4575283472122610548785),(1450,486444287844851717),(1451,2089311044680208033113542966165508),(1452,77078355872688551347273756),(1453,9076798001594171441302),(1454,56631627014151),(1455,8389361709),(1456,9076798001593969721415),(1457,30239858483222),(1458,1639370194458026028),(1459,16617276999079299664230745996400173077),(1460,12839492374438441771036),(1461,56631627382820),(1462,29319956358351318570876972),(1463,56631425687559),(1464,56631627227183),(1465,46731995848709),(1466,59380540940324),(1467,56631426293839),(1468,463926292258414633),(1469,1548350),(1470,9076798001593969074199),(1471,105007051849766),(1472,59380540940356),(1473,55531578957860),(1474,609136625549340423124380074134),(1475,2515249074903823188992562502352900),(1476,77380587498732848476881044),(1477,4612176966318350024741),(1478,37480722140567033904218156),(1479,609136625549358428175966994566),(1480,8523595835),(1481,77078356174455570743861416),(1482,25389360799404313821626372),(1483,55531914567757),(1484,9408663735840623763606),(1485,990910129817288852),(1486,1024059),(1487,391853304319385607),(1488,68727664812061),(1489,1824027674583752780),(1490,14942299595603071041604),(1491,34088820334630),(1492,3691298841),(1493,1148557009912430780),(1494,136901614280758),(1495,2576173057811192995662985037332508),(1496,6936791021114887479429),(1497,77078356174455572153204908),(1498,69827377872990),(1499,6789217068525882155156),(1500,7859141737249454276765),(1501,139654017458350),(1502,385041),(1503,8389001261),(1504,56631627333679),(1505,563005485335814217),(1506,3691397145),(1507,1067478469435760772),(1508,56628540227631),(1509,2089231806845254059076751080964100),(1510,56631426162767),(1511,1765480330611507246),(1513,6510215247),(1514,74355948497810652570968233),(1515,75264709141079201391853694),(1516,9408961004756541432034),(1517,309515236398312681017432178729),(1518,4021840609816753848364),(1519,53332622778385),(1520,828762947890700311),(1521,6936791021115223023769),(1522,454910296508121096),(1523,6510313559),(1524,6308945975),(1525,70126147029240945290018964),(1526,30225949719762040749342724),(1527,68916630855267512113897604),(1528,68915560935102388437680260),(1529,29140078370836),(1530,1153058409375654072),(1531,9187550532977523703905),(1532,6510272592),(1533,1121526065091354820),(1534,9187519006128649724039),(1535,1153058409308528824),(1536,1842020078028251140),(1537,28413077566733106960080900),(1538,77380661294714143680905388),(1539,454917444139032612),(1540,463926292661215268),(1541,6789217068525814513749),(1542,68725987041367),(1543,69827377872958),(1544,52232909922324),(1545,9224493560170953719986),(1546,32989040254996),(1547,1135037410910355612),(1548,572010484829167645),(1549,9408884439714182586569),(1550,8449455562006065258644),(1551,8389115957),(1552,1067452079008948356),(1553,9335178530960543547549),(1554,45943830283361617287807000),(1555,9335178538108174377117),(1556,9187325324955051303060),(1557,55616823422429918951276689),(1558,8389058613),(1559,4161085457),(1560,69827176546359),(1561,130307430326444),(1563,69822679785494),(1564,968373436022988947),(1565,16913375373),(1566,1044962122512498852),(1567,69823015346224),(1568,9408852908469007302810),(1569,1153061706366836926),(1570,138554371571901),(1571,68726725247029),(1572,5213205741062439599101694346436777),(1573,70126220762165797121491079),(1574,70126147096801536703266948),(1575,70126220762173494038659208),(1576,7932955736241568268438),(1577,1148557009039925461),(1578,8523224525002509721750),(1579,7859141737249454194841),(1580,1139548160517439581),(1581,9445872501803636400285),(1582,1450046),(1583,623976489818177386205701701686),(1587,846777347407683732),(1588,1031424932129874068),(1589,139654017433777),(1590,8449455565305607004329),(1591,8523251547150365376678),(1592,9408911461862038323398),(1594,88859848212345678522023942),(1595,1040457421293019305),(1596,1842018980395655174),(1597,68725986992196),(1598,959366236768223379),(1599,51682885427225),(1600,9445872513898734149806),(1601,1139532205316579349),(1602,6789217068525815013509),(1603,6308945945),(1604,8449626711987856973988),(1605,9408970007006248550533),(1606,47832447205383),(1607,16040902799),(1608,12027736547755672788998),(1609,2555890648811672126099030318399508),(1610,57128534157826009028919432),(1611,824258248953766021),(1612,8523538457),(1613,1548415),(1614,9999425558),(1615,22541666254865),(1616,9335097462319832539309),(1617,631423777755100336306609701014),(1618,1148554809748234424),(1619,572025879535558743),(1620,68725986992148),(1621,1947334177454572539667616391888904),(1623,1076477972109123718),(1624,4990047236500344315685013342699654),(1625,6752269527285920596103),(1626,1040457420286271559),(1627,15053115172981817532478),(1628,41210611658986026705938331489403060372),(1629,307037240588872628475169177628),(1630,572010484829134927),(1631,68726255427661),(1633,4095636594410358423596),(1634,454892702778163205),(1635,463893304023654407),(1636,9408979023553500029150),(1637,1153058409375260841),(1638,9224480048822248685746),(1639,1153060606586691772),(1641,250093207523070283725406642182),(1642,47833453633555),(1643,463918595274121235),(1644,495452590638293065),(1646,9408979012556504359090),(1647,51682885181459),(1648,70124486763719268796407943),(1649,255042852133805447216663412740),(1650,255044061170355068633245335556),(1651,9408839397120100843670),(1652,68725584339012),(1653,47832447107091),(1654,68727664713805),(1655,15717068780756244143063044),(1658,139652338819167),(1659,109957673000977),(1660,26296165952668867930267652),(1661,9408852905719624155286),(1662,68727664771117),(1663,6107619353),(1664,572017629976780822),(1665,30830486416546749686530052),(1666,30830818516490723529252889),(1667,6510329933),(1668,240187571441019956135555612716),(1669,70124486763723117422649479),(1670,1121524411662123108),(1671,126452360929359),(1672,16710795288),(1673,10134208599),(1674,191870819483724),(1675,16322195845417701916852228),(1676,222853690697250034379311685678),(1677,240188780698889970741001199662),(1678,609138438975003848568770707606),(1679,9076870067985376010409),(1681,21762140573662811898560516),(1682,30224768984008543076139012),(1683,77380439978821254500040758),(1684,17531416839961858464342022),(1686,53332421566549),(1687,136905774579814),(1689,222105375793193),(1690,495452587550883862),(1691,8560118009301034123397),(1692,7822122094977765023765),(1693,8744747577974843482260),(1694,71939646596761015184359593),(1695,9076622342514455814294),(1696,247606143699950350403966746630),(1697,69824827482185),(1699,103915929854108),(1700,846777347407683748),(1701,8560329705974398263431),(1702,15717068780757343856017412),(1703,1783478785128718412),(1704,1648378493358686257),(1705,9187334333253415149718),(1706,8449433044008532385925),(1707,77078245480485829779841196),(1708,222854899623056136557652131844),(1709,391847256133091353),(1710,391847256133115929),(1711,1071983720276615337),(1712,963883583378350217),(1713,9076870068535266394247),(1714,30830929165428868883472390),(1715,74356870835014338048475289),(1716,382835107062530056),(1717,463901001410486280),(1718,1071984270166507591),(1719,954875284611965077),(1720,51682885427219),(1721,14831853648),(1722,824258248618221716),(1723,77379554490085665703985309),(1724,1121520016099434630),(1725,9076653869361651949734),(1726,7859159753297432559769),(1728,55531914371117),(1729,47834460495897),(1730,224854221955118),(1731,9076622340864583655447),(1732,56630687752199),(1734,161082346160172),(1735,68726725238869),(1737,572010484828921881),(1738,69825498636310),(1739,46733808017433),(1740,454896551270432809),(1741,1035941177416278159),(1742,563005485268770889),(1744,454910296507981849),(1745,563005484866117705),(1747,14905298006218704732185),(1748,454917444138770437),(1749,463926292795170823),(1750,454917442997755909),(1751,360328106927792153),(1752,68726725271643),(1753,4021845109568224796722),(1754,9076653868811761819798),(1755,631425591586668726654827495614),(1756,391843405828792327),(1757,1842011282874712068),(1758,30829748429675369062522886),(1760,67627347927078),(1761,1115661286357856176067371830755332),(1762,6510272567),(1763,56631426015279),(1765,815235655193903236),(1766,98531217785703672605704233),(1767,247610980067397153520426827782),(1770,454889953395122181),(1771,15089828495700107870212),(1772,9408979023552627589310),(1774,15089900570886466060292),(1775,3210048747190408757255),(1778,633894820027031418338370387996),(1779,13503584172140067668006),(1780,53882311630898),(1782,37480242601799905253621788),(1785,14646899455855478063108),(1787,47831507476487),(1788,68725584339004),(1790,68727664844845),(1793,98961750958101),(1794,1548343),(1797,15052980064994137382983),(1798,55528894341140),(1799,172880225806060309890126654625872573833239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c69982ef0ee5 0x14fc592878900c2 0x5c415b84b90976 0x15f42bd86b30006) (w 0x5bc10980a30aea 0x10fc20c8bec856f 0x1cfc25b85ad0996 0x1e84677832d0a86)) (q (w 0x14fc3b9843285df 0x362417784b90976 0x15d415b81ef19d6 0x1acc001816f0af6) (w 0x84c0f881710146 0x10401d84ca8007 0x1d6c3a2846909a2 0x407d87310e6e))) (q (q (w 0x1a743d1416f800a 0x29cc06180fa856f 0x74219897b0e76 0x84c2bf80a285df) (w 0x1b0c223823a8833 0x28c2a7836d096e 0xb922c3c21302e2 0x1a9642682b90636)) (q (w 0xae439bc507108d 0xc6c429474585ca 0x36c3fd86a50e8a 0x111c3618355107e) (w 0x5c4051823b078e 0x84c25b841903e2 0x28ac561800e8477 0x206c15c831b1aaa)))) (q (q (q (w 0xf0a3a2c8071022 0x1e465ed87738532 0x199410f85f70f25 0xdac35b8b290392) (w 0x1e243a1879106b6 0x31c26884690dc6 0x7c40b88cef1a9a 0x152c10980a30a36)) (q (w 0xa642c782f08f47 0x1e8c4b887a78526 0x8ec28d854b02de 0x84c0f881710146) (w 0x2b7c0b7c5870832 0x1c4c3b38dc28477 0x5c425b801d072a 0x8ec0b7821303e2))) (q (q (w 0x1ebe0f687128b0f 0x161c11d816f0f46 0x1d643c586648f47 0xbd41de835b0d6e) (w 0xbc423484d105e6 0x1e84149829903de 0x161c2a587a312e2 0x106410980a30476)) (q (w 0xe94268416f82de 0x1d4409b87770192 0x7ac3c684330e8e 0x186030858f159a) (w 0x5c4030858f0f21 0x32a40518c110976 0x5bc25c854b149e 0x1e9c11240618426))))) (q (q (q (q (w 0x293c654801f002e 0x5bc25c854b0976 0x18603082130146 0x182064c3930eb9) (w 0x84c051816f0c7a 0x18400188aa80c3 0x1ec45b8821e8007 0x11a46b2891700c3)) (q (w 0x18e42e48d4d09a2 0x1afc361869d0bae 0x7c40b880a31bf2 0xf4c4e28cbf0426) (w 0x33ba0b7c003096e 0x17442e48665018e 0x7ae2908db10bae 0x6c6d485c715e9))) (q (q (w 0x8ee07d80010026 0x199415a80610eb9 0x171c2ed86b50c72 0x2ef403a822280c3) (w 0x1e2448b87271652 0x1d66b287b10f1a 0x1406184d108d2 0x11a40f48dde8447)) (q (w 0x1ce43ad871b1652 0x7a607d8cef0e62 0xf4c1b581eb0446 0x271425b8b3502de) (w 0x5c405181f10972 0x5be1098003197e 0xb9a0f5ca8b1aad 0x203c15c831b0216)))) (q (q (q (w 0x88e3fa8839109a 0x6ec2eb872900e9 0x4dc2688d6500c2 0x163c002851b0f12) (w 0x84c65f80a303e2 0xc1e583d302de 0x37343948b2880eb 0x36ac2e484d10bae)) (q (w 0x1e243c189cf027a 0x1d42c782b58f1a 0xc65f83d30796 0x84c051816f0a36) (w 0x1845c585d880eb 0x9d405740618b8e 0x1bc19c821f0776 0x1e242ef8af50d72))) (q (q (w 0x10cc397878d0e9e 0x2be28d84691aca 0xd6c48b8b290ed1 0x2bc0dd8b8b1416) (w 0x1344234878900c2 0x146c00280c3018e 0x1cd43a7823a80c3 0x2bc2c786e2815f)) (q (w 0x5c403a84bb00c2 0x5bc0018cbf03e2 0x1d62030c2130146 0x273c1e0821f04ea) (w 0x175c31c85c9052a 0x12dc36180e301ea 0xdb459b8a4f138a 0xc0f880610a9e)))))) (q (q (q (q (q (w 0xe7c48b40618426 0x35941e58b1f00eb 0x13440f381ef08d2 0x1409c8ceb0ece) (w 0x146c0018061197e 0x1f4a002c2130146 0xc0308cbf00ea 0x1d640f3821e80eb)) (q (w 0x18e415b80af852a 0x2ba11dc9cf0ba2 0xdd436040af939e 0x9dc2ed80af0cbe) (w 0xdb457f85c90476 0x12dc0b780e301ea 0x84c0f884b9138a 0x8ea0b7c00300c2))) (q (q (w 0x2ba11dc5d70b92 0x197c35e835b06d6 0x9f2057c5c90bb6 0x11c423781e70726) (w 0x1c7437187591652 0x11a415a41e7939e 0xadc0f3814109a2 0x8ec05781bb0baa)) (q (w 0x32fc0f883d30796 0x28c28d800300c2 0x2be0b780050426 0x11a426882f50779) (w 0x37543d0829300ea 0x17742e4866319de 0x28c28d81f102e2 0x12ec002854f0426)))) (q (q (q (w 0xc31c8061015e 0x7a203ac16f0d72 0x1d400d8b8b0562 0x32fc0b881f10c72) (w 0x153c10980a30a36 0x2bc25d816f000a 0x7a2030c00300c2 0x282c5aa835b06d6)) (q (w 0x1405784bb00c2 0x7c40b7851b0a9e 0x32fc10981710146 0xd8425d40058006) (w 0x2e5c6d48b5680c3 0xc2e38b791b56 0x116c69d864680eb 0x22aa057c19d0db2))) (q (q (w 0x2a2c4b7416f800a 0x288c172819d9aae 0xae418d86890d4e 0x1cda0ddc84d112a) (w 0x30120f3c003138a 0x79c15c831b1446 0x36c05185730e06 0x273a0f3c2130972)) (q (w 0xc6c07182e7067a 0x79c42c81850572 0x16243c687fb0376 0x28c2b981f10b1e) (w 0xf4c25c80db0832 0xc10984b707a2 0x84c0b8883f02de 0x61610980a30b22))))) (q (q (q (q (w 0x23ec34489330df1 0x1ffc3f687030d4e 0x79e3f587f51002 0x17640f4c50713c5) (w 0x2b2c34288510b8e 0x241c369837b0c6a 0x15cc42c87030d4e 0xcfa11dc5330b9e)) (q (w 0x134409088ad11f6 0x23ec602427788d2 0x9f618d82b90e06 0xa5606d83d706c1) (w 0xa5425d83cb11fd 0xc6c13b827d0f92 0x5bc447823b0572 0x61429981e70006))) (q (q (w 0x28c2b980050832 0x20fc10981f102e2 0x28c2c8821302e2 0x1ebc6b2416f8426) (w 0xf444e2816f00ea 0x28c2348003096e 0x198c3ea40758426 0x140018ded172e)) (q (w 0x28c28d816f0832 0x1a9c05740038426 0x158421d40058706 0x13420b8c555015f) (w 0x28c09f858900ea 0x12ea03ac16f0426 0x7b42a6823d0566 0xe5438980030ece)))) (q (q (q (w 0x1d428d816f0b1e 0x10ca001c2130146 0x12dc07083d11bba 0x271468284bd0972) (w 0x2114507880080eb 0x5be1558c8c8147 0xd543dc418598f2 0x7c60e982eb14fa)) (q (w 0x319a03ac58900e9 0xaec565423b9552 0x8ec172823d8cda 0x20cc07887ec84ef) (w 0x5646dc89ce852b 0x6143f580e115de 0x2d7c3ae42b3852a 0x353c1598432856b))) (q (q (w 0x742ba857b087e 0xace25b84b90b5a 0xda15acb350569 0x9c41de4037812e) (w 0x215a15ac2b50786 0x134215bc833188e 0x30040ac871f007e 0x7c442742f181c2)) (q (w 0x18ac5f541f190ae 0xbce44e886903a6 0x1daa17ac66105a1 0x1faa19cc31b0632) (w 0x10ca19ec7ff1356 0x742d682f1087e 0x1ffa1bac4b9096e 0xe543b380fb15be))))))) (q (q (q (q (q (q (w 0x10cc39d82f10fda 0xb1c25b801d0b1e 0x2bec68143a58972 0x12dc6dc841514be) (w 0x5642688cfd166a 0xe962c483a487af 0x2b7c39d876701f5 0x1f7a20cc433072a)) (q (w 0x1c7415a44718112 0x33e40a0836d056b 0xb1c23484d10186 0x161e25c84b7003a) (w 0x11438d839305f9 0x3ee07d8cef0e62 0x17442fb875f0f1d 0x1d9c67586650726))) (q (q (w 0x33e426880fb018e 0x36c46fc8cfd06da 0x161c063c4190a42 0x741638b3510a6) (w 0x3ee0a884b9096e 0x1c4c3b38dbb09a1 0x10662198395027e 0x215c2c3c58f0b12)) (q (w 0x12dc00e83a501f6 0x19843ea40fb8972 0x7c417985d199da 0xf1c1e883c501b6) (w 0x174440f41f1896e 0xc07d81f1105e 0x14841eb40fb8972 0x163c06341f18832)))) (q (q (q (w 0xe940a88929018f 0x12dc00e82c70006 0x3ee59a80fb0972 0xbce17486770bd9) (w 0x207c0e9862b06aa 0x174442788470d86 0x3ec1e883c7088e 0xf1425c80db0006)) (q (w 0x188461e40fb896e 0x3ee07d88aa874b 0x17c42fd862110a1 0x2d9c427846908de) (w 0x197c16881b70bae 0x18d435f8df90cc2 0x207c41982b706ce 0x12dc1e284b90006))) (q (q (w 0x175c6a043d781f6 0x311c1b3837105a2 0x12e4072816f0556 0x4cc0f84419896e) (w 0x743f5858f01c2 0x31a0f8c4b9096e 0xf5c20c81f102a2 0x12e425b801d0006)) (q (w 0xada063c0fb166a 0x12dc06384470ba2 0x92c1dd40c781f6 0x7e20f8c2d11a82) (w 0xd8c3ae42b78bee 0x2b4442143d786ae 0x31e07d80c710ae 0x163c07dc2f10865))))) (q (q (q (q (w 0x12e425b801d05e3 0x10641e888988833 0x36c3b58c690ff6 0x106606384b70972) (w 0x21922e8c0031059 0x15fc44785f78a0e 0x24ca31ec9c50832 0x814007830f03ae)) (q (w 0xbbc0d688971966 0x273c06080e30e8a 0x1a242c7878d0196 0x31a431e889f1116) (w 0x36c176857f0ba2 0xb1c25c84b7003a 0x54406383390572 0x262436144198832))) (q (q (w 0x12e406d8419088e 0x31c19c82b9096e 0x14844c486be8833 0x31c15c83390832) (w 0x20e220cc4b901b6 0x36ca290c7f501e2 0x1fac3308c4706ce 0x741e882f1067a)) (q (w 0xbc620c84b9096e 0x17ec2f886210ff1 0xb44234846f036e 0x311c1b38b670c6a) (w 0x1fac3fb86610cbe 0x12dc1e284b9067a 0xcf6178876b0832 0x54c098841f17d9)))) (q (q (q (w 0x3ec234846309a2 0x12dc00e833d01c2 0x1da0a9c2f10972 0x26dc3ac8723177a) (w 0x20f41fc89cf065a 0x1fac07083ed18ee 0x1dc09684d080ef 0x1b0c3f5883b06d6)) (q (w 0x54c1e38447188e 0x2cd4063800305e2 0x106425c84b7003a 0x1afa03bc5890ed6) (w 0xbc62eb815385ea 0xcf641f8c4706ce 0x20ac30f841f1041 0x13442fd85f10076))) (q (q (w 0x11a4231846f036e 0x198432f8b6705a2 0x111c35f8df9161a 0x20a462383670c6a) (w 0x106419e83c5103a 0x18f600184b9096e 0xbbc2688cb51079 0x32c4e780e30186)) (q (w 0x32e41d801d0f1a 0x162406583c70681 0xcf40a888390b1e 0x15fc25c84b70832) (w 0x1de06380770c7a 0x1d1c01d877b0771 0x11a423181c709a2 0x19845b3837105a2)))))) (q (q (q (q (q (w 0x111c35f8df9161a 0xcf403b8c4706ce 0x12e425b801d0832 0xde445d40778006) (w 0x3ea065c1fd001e 0x12f41e8858f0b12 0x12e2177c4b9096e 0x141c37e433d81b6)) (q (w 0x173c17787ff096e 0xbbe2bf80771126 0xbbc44e833d18d1 0xc03b882f018e) (w 0x141c26a8868818f 0x12e425b80f10ffe 0x1dc44980c71086 0x742c340778afe))) (q (q (w 0x1fb425c84b707a2 0x15ec2ba8374818f 0x2504234807485df 0x3ac03b8b5900eb) (w 0xdc606382ef0972 0x31c1b8807510b1 0xe0c31582f280eb 0x222c407885f03a6)) (q (w 0x1c0c4a28814818f 0x12e406d8431018e 0x1dc35384b7078a 0x1dc5ac89410b12) (w 0x12e407080eb05de 0x7e4539886a818f 0x1c741c9862b0ea2 0x323417c82fb0bda)))) (q (q (q (w 0xe0c17482a90cee 0x227c40d813303a6 0x3841e280c710b2 0x12dc06d801d01d6) (w 0xc03a87fb0972 0x67203ac76b00ee 0x12e406d8c671446 0x1dac40086a70d12)) (q (w 0x3012063c3390572 0x288c407881b0e06 0x12e406d80eb1262 0xae419c80c705de) (w 0x1d603b857300ea 0x161c063c1e90375 0x15fc03b857301b6 0x1d42e783d107a6))) (q (q (w 0xb9a0cec4b70972 0xbbe0e981e9847a 0x24a44278703067a 0xc42c881f109a) (w 0x1b342f742f3858e 0x74c60e82ef14fa 0x381413b4371864a 0xc941b8888b0e06)) (q (w 0xb9c15487d484ef 0xc9413b889f03a6 0xf1406d85730ba2 0x67417984b9096e) (w 0x1d403b85730afe 0x1a9c34481ea833b 0x288c4b78cf503d7 0x132425c80db05ca))))) (q (q (q (q (w 0x9de19c82b90ae6 0x209c3818c0b1809 0xce415c80031062 0x6ec381823a85e7) (w 0xbcc19c833d05da 0x227c4e288fe8377 0xbcc0dd833d18d2 0x15cc03a819d04ee)) (q (w 0x380c3fd407580ee 0x1fa407b87ea833b 0x3c43fb4277930e 0x381448342f39076) (w 0x9dc2b2829506eb 0x12e405182b30a42 0x22fa14ac07700ea 0x211a159c4970802))) (q (q (w 0x20cc426850709aa 0xa5403a84b9096e 0x1d441f42958afe 0x23e214ac29515a2) (w 0xe4e381856506fa 0x14843818aed075a 0xee634484b904ee 0x17da200c1ad1029)) (q (w 0x12e425b888f09aa 0xa542bf83b9107e 0x1de2b9807700ea 0x225428384d510d5) (w 0x211425c84b719ea 0x132403a80770146 0x1de0f5896e80eb 0x28e15c8c671446)))) (q (q (q (w 0x24cc0078203061d 0x26644ce8d490396 0x7ae34482b90706 0x3ee4e980ef01f5) (w 0xa562c780750a36 0x36e438f43b98fda 0x233c0ac8b1301de 0x10cc1dc87fb027e)) (q (w 0x1d428d854b0b1e 0x153414a43b99156 0x1d41dc87ed16b2 0xe8470286d6852b) (w 0x1d429986a70afe 0xa562bf83b9052a 0x224c1dcc50710d1 0x2ef41b5875c8833))) (q (q (w 0x125e2a58acd077a 0xef225ec57f111d 0x74c1d244d586b6 0x12ec0098caa8c7b) (w 0x1d42a5851b079a 0xac424b886509a2 0x141c1ca87d50b0e 0x152c429857f027e)) (q (w 0x125e03a8295097a 0x8b421d82811885 0x1a7662081ff08a2 0x213c06381b716d5) (w 0xc40f82ef05ce 0x2b2c3428851047a 0x1d4299890706f6 0x1a72063c7030ae6)))))))) (q (q (q (q (q (q (q (w 0x3c0bc85c300f6 0x40c08782e102ca 0x25bc565866b018e 0x241c0c086d306f6) (w 0x215c3538b590e06 0x15cc001881f1252 0xa542bf80750a66 0x20ba063c497097a)) (q (w 0x1d4299800306ea 0x245c1b488b482cb 0x12ec2188d6503e6 0x134402282b101ea) (w 0x1c4c3ea87670b0e 0x21820bcc54d072a 0x10841f3886906e2 0x4c5cb80110a0e))) (q (q (w 0x1143318cef01b6 0x1f543b384bb09a2 0x110422283950e26 0x5442598ded087a) (w 0x4fc0b28179027e 0x163c25e8497018e 0x1d428d8573052a 0x163c07d40c78afe)) (q (w 0x1fd403a851b0a96 0x36c4e941658afe 0x59444980a302f3 0x31c19c85730fea) (w 0x5962bf8003104e 0xa560e581d102e5 0x224c6a4838100ed 0x54414a82230a9e)))) (q (q (q (w 0x15cc001882702ca 0xae4176857f00ea 0x2b9203bc0c70672 0x24cc5ea416593ee) (w 0x319c1bf83790447 0xdc634482b905df 0x24cc0e58c5d0459 0x80c023830f0716)) (q (w 0xc4c15c8689029e 0x414089800f0406 0xce434485d106e2 0x125e26480c70572) (w 0x247a07dc0fb0fd1 0x15361d6893306f2 0x146c2c7849701f5 0x3ee03a854f0a96))) (q (q (w 0x36d418781430195 0x42c34482b90a9a 0xce408581ad1966 0x125e64a82ea8197) (w 0xc3c0af89330396 0x57e34482b90eae 0x204c55083f3121d 0x20440af81e5040a)) (q (w 0x80c3ab458798d2 0x43c0ae800f0b87 0xae42c3815d8206 0x72c04284968b0f) (w 0xc3c0a18933001e 0x125e34482b90eae 0x7941028aa31025 0x32cc4088809092e))))) (q (q (q (q (w 0x170a335cc690a0e 0x40c087800f028e 0x32c2c3866b0d3b 0x1d42a785d101f6) (w 0x31c19c82b90afe 0x9f43b540fb80ee 0xdc22c3c003105e 0x241a1b8c9d301b6)) (q (w 0x19ae40c87031552 0xdc433580eb13a5 0x161c19c82ed03ce 0x141c551886883cf) (w 0x57c0f28205114a 0x544176818f0672 0x9f42c382b902ba 0x15fc03b80fb03ce))) (q (q (w 0x31c2b980750a66 0x81455188a482bb 0x106424b815f83ca 0x544176818f1966) (w 0x9f40ae869d0672 0x1dc07d858703ce 0x15cc2bf80c70572 0x1de41f80750a66)) (q (w 0x562063c57f1071 0x29fc11640fb80b6 0x19dc28389cd039e 0x1ec18683131266) (w 0x252c00783c50406 0x36c08081090976 0x3202084c31f0d12 0x1a9c37c815d875a)))) (q (q (q (w 0x324a0f3c6890e06 0x273c15782d306ae 0x9f625d83d30b8e 0xdc63fd8d8300ed) (w 0x1e9220ccc410875 0x2c3425d82d3079a 0x662c784330032 0x17da24bc5071041)) (q (w 0x146c2a583670032 0x1d403b84bd06e2 0x640f388aa8033 0x12f4299857310a6) (w 0xadc332437180ea 0x61438a87ad0e9a 0x111425d80f901ca 0xbec26883a3073e))) (q (q (w 0x163c09f88db1bda 0x1d428d80030032 0xaac0b784bd0b46 0x71a00cc07706e2) (w 0x1eb439f86650baa 0xdbc3d4871f065a 0x12ec00f835d030e 0x3dc2a7891105a6)) (q (w 0xdc40b782ab0032 0x1d428d800300ee 0x1d60e98d488033 0x144200cc0191159) (w 0x168c25986910992 0x5be1e5851e80ef 0x2bb451384810b41 0x61e499899a830b)))))) (q (q (q (q (q (w 0x1c7c2ea81fb0cc9 0xfbc0b78cd283f7 0x7ea0b7c5410a3e 0x12ec16a82d3198a) (w 0xade2a68db483f7 0x206442186890216 0xd76494882f10ae 0x207c40189051039)) (q (w 0x20fc0f5885286df 0xe040e58d4883d7 0x7ac4038805153e 0x484494835d06de) (w 0x15042678003027e 0x6403b85a90a86 0x18ac13e889883d7 0x121c230842d1aca))) (q (q (w 0x13341f685ab0ba6 0x219404684bb078a 0x14d426680430d46 0x10c0b7853f0a82) (w 0x16a40f584cd099e 0x1de2e880770032 0x23641c8c691115 0x289a0b7ca4d0fd9)) (q (w 0x4b43fa41eb8cae 0xade34482b684fb 0x12e4267812d0675 0x5bc11d87fe86bb) (w 0x1dac1ae818101d6 0x1fb21b7c4b901b6 0xe7e2678371825a 0x1fdc3fc8b71077d)))) (q (q (q (w 0xe2c3ac80eb06da 0xc5462a824906ba 0x1a2415c818718d2 0x36c3b58b35073e) (w 0x30c2668043139e 0x48425c84b7003a 0x1ffa1cfc019099e 0xd741b780eb0e06)) (q (w 0x133c25c827d073e 0x133a1aec0770032 0x4b43ff427d84fa 0xe7e4ca87e886df) (w 0x80c09687e90a9a 0x1a2415c83150626 0x4843b5854f06e2 0x23ec1b743a3899e))) (q (q (w 0x4841d18371030e 0x14cc13e876b099e 0x9f603b801906ba 0x6413e8c870fd5) (w 0x133c19c837084fb 0xce409687ea8673 0x2fa400c827d099e 0x3d415a427d8032)) (q (w 0xcec25c836d0186 0x133402181510972 0xadc42642b5899e 0x203c192810b17d2) (w 0xfcc40942b7904e 0xae40658c551012 0xce628388530197 0x2a7c0b2c1ad02c9))))) (q (q (q (q (w 0x36c19c881f1006 0xc494854f0a66 0x42c0b243398242 0x59640f8803153e) (w 0x1a1432b86210c21 0x30744288a7d06f2 0x278c40383f303a6 0xfb428380cb108e)) (q (w 0x170a065c00302ca 0x43c403800f0572 0x594065810b0206 0xc49483390976) (w 0x4fc2a785330242 0x13340908003056e 0x32e15a854f099e 0x2b1c042892d18a9))) (q (q (w 0x424659850702da 0x6b440e89291066 0x20e4402813f0213 0x133415a854f0196) (w 0x32e00184cf0242 0x2a7c14a838105c5 0x21320b2c3250572 0x133c0908165027e)) (q (w 0x59600188271126 0x23ec2cd8595015d 0x207c4178a9f0376 0x18842f640af8006) (w 0xfcc0e9885114fa 0x6ee1e2884713c6 0x6ec15c8a23153d 0x141c09084b7099a)))) (q (q (q (w 0x2bc19e80031252 0x133c09080031252 0x32c0b284cf027e 0x2be00c807704fa) (w 0x17bc2e58ac70999 0xf144e681cf0c82 0x210c001881d096e 0x141c001881d030e)) (q (w 0x24a441984cf0242 0x2bc5f488390006 0x6403b827d0196 0x2a3c6408314815f) (w 0x1a2435387030242 0xc40f882f099e 0x317c0af8868852b 0x57e0a88857031e))) (q (q (w 0x13341f781bb00c1 0x8ec5ac8847027a 0xa54283815f0e06 0x59426781210a66) (w 0x6403b80cb015e 0x57e001827d1252 0x63e42b8add18bd 0x15c0ddc3ed0999)) (q (w 0x1ec0ff822d0506 0x241c170896f001e 0x57c081810f031e 0x24a414a84cf0242) (w 0x2bc0b285330006 0x6403b827d0196 0x182065c01917d2 0x18629e83ef0862))))))) (q (q (q (q (q (q (w 0x133408488050682 0x20e409e81370006 0x2bc06584cf0242 0x4fc00c807704fa) (w 0x60a057c019099e 0x31dc44540cb803e 0x175c0c14109911a 0xabc00f84310d7a)) (q (w 0xb4c16b84bb0cc2 0x7ec065415f9bf2 0x32e25d84b905aa 0x1d720b2c077111d) (w 0x8b20c7cd4106ae 0x3c43fd41ff808e 0x1bf463b88a48477 0x6464387fa84fb))) (q (q (w 0xad61608c54852b 0xfbc21886e3096d 0xef414e88b8856f 0x6c43ec429d8786) (w 0xc7c61541b1835a 0x6c428388470fbe 0x36c090829d092e 0xcee12583c28673)) (q (w 0x273c15b813f0671 0x37e40af80e501f2 0x10c0018aaf06ce 0x2ef41eb829c82bf) (w 0x185c100837c853b 0x159431085cb120e 0x110424a42b78d0a 0xa740a880730842)))) (q (q (q (w 0xadc42789e3138a 0x211c1f983ef10a2 0xfb40018857100e 0x1e744e7871d01ee) (w 0x3e438a872518f2 0x34ec46e433981ca 0x1f9a19ec7030aca 0x31544094341853a)) (q (w 0x202400783f30582 0x2140448341067a 0xc7c659818702da 0x20b420085070672) (w 0x36c0af81210006 0x3e44e7871d01ee 0x133409f80e50086 0x59414a8019099e))) (q (q (w 0x1a8219cc077015e 0x7c4e781831c1a 0x14f415782d70862 0x10c200897306ca) (w 0x2cba0c1c4bb0972 0xe1413485950202 0xeac46e81e7067a 0x4dc06582a90622)) (q (w 0xc7c0c386890e06 0x14cc1dc8507108e 0x141c40481210972 0x40613e88568197) (w 0x79e4f182b710a1 0xc7c1888a8d1901 0x201a134c6a70d12 0x1994154826903ce))))) (q (q (q (q (w 0x1c0c09b871d0f26 0xf346f6851d0202 0x10441f983ef0796 0x10c1f681210196) (w 0x12ec25c84450a66 0xc7c62a88628197 0x141c3c6884707ee 0xb5c218801f139e)) (q (w 0xd9429e82a9055e 0x60c2e880cb12e6 0x13340af80430242 0x59414a8019099e) (w 0x12ec25c844500ee 0x349203bc0af0672 0xb4c0fd801f06c6 0x1dc15581391222))) (q (q (w 0x57c19c84b90976 0xa5426784cd0086 0x6400180af02ca 0x1de2a1881a8033) (w 0x36c07589311035 0x32e15c8c54815f 0x7e200cc0191159 0xf3420e410184ea)) (q (w 0x3004230843282bf 0x3bc2d58b091a0e 0x81463741658afa 0x79e1a982468307) (w 0x38c1b0871f0891 0x25bc4f440e381ea 0x7e43a9846681eb 0x35620fcc279008a)))) (q (q (q (w 0x164400c41fb879a 0xae464d82e484d3 0x299a13ec929103e 0xef42358d6506d2) (w 0xe7409b86e50862 0x12ec401853d088a 0x9f406d810b0972 0x133c266804317d2)) (q (w 0xc3b582691722 0x3bc38f427d8032 0x24c4408429581c2 0x31dc3fb42b7913a) (w 0x141c44543398ff2 0x2a9400c433d90c2 0xd7622084208683 0x12dc6a685f5175d))) (q (q (w 0xe7434f81fb01c6 0xd0426680431396 0x646a184cf0186 0x1432071c26902a2) (w 0x132425980e30b46 0x2132071c4110d22 0x1845d7408d811a 0x10c552839d026e)) (q (w 0x12ec22284130b56 0x133c26680e30972 0x1cda030c01904d2 0x38e19e808d18d2) (w 0x10cc38f801d1b59 0x1b9423580e3172e 0x272c1ce865f0d3e 0x184266804304fa)))))) (q (q (q (q (q (w 0x6413484cf0186 0x307415b884e867b 0x2b415bc3bf06aa 0x124c32f81a90bba) (w 0x1e5c4e5839d02ea 0x118459287650e7a 0x353425a801b0b56 0x16a457c853f0a6a)) (q (w 0x2e44061833d1832 0x9a426784cd0086 0x9f419281510032 0x1c7c65b40ad80c2) (w 0x38c1e9839d026e 0x38e22284cd0086 0x299c68d8d81077d 0x5d62e386e50c9e))) (q (q (w 0x5d43278d1b056d 0x11846b2839d0dca 0x306457c85350b56 0x12e425d844501c6) (w 0x13340218b91015a 0xc9400c8269099e 0x29c2056c06104fa 0x18ac68540e38a0e)) (q (w 0x213442f888b001e 0xda41df829101c6 0x1c7c6b283d314ce 0x1b945d78cb708d6) (w 0x272c1ce81370d3e 0x10c5c884c9154a 0xc9400c84cf099a 0x306440a40e3888a)))) (q (q (q (w 0x12e425d80e302eb 0x36c0858103021e 0x9a413e8061015a 0x32643fd40618032) (w 0x1860308019015b 0x182071c1d31879 0x347a030c26917d2 0x6a63468c7714ca)) (q (w 0xeea030c061107d 0x12ea13ec6e11aa2 0xeea15bc2c70a42 0x1084238433d9676) (w 0x1cc0d8844102da 0x5441ce829d196e 0x273c38f87250a0e 0x3e402187150e3a))) (q (q (w 0x133406d80e501ee 0xc26781210976 0xc7c13480610032 0x6ac14e87e08363) (w 0x273c38f8e0b101e 0x3e40218cb90e3a 0x133406d80e501ee 0x12cc26781210976)) (q (w 0x9a403086910992 0xd720d8c1b1063e 0xe7414e8cb700e6 0x1c7c3928507108e) (w 0x10c38a871d139e 0x12ec26680e501f2 0x18400c8003099e 0xd760d8815104d2))))) (q (q (q (q (w 0x6c41ae86d11099 0x63a0d8c26900c2 0x7c41fe83630c9e 0x1cc2208b970842) (w 0x198432f86e5196e 0x2da44e5839d053a 0x1c7c39287810f3e 0x1c54196871d139e)) (q (w 0x39407b80f90086 0x133c25d84cd01e2 0x9a403080190006 0x382a001c5a30682) (w 0x39407c80430e3e 0x18426784bb099a 0xc15b407384d2 0xe03081b100e6))) (q (q (w 0x1114562839d175d 0x6426685a300e7 0xc1a0826900c2 0x13340398018831f) (w 0x373a039c06104d2 0x111425a8e0f024e 0x2fe403941b18086 0xd0413484cd0826)) (q (w 0x299c37240738006 0xd8c51942b78722 0xade2228789056e 0xada1a0c69f1395) (w 0x16ac44642b787ee 0x1b941c5830d040a 0xadc6b2846108d6 0xc7c2228b910682)))) (q (q (q (w 0x133403980430242 0x9a40308019099e 0x91a039c18f0006 0x300c19c434184c6) (w 0xfb41f981090a6a 0xf341e584cd1a86 0x6c43fa4109888a 0x14d415b89c08363)) (q (w 0x10c2228b910362 0x18408484cf099a 0x9a4001818f00e6 0x148a001c8530032) (w 0x7ec65b8661033e 0x12dc1e38d431276 0x13340218c7901ca 0xa7423840738972))) (q (q (w 0x1cc40481ad02da 0x133402189cf0e3a 0x6426781210a0e 0x39406d831f04d2) (w 0xc25c80f901ee 0x1c7414e410980c2 0x6ac02187e1139e 0x3e465c880f099a)) (q (w 0x48406d80e501ee 0x12cc26784b90b52 0x42403086910992 0x3de0018269063e) (w 0x22c179862b0859 0x32dc3eb83d1093a 0xf14163839d053a 0x16a43fa410987da))))))))) (q (q (q (q (q (q (q (q (w 0x1c7403987ef0212 0x13340218c79139e 0x12e407280f9096e 0x283c1348019099e) (w 0x3de07b80610006 0x211c28385a91099 0x9a400c84cf00e6 0xc50780f70fda)) (q (w 0x71a001c5d100c2 0xb54169807384a2 0x426220841a81ef 0xc03083a70031) (w 0x6615c8a208007 0x1863118cb10c2d 0x1ff20c7ca650c25 0xbba0cfc81701d6))) (q (q (w 0x6b615c88b10d12 0x7f418783ad1159 0x6b434182e506f2 0x32920d6c0030572) (w 0x6b441f41b18c52 0x12c421c865a84d3 0x252a14ec67b0dfe 0x2a8a15bc2b915b2)) (q (w 0x219c45182d583ca 0xadc28380cb0626 0x22c444d819f0d12 0x36c63482b90006) (w 0x19ec06a800e856f 0x8141a382ef8b9a 0x641c48719155a 0xb943418c691456)))) (q (q (q (w 0x27fc0e882b91446 0x28c057880085e7 0x36c15b82f30a12 0xade2bf8890815f) (w 0xbce40d80eb1001 0x36c1768a97129a 0x17344d8829c8673 0x355c00c8a8b040a)) (q (w 0x2aec0518a9f1266 0x27fc51181d10672 0x31a405782b70d06 0xc26484b30572) (w 0x2102051c57301b6 0x31c13b80030a12 0x36c2c882690146 0x24c455288ae8147))) (q (q (w 0x252a057c00301b6 0x22dc43340c7992e 0x31c06588a30a0e 0x306444840c78006) (w 0x2bc40b819f018e 0x1fd2057c0a30006 0x2a5a063c80f01d6 0x36c05786831a26)) (q (w 0x1c72051c6dd0146 0x28c41f40af8262 0x9a61468a648147 0x59626781650999) (w 0x2b6c4588173033d 0x5ce06d82b91446 0x2ab4187820505dd 0xce455d8a9f1266))))) (q (q (q (q (w 0x1a0c4ff8a2303a2 0xae463481ad02e6 0x28c41f80db0006 0x5ce2228dec8147) (w 0x2a3a0cfc0031151 0x27fc1bc81d11296 0x1a0c15c810b17c6 0xa040ff814e853b)) (q (w 0xae41bc81fd061e 0xaca0ffc2e10d06 0x2ae4635843507d6 0x8d425087070a1e) (w 0xce609088e6856f 0xc4c1018995152d 0x1a0c15c86dd0672 0x4140ff435d833e))) (q (q (w 0x14143858d2683ff 0xd86604886b0c5a 0x1c2c2ee8505159d 0x188c69386170b8a) (w 0xd8644f8361114e 0x141444a8cf5099d 0x6dc2648c0910d6 0x188c15b8d2686df)) (q (w 0x227c1b0836f114e 0x80c53180471266 0x6dc0e5814f155a 0x12cc0ff8a1b00ea) (w 0x1a0c15c82ed0992 0x7fe0908113020a 0x7fc15bcadd0625 0xd740d681050226)))) (q (q (q (w 0x67c34182b9053a 0x7fe34b89ca835b 0x1c1c52484270819 0xbba14ec2350942) (w 0xbbe0fe820512ea 0xd764558a9b1029 0x17340688a910cf5 0x286c03a811d0396)) (q (w 0x23841ae896f135e 0x2a3c1898203152e 0x12cc36e83390196 0x6b40cf86830572) (w 0x1b1c316898e86bb 0x1734604867b10d6 0x227c34182b9114e 0x188c14e8d2686c3))) (q (q (w 0x3c54580d506c2 0xd0c499896f1256 0x1324259830f0032 0x288c1728c6905da) (w 0x7444a581b70572 0x1a0c177868313fe 0x74415c82e518d2 0x3024435401993fe)) (q (w 0x8d4311862d114e 0xd0c499892b113e 0x645568203008e 0x27fc1728a23036e) (w 0x237a00cc2b918d2 0xa76066814f019a 0x62177ca731011 0x67c0d6835d053a)))))) (q (q (q (q (q (w 0x51c08e429d8992 0x6414e80cd0012 0xd740d6819f0966 0xb944b78a2a8033) (w 0xd765278812853b 0x203c1b0c57f15f1 0x1fa409682ef0a0a 0x8dc215850e85df)) (q (w 0x6c631481b10be2 0xdbe1ae8a4705dd 0x21a41b8c12d14e5 0xdbc1d1c7ff114a) (w 0x1a5c373898f0c5a 0x29440d885cd0cf6 0x1324259810301a2 0xbba0d8c6830572))) (q (q (w 0x18b41d1835d149e 0xadc0878025046e 0x91c12d82670362 0xd54170834312de) (w 0x1a0c547829d0196 0x3a0d8c2b90e32 0x72c2e682471556 0x6c44d78a1b00ea)) (q (w 0x2a3c1898203053a 0x6b400c80cb0e32 0xae4051819f0d06 0x1c0447c4019907e) (w 0x233413489e68147 0xc4c33b830d0c46 0x188c5fa41ad8d06 0x9a60e788ca8363)))) (q (q (q (w 0x6419083191081 0xe0c53640198006 0xade3208246853b 0x289a170c8cb048d) (w 0x29e417042ef8e06 0x8dc13f896f18da 0x29cc45042e18466 0xdbe284819e86bb)) (q (w 0x21941e58c7b111d 0x1ec00743a386de 0x2f8a1d5c085074f 0xee61bc82470576) (w 0x25521d1c3a31155 0x29f41bf88990c52 0xd421dfc10b05d6 0x74c44c43cd87e6))) (q (q (w 0xefe1d1819f077e 0xb9c2f582bb182d 0x74c3148c1d14fa 0x17aa200c89907ef) (w 0x293c407441393f2 0x100406d85091952 0xefe0cf83a3077e 0x1006085837905d5)) (q (w 0x36c28487111125 0x9fc200881907ee 0x128c1d582370466 0xefc44e862903a6) (w 0x353a11bc19f0746 0x142c11b427f939e 0x22dc4504237833e 0x21941dfc57d0747))))) (q (q (q (q (w 0x18d42ec43f7911e 0x2712200c7010da6 0x171c200842d8a66 0x217c44688950796) (w 0x206a218c2e70ce6 0x271429985430802 0x10061e588a10b8e 0x150c38089a703d1)) (q (w 0x10c4200880910d6 0x19cc14e862307ee 0x182224c2e70a12 0x119e100823300f6) (w 0xfdc218840110d5 0x112434a870108ce 0x25bc33686730a12 0x13241758a7d05ce))) (q (q (w 0x1c4442f43f7853a 0xa7406d82271012 0x225a1fbc3f70a12 0x2262200cd0d1896) (w 0x1ec11a43f787ee 0x19dc3098061050a 0xe0c1dc8be30402 0x6dc60488a08773)) (q (w 0x112630a8bb28863 0x8dc1fb843110c9 0xee2233c019033e 0x223a1dcc6230396) (w 0x5d4503446b8a12 0x188c34a86b308d6 0xfdc23384c90772 0xee600c819f046e)))) (q (q (q (w 0x21940cf867f0861 0x67c11b83f70772 0xb821dcc8990032 0x128c1d582e183a6) (w 0x8dc0cf83b90c52 0xeae2a18814846f 0x8de0cf850b046d 0x19921dcc54f1029)) (q (w 0x22842e388ab0d32 0x21921fbc2e70552 0xfdc218c0db044e 0xe5c6ad43f79132) (w 0xb9c15484678ff6 0x8dc00c88530862 0x125615482f888e3 0x128224bc13305ce))) (q (q (w 0x8bc0258379050a 0xaa40f2840105c6 0x204417c82fd132a 0x4cc1cb84971536) (w 0x11c4427889d0fee 0x641fb85f30c46 0xbaa1fbc237033e 0x36c25d44019c0a)) (q (w 0x2b22200c3cb0802 0x19cc15d84cf0ae6 0x4cc45a835505c6 0x22b438284010fde) (w 0x3294456440190a6 0x29cc68644718c46 0x227c3fb8ca50266 0xfdc2008861109e))))))) (q (q (q (q (q (q (w 0x143c11b819f0032 0xfde11b84c90966 0xfdc336843105cd 0x10c60998a728803) (w 0x218442787f7112e 0x641fb867f0802 0x1fe21fbc237033e 0x248c23344019812)) (q (w 0xd72233c3cb046e 0x119c23884010266 0x644298237033e 0x226443283f7036e) (w 0x8dc25984c90a1e 0x1c1c0d888a086bb 0x100611b87fa87ef 0x67c1fb83f31282))) (q (q (w 0x132425988530a1e 0x21941ae82370032 0x1eac4fd85ea86bb 0x74c31485cb01c6) (w 0x17ac01989f881c7 0x250442943f78bda 0x21943fd88a107e6 0xb9a071c4b301c6)) (q (w 0x119e334866d07ee 0x24dc287870701c5 0xd7431481d308ce 0x67c00c84c90966) (w 0x67c28280e3846e 0x10d41f588be86bb 0x12841428c6b1776 0x1f41038943080a)))) (q (q (q (w 0x19f4380893688cf 0x125e1cd88bc88e3 0xb9417582bb1215 0x223a25ac379093b) (w 0x22ac1ae84bd86c2 0xe0c24a82e48a23 0x21340638133072e 0x364c429449581b6)) (q (w 0x233c4264495892a 0x119e31684668a3b 0x33941e9c3d30975 0x16a4696857d0a7e) (w 0x3c01c846710a2 0x201c1c188bb1232 0x1b74259884f1832 0x125428e88cf0afa))) (q (q (w 0x2434503893688cf 0x36c075881b0706 0x233c31684710d66 0x18b4238846710b2) (w 0x641ae84010a22 0xd760cf80e3046e 0x10062f583db1889 0x1fd2215c42b0f55)) (q (w 0x3c55e839f1832 0x327455e439f9002 0x119e426800f0266 0x201a24acabd001d) (w 0x206a28ec00f020a 0x4cc6ca800f020a 0x150c5f3451d8a3a 0xe7c23384950a3a))))) (q (q (q (q (w 0x11c403e80870a0a 0x18b41ae851105c2 0x8dc0cf801901c6 0x1dd425b4019907e) (w 0x38e474885480fb 0x20fc00c8327033d 0x8de1f389688033 0x33221aec28d06f9)) (q (w 0x1f721cfc6550d0a 0x1772233c15900da 0xb3633284bb059a 0x55a19ec39b0679) (w 0x1414432449580be 0x147610281ac8a23 0x7c228fcd830ffd 0xe5c61b81410272))) (q (q (w 0x18209cc2ab06ce 0x27ac1884061840a 0x1c1455288ac83e3 0x7e00f84ba8a43) (w 0x147a290c521033d 0x67c29080190a12 0xb442eb8c468a3f 0xaac2a0836718f6)) (q (w 0x148e28f870e8a43 0x28ca25ec51f0979 0x147c385453d86ce 0xc3437588cc8a3f) (w 0x21922a6c20518aa 0x298c00745878a16 0x1746311854c8b87 0x148c25e89f30a3d)))) (q (q (q (w 0x21345688018897b 0x148e2588c128a3f 0x313a2e9c3f312fd 0x14ec48b45d58c42) (w 0x273c45c45d78a96 0x18634180608bb3 0xc4a2fac6291995 0xdbc3fd45f78286)) (q (w 0x18ae6d0889886df 0x12f40cf85f50032 0x67c282886506de 0xdbc569801886df) (w 0x6c619081b086df 0x219445083cd111d 0x19960cf84bd0362 0x67c332850b0ff5))) (q (q (w 0x1044287466586de 0x19ae0a884c90966 0x19ac42f862d1995 0x64501819f097a) (w 0x211a332c36f0cca 0x6428f8d9d0a42 0x1fd429087ec8a3f 0x640cf851f0a16)) (q (w 0x19f409c88948a3f 0x2134314832b0d2a 0xd84109888b0fea 0x147c00c819f097a) (w 0x280c462884c8273 0xdbc00c83670272 0x228209cc8ab0cca 0x109c11a436f8c46)))))) (q (q (q (q (q (w 0x338a25ec20513ce 0x5cc25c451f87f2 0xe3406441738976 0x14861f988e48193) (w 0x67c09c8707111d 0x19943808a308ccb 0x1992335c139033e 0x29c426646659b2a)) (q (w 0xcac28e88a10a16 0x1c0426487fb10a6 0x4843358139033e 0x4e43598a070cca) (w 0x360c00c8ad1033e 0x11ac3fd432b8032 0x17d62fa88988a3b 0x1f22c3c5870ff5))) (q (q (w 0x214a03ec2cd0d2e 0x1f2166c36f1996 0x214a03ec3cb0b8e 0xcac166807d0bea) (w 0x1f600c8139033e 0x1f603e8587033d 0x4e64268505108d 0x2b4400c8d8300f9)) (q (w 0x120457640198032 0xb3635386f700fb 0xbac61485e31225 0x17d66578b8e86df) (w 0x1f42332c28b0619 0x24e43da466b8ef2 0x7742f6469d85ae 0x195c30946a187ba)))) (q (q (q (w 0xf740ea83a48d47 0x1ae60c786168d6b 0x2312323c6470db1 0x1a8a039c9f500e6) (w 0x1a8e342824713e2 0x3472360c3db1305 0x2ca44af46d18d1a 0x36541ab813d0e3a)) (q (w 0x39607280f91466 0x1b9e43585051129 0x1a0c34a83230a1d 0x1bf61e587ca8def) (w 0x10b6353842d0dad 0x161a391c0f10b0d 0xed22c3c72313a6 0x196c51347238cae))) (q (q (w 0x2dc14182a48e4b 0x122c2d54727817e 0x396072888e8917 0x1b4a15bc6ab056d) (w 0x23d2369c63f0ada 0x161c41f472993a6 0x187437b8ad28b0f 0x1bde20884c90966)) (q (w 0x242fa472f8b46 0x10b41aa86fc8e6f 0xe8c456872f1132 0x1fea216c82d0afe) (w 0x1cbe28486fd93a6 0x223c39785090339 0xadc36d442d885a 0x12e215bc37d0dae))))) (q (q (q (q (w 0xb34392473d8a66 0xe1e1a183868e4b 0x2262166c2cd0efd 0xefc37b8745844e) (w 0x1b6a1dfc42d111e 0xdf61be82470c8a 0x142437bc9d90ff5 0x97c2f743bf877e)) (q (w 0x1d5e15589728ea7 0x10b621680e5077d 0x10b4284819d077d 0xe7437243bf905a) (w 0x15f4108864b085b 0xe8c44782271132 0x1c1c072888f0afa 0x20fc41683bf144a))) (q (q (w 0x159415b40e58b0e 0xe8e32b8a68856f 0x15b424c809d08b9 0x22a21dfc63f07b6) (w 0x14b4258449981ca 0x265c1a9852d81ae 0x16746734587857e 0x1dd615c8d548ed7)) (q (w 0x3382065c3190195 0x22c1594779863e 0xace1278b8c8117 0x2e123bfc6891aad) (w 0xc842e847818d16 0x8f615c823c8ba3 0x232225ec6250979 0x7cc4c5478b8256)))) (q (q (q (w 0x1e461c189188f1f 0x24922f3c5e718b5 0x1e4e38086a70e7a 0x223c388c7111029) (w 0x1e4e45685110f26 0x1b5c15d85250875 0x19fc4b782470c2a 0x195432b87010d4e)) (q (w 0x18742e58ca117b2 0x3943c988ad0e8a 0x24cc3208baa8a4b 0x2a340288b931552) (w 0xae4341831d0e02 0x14629280e5115a 0x14cc2a189250fd1 0x1a9c38084b90e8b))) (q (q (w 0x1e5e4e987ec8f27 0x1e5c467879311e9 0x1e4e0728051115a 0x14cc2a189251011) (w 0x1e4c479850b0972 0x39445687010d4e 0x214c29088a08f27 0x14629280510f26)) (q (w 0x274c3fd890502e9 0x149602880e50e52 0x214a0bac175111d 0x1496028852511d2) (w 0x12cc287890502e9 0x5d642984110992 0x5d2394c5090ff5 0x14429288e90e5e)))))))) (q (q (q (q (q (q (w 0x56a028c01901ca 0x19cc18b417580da 0x1440cf45258cce 0x23ec391896e80a3) (w 0x29841a0472f920e 0x2a3455482e31202 0x287a1a0c2b90636 0x1fa23c9c0db1262)) (q (w 0x24c43c988011832 0xc7449880c701b6 0x3654456479381b6 0x1e7642981330f2f) (w 0x1fb43cfc8e91001 0x23a4426479d8f3a 0x1e4c3ce47a3912a 0x14407287930f46))) (q (q (w 0x2a5c09087968f27 0x1e5e19180db0d06 0x4843cb88e71129 0x14406d80e5152e) (w 0x1e4e3c983230d06 0x15f43cbca83099d 0x1e4e3c987a3115a 0x15f402881650ff9)) (q (w 0x241460c881682cb 0x22c40b2849901c6 0x1fea071c7931122 0x14cc5f34165943e) (w 0x1c0435389250f27 0x287c3a28be68f3b 0x126435380510f3a 0x29823a2c0e30e02)))) (q (q (q (w 0x15cc3cb479d86f6 0x19f41a0879d1596 0x2b2a3cbc3290e02 0x22823cec7010cfa) (w 0x15cc4328a83118e 0x18741bd8aa90f3a 0x1a54285879706de 0x14406d87450652)) (q (w 0x38c380867d0932 0x19545ec40e39152 0x223a194c5cb0c3a 0x29540f040e381c6) (w 0xae44ff8a971446 0x36c2648683063a 0x2aca1b7c0e500a2 0x1b6c5c486ab04c6))) (q (q (w 0x159461383830ab2 0xdbc0b744998e0e 0x36c07180e50932 0x23a4179416f80a2) (w 0x1264284816f05e7 0x394071805101b6 0x19cc5d682e482df 0x36c0b28c270706)) (q (w 0x10ec32c8bd686df 0x10c46f2449991d2 0x1acc24c88e90dce 0x19bc2ac81810b46) (w 0x1e7c3838c270cce 0x1b6c31f85e3056e 0x1c1c2b283831712 0x14406d836f05e6))))) (q (q (q (q (w 0x14240b780e501c6 0x309c50f416f81c6 0x5bc28487fb0d4e 0x22a4071805101ca) (w 0x25bc24e40198032 0x66001801880a3 0x38e33486770621 0x91a072c31f030d)) (q (w 0x1a8a0b7c96f1636 0x24cc6378677057e 0xa340d44187840a 0xef46c381548353) (w 0xbce0df869c856f 0x1f3a1b7c01910e9 0x126670682d7038a 0x199e3c28c910999))) (q (q (w 0x223a334c9d910c9 0x2ad446e469d89f6 0xd5c59446e78d4e 0x1e5e1c58a3c8e8b) (w 0xf023cec209048d 0x6f438e47a38736 0x18fc1ef85ee8f4b 0xc842e881ac8f4f)) (q (w 0x14c4f341ad840a 0x91a030c62300c2 0xaa415b47a98502 0x260215bc36505a6) (w 0x357a3d5c5cb03aa 0x1b9c39141a98352 0xe4e2ae87030726 0x33140aa8127015d)))) (q (q (q (w 0xd641b4875c815f 0x33141e7892286b3 0x5c2ee4369838a 0x24cc15f83168e47) (w 0x1ebe15682d28f5b 0x34043258d6d1281 0x10a609984290266 0xcee1b1833b05ad)) (q (w 0x50417d804509a5 0x6ee0dd8c768283 0x562269c3df0875 0x332a3d8c13100be) (w 0x21920d6c623035a 0x8e400747b589fe 0x223c1c988528f73 0x3a464c88ad102a))) (q (q (w 0xbb456a43938dfa 0xf5c1e143938726 0x1f1e1558bc48dfb 0xe4e00c839310e9) (w 0x133a3e4c65509a5 0xe4e1c9812d0afe 0x168621a84370b41 0x3f23e8c393107d)) (q (w 0x133a3e9c32d0e62 0x1fea09ec9cf027a 0x50c15a47d18fa2 0x13f444742b5863e) (w 0x2ae23ecc7d10faf 0x36c57047dd94a2 0x643ec88748fc3 0xaac0f782fa8fb3)))))) (q (q (q (q (w 0x3a4098866a8fcf 0x1f9a335c0e902aa 0x1f843e247e78266 0xd4e0bd83528f8b) (w 0xc3a3f0c4a70cf5 0xc426342d585aa 0x1b1445040318bde 0x133c27c8a710ae6)) (q (w 0x25bc09984c91282 0x1fae31086a28d8b 0x892401c13302b1 0xe7a402ca9912c6) (w 0x111c1ea439f8b36 0x2ca42e4871c8b37 0xb5c15682af003a 0x17260df8d990f96))) (q (q (w 0x82409c3651582 0x860e083cf00d2 0x16b21e7c3591a65 0xf022a3c48d0a8e) (w 0x2d441e748178526 0x2c1c3c48a1c879f 0x1a7c45b89e0903b 0x10845a782249053)) (q (w 0x1c740e080690bbe 0x7063c483c9173e 0x2dda1e4c7e10309 0xae41e4482b8b8e) (w 0x205a1e4c6a70d12 0x1f14179439b8736 0x22642e4883e85e7 0x1f161e1882d0b93)))) (q (q (w 0x34cc6b884890381 0xd04280885310ca 0x26da0e0c8990d66 0x1fec0d980bf00b2) (w 0x14e455b845b0382 0x22b440a86a711ba 0x16ac243882d1532 0x179c1e182910b52)) (w 0x1e4c2bf83550f8a 0x383 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,631425893006340754539971584148),(3,8412530502476195242009),(12,16979255381),(15,46731727372293),(16,3726571088203458117637),(17,515044718053547161499015979150),(24,39216871107069651019518920144064970920),(26,108312969494662),(27,59243416400319521383055493),(38,13825794191),(40,9334881263145949929620),(48,616563963369094323335022846103),(57,722987209224346665920328048644),(58,1031427681043259561),(59,9371648620262064889941),(62,77380661434359820748185790),(63,62870046267194771252543621),(69,8523328117690751852689),(70,67706081564503874487107636),(73,900812294652559497),(74,123159329702032),(77,62870636653085369849487496),(81,1148557009912299708),(86,10201587799),(87,122407465870126401263443988),(99,8264843990133075779605),(100,222105577119788),(101,1040432131384615062),(103,75566055071195379098886291),(113,1022421581367271574),(114,9408663730893022765206),(122,9334881264245931360420),(123,88255274419400942389723140),(125,13745371881479),(128,10847144917140509089798),(132,418877101442646084),(156,1121496369216421942),(158,1787980734951211012),(160,423386197420032007),(169,563000534983155748),(174,77380661434362018496241847),(175,382846105198592005),(178,85772108210197),(183,9445872497403442348204),(184,139103322218702),(185,37480242588286357592047636),(186,40133852299281),(188,9999933465),(193,8523251547150365376681),(194,633902378470275643323539177662),(195,77077581330115492394139817),(196,77380661434350473758605366),(199,628947897455209185316324098214),(206,98966247743509),(207,16643711061),(210,4021840617514677665836),(211,51681207427091),(212,9371986446865275478185),(214,1121523313090568342),(216,1153058409308151977),(221,8523427186985136799831),(224,42540427879315397424735157268605837399),(235,828761848849604741),(237,8707908163811694452869),(243,75564874335436931207626906),(244,5192928284427612446227116366004372),(245,77380661434359820211175599),(248,9076626847213796114492),(252,4095636594411230789671),(253,27203967239142594794635270),(255,16845365335),(264,1121527164602982497),(269,76473007717346079250292900),(270,1121523314164293729),(273,631423775762676315618001911977),(275,55531042054164),(283,623991905946996022877976330372),(284,74357498236005667501957255),(285,83568588398613),(286,9445881522747390468275),(287,8523726907),(299,3020234781),(308,9335097462319832473769),(315,810733705034899477),(318,110621398517228526578942012),(319,29319956398883712532529156),(330,1842018978516606982),(333,9335079443514820132892),(334,9334881263145278742681),(345,4575283464424686755886),(346,1040432130579177619),(347,74355690162257349088321556),(354,53332018831428),(356,2693544428271510560804),(357,495452588557656105),(358,633902378470275643873630453950),(362,4989943235330579381096770515427401),(368,76473118411300978417803400),(375,9408979023553500029118),(376,37782953708079374922121269),(377,5192923322693485368544902318039081),(378,67623992074276),(379,33539064520742),(390,855785096552431766),(394,9076653869361651949718),(404,1148554809681158351),(405,141298586280021),(406,213856219611140),(407,74960337607122626161082516),(412,10134478935),(413,3557138452),(414,69827176136751),(415,9408663735841026416790),(418,66498963579883003948712076),(420,4543769842966944693432111093366920),(423,1108009767241474203),(424,6510272582),(425,619035913110468662295442718866),(428,222105442828317),(430,1139542110183596189),(432,68725987008597),(436,454903698095767557),(439,16980279383),(440,56630687899673),(441,562996686222671901),(442,1148557008301686839),(444,103915996954781),(446,77380587498742194661343389),(451,860291444757594268),(456,222109872152620),(457,76473081297118850762317849),(461,8523210793),(463,1148557008704381135),(464,141304359002208),(465,9408884439714383716527),(466,1040457421158686884),(467,761192459464155268),(468,68723436593188),(469,85768417288277),(472,17047216310),(474,9445881522748464226476),(476,85770296336469),(479,9335083938325132976273),(484,42540468506032211561195810578253668533),(486,56631359103049),(487,222105040134173),(489,55531041619973),(491,222105442885678),(507,70126147164364328548991125),(512,623991905946996016830192525476),(521,574473397570472579475550011524),(524,77077323026173159754268826),(530,8707894637619850805385),(532,70126220505415531538866201),(533,623997043881729379004184961193),(534,8523726942),(536,463918595274367001),(537,224306412503116),(548,9408979025202096079020),(550,563000536124137532),(562,33551012273072582468943916),(563,6641476425017444212758),(565,16711360608),(566,139105066926284),(568,9408979025202364457129),(573,122608969900183),(581,53332622827537),(583,68725986926609),(586,328776518169952263),(587,69827377741871),(588,3726512548007116963846),(590,6936804533563708219540),(592,1071984270166769830),(593,1031423831812808851),(602,6789217066326523355284),(606,69823804916390844010201257),(610,8560320698775009263765),(613,88255274414892394825711620),(617,1031444175731146949),(618,8389115963),(624,119859250946199),(648,16711950408),(654,16710893592),(655,31133160660864922755940356),(656,56630687899703),(657,5071218964876397398796687138766994),(658,1130507972356915350),(660,71335183677961894102401192),(662,117661972979867),(670,8523849781),(675,53331481927709),(678,636378257774015576790543966358),(680,98967322140813),(683,139103053717710),(684,1153060607526084765),(689,8301958157414907936913),(696,68727664902197),(699,1783495277937418316),(707,5071174397523272421231499501068471),(717,11953981098307493601284),(720,123160269340877),(737,74356280539203979342659716),(740,8412525993377264967721),(744,77682892871240829436764310),(745,572013784035156041),(746,69823915520293541906776200),(747,37782363340203724858834988),(748,283750966988161028),(755,1153060607123431581),(762,40878608940755437874414784485063458950),(763,74355727132375418844422291),(772,619042261483807790925434208406),(774,118211661643980),(775,616568497283720817802066059390),(778,1148557009912176828),(780,5704917069),(789,1026867449184034841),(798,1040457421158785193),(803,76473782489603825087250604),(818,8818399452329718177942),(819,122407502795158439852572678),(820,109953914445844),(821,26296350424623101465829401),(846,16711852128),(848,8560320698774204096645),(849,77077581330138582339649705),(850,67706782689426603701436470),(858,1040457421494231173),(860,76775866388575340004229286),(864,9335097462319832735945),(866,5172640914600990878103780595261465),(872,71939646596753318401589398),(873,9445872513899338244253),(879,9408695262138332397718),(881,1783494178157273166),(883,1153061709319733421),(890,77380661420849021262217422),(891,83567782993940),(893,1153061708313116862),(894,222104905973806),(904,85768417222676),(905,5838921766),(906,216055242866692),(907,5172633490890096238072543470608551),(908,1121500773102297238),(909,213858904293420),(910,222652312633348),(911,224851335888900),(912,7748447747163028619411),(913,454917440850173957),(914,77380661434359820144066734),(915,62870489056614781230874760),(916,16711950360),(917,55617340012335922936791142),(918,3318031),(919,633902378470208089879018397877),(921,3136207726600731828249),(922,3252501),(923,40878608940755437874414784485063458949),(924,3318037),(925,3350805),(926,14831755284),(928,3219749),(929,3252517),(930,1819487788119498793),(932,3350821),(933,3186983),(935,3252519),(937,8707894651363545030829),(938,216057927548972),(939,46732935602205),(940,217707194990636),(941,213861052039244),(942,222105241501740),(943,224854020571180),(945,1480737233094692327419541605974025),(946,216060075294796),(947,47832917008403),(948,393263),(949,1148538315932745878),(950,1144052860663341242),(952,8523251547150365327510),(953,4026900521),(954,1031424932129742981),(955,3252549),(956,8560113501852780404871),(957,3318085),(959,9408965508355497320620),(960,70126220933327874010955926),(961,3252551),(962,3318087),(964,222657145061452),(965,46732935602201),(966,217709342736460),(967,56628540219439),(968,1139511872942481555),(969,14831853655),(971,9076626847211916353587),(972,68725181653069),(973,3318097),(974,1040433780786299047),(975,1143997874074738712),(976,22542538678277),(977,8523218991),(978,14942101413027458990086),(979,9335083949870810767524),(980,105015844151468),(981,8560329707623531487365),(982,77078097640790622163222678),(983,32989308690452),(984,47833654960135),(985,54429382639636),(986,16711852104),(988,609136625549358428176033923204),(995,3691421721),(996,77077839584557265688633541),(997,454900949786730537),(998,138548934582325),(999,18135842856281024290144260),(1000,1139537711398584407),(1001,25388475337673277540712452),(1002,5838921778),(1003,14295441504),(1004,1139537711398125655),(1005,756683907134595081),(1006,139650795970704),(1008,9224480046622621474994),(1011,3800421122591875735577),(1013,77077544427643235665805481),(1025,47832447000584),(1026,900803498021822500),(1033,454911394677334045),(1035,4161134633),(1038,38386973792437332219338781),(1044,38386863170525733774237740),(1045,56631627620431),(1051,3691421734),(1114,491575),(1115,56631157776457),(1116,26575626284),(1118,69827377741886),(1120,53332152991766),(1121,382838957635182617),(1122,382838957366747161),(1123,463922444504735766),(1124,46732801155094),(1126,1071984270166614182),(1127,47832447000596),(1128,71636714075510014758789289),(1129,77380661420844622678540462),(1130,67624126308374),(1131,69825297047574),(1132,34088551882774),(1133,47832917008437),(1134,1153061709319864540),(1137,69827377725500),(1140,8523538487),(1141,53332152991769),(1142,1148557009912430812),(1143,60480052568134),(1144,65976335400984),(1147,201766424133708),(1150,123705326469192),(1153,819739250458689590),(1154,1139511323186667673),(1155,1148557008301686972),(1156,9334908288592877338778),(1160,30240126828564),(1162,84122639433780),(1163,3320765255823988736044),(1164,846777897163399315),(1165,959370087072440467),(1166,117110136283270),(1168,9408695262688423854230),(1171,1564720),(1173,105015844151461),(1174,100617327526020),(1175,8781695141206178586793),(1177,140200551833772),(1178,1148557009912398008),(1179,9445854497302006636713),(1182,950360688727212182),(1183,30829748465705265861550086),(1184,47833453879321),(1185,8523301086745796616327),(1186,9445872513899069612189),(1187,74355727132368820700758148),(1188,7932928714643804045462),(1189,100615582834820),(1191,130306960736462),(1192,138004615635100),(1193,69822679760934),(1194,9298203974172413362340),(1195,46732801155080),(1196,4095636601008770613294),(1197,8389001245),(1198,29138735923205),(1199,1040432),(1200,9445881522749001547998),(1201,900803498021822473),(1203,2140029502323630850052),(1204,9298203974172413624516),(1205,76171071437359852419358856),(1206,5213205735924504865738419768565929),(1207,139100905971886),(1208,26391030702085),(1211,76170886956420413016080517),(1212,32989040255012),(1214,828762948898160788),(1216,8560320698775009263749),(1218,9335097462319832735908),(1219,810733700538114069),(1222,34088551882790),(1223,1153058409375260853),(1224,110016824841387825380556841),(1225,8560329705973257527462),(1226,99516339626118),(1227,9224412492627606724791),(1231,69827377856604),(1233,9335160511064878760114),(1234,53332018634781),(1236,140204578291884),(1238,30240126844950),(1241,4685909891719534927897),(1242,22541666271249),(1243,5838675976),(1244,16711868500),(1245,47833655091225),(1246,68723033915428),(1247,109962437779481),(1249,10133643272),(1250,55531511914569),(1251,71333560125763489279221905),(1252,136901614182452),(1255,218254266122244),(1256,454914145604149268),(1257,5838675988),(1258,8523620444),(1259,136901614297140),(1260,40134926082068),(1261,328801260268757017),(1262,53332018438169),(1263,8560320698771720339541),(1265,8412616117598292582454),(1266,563017029805252677),(1267,8560329705973257527465),(1268,846777897297813668),(1269,1564732),(1270,8560320698774472663204),(1271,30239321432071),(1272,1040433780048076967),(1278,563000534983155732),(1280,563000536660877337),(1281,563003285439946777),(1282,1026871298280202260),(1283,141303955308668),(1284,8523296573793340145704),(1286,53332622876701),(1288,92363875885065),(1289,9224480046622218576019),(1290,851279296895164548),(1291,515045322516465967765447049350),(1292,3726656680789190877209),(1293,1121499673590669476),(1297,828761849185280148),(1300,8389042224),(1301,76169374120719644240347284),(1302,117661167321113),(1303,761192459464155270),(1305,1040444),(1306,4026867729),(1307,16711360596),(1308,40134926082070),(1309,8560118009300698333224),(1311,16711753824),(1312,436889300592959505),(1313,16711868512),(1314,140202833862860),(1317,328789163828887577),(1319,68725181227028),(1320,17047216301),(1321,1121523316177813670),(1322,117657945956485),(1323,77077544414117043620905126),(1324,623979512796944334466520883333),(1325,118209782145156),(1326,71637267518359673010102420),(1329,9076694401758298259591),(1330,139654017376430),(1331,38387490413869084560539692),(1332,8781695141208258961583),(1333,9076626847213795205143),(1335,8523251547150365376687),(1336,117661166788679),(1337,56630687899670),(1338,9076843046387410083975),(1339,619037123143232545580559597714),(1340,1022420481855627428),(1342,1022418282630906004),(1344,8523224525002509566087),(1345,12214525975),(1346,139650796069038),(1347,8449437547608159715461),(1348,9445881521099733713007),(1349,9076874545743393079471),(1351,9076626847213997645974),(1352,76473819184913246393303190),(1353,60480052568102),(1354,8523251547150365401238),(1355,76775866172376166591283348),(1356,9664077865),(1357,69827377668125),(1358,9076626847213796245567),(1359,9408668240540769550486),(1360,56631627399206),(1361,463926292795432998),(1362,8523849815),(1363,97318457376933),(1364,77380661434328480975610037),(1366,1121500773102297223),(1367,68725181423645),(1368,1135017067729715261),(1373,9408969982265559056532),(1375,9408668240540568223894),(1378,8523259933),(1381,77380661434359819607163062),(1387,824242854582960260),(1391,8389058589),(1393,846777897163571333),(1395,68725987065885),(1396,130307430383781),(1397,31131979875570177766735876),(1400,69825498669118),(1401,15944596389893),(1402,88859811120683203371794438),(1403,6510313563),(1404,68725987065941),(1406,1842018980529905672),(1409,34088551653395),(1410,53332421550148),(1411,69825498669085),(1413,77380661434351023514378446),(1415,6510305365),(1416,8523849787),(1417,5704458259),(1418,130307430523052),(1419,14831853662),(1420,1148540514956067020),(1422,25389360799403214108672004),(1424,463924642386993193),(1425,450608),(1427,1823973793681547270),(1428,222105241526313),(1429,3726625152843020312601),(1430,218258762702873),(1432,68725986992208),(1433,454889953395154949),(1434,8389361723),(1436,9408965508355497582782),(1437,69827176046639),(1438,69825296998447),(1439,69827176439887),(1440,9999425544),(1441,3542180230654153293840),(1443,69827377856572),(1444,626472621138346745410595561624),(1445,3320778767723590647824),(1446,4575283472122610548780),(1449,4575283472122610548785),(1450,486444287844851717),(1453,9076798001594171441302),(1454,56631627014151),(1455,8389361709),(1456,9076798001593969721415),(1457,30239858483222),(1458,1639370194458026028),(1461,56631627382820),(1462,29319956358351318570876972),(1463,56631425687559),(1465,46731995848709),(1466,59380540940324),(1467,56631426293839),(1469,1548350),(1470,9076798001593969074199),(1471,105007051849766),(1472,59380540940356),(1473,55531578957860),(1475,2515249074903823188992562502352900),(1479,609136625549358428175966994566),(1480,8523595835),(1481,77078356174455570743861416),(1482,25389360799404313821626372),(1484,9408663735840623763606),(1485,990910129817288852),(1486,1024059),(1488,68727664812061),(1489,1824027674583752780),(1490,14942299595603071041604),(1491,34088820334630),(1492,3691298841),(1493,1148557009912430780),(1496,6936791021114887479429),(1498,69827377872990),(1499,6789217068525882155156),(1500,7859141737249454276765),(1501,139654017458350),(1502,385041),(1503,8389001261),(1504,56631627333679),(1505,563005485335814217),(1507,1067478469435760772),(1508,56628540227631),(1509,2089231806845254059076751080964100),(1510,56631426162767),(1511,1765480330611507246),(1513,6510215247),(1516,9408961004756541432034),(1518,4021840609816753848364),(1519,53332622778385),(1520,828762947890700311),(1522,454910296508121096),(1523,6510313559),(1527,68916630855267512113897604),(1528,68915560935102388437680260),(1529,29140078370836),(1530,1153058409375654072),(1531,9187550532977523703905),(1532,6510272592),(1533,1121526065091354820),(1534,9187519006128649724039),(1535,1153058409308528824),(1536,1842020078028251140),(1537,28413077566733106960080900),(1538,77380661294714143680905388),(1539,454917444139032612),(1542,68725987041367),(1543,69827377872958),(1545,9224493560170953719986),(1546,32989040254996),(1549,9408884439714182586569),(1551,8389115957),(1552,1067452079008948356),(1553,9335178530960543547549),(1554,45943830283361617287807000),(1558,8389058613),(1559,4161085457),(1560,69827176546359),(1561,130307430326444),(1563,69822679785494),(1564,968373436022988947),(1565,16913375373),(1567,69823015346224),(1570,138554371571901),(1571,68726725247029),(1572,5213205741062439599101694346436777),(1574,70126147096801536703266948),(1575,70126220762173494038659208),(1576,7932955736241568268438),(1577,1148557009039925461),(1578,8523224525002509721750),(1579,7859141737249454194841),(1580,1139548160517439581),(1582,1450046),(1587,846777347407683732),(1588,1031424932129874068),(1589,139654017433777),(1591,8523251547150365376678),(1592,9408911461862038323398),(1594,88859848212345678522023942),(1595,1040457421293019305),(1596,1842018980395655174),(1597,68725986992196),(1598,959366236768223379),(1599,51682885427225),(1600,9445872513898734149806),(1601,1139532205316579349),(1602,6789217068525815013509),(1603,6308945945),(1604,8449626711987856973988),(1605,9408970007006248550533),(1607,16040902799),(1612,8523538457),(1613,1548415),(1614,9999425558),(1615,22541666254865),(1616,9335097462319832539309),(1617,631423777755100336306609701014),(1618,1148554809748234424),(1619,572025879535558743),(1629,307037240588872628475169177628),(1630,572010484829134927),(1631,68726255427661),(1633,4095636594410358423596),(1635,463893304023654407),(1636,9408979023553500029150),(1637,1153058409375260841),(1638,9224480048822248685746),(1639,1153060606586691772),(1642,47833453633555),(1643,463918595274121235),(1644,495452590638293065),(1646,9408979012556504359090),(1647,51682885181459),(1652,68725584339012),(1654,68727664713805),(1658,139652338819167),(1659,109957673000977),(1661,9408852905719624155286),(1662,68727664771117),(1663,6107619353),(1664,572017629976780822),(1665,30830486416546749686530052),(1667,6510329933),(1668,240187571441019956135555612716),(1671,126452360929359),(1672,16710795288),(1673,10134208599),(1674,191870819483724),(1675,16322195845417701916852228),(1676,222853690697250034379311685678),(1681,21762140573662811898560516),(1683,77380439978821254500040758),(1684,17531416839961858464342022),(1687,136905774579814),(1689,222105375793193),(1690,495452587550883862),(1691,8560118009301034123397),(1692,7822122094977765023765),(1694,71939646596761015184359593),(1695,9076622342514455814294),(1697,69824827482185),(1699,103915929854108),(1701,8560329705974398263431),(1703,1783478785128718412),(1705,9187334333253415149718),(1710,391847256133115929),(1712,963883583378350217),(1713,9076870068535266394247),(1715,74356870835014338048475289),(1716,382835107062530056),(1717,463901001410486280),(1719,954875284611965077),(1720,51682885427219),(1721,14831853648),(1722,824258248618221716),(1723,77379554490085665703985309),(1724,1121520016099434630),(1725,9076653869361651949734),(1726,7859159753297432559769),(1730,224854221955118),(1734,161082346160172),(1735,68726725238869),(1737,572010484828921881),(1739,46733808017433),(1741,1035941177416278159),(1742,563005485268770889),(1744,454910296507981849),(1745,563005484866117705),(1747,14905298006218704732185),(1751,360328106927792153),(1755,631425591586668726654827495614),(1758,30829748429675369062522886),(1760,67627347927078),(1762,6510272567),(1763,56631426015279),(1765,815235655193903236),(1771,15089828495700107870212),(1772,9408979023552627589310),(1779,13503584172140067668006),(1780,53882311630898),(1785,14646899455855478063108),(1787,47831507476487),(1788,68725584339004),(1790,68727664844845),(1794,1548343),(1798,55528894341140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20741a0c5e71029 0x341c65e882d0b92 0x15f45c883c30b56 0x1b5a0e0c3550382) (w 0x1e4e45686a70f26 0x20741a0c341107d 0x18d4338889905e6 0x14cc65e86db0dae)) (q (w 0x20b42d485ab1a0e 0x7043c9857d1722 0x5043d282d08383 0x5060648d710556) (w 0x1224179c50110c9 0x14641c789170f4b 0x5044298689030a 0xef42d58d070716))) (q (q (w 0x13241e182930532 0x12241c789168283 0x16a42d58d070a72 0x21941e183bd0532) (w 0x25bc280881504da 0xd540a0883f0bce 0x506456857f105a 0x146447584611975)) (q (w 0x341c1c58689030a 0x214c33585a90b56 0xf0c3f38293077a 0x1acc41f87d11142) (w 0x1fec41680190992 0x129c2f084c68bcf 0x2aa40c282dd0792 0x31fc42986891266)))) (q (q (q (w 0x132437388dd0bce 0xd5445681410ff6 0x34d20a0cb170382 0x15fc0a0418583de) (w 0x1e2441484928283 0x341c1c88cbd0f36 0xa6414f83bd0b56 0x20b41aa857d0786)) (q (w 0x7fc36b41418282 0x1e4c2be85a90a66 0x1a920a0c88f0282 0x45c00241c18222) (w 0x4dc09e40058ad6 0x2fbc0088137899e 0x7fe68a8552827b 0xf262b58a5d1845))) (q (q (w 0x375a2a9c0651801 0x2e1a2f0c4cf1ae2 0x30040aa815900ba 0x179e0328af280bb) (w 0x16a2335c06512b9 0x63401046a583fe 0x16a469985e10316 0x8409e88528043)) (q (w 0x1e343c48813107e 0x341c2d485390866 0x16ac41687a505e6 0x6fc16487ca8043) (w 0xd5441f85c910ca 0x4341e480050a02 0x2642002c6a7102a 0xd8c3af86670f7e))))) (q (q (q (q (w 0x2f7c41f835707ae 0x1f945de89050786 0x10c0d58a831532 0x1acc26684cf000a) (w 0x1a4438688150b56 0x20b401085a30282 0x17421940058afe 0x17623084cc8043)) (q (w 0x26d40ac80710925 0x843ca8c010b5a 0x174010c75b0866 0x14e468387fb0bce) (w 0x15fc35985a90b56 0x2d5202ec005105a 0x194599815b16a6 0x10fc2ef40218042))) (q (q (w 0x1a9209ec5ad0886 0x6435987fb19fe 0x23aa0c5c05d000a 0x1fec2d5818d88c2) (w 0xb24683818a8593 0x843fd418b800a 0x15d4416857b000a 0x20fa010c6b30316)) (q (w 0x62e0db81bf1692 0x20540c58b830279 0x1a44002805d0042 0x35d2002c899105a) (w 0x6dc0de883f122a 0x403488b715ea 0x1e243c68751026e 0x15fc00c8853105a)))) (q (q (q (w 0x2f9c5fc85390912 0x16a2010c5471b8a 0x219202ec5750a72 0x15a010c5010042) (w 0x10ec03c80a7041a 0xd1404b809d001e 0x6ac0868a831426 0x22842e586850242)) (q (w 0x133445b84cf07da 0x122465d87e50a32 0x16a42d58d070922 0x219435380190d66) (w 0x142bf88150ad6 0x504348870d0042 0x300a002c5010b46 0x20b43fd84890bce))) (q (q (w 0x341c2d5805d10ca 0xfc28f8d028043 0x23ac4db80dd08c2 0x1fec2f3805d13a6) (w 0x104468385ab105a 0x862bf80050042 0x1fec0c68cff1975 0x8400280190d66)) (q (w 0x15fc2d585a91a0e 0x860798368800b 0x1e32034c32500a1 0xd62010c021026e) (w 0x25e519895f167a 0x1a641f891500d1 0x5b2010c05d0041 0x205408681ab1a26)))))) (q (q (q (q (q (w 0x22b41d68c6e814f 0x1a404b82b903fa 0xc7c00c8021107e 0x1224683805d0f12) (w 0x29c45b88a10b56 0x214c3f2831f0112 0x16ac00284911132 0x2282010c2f31b8a)) (q (w 0x1442988b70376 0x161798dc50042 0x2a8c3b28279179d 0x5c1ec402199b2) (w 0x1202ec41f0836 0x1ddc6a740058afe 0xd941de405d80ba 0x1600287fa80d3))) (q (q (w 0xc641c0822312dd 0x1204bc6890572 0x7143914005990e 0x15fc00240a792ba) (w 0x114422785e8800b 0xe9c17040dd893e 0x1fec079c3250946 0xaec468867a821b)) (q (w 0x1a9c34286a306f6 0x4f607482b6826f 0xc20c5c591116d 0x1444740318ea6) (w 0x6ee27e87fa831b 0x1fec0dec9bb10c9 0x63441684fd038b 0xade27c818c8447)))) (q (q (q (w 0x14043fd42c98446 0x1fec27e818c85c3 0xe9e0c582f286d3 0x345a1e4c01d0839) (w 0x114654988ef07f2 0x2be15780df015d 0x1d4405780a708a1 0x2a4c47783f903ee)) (q (w 0x2a22053c5c71b8e 0x22b405386890742 0x22b4353838b10a6 0xda41648213000a) (w 0x25c41f40a7872a 0x22b42ae890710a6 0xb240c68395014e 0x15745bd8906814f))) (q (q (w 0x2264053818d115a 0x1be2053c3691932 0x13f43f68689059a 0x1a9c62987030c7e) (w 0xe2c1ca88ad015f 0x1fb2166c18d014e 0x190446d80af1266 0xb344568c5309fa)) (q (w 0x1fec1d380a7031a 0xbac702808c815f 0x20e40e98111064a 0x29c05785cf0fea) (w 0x23627e80050592 0x2be2ae83751001 0x2252046c08d0ff5 0x18fc52242c99932))))) (q (q (q (q (w 0x22b462987030312 0x6260c684310aba 0x6340c484f910c9 0x228404680a71932) (w 0x5041d08894811b 0x1f62053c8e9000a 0x10a20c4c08d000a 0x2dec17442cd872e)) (q (w 0xd5448388ac86eb 0xda4166855d116a 0x1a44319818d011a 0x20c4381872e8743) (w 0x6f41b443a7903e 0x15740c483a1074e 0xda464c808d031a 0x1fb21b4c18d09f2))) (q (q (w 0x20040578907012e 0x6240c684fd0aba 0x2be474809786d2 0x13f43f683390195) (w 0xda40c4818d011a 0x241a04bc0af012e 0x6342ae88ad0d8a 0x7e2057c0970312)) (q (w 0x250417e8d010b1a 0x4cc057839711ae 0xda4109808d0be6 0x1a346bd40af812e) (w 0x1c0c0f540cb8632 0x25bc06588590d0a 0x27ac1c0837b13e2 0x319c42c40cb86aa)))) (q (q (q (w 0x2bc64c80cb120e 0x6240c6855d011a 0x25c0bc809706d2 0x2be06187d2812f) (w 0x25bc5098ad7151d 0x1dd4346831b0d8e 0x29c2e5884d0382 0x23404b81410312)) (q (w 0x26ec3fa40a7800a 0x1442f8827014e 0x1fd409b82c8814f 0x74c31e85eb01e6) (w 0x18843d582690312 0x25c2e58005014e 0xf942f74005811a 0x26ec3fd40a783ba))) (q (q (w 0x233414282308197 0x3ce4f8824714ea 0x18843cf82cd1159 0x3cc007414190a6) (w 0x3ce33682bd0576 0x4dc27e8c690281 0x74c31e80050bd6 0x88c31082690312)) (q (w 0x5e604680970b96 0x1b2c0a0868d0cf5 0x9a40e980f30bd6 0x432079c5cb0c42) (w 0x214c06d8621119e 0x5e426080f300ea 0x18f413487ab026e 0x18842e581d30bd6))))))) (q (q (q (q (q (q (w 0x14111818909fa 0x1615b808d012e 0x20b2046c5031152 0x236432808d0196) (w 0x200a04bc5030ff5 0x11f432d40f380e2 0x1e0437984a0821b 0xc842e88d26826f)) (q (w 0x1bac5fa41418c46 0x2a1a0bcc8cd061a 0x178c57441898232 0x2aa450d8bab0c2a) (w 0x1c0c640418d931e 0x7ae31a85708383 0x83a0fcc4630999 0x156309861100aa))) (q (q (w 0x107a107c7031615 0x8d2111c15916fa 0x2e02118cd37011e 0x98429442b78796) (w 0x1e7430d42c98bd6 0x258c41042cd8b96 0xda60ad83398fb6 0x31c21d0c6871991)) (q (w 0x5521d3c655080e 0x1d62009c1590026 0x210a1fccb5f166a 0x16646ec44298f9a) (w 0x1a9c38644518d0e 0x1842248c6db0db2 0x124e33f85cb0c3a 0x56401e803f0bfd)))) (q (q (q (w 0xa5c5a544a396ba 0xb040a580d8852f 0x2d8c1e04519895a 0xac401e89668a73) (w 0xbe417e801302b2 0x21222aecb030a72 0x17b22c6c84b0032 0xa3436845918c3a)) (q (w 0x172612082090ee2 0xaca2e8c57f15cd 0x3340a742b3871e 0xc843118c4e829f) (w 0x179e014896a8bc3 0x6dc33081eb0be1 0x7ae1b382d705a6 0x8141198779145d))) (q (q (w 0x21ba2f8c2b5063e 0x20fa32dc019000a 0x2ee441f46679446 0x1a9600388248d47) (w 0x1c92362c59f1631 0x422363c67d0e02 0x16641d04109888a 0x2f341f8841a8743)) (q (w 0x1cbe31f85ee8e47 0x15b436c863f14b9 0x11fc2428ca28ea3 0x11cc20747538d0e) (w 0x198435b82d28eb7 0x115c22780be8d6f 0xf40ab444f87ce 0x1e0615c8cdc8ee3))))) (q (q (q (q (w 0x1e4e07080ef0e39 0x185c308828b0cb9 0x1e6e31389688f2b 0x186c30882050c65) (w 0x19ec297843a8c67 0xcba3cec5cb080e 0x31a40ee80a7188a 0x25442f7432f8b96)) (q (w 0x12a41a7479f85b6 0x1ab43f047a598fa 0x1f1606f87148f57 0x1d9e3b38d5d1639) (w 0x1f2e2e38dc71781 0x1f4e00c85411165 0x1c2a3ecc7cb122d 0x15142d647e180a2))) (q (q (w 0x11e405a47e7891a 0x1c41114479817e 0x95412783c29027 0x20762e5899284ab) (w 0x65606680d30329 0x14e240fcb27079d 0x14e63c489170192 0x1d8409880fb0541)) (q (w 0x9c43ae87550e3a 0xf6207dc3c3077a 0x172c2c84131887e 0x34bc307849287b3) (w 0x33f431d44938b96 0x1e346d1869b0d76 0x1eec2a0848d0912 0x183e45c83c08b23)))) (q (q (q (w 0x2cb42a085910b59 0x15043cc85ac8b23 0xa3e14780aa8f77 0x1b420bac29502e9) (w 0x172626e85c914ca 0x1b5208dc0090235 0x11542f3482196f6 0x179e0ea85eb0bda)) (q (w 0x68660781a11769 0x1b6206cc2c301b1 0x121414742c396f6 0x19c02f89ce851f) (w 0x20a612c8186904f 0x138a216c5850859 0x83a184c6790612 0xf1c162420f8b32))) (q (q (w 0xb040a58312858b 0x3408d43c78d1e 0x1bd635686f48237 0x11721f2c3e51735) (w 0x9342ae4833812a 0x320414689609073 0x2f4a41dc6a70df2 0x136c37f483d8912)) (q (w 0xa3432e44db89ae 0x40c0ec897c9083 0x9a219fc31b067e 0xf9a134c5cb0c42) (w 0x1f12422c02f08ae 0x11840fc47c581da 0xd0c12d87a883f3 0x3b400a89108f53)))))) (q (q (q (q (q (w 0x119c41a484992ba 0x5c1ea446781d2 0x20d600288aa87ab 0x176609181290bb1) (w 0xef41e181590532 0x48c09489ce90a3 0xe641c7871a90ab 0x1a3420282389123)) (q (w 0x24cc4208612912f 0x1a342c382e50606 0xc1c39048a38572 0xc5a457c2b905ca) (w 0x82453488b1851a 0xd0c45148bb8d1a 0x1a344c9831708fa 0x19c412182b90b96))) (q (q (w 0x35406884ad0952 0xd0c18182e49147 0xb6c4aa48bf8572 0x172c2c38a9506f6) (w 0x12b425486710486 0x228c309458781aa 0x1a340688587117e 0x63c4c945878b96)) (q (w 0xae42c3867b1352 0x90c122868d0b96 0x2a5416f8954831f 0xd340c788af019a) (w 0x19ec1a786ab068e 0x172c34682430b0e 0x306c358418f8572 0x108c3ca45878872)))) (q (q (q (w 0x19ec2c3843b0d5a 0xba408380d107ee 0x17b42f5845504ce 0x82412381d91942) (w 0x63c15c85cb0d1a 0x19ec37888408b0f 0xae406680d1062e 0x161c309899308fa)) (q (w 0xba2451c68d0b96 0x22be0ec85eb04ce 0x25a2360c6c108d9 0x1ac421b84238846) (w 0x354206867b0d82 0x91c1d188bb0296 0x184c23e88a3115e 0x340c785871326))) (q (q (w 0x63e15c85cb0d1a 0x77435083f7150d 0x161c2e187b88b0f 0x63c15c85cb0d1a) (w 0x102445d865c8b0f 0x8344c9861300a6 0x3c2e582b90d1a 0x25bc1744409831e)) (q (w 0x1a8452a83f71176 0xae42e5840903ba 0x2022204c5870636 0x91a2c3c86b1536) (w 0x22bc174864906f6 0x17b42f583f707c6 0x83400781dd0d42 0x172c346861314d2))))) (q (q (q (q (w 0x79a360c18f0572 0x195c499852d12de 0x32842048cdd0d4e 0x79e36082b90b96) (w 0x77401a889707cd 0x10dc32489690bd6 0x1a344d4867b0962 0x79c0c782b90b96)) (q (w 0xfdc44b800e8813 0x76445785ed0066 0x1ee60c782b90b96 0x172c1068a651325) (w 0x10240c7800f0d82 0xf8c32444098f72 0x10240ee85ed0bd6 0x79e3dc81e70b96))) (q (q (w 0x14c00786a10819 0x82432c88bb1326 0x63c15c85cb03ce 0x260400741e78d82) (w 0x834204c00f03ba 0x79c0c785cb0c26 0x77400746a18d1a 0x22bc26085ec8d83)) (q (w 0x1bc4499867b03b2 0x14c45d831714ca 0x172c204820d1326 0x1a340f3818f0572) (w 0x63c20441e78d42 0x102c11c44098b96 0xdec32442398d1a 0xd41f182e90bd6)))) (q (q (q (w 0x13062e5800f0066 0x91c26086c10bd9 0x1a3430b82090f72 0x8e4204818f0572) (w 0x1922260c5cb03ce 0x10ec255867b0d96 0x17ac1fb83e305d2 0x1ee400781dd0bda)) (q (w 0x10240c782b90d1a 0x101c20185cb0472 0x12e20c7c1e70982 0x36c08288ab0772) (w 0x1e7421d85190d52 0x12b433d8875080e 0x172c15c840b001e 0x24cc35841e78d1a))) (q (q (w 0x10dc1a686430c7e 0x117404e817c8773 0xb7c2b088050e42 0xee42f78517036e) (w 0xc6c0a586a90876 0x79a04ec4ad069a 0x7642f741e7886e 0x1ac41dc83ad1352)) (q (w 0x121c04e81e70876 0x1c44ed83c5083e 0x314433d87fb069a 0xf1c0a584ad0636) (w 0xae42e5868d001e 0x101c205860707da 0x219430e8621105a 0xc5a04ec18f0c3e)))))))) (q (q (q (q (q (q (q (w 0x183433d41e79386 0xeb44998c8b0c86 0x276c1e285ef03ce 0xfb415c85cb0d1a) (w 0x1c40ee84070c0e 0x1dd43fd861f10ca 0xee60c78621105a 0x153c1aa8bb11029)) (q (w 0x17bc31a899f168e 0xee445689db078a 0xfb415c85cb1156 0x1fec0ee861f10ca) (w 0x63c310882d0eea 0x102625589a28773 0x130621d83e30e5d 0x2740ee83b90812))) (q (q (w 0xae42e5868d10ea 0x774260409d880e 0xda61b487fa8773 0x1dd418d85f70b85) (w 0x67c44144c18572 0x187404e85f790ea 0x1304065409d831e 0x1884416868d0c0e)) (q (w 0x220c0c7861f10ca 0x181e05087268983 0xf940538527129d 0x131c2b4817c8a4f) (w 0x1e74297860d87be 0x3c0a58c7d0f4a 0x129448e867b0a4e 0x274260840b080e)))) (q (q (q (w 0x27615c85cb0d1a 0x130629784a50c19 0xe14320856b0921 0x167c16686b102fa) (w 0x1394260843b0902 0x31f43d284e30a5e 0x2740c7861d0296 0x172c15c84a50cf6)) (q (w 0x116462244c18d1a 0x77405382e90d92 0x1bbc420445987ca 0x138c30d8c510902) (w 0x1206346814d041a 0x130222cc11908b1 0x120422c800f020e 0x172c34684a50cf6))) (q (q (w 0xba222cc09d0572 0x22c2240c1d90702 0x1a3412382cd0412 0x1f92260c09d0572) (w 0x5f2293c82d146a 0x13040ec82e906fe 0xae463e87a50a5e 0x172c3468a13020e)) (q (w 0x14be3ed815882fb 0xd1c1238a8b0599 0xae448d8a230c1b 0x1a345098107013a) (w 0x36bc43246a18b96 0x14540d78d77090e 0x1c2429584c7078a 0x12a41c486b10eda))))) (q (q (q (q (w 0x10ea0d7c347020e 0x1c2635486cb8f4e 0x20944178aa51061 0x1fec38481af0e43) (w 0x186c1238a570cb2 0x50c293809d060e 0x1874310845902fa 0x284c1a3818f0c3e)) (q (w 0x1a8416d85cb0d1a 0x6cc2de8418835f 0x2d41ef8bbb08ee 0x96c132879f0172) (w 0x12a40d7824106fe 0x2c04880d31426 0x1a84183861b051e 0x3404e85cb0d1a))) (q (q (w 0x18840be81430a4e 0x181a069c18f0c3e 0x16ec2ad855f0b6e 0x17940ec84c70a2a) (w 0xae429380d305d2 0x24425484590c3a 0x34310817d0286 0x41c005818f0c3e)) (q (w 0x1fec19c815881a7 0x157c2db80a10e4e 0x131c28a85bb0ab6 0xd5417485e503b2) (w 0x116430e82b901a6 0x50c04881210952 0x187c006862102fa 0x286083800b031e)))) (q (q (q (w 0x1972069c6af14ad 0x1f220bec6b10872 0x83430d817d0d5a 0x99c3cf80a7001e) (w 0x90c0ec82e906fe 0xae42e5868d0482 0x21aa0d7c0a1013a 0x21a4132c85d154a)) (q (w 0xa3c0388720851f 0x130409087fb02b2 0x63c22c86210c3e 0x6ec2978ab0851f) (w 0x16ec2af80230a4e 0x179409084c70a2a 0xba418b8435090a 0xd34152865d1776))) (q (q (w 0x34c1478245068e 0x188430e861f0c36 0x19ec22c809d031e 0x34e34685cb0572) (w 0xb341a386c105d1 0x6bc0698605041a 0x19ec050809d031e 0xc6c34685cb0572)) (q (w 0x10ec2b384c681a7 0xb34123865909a6 0x34c35486ab0902 0x172c15c867b013a) (w 0x183417240d38d1a 0x1a3433d80d31446 0x34e04e82b90b96 0x145427085630a4d)))))) (q (q (q (q (q (w 0x1b2c1aa8389188a 0x129c26982db0bde 0xa3e2b386d8835f 0x303c4438c990ffd) (w 0x10ec1478339873a 0x6bc17485e3115a 0x195c54586590636 0xb3426082470c96)) (q (w 0x187c15c85cb0d1a 0x2740c786210c3a 0x34c253867108b2 0x187c51687fa81a7) (w 0x6be22c818f0c42 0x6ba166c1d91911 0x197449986df028e 0xae4346820d0c36))) (q (q (w 0x34c1228435013a 0xd1e2e583df059a 0xd1c0078775035d 0xb741a941af8142) (w 0x19743578933061e 0x83415c868d048a 0x55419c880085bb 0x48454582df0f4e)) (q (w 0xb7452b84c1048e 0x3c106861b0c96 0x36c08c8111022e 0x27415c868d035e) (w 0x10dc21a80a108b2 0x6be2e583df059a 0xb764568c0f1155 0xb7416fc0051105)))) (q (q (q (w 0x192c45488ad073a 0x116404e85cb0c36 0x1a34106818f0c3a 0x19543d5843a85bb) (w 0x83430d82dd0673 0x172c15c81af013a 0x51c54042dd8d1a 0x19041bd80d2868f)) (q (w 0x774053832f05d2 0xb7400781190eea 0x187415c85cb035e 0x1bda050c0a1031e) (w 0x99c2f740a78292 0x29640ee803315c6 0x29c5408a95001e 0x20b415c85cb01b6))) (q (q (w 0x63c30f88650c42 0x3c0a68a80814f 0x29e15c80a7150e 0x22b449981d906e9) (w 0x3144325838b181e 0xae42e5868d0c36 0x21d40018883013a 0x153c59a40d38142)) (q (w 0xde439f88150e36 0xa4c00882e90996 0x292c00781b70496 0x794104820d0442) (w 0x6be03882b9058e 0x6bc0f3830501a5 0x21d415c868d0b9e 0xc6c3fd80710142))))) (q (q (q (q (w 0x187c4328621105a 0x1fec0388b41031e 0x220c45580a70636 0x2194310882d0006) (w 0x63c05088750c3e 0x36c08186f6814f 0xcfc2cc851681a7 0x34c28c834f0d62)) (q (w 0x12b433d84e30a56 0xc44180a70296 0x1a3443a882d10ca 0x187430f82b90b96) (w 0x28404e818f0c42 0xc6c1a3800e814f 0x2a5a069c2b90eea 0x6be15c8a23157e))) (q (q (w 0xcfc54b810301a5 0x22a20f3c31b01a6 0x29e0c7861d014e 0x3d6104830701e9) (w 0x17bc3208909048d 0x2654019830502f6 0x19644b782e905c6 0x7741dc80f50c36)) (q (w 0x1a34204814d001e 0x29c04e82b90b96 0x1fc400c87f28067 0x5ee00c888281eb) (w 0x5ec42d89bb10d9 0x6441240f581ea 0xcc07ac0f51046 0x63c310861f01a6)))) (q (q (q (w 0x3d2019c0a70142 0x187c019814b0286 0x29c050818f0c42 0xcc34681e68067) (w 0xe0466782cc81a7 0x16cc2cb84c10876 0x19ec27185170d56 0x34c07a8409095a)) (q (w 0x188404e80a10066 0x29c0c7861f0c3a 0x79e34685cb0572 0x83430d8841062d) (w 0x3d420483b9001e 0x274050803301a6 0x29c0c7861f0c42 0x79c34685cb0572))) (q (q (w 0x1a7c0b98874859b 0x1b620b9c8ad0dc2 0x2e216ec6d50b72 0x47401283690056) (w 0xa9406d81730302 0xb742f1864105d2 0x11dc18b896f0716 0x192c3028659090a)) (q (w 0x117c0f386b30572 0x1a3427186710b46 0x34c07a82cd0b2e 0x187c05080a70066) (w 0x960c78621013a 0xc0c260899506a5 0x774571864105d2 0x8344b7800f05ba))))))) (q (q (q (q (q (q (w 0x19c4012861b0412 0x3d4204859709c6 0x274050803301a6 0x29c0c7861f0c42) (w 0x79c34685cb0572 0x2840698517059a 0x960c7861f0c3a 0x24cc1dc811d0901)) (q (w 0x11441cf8703128a 0x79c01286a70a2e 0x29c06980f50812 0x187c30e86210142) (w 0x172c34682b9031e 0x114c50a821a804b 0x1bcc375883b0daa 0xa3a015c63f0d4e))) (q (q (w 0x102c25887a7142a 0x24cc134802b0c36 0x172c3468cdd062e 0x18fc353820d004a) (w 0xb74147850c8067 0x143422981c0813b 0x27450a87a70bde 0x9a401586130c3a)) (q (w 0x172c34683ad1266 0x28631f86a7004a 0x187430182ef0a19 0x18fc2e585eb0f4e) (w 0x1a9c30a809c814f 0x285412f87ea81a7 0x101405080a701a6 0x942e5868d0816)))) (q (q (q (w 0x138a050c63f041a 0x1a9c36a809d0dd2 0x17bc22780a8813b 0x27450a825b0f4e) (w 0xcc40b4816b00ae 0x187c32b802b061a 0x31dc529861b14ae 0x19e415f80a10c2e)) (q (w 0x942e5868d0066 0xae21d863f041a 0x187c2898c530a29 0x51c0a6861714a6) (w 0x1a3431f802b00a6 0xae21d820d0b96 0x119c0ac87db1011 0x13840dd819902aa))) (q (q (w 0x1174121849b0b7e 0x17bc50a855103be 0x144c28a84d30ab6 0x940908147029a) (w 0x187c5298c770876 0x8342e5868d0c2e 0x24c05480568067 0x24e2ad845d0936)) (q (w 0x138c37983310619 0x294c0498515094a 0x186c32b86170c3e 0x17bc2a8820d0d1a) (w 0x24e63b80250b96 0x27641f87cd05a1 0x1bc418b40a18552 0x15a405080a78cf6))))) (q (q (q (q (w 0x1a3430d843b097e 0x2e8421440a9841a 0x34e4478815077a 0xc5c1c5809d0cc2) (w 0x5fc05881990142 0x117404a807900ae 0x90c04984fd0152 0x6dc50a855103be)) (q (w 0x10ec01284d30bde 0x1a3430b861f18ee 0xac019820d0b96 0x294c4544057801e) (w 0x24f467d4079841a 0x24e28985170662 0x25600184f11105 0x31e40dc87bf16c9))) (q (q (w 0x31ec25c81530d86 0xd9c416888f0a82 0x254455883f0072 0x185c30f80930b9e) (w 0x31dc52985cb0d1a 0x21d4012800f041a 0xac019805700f2 0x51c1984033801e)) (q (w 0x24cc15f8317061e 0x195c0198643048e 0x1a3463b8a530c36 0x10ec10680250b96) (w 0x1eb41234033801e 0x18841d283a3039e 0x16fc22e40578d1a 0x46c018809f0332)))) (q (q (q (w 0x24cc263817f0c86 0x298c186893d057e 0x134c2ad80570662 0x942e5868d0a26) (w 0x10ec205840500a6 0x9dc25d4031841a 0xdcc40a405790ea 0x15a03cc8751156)) (q (w 0x17a41648345078a 0x1be432185b50b5e 0x19cc15f82ff048e 0x47c5ff83a3014e) (w 0x6c430e8bd90962 0x1a3401884fb0e0a 0x10ec10680250b96 0x3c01980530816))) (q (q (w 0xf646108bfa8063 0x143c0d6805789a6 0x102c01280310a2a 0x3c0198053080a) (w 0x19841c580d28063 0x1c3c2d0809d0df6 0x20ca049c4fd0a06 0x180c04985690692)) (q (w 0x77c12c86430bd2 0x942e581b70aa2 0x1014205802b0876 0x3c019804f0096) (w 0x12e01884fd09a6 0x180c49985251b6d 0x12c2f785ed0c86 0x1a34269850309fa)))))) (q (q (q (q (q (w 0xac21d820d0b96 0xc4007803300a6 0x18740bc8a628057 0x14c106868d0646) (w 0x220c00188748097 0x102c01585f6809f 0x3c01980310096 0x3940e787788057)) (q (w 0x14c018802b0c42 0x220a015c00f0066 0x115c5fd40318fa2 0x914358403388b6) (w 0xafc495409394ca 0x9c42218916813b 0x2cd41e183bd0d86 0x112c47b409f96be))) (q (q (w 0x1a6447186bd04fa 0x11bc34c86bf0a36 0x124a050cc0f117a 0x1143b340a98c3a) (w 0x250446782fd0026 0x14dc68440b18266 0x34e68385a90b56 0x39617c810105f5)) (q (w 0x159407ac7031075 0x38407789ce8203 0x7dc300411b8dc6 0xeec12786bc823b) (w 0x17cc054411f86d6 0x5a624187528153 0x6320b5c56d06f9 0x1a9c3a841738e02)))) (q (q (q (w 0x5fe2208cba82f3 0x293a0c6c68d0c65 0xa5c68c418f81d6 0x6e603888508333) (w 0x2fc05b82830155 0x79e35a800e8383 0x7de3ff80f11085 0x15720f3c2c103cd)) (q (w 0x74c209420d86d6 0x1afa10dc5cb0c7a 0x3d2134c69b0a36 0x6443840f58b32) (w 0x10cc4138afc84fb 0x176a141c5810aee 0x34048428f8496 0xcd417c40918016))) (q (q (w 0x144394297866e 0x53462842a58032 0x9d413d8600859b 0x107c098841c84eb) (w 0x9ee0fd841c8263 0x1e5216ec6571351 0x10dc25842ef881a 0x19d4626879b0016)) (q (w 0x9341de42f98c4e 0x2411b42ff8782 0x172c3ca8b8f086a 0xc5e15c8948860f) (w 0xcbe29d854b1685 0xcc60aa855302b5 0x276a19ac57d092d 0x2cb43074337878a))))) (q (q (q (q (w 0xd263c9875c867f 0x31da1a6c5450f11 0x1b74176814109ba 0xd3e24485aa8283) (w 0x1c7a1a9c5750999 0x18ec6c743698f62 0x17c21b9c7bf0866 0x76a1bac621039e)) (q (w 0x974212808f0052 0xdd411785d50546 0x18840298187039e 0x273a0edc20518ee) (w 0x100c09b405b80b6 0xdd629286fe826f 0xdee12389a9132d 0xa521bec6a70e1d))) (q (q (w 0x209c0ad81590252 0xa5658984330f1a 0x9bc1398dc10d75 0xe643e583c10c76) (w 0x1ef45ce8b5f122e 0x20f414a43898f12 0x16b214acb0f058a 0x15241b6809f813e)) (q (w 0x9bc1398600873f 0xdd213ac2750782 0x17ec2ff864b03ca 0x4c28f43758d12) (w 0x169c22186ba874b 0x337c1d243b98a8a 0xe962bf88eb025a 0x8321ddc2750e35)))) (q (q (q (w 0x1252106c8b50256 0x10e437a4403825e 0x104e23f8d9a8813 0x341c2d5824d08c9) (w 0x10b459e8af11722 0x9361ce83c11466 0x2f2a20cc44513c9 0x102c52b441f824a)) (q (w 0x10a63d08b1c884b 0x110e34286ad0df1 0x113e53c84c505d5 0x9f2229c54310f1) (w 0x13fc1f4427d800a 0x76c0d443e9898e 0x6a61028c6f18aa 0x315a0edcabb107d))) (q (q (w 0x2fc222bc2b90636 0x167420444599b96 0xdbe002836e8813 0x118401f83a51a05) (w 0x303447585ab1a0e 0x116e00981590afe 0x11762198d4f0915 0x117e41f89871a71)) (q (w 0xc32232c00310f5 0x202a024c049008e 0x2d2a233c5410a92 0xa9444044838c32) (w 0x122e32d887c854b 0xf5213ec27d10fd 0xf565ba8b6b088e 0xf642f583df0c91))))))))) (q (q (q (q (q (q (q (q (w 0x124e0ef861d0b96 0xf9c2f581dd0a51 0x103421a89690c92 0x184c30882410416) (w 0x86a02ac5cb00aa 0x18742e5863d0856 0x86e1ab88c28417 0x2002215c07112ad)) (q (w 0x125641f85030a7a 0x18742e582391105 0x126e5018874892f 0xc8c025870b17fd) (w 0x168c5fe80970a1e 0xc44375870a8097 0x19fc191814317fe 0x18742e58bf70b46))) (q (q (w 0xca402b40978582 0x284c24a80578d5a 0x12c00780970a1e 0x172c2d180250cfe) (w 0x18603081ac8097 0x172c030804b1155 0x284c02b817c8097 0x90c12085cb0cfe)) (q (w 0x125a02bc0250926 0x143c02b800f137e 0x168c030804b02a2 0x12e30e85cb17ee) (w 0x15e35684af1825 0xdec0ef80d51aa5 0x2fec1ec86431266 0xe8c02b843b07b6)))) (q (q (q (w 0x9430e85cb0652 0x192429440578582 0x66c2338c46812f 0x35631a8c3b04ce) (w 0x97c0cd84670b51 0x25c06a85eb0592 0x3441ed856f19ea 0x18742e580d705f2)) (q (w 0x1c2c0d884ff1156 0x356012883f0b46 0x90c3ca8435012d 0x35433d86b10126) (w 0x172c5fb80250cfe 0x1c2c0d882c10c3a 0x108c3ca40d58b46 0x15c06a8439086e))) (q (q (w 0x19fc0258897001e 0x138a025c61d0b96 0x197405386ef043a 0x22ec33d8237086a) (w 0x296c00782c1095a 0x12c27984e90472 0x18742e58bf70cfe 0x1fec24d88aa8097)) (q (w 0x20fc27b84e900af 0xd9c51a40a7804a 0x754455882d0fca 0xf8c012883f07b2) (w 0x13405c40d58096 0x185c1048aa701aa 0x75401380a7081a 0xcc1f180dd07b2))))) (q (q (q (q (w 0x18742e5867f086a 0x9e02580090b46 0x22ac43a8541188d 0x25dc01a85eb0c6a) (w 0x9441f802712d2 0x24005861d0b96 0x13fc02b40278096 0x9441f80270a16)) (q (w 0x1840a085c8804f 0x172c190820518ee 0x10ac41640358c3a 0x9441f803510ca) (w 0x220c3fd887509e6 0x214c01380250fa2 0x29e0bd88748097 0x214c013804b09ee))) (q (q (w 0x9401880268097 0x214c025850309d2 0x1f6c4b18a08804f 0x10d400482ee8097) (w 0xf644b4826303be 0x18742e5867f17f6 0x35e1f1843a81ab 0x56a06ec0271485)) (q (w 0x19842b8414188be 0x2a655280a88363 0x1e20eac47d1af1 0x2ffc2e085b9068a) (w 0x12c460982a90602 0x35bc121800b02fa 0x10d421c8097046e 0x19fc30b87950412)))) (q (q (q (w 0x211441f861d0b96 0x141427d802501aa 0x14a422a80968017 0x3540058a650482) (w 0x9430e85cb0a0a 0x2e45580a9111e 0x2411b84370055 0x2f6419481d5001a)) (q (w 0x141427d861d0b96 0x1e62ca84428057 0xf1443a819d0975 0x1be44d486430bd2) (w 0x1fa204bc70509f6 0x502054c875155e 0x2dc0cb80a90096 0x14b4258809101a2))) (q (q (w 0x1bbc2da867b0156 0xcc04b85b10b5e 0xc0418180790876 0x1c14015861717fa) (w 0x223c27d8505194a 0x2c1948bd90746 0x37430e85cb0cfe 0x9441f80271156)) (q (w 0x11ac06e888310a6 0x6443e400b804e 0xc4284850310ea 0x9c01280dd0016) (w 0x225c0f3400b90a6 0x2c19080350352 0x2e2e5861d10a6 0x109c63588290bc1)))))) (q (q (q (q (q (w 0x279c30984bd08fa 0x81419086230cfe 0x19dc5288182804f 0x29541f5808a8057) (w 0x197421a802b054e 0x19dc54581830dd6 0xd63f081e28057 0x250c00780cd14a2)) (q (w 0x1bac0158d37045e 0x19fc27f82051516 0x6b466585050a16 0x9c33b818309e6) (w 0xd2015c3210c46 0x33412c8281030e 0x295400785e1046a 0xac4978405084e))) (q (q (w 0x6b401386770306 0x332c285850509e6 0x9e10283210c46 0x19dc4f384dd00c1) (w 0x1534375830f0057 0x332c10283210cfe 0xac18640358c46 0x814190867f061e)) (q (w 0x317469b402b8c46 0x31541c5820514b6 0xa3453289e70cee 0x2c01380350056) (w 0x1c2a025c3210c46 0x96432340318062 0xc402882e30986 0x227a018c50f0e16)))) (q (q (q (w 0x992028c87f154a 0xb8c0db8051180e 0x22ac27d85c510ea 0x12c3d480310e0e) (w 0x29944f3866f0cee 0xd41468841086a 0x9c66583210056 0x161a030c6230016)) (q (w 0x3c0ca8277044e 0x78c2f080470166 0x1ea452a87dd14a2 0x1c1c45585c10056) (w 0x315431180271996 0x13ec43a83210cee 0x332c38388ab00a2 0x1ea401880610c46))) (q (q (w 0x210421a8ccb0642 0x29944f386770cde 0x9c01a802b051a 0xc602586230016) (w 0x91c0f183430939 0x11c00780cd14a2 0xc469b822f046a 0x279c33b8c55040a)) (q (w 0xd4015828d14ca 0xc84311800b004e 0x1f74016807e8063 0x58c0a38235001e) (w 0xc42f882b502c2 0x12144f3867718aa 0xa344208a651776 0x188c1028321006a))))) (q (q (q (q (w 0xc600580270056 0x8d401680b70fb9 0xad40b081630b86 0xaa01ac2050be2) (w 0x12e0138291124e 0xfa4441832b10e9 0x8e01180bb0326 0x17040d987910e15)) (q (w 0x29440f182e50046 0x8bc118800f019a 0x19fc01a804b1a6e 0xac66582050642) (w 0x11fc23984350cea 0x9c31184dd081a 0xa8c047402380a6 0xc8431185e1045e))) (q (q (w 0x5643fa402b840a 0xd44608882806b 0xac12c823500b2 0x814190800f056a) (w 0xae01383ed0c46 0xac52a81cd0be1 0x484011877f194a 0x11ec02984dd0cde)) (q (w 0x24bc30986d1119a 0xc8410280270062 0x8e311800b0cfe 0x9e07680df06d1) (w 0x1d7a011c02310a5 0x6c4169402b86d6 0x14142778a2c8063 0x2a5a01ac0230e52)))) (q (q (q (w 0x15fc689404b953e 0x12c44781491106 0xd1c22c810f190a 0x1fec33f831d0572) (w 0x1461d68a6e8097 0x4b44998c9d1445 0x28e443240538572 0x22ac0c7887509fe)) (q (w 0x20544ca8bb680c3 0x1440298aad00c2 0x1c18e82b9025a 0x12c416888f1726) (w 0x20b4003888e80a3 0x13fc046404b8096 0x22aa029c01910ea 0x12c0298061954a))) (q (q (w 0x6f2025c051115a 0x54402b805189fe 0xd4025883f111e 0x8c029882d10a6) (w 0xa4c06940798016 0x1fe5ce83c30532 0x223c03c83611a21 0x8c02988ab006a)) (q (w 0x1e62bf807e80a7 0x122421980270661 0x16a42d58d070a6e 0x1fe27b87fa804f) (w 0x26e427988651b42 0xd4025883f1132 0x220c005802310a6 0x13cc441400b80a6))))))) (q (q (q (q (q (q (w 0x20fa01ac8650047 0x1e2c005404b800e 0xf7c622844e80a7 0x22e2e585eb07b2) (w 0x1352046cdc50015 0x179c105408f871a 0x22aa048c6230b96 0xe54005409782f6)) (q (w 0x2ae4f683d88153 0x14742bf8af9146d 0x2ce03f88830ff6 0x344205bc7011075) (w 0x220c05988ab0032 0x20b2059c7fb09ee 0x1a6461840bb800e 0x34620584a0819b))) (q (q (w 0x8da05dc4c90175 0x3562e580550e6e 0x49457882830dc9 0x2aa06ec3971472) (w 0xc1a055c61d0b96 0xb6460982dd0126 0x10dc25880ab03b2 0xc9c2fa800d01aa)) (q (w 0x2c176861d0b96 0xb6c36d40938cfe 0x2ae4c2863f0ac2 0x5bc36b865908d9) (w 0x1554364852281ab 0x2fec16c82db01aa 0x328405583e707b2 0x17d400680090126)))) (q (q (q (w 0x19fc2e5800b05da 0x152006c3270c3a 0xc9c349800d014e 0x20fc00582ed0cfe) (w 0x2cc0a8850f0c3a 0x15432580cc801b 0x1c1c45688ab0122 0x143c0068bff194a)) (q (w 0x54400582ed0cfe 0x28fc30e883f0166 0x46c4e2400d9486 0x2cc1fa83ef044e) (w 0x2cc09984d10a22 0x226404b88830016 0x21d4521800d111e 0x172c4b6400d8d3a))) (q (q (w 0x24e67b87e480ab 0x372053c08d0019 0x13a43258875058a 0x20fc00388830422) (w 0x20b4059800d0016 0x156421d40ab814e 0x22aa066c7010c2a 0x33643a80cd0b22)) (q (w 0x195c1bc888309d2 0x20b400382110652 0x2cc053800d107e 0x342003c0ab115a) (w 0x2ae311800f040e 0x81c11a805902b5 0x26546a5850e81a3 0xe0c38540d5822e))))) (q (q (q (q (w 0x102c3c8800e81bb 0x185c11a8d610e16 0xa1432c86571a6e 0x35606a84b50402) (w 0x12d4172865701b9 0x8d41488b2281bb 0x1c2c3748609008e 0x3174068411b8b46)) (q (w 0x46c38088ad072e 0x36c08b89950a1e 0x19dc33a860b01ba 0x54400580d50cde) (w 0x24dc19384110b46 0x1c311867f107e 0x143a068c0b3001a 0x45c08981050156))) (q (q (w 0x168c41f80b302a2 0x136c44140ab801a 0x91469e83830e16 0x2ac25a8a2305ca) (w 0x3445fb866f0cee 0x29c208800d0b46 0x19fc41f8937064e 0xec2003c0070c46)) (q (w 0x2dec17240d18dd6 0x3445fb80ab0cee 0x19fc3118327126e 0x3441f800b05da) (w 0x2ae003838b0822 0x20fc0a880bb0a1d 0x2ac208800d0b46 0x284440140bb8166)))) (q (q (q (w 0x2ee05d84e90d4a 0x2ac006883f0422 0x32068c00b0166 0x2c05980ab0176) (w 0xcc0cd40bb907e 0xd2c6098339097e 0x19fc08b83af0576 0xa341bc800b05da)) (q (w 0x1bc405d85cb107e 0x20b2019c0d1000e 0xa341bc80ab019a 0x20fc06880070caa) (w 0xec400680b30066 0x1e00582ed000e 0x20b400580f30165 0x5940ad40339106))) (q (q (w 0x1c4003815110ea 0x20b401984e90166 0x2ae6c988828067 0x21d40b2854313a1) (w 0x54440a80bb9132 0x1c45680ab09d2 0x2e00580b3001a 0x172c02a8c490a1d)) (q (w 0x2cc0a8870b0016 0xc9c208800d0b46 0x188c33f883f126e 0x22c048400b8066) (w 0x188c41f832703a6 0x13a40a880ba80ab 0x2cc04680551106 0xcc311800b08e2)))))) (q (q (q (q (q (w 0x20540068007107e 0x29c01a4007800e 0xe4c4414007800e 0x2cc0a88007058e) (w 0x3602980b28017 0x1a019c3571b79 0x2c2748875001a 0x36f413686b88017)) (q (w 0x22aa006c5f303ca 0x307c003400b8016 0x7aa003c00b0152 0x16c3c6400b878a) (w 0x2c3c58985831696 0x4c57c8b31052a 0xd609581590f76 0x14e66f812d08b5))) (q (q (w 0x1d7202acae3107d 0x7d41a4405b964e 0x1614126408b83e6 0x14e2bf8052811b) (w 0x20fa048c3950419 0x15ec1a740a7822e 0x2ae085883e8153 0x20fa059c719107d)) (q (w 0x14dc2d440bb857a 0x346074833a819b 0xf0c2b8824b05e9 0x20fa06ac36304aa) (w 0x72c41f40dd86fe 0x42e171883e820b 0x20fa089c2e7107d 0xc5441f411783ae)))) (q (q (q (w 0x4ce172883e8237 0x20fa088c111107d 0xbac41f414185d2 0x40e081883e828f) (w 0x20fa083c107107d 0x46441f410f821e 0x586192883e8233 0x20fa0b7c1d1107d)) (q (w 0xc6c41f417b8632 0x60e15c883e82fb 0x20fa0c3c2bb107d 0x76441f419383a6) (w 0x65e0ee883e832b 0x20fa0cdc383107d 0x27a441f419d8702 0x6b650d883e8353))) (q (q (w 0x20fa0d9c379107d 0x28ac41f41bd931e 0x7464b7883e8397 0x20fa0e9ca97107d) (w 0x2a7c41f41d59552 0x766543883e83af 0x20fa0eeca79107d 0x247441f41df94fa)) (q (w 0x79e4a2883e83c7 0x20fa0f5caad107d 0x25f441f41f39872 0x80669f883e83eb) (w 0x351a103c775107d 0x2a4441f4209858e 0x836482883e8417 0x20fa108cb99107d))))) (q (q (q (q (w 0x8f441f421d952a 0x8de16382768463 0x20fa03ac075107d 0xa7441f41e983d2) (w 0x91648c883e847b 0xe1a126c791107d 0x5cc41f4255858e 0x96616387d082e7)) (q (w 0x20fa12fcd7d107d 0x1e0441f42659236 0x7de16381f684cf 0x20fa0d7c1af107d) (w 0x265441f42778902 0x6260c4883e8503 0x20fa012c025107d 0x115c41f4283862e))) (q (q (w 0x5e00b84ba850b 0xa7643b800710e5 0x7e07c801f05ad 0x1a1437f837d0df5) (w 0xa7400c8880854f 0x19540b880f4853b 0x17b207ac3a10d0e 0x1a1c5ad417183be)) (q (w 0xae1ad802a856b 0x285a15cc17d0235 0xa3a15dc24104ba 0x64455428f849e) (w 0xb1e012804a857b 0x4ee0f6813b05f5 0x1afc2b8844b0c75 0x2cfc48b41ed86ce)))) (q (q (q (w 0x12342bc87888593 0x301a16cc5ad0b52 0x2ac09942db836e 0x2ec09942dd8336) (w 0xb9667f83a485c7 0x57635386ed02b9 0x5020b9c9d702e5 0x2c4416442e7832a)) (q (w 0xf0c2a28537049e 0xd9c4718571067a 0x19f405b424f8d32 0x1160228d28816f) (w 0x9d2164c3570f5d 0x2c6cb42e9882e 0x92c4bc400b81e2 0x2f74237823e8497))) (q (q (w 0x9bc6e041a5834a 0x65c0a042eb9676 0x263402088d885df 0x15e42c183888083) (w 0x311c1788c7a85eb 0x502178c54106ce 0xd7436d42f981b6 0x159438183a108a2)) (q (w 0x3e607c83d285f7 0xc06210846117c9 0x1a9c39282090dad 0x11d423b88d28413) (w 0x1f2181c2430482 0x1f61da86891266 0xc1e36a8b150dad 0x20b218aca291155)))))))) (q (q (q (q (q (q (w 0x20f416c407580ea 0x34c41e8b6c85b3 0xc5e26f86de81a7 0x496092812f0659) (w 0x26b46b4803d01c9 0x1cc39f874b024a 0x119c229881880e7 0x21ec00c888881cb)) (q (w 0x1ce1558072824b 0x2ce0f5814f0165 0x20b2097c6770265 0x2ec089414f8326) (w 0x40c17141938206 0xc660a4820085c7 0x20b203dc07b1059 0x11bc66142338466))) (q (q (w 0x34413887ce8637 0x5541e1803b077a 0x346074836502b6 0x6e2057c01b015d) (w 0x3142073c9d901ce 0x163218ec12103ca 0x10ca191c84b000a 0x12dc674832f02ea)) (q (w 0xc9613480cc82eb 0xc9e06d8557098d 0x1b1a14ec2a50539 0x19b41844329800e) (w 0xcae34384088613 0x632196c3610579 0x9cc175418d800e 0xa9e00382a684e7)))) (q (q (q (w 0x5a018c3670061 0x171c251401781de 0xa8e151882c81df 0x20b20e6c1cd1059) (w 0x18a44164105820a 0xcbe316882c85d7 0x20b2198c6211059 0xc8441643398c4a)) (q (w 0x226044882c8643 0x20b2042c0851059 0x5bc41640818102 0xc7e18f882c82df) (w 0x20b20bdc17b1059 0x7f4416422b8456 0x816102882c83fb 0x20b20e7c1cf1059))) (q (q (w 0x8a44164087810e 0x80e101882c8453 0x20b20b0c1611059 0x8bc416433d9392) (w 0x8b6116882c845f 0x78211ac2351059 0x84c31841e18426 0xf0441c83bc8427)) (q (w 0xd1629b8af68687 0x22b21a3c2f50b51 0x6c44de43498d12 0x60c0be825e8363) (w 0xa842a2845c84bf 0x273c38f876107f2 0x126407680df0f8a 0x307c1388367064a))))) (q (q (q (q (w 0xd865358aa086bb 0x16b42318269013d 0x221a1b4c5a904d3 0xf1c00743799932) (w 0x8ca1bec31f010a 0x4dc4998305039a 0xf46b44087810e 0xc7c6b3413796ba)) (q (w 0xd5c24c437f8d1e 0x23bc13c81371a52 0x1cfa13cce0d1542 0xb4c07b82510776) (w 0x3da1c0c6630f66 0xe0e3a08715055e 0xe0c3a6838118e9 0x19c02f821b04f2))) (q (q (w 0x9e60a881f702b6 0x3da0afc01702bd 0x36841b18bc91b1a 0x86c13c88c50556) (w 0x57e0af815103ee 0x2641518081017d 0x56c00a82d68103 0x56074836501a2)) (q (w 0x251a04cc203001d 0xc7c042807b0456 0x964002829c817f 0x1442d40d18992) (w 0xb4c00d81c68457 0x1d541af82ad0752 0x10c0ab42598e82 0x5dc06c403f807e)))) (q (q (q (w 0x5de1aa814681b3 0x21ba13cc20506fd 0xab6078829d89ce 0x192c3318b7f1671) (w 0xb2e0f782cb1642 0xe06087816f028d 0x74a1bec20506f9 0x27411a41d382fa)) (q (w 0x91a04ec30d0626 0x24cc15f830d03fa 0x53c0fa4383957e 0xd7e1af87ae83eb) (w 0xe1e2688469099d 0xa6459480c9174d 0xe3632f86bc8193 0x414007893303d5))) (q (q (w 0x27411941eb82de 0xc3c3d4822e8727 0xea666b8826874b 0x70e31c81c30bb5) (w 0x103c28b81450ed5 0xebe0db822c828b 0x1674356814514ed 0xbe20a2c4390956)) (q (w 0x53c0e884b90462 0xbe641d85330eae 0xec63f689e31b2d 0x1be037829f1ad5) (w 0xed63ff8da11139 0x18d415b43bb90f2 0x1e5c1de43d38fee 0x14cc36c835505a6)))))) (q (q (q (q (q (w 0xf6604982d38b5a 0x104c256859f0e2d 0x2f4007804d191e 0x20610182a30102) (w 0x8b4040848705a5 0x1a9c34383d90546 0x73c06d888f0706 0xe0c05f816d0c82)) (q (w 0x1a1c429831f0292 0x206348870f0c5e 0x52403a820103a1 0x1a1c317808110a6) (w 0x17fa040c6910e1e 0x1bb40f284e307da 0x19d42e280e306fe 0x52418f86870cee))) (q (q (w 0x19040e785ea817b 0xb042568cdc817f 0x1ec042800e81c7 0x9741318a3a810b) (w 0x5b406d83d904bb 0x1a9c34380e3010a 0x5b618f81490706 0x98423c804d0169)) (q (w 0x2241518a3b046a 0x1340b6888e809b 0x20418f81490706 0x214c348870f017a) (w 0xe1462c404d9142 0x190404981b50b5a 0xc243ad80b88103 0x35c490859f02d2)))) (q (q (q (w 0x3c1de81450716 0x9ac10183550d9e 0x20415181ab045a 0x19040b382430d4e) (w 0xe0c0e786910e1e 0x223c422831f0292 0x19040e780e30bde 0xe0c348870f0c5e)) (q (w 0x2e605e831f0292 0x27604e81cd0131 0xa8c36c80931ae5 0x38c04e8a3b04b6) (w 0xe0c12e86870d4e 0x1c3c05e831f0292 0x59c05c888f0d22 0x1434429804d1142))) (q (q (w 0x4140d4404d8d22 0x8040eb81d10127 0x2760b086870292 0x2e60a18103035d) (w 0x6bc108810f0131 0x2660b086890172 0x143205ec16f0225 0x1c3c0268853013a)) (q (w 0xa54432404d8d22 0x223c43a87fb013b 0xa0a026c04d01af 0x38e0bd8203029a) (w 0x24e0bd819d0125 0x1f9418180890135 0x245c0b58bbd0876 0x1a9c587883d102a))))) (q (q (q (q (w 0xb1412482430482 0x2ef404087e28113 0x2d3448b81ab056e 0x20f404488151142) (w 0x1a9c35982c5161e 0xd5c4d282490656 0xe2c1e08291077a 0x219434382410e4a)) (q (w 0xc7c0a4838310ea 0x1434447804d10a6 0x20f404f404d8d22 0x22ac1b38df90a82) (w 0x223c026887510ca 0x24c03a8306809b 0x52404c408183aa 0x220a026c04d10a6))) (q (q (w 0x13402740898006 0x1a9c040404d81ae 0x3614219404f82f6 0x2f2445a8b0f107a) (w 0x219445082c50556 0x206447804d10ea 0x8b411a814f0c5d 0x26e2a184b68133)) (q (w 0xbdc09a837703f6 0x1ec04c81e505fa 0xb8c3b7800f0072 0xa441aa87890702) (w 0xb14587883d05fe 0x1a4459188b5072a 0xbd4450403982c2 0x1ee2a08af9058a)))) (q (q (w 0x2ddc48b40398072 0x21d401c88648133 0xe6447804d0102 0x20601c82950ff5) (w 0x35e1ca812b0685 0x13401c80810fde 0x35c3fa408190ea 0xe602680390102)) (q (w 0x1361b3854106d1 0x1d843b2882b04b1 0x35419282710542 0x2061b38c1f1452) (w 0x2912087c28f0785 0x1a9c38181010da6 0x287 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,2040039),(5,8560320643241081217049),(6,42207978913407579308308911862795526150),(9,1677901829),(10,3557007385),(11,46730921975813),(12,16979255381),(15,46733271146501),(16,311992023466418580665611681865),(17,16711753814),(18,127008962437172),(19,309514329740850462642976137241),(21,224858516987950),(24,68726724927508),(25,252558206088528760762347610118),(26,563003285439963161),(27,59243416400319521383055493),(28,77077507511629394467561512),(31,39034340671495),(32,34088551882759),(34,21460573363691889757585447),(36,855785096552194183),(37,8412152194057900466201),(38,68725986992181),(39,9445881522744772165672),(40,1121513411042418713),(41,563003285574320153),(42,846777896961876020),(43,1135023664531251253),(45,17531121683041232512786438),(46,2028481149447986733830678185058374),(48,16912474199),(52,4161183773),(55,463910897484898321),(57,252569994295902161458660843524),(58,1031427681042202664),(59,9371648620262064889941),(60,4612122915424898089001),(61,1035896640282206281),(62,9445881522746383851692),(63,16711868440),(64,37782732329127294731091984),(66,84122438541352),(67,42373848456665525965448584906792804392),(68,14362288213),(69,255041339906525182220868722709),(70,1040481),(71,8389091383),(72,8389058585),(73,1139511322648936488),(74,123705326772309),(75,14362312789),(76,255045270354442611095450796076),(77,53332018757661),(78,109957673033753),(79,4612122918174818156604),(80,572025878998401084),(81,1148557009912299708),(83,117108525670452),(84,53332153065545),(85,86321931657268),(86,10201587799),(87,25388807397082652425232390),(88,3210111805282712780825),(89,75263528333258758529654836),(91,1148557009912316124),(92,9076626847212118368308),(93,12013690932),(94,6789203541231573303336),(95,9335097462319832473640),(99,8264843990133075779605),(100,1819484489316114470),(101,83568722780201),(102,68725987065947),(103,75566055071195379098886291),(104,9334737114967692730421),(105,37782510873621169109844012),(106,8389042221),(107,450585),(108,7748474770410060284051),(110,103915459944500),(113,968374534258720808),(114,1135023664799686749),(115,328795760898580505),(119,56631627030535),(121,391853303446970393),(122,1148557008704381143),(123,88255274419400942389723140),(124,55531041890309),(125,215419702862970880195890921476),(128,9408979023552627589277),(129,84122639949876),(130,95118829191208),(131,117107988783156),(132,51132458672198),(133,846777896962129972),(134,131407076188334),(135,55531914362925),(136,117108257234996),(137,828760198978109492),(139,828757449729155124),(140,117107988668468),(141,9076653869361651695668),(142,727941992360187564790974316550),(143,68727664525357),(146,1144053407936053374),(151,1022420481855356980),(152,97926681115942210632744964),(153,846777896961998900),(155,31133566480214698580189191),(156,1121496369216421942),(157,30239925542919),(158,9076622334259930308633),(160,846774597487591476),(161,9408979023552896049309),(163,846777896022474804),(167,125905154768936),(169,563000534983155748),(174,9408979010907908071607),(175,5111474260382939851513373441458201),(176,101715093651496),(178,85772108210197),(183,90718635196456),(184,70126147029240944149037108),(185,1148557009911996468),(186,20771134755935551378878916433750990854),(187,828752501322260532),(188,77078355976275195363303572),(189,101717106917416),(190,101717107744820),(191,37480131907821365780660252),(193,12282388532),(194,495452587550908438),(195,12550823988),(196,8449568153646620778548),(197,69825901289545),(198,71939609689777462985670839),(199,68725181227033),(201,828752501658509364),(202,125905692565556),(203,125905155432500),(204,27203819665191654587318321),(205,139100905775156),(207,16643711061),(208,69827377872919),(210,314469716896847794659022716972),(211,51681207427091),(212,846777897297674292),(214,1121499673590530100),(215,9076626847211917049908),(216,68726724927524),(217,103915527053364),(220,328795760898547716),(221,15101239320),(222,1153058409375260724),(224,62871743399174749788635270),(225,563005485335617581),(226,109961364037673),(229,76169374120717993496444980),(230,95118829854760),(232,139100905914420),(233,76775866167856072209104948),(236,8449437545956878884916),(237,9408969982263881269300),(238,1022420481855488052),(239,1022418281489924148),(240,1026915284114505769),(241,117107988676660),(243,9445872513899069415476),(244,5192928284427612446227115225022516),(245,77078208303230768560635944),(246,13429792702690895503404),(248,9076626847213796114492),(249,968358592548855860),(250,8449437548705657290792),(251,9297843628468399939605),(252,5839134799),(253,27203967239142594794635270),(254,100617059360808),(255,37480131907821365579317276),(257,100616522227752),(258,127005875298344),(259,1031424930250530868),(260,5192928284428498097129128608366645),(261,76473819184913245789143092),(262,1139511321576022068),(263,9408979014756534509774),(265,1049465172316979241),(269,46733204037657),(270,8523251547150365147188),(273,609133602644441458771784572936),(275,55531042054164),(276,128104313167912),(277,9334953287748799856712),(278,6789194543930004275240),(279,8560118009300832780328),(280,9445881522747390451764),(281,8560118003803140194344),(283,702645110458195989),(284,8560329705974398378119),(285,83568588398613),(286,9334881253798960111668),(287,8523726907),(290,846777895552704564),(293,270246217769164845),(294,1139511871331786804),(295,69827377766453),(298,860291444220592181),(299,3020234781),(300,118781573913544846685339688),(303,959370087005102132),(306,959370087072161844),(307,9408979012556504358964),(308,563003286111354940),(313,69825900978223),(314,6912786479),(315,9335083923479846879284),(316,8523364136590958075944),(317,222854899623056137107407962118),(318,1139536064412590180),(319,29319956398883712532529156),(320,86321663098932),(321,7932928714642998607924),(322,959367336950964276),(327,55531914272813),(331,33539064520726),(333,9335079443514820132892),(334,1008924527520645204),(338,1139537163924217958),(339,9408911461311812714686),(342,67707778903647234107318293),(345,4575283464425022300206),(346,9408839394920943370390),(347,486445391383535689),(348,9076653868809882615860),(349,586846450364727971847129333894),(350,8322211925),(353,1139548160517701694),(354,53332018831433),(355,69822218027972258880102425),(356,3959857172),(357,631424986090592553798444965929),(358,7932955736241568268423),(362,4989943235330579381096770515427401),(364,222657614938185),(365,743149470430699593),(366,9334881261495541506100),(367,139102583955577),(368,14295834648),(370,463924093772202009),(371,8449455560357066211380),(372,463915296739418121),(373,136904835899432),(375,8449455560355388366900),(376,563005485268770869),(377,14295441480),(379,33539064520742),(380,348491518001465396222339742193397419802653),(381,9408979018055069393053),(383,507949),(384,3726625152293264719880),(388,8191322751510859112615),(390,855785096552431766),(394,16911867952),(395,631414407583770546413858341030),(396,9076766458802043297844),(397,4095636603756207259692),(398,7932955736241567227927),(399,101717107744808),(400,136901614297128),(401,1139528365683712054),(402,68725987041340),(403,9335011883480209981461),(404,1148557009912053934),(406,6510272597),(407,136904835670056),(408,128108608659496),(410,572025878663061551),(411,887249263464357913),(412,128108608430120),(413,3557138452),(414,136901613223976),(415,382832359558684697),(416,1153060607122374684),(418,8389402715),(419,563006584780456012),(420,16577388670),(422,14942425702990713929806),(423,53332622827593),(424,6510272582),(425,53332421566534),(428,222105442828317),(430,20771236197695943046350767891134226438),(431,68723436593172),(432,609122116668419396535400841239),(439,16979533911),(440,56630687899673),(441,123315045737117300424278060),(442,631416522429119541329473060934),(444,1135024762365378585),(445,77077544414123640489361580),(446,69823399006939383589814312),(447,7932924208294592192552),(448,6936804518167793008680),(449,9408668240540165390376),(451,5839118358),(452,4612149939772582379596),(454,68726725304380),(456,222109872152620),(457,609136623815170812868958421032),(461,8523210793),(463,563003285775695901),(464,1148557009174143191),(465,9408884439714383716527),(466,4990047223805073543605530114949160),(467,9408884439714182652111),(468,14647178713120658104329),(469,85768417288277),(471,6789194543928124440613),(472,68916151235402047548735541),(474,76170739035634568348114997),(476,563017030140936269),(477,76170739305865941770379317),(479,9335083938325132976273),(483,968375087236694163),(484,328801257114370053),(486,56631359103049),(487,222105040134173),(489,71637267212068164070875160),(490,97926791872973894003752969),(491,222105442885678),(498,8449599695888791535749),(507,70126147164364328548991125),(512,623991905946996016830192525476),(513,328793011045695495),(524,68727664648261),(527,2089231806845254059076751081005060),(530,631419243840523382536120090759),(532,207989644148403042586919583750),(533,382846104058011673),(534,8523726945),(536,463918595274367001),(537,224306412503116),(548,9408979025202096079020),(550,563000536124137532),(552,1148557008301646014),(562,1144030862041358423),(565,16711360608),(577,3320796783771501789200),(581,1139533865389334624),(583,68725986926609),(584,9335169523762027266236),(613,88255274414892394825711620),(617,1031444175731146949),(618,8389115963),(656,56630687899703),(668,27203708975710116329652246),(670,8523849781),(675,53331481927709),(683,139103053717710),(712,4612122914325386305561),(717,11953981098307493601284),(744,68725987008541),(745,572013784035156041),(747,37782363340203724858834988),(748,283750967458062340),(778,1148557009912176828),(780,5704917069),(789,1026867449184034841),(813,1139533859148005463),(818,8818399452329718177942),(819,828760199582089268),(820,109953914445844),(821,29139809804293),(849,7859141735599918260276),(859,563017579627978772),(860,76775866388575340004229286),(866,140202699579596),(873,9445872513899338244253),(879,9408695262138332397718),(883,1153061709319733421),(893,1153061708313116862),(894,222104905973806),(904,85768417222676),(905,5838921766),(909,213858904293420),(910,222652312633348),(911,224851335888900),(913,463924642991120452),(916,16711950360),(917,55617340012335922936791142),(918,3318031),(921,3136207726600731828249),(922,3252501),(924,3318037),(925,3350805),(926,14831755284),(929,3252517),(930,1819487788119498793),(932,3350821),(935,3252519),(938,216057927548972),(939,46732935602205),(940,217707194990636),(942,222105241501740),(943,224854020571180),(945,1480737233094692327419541605974025),(948,393263),(952,175654130839355399),(953,4026900521),(955,3252549),(957,3318085),(959,9408965508355497320620),(961,3252551),(962,3318087),(964,222657145061452),(965,46732935602201),(966,217709342736460),(967,56628540219439),(969,1824004580007124998),(972,68725181653069),(976,22542538678277),(977,8523218991),(980,12819341489),(984,47833654960135),(986,16711852104),(994,1769943792292634630),(995,3691421721),(997,6913040431),(999,18135842856281024290144260),(1001,9371513496330056687701),(1002,5838921778),(1003,14295441504),(1004,31133566502746443095687212),(1011,68725986926665),(1033,609133602644441458771784704025),(1035,4161134633),(1038,8560329707622524969126),(1039,2029326511637369364486),(1040,1153060609606910014),(1043,1787969185918369801),(1050,117106310848599),(1051,3691421734),(1054,6510207049),(1060,30240126738437),(1066,218254736023556),(1096,26105864236),(1114,491575),(1115,56631157776457),(1116,26575626284),(1118,69827377741886),(1123,463922444504735766),(1124,46732801155094),(1127,47832447000596),(1130,67624126308374),(1137,69827377725500),(1140,8523538487),(1142,1148557009912430812),(1143,60480052568134),(1144,65976335400984),(1150,123705326469192),(1153,819739250458689590),(1155,1148557008301686972),(1163,3320765255823988736044),(1168,9408695262688423854230),(1171,1564720),(1174,100617327526020),(1177,140200551833772),(1178,1148557009912398008),(1183,30829748465705265861550086),(1184,47833453879321),(1189,100615582834820),(1193,69822679760934),(1196,4095636601008770613294),(1197,8389001245),(1198,29138735923205),(1199,1040432),(1208,26391030702085),(1218,9335097462319832735908),(1241,4685909891719534927897),(1242,22541666271249),(1243,5838675976),(1244,16711868500),(1245,47833655091225),(1249,10133643272),(1250,55531511914569),(1251,71333560125763489279221905),(1255,218254266122244),(1257,5838675988),(1258,8523620444),(1259,136901614297140),(1260,40134926082068),(1261,328801260268757017),(1262,53332018438169),(1263,8560320698771720339541),(1269,1564732),(1271,30239321432071),(1278,563000534983155732),(1280,563000536660877337),(1281,563003285439946777),(1282,1026871298280202260),(1283,141303955308668),(1286,53332622876701),(1289,9224480046622218576019),(1292,3726656680789190877209),(1300,8389042224),(1305,1040444),(1306,4026867729),(1307,16711360596),(1308,40134926082070),(1311,16711753824),(1312,436889300592959505),(1313,16711868512),(1322,117657945956485),(1323,77077544414117043620905126),(1325,118209782145156),(1331,38387490413869084560539692),(1336,117661166788679),(1337,56630687899670),(1345,12214525975),(1346,139650796069038),(1353,60480052568102),(1356,9664077865),(1358,9076626847213796245567),(1360,56631627399206),(1362,8523849815),(1375,9408668240540568223894),(1378,8523259933),(1381,77380661434359819607163062),(1387,824242854582960260),(1391,8389058589),(1395,68725987065885),(1397,31131979875570177766735876),(1402,88859811120683203371794438),(1404,68725987065941),(1410,53332421550148),(1411,69825498669085),(1415,6510305365),(1416,8523849787),(1417,5704458259),(1420,1148540514956067020),(1425,450608),(1428,222105241526313),(1429,3726625152843020312601),(1430,218258762702873),(1436,9408965508355497582782),(1437,69827176046639),(1443,69827377856572),(1446,4575283472122610548780),(1454,56631627014151),(1456,9076798001593969721415),(1461,56631627382820),(1463,56631425687559),(1465,46731995848709),(1466,59380540940324),(1467,56631426293839),(1472,59380540940356),(1480,8523595835),(1482,25389360799404313821626372),(1485,990910129817288852),(1486,1024059),(1489,1824027674583752780),(1490,14942299595603071041604),(1492,3691298841),(1502,385041),(1503,8389001261),(1505,563005485335814217),(1507,1067478469435760772),(1508,56628540227631),(1518,4021840609816753848364),(1520,828762947890700311),(1522,454910296508121096),(1523,6510313559),(1529,29140078370836),(1532,6510272592),(1538,77380661294714143680905388),(1543,69827377872958),(1546,32989040254996),(1551,8389115957),(1553,9335178530960543547549),(1554,45943830283361617287807000),(1558,8389058613),(1559,4161085457),(1561,130307430326444),(1563,69822679785494),(1567,69823015346224),(1570,138554371571901),(1576,7932955736241568268438),(1591,8523251547150365376678),(1594,88859848212345678522023942),(1601,1139532205316579349),(1612,8523538457),(1613,1548415),(1614,9999425558),(1615,22541666254865),(1618,1148554809748234424),(1619,572025879535558743),(1631,68726255427661),(1635,463893304023654407),(1638,9224480048822248685746),(1642,47833453633555),(1654,68727664713805),(1659,109957673000977),(1667,6510329933),(1671,126452360929359),(1681,21762140573662811898560516),(1697,69824827482185),(1713,9076870068535266394247),(1737,572010484828921881),(1742,563005485268770889),(1744,454910296507981849),(1747,14905298006218704732185),(1762,6510272567),(1779,13503584172140067668006),(1780,53882311630898),(1785,14646899455855478063108),(1787,47831507476487),(1788,68725584339004),(1790,68727664844845),(1798,55528894341140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec20a2c0950071 0xe2c03488070286 0x1a6343885708a2 0x59e0ad84150975) (w 0x50c3ff815f03ee 0xadc44c415f8d0e 0x57c1da82fb0c6a 0x20820afc039028a)) (q (w 0x114403e838b0c82 0x1f638186a7041e 0x5a63ff80151031 0x1fa4408816711dd) (w 0xe2c32583bd06ca 0x5a422883a100fa 0x514034815f046e 0x22aa03ec8a10072))) (q (q (w 0x4041dd41438286 0x205434385990286 0x51401c807d0eae 0x1f60a286910a26) (w 0x71c3a487bf03d9 0xc435b82d704a6 0x7c3fd80f11402 0x36843fd401f86ce)) (q (w 0x21940a2807d003e 0x22ac4f58450803f 0x1fb417c83d280fb 0xe84027828d0daa) (w 0x309438186a708a2 0x16642d186dd0ffe 0x8c40a0404f8d0e 0x36c075829b029e)))) (q (q (q (w 0x1b5431a873d056e 0x168c38186a7120e 0xd5402788ab0b32 0x220c45084f100fa) (w 0x13e00f80390006 0x175a01cc4f10071 0x171c4e2828f0e46 0x7d41c788990796)) (q (w 0xf0c14083bd04e2 0x228442980e302f6 0x63c40a87fb01ae 0x171c16d407d8ff6) (w 0x1d41408899028e 0x214c40a80e302f6 0x2441b683551142 0x7c01c87fb00fa))) (q (q (w 0x21940018883009e 0x114477401f90ea 0x1a5c32581ed1526 0x224437c86fb0f6e) (w 0x28a41de82710716 0x2ce201cc367173a 0x13d400f404f8c96 0x348c5de875c80fb)) (q (w 0xcec09480170e3a 0x86c4648b1302b6 0x10443fd823b002f 0x1f603e801f01d7) (w 0x21546918bbd0eb1 0x21d2080cb130252 0x2f74018407d80fa 0x71c0d8403186be))))) (q (q (q (q (w 0x2e7445c8bdd0e86 0x123c01880ed01aa 0x9c412c87610542 0xd9c06a83c3077a) (w 0x1f603e80888063 0x21d201bc3dd006d 0x1104172407d80fa 0x7420a1cbf917ce)) (q (w 0x296c187805503fa 0x5ec0498abf1266 0x214c0a2c6870306 0x1f603e815f9156) (w 0x118c3cc85790711 0x59e2a085ad0b52 0x1f6450807d111e 0x13d40b4c0d70ff5))) (q (q (w 0xc441807d003e 0x7e276801e80fb 0x1f20b5c4f10ff5 0x1a9c0f3401f803e) (w 0xc00f888280fb 0x151404f401f90ea 0xc2c3d4822c82db 0x10417f8032833b)) (q (w 0xe5459188b504de 0xce42985f3106e 0xdf41c94041803e 0x8e41028149063e) (w 0x1a143fd83310b96 0xa441d785de8363 0x20f416283c1169a 0x226417883cb160a)))) (q (q (q (w 0x2141c5824910ca 0xc7c1e3830d0706 0x8140d887fb0292 0x106020888f003e) (w 0x24cc1bd8679062d 0x20741d185cb017e 0x145a05fc2050662 0x224020869102a2)) (q (w 0x1a20dac16b0083 0x1ca034c1510016 0x17cc2e780691092 0x1e2c42940698662) (w 0x1a4315886480e7 0x220c020801f036a 0x2c45540698006 0x7c05f81b10662))) (q (q (w 0x18ac0b5400b80d2 0x552034c0410016 0x3e4706815b0202 0x3c410d806910c2) (w 0x220c020800b02d6 0x13d4075400b8006 0x3a005c0890016 0x61c0828229084a)) (q (w 0x93411e8381025e 0x5840cd80ab05ba 0xfdc36681468083 0x1a62e5814f0bd6) (w 0x3c12386571ac5 0xe040978187020a 0x2ac16e824d047a 0x3ae0b086850336)))))) (q (q (q (q (q (w 0x213a07cc00b02bd 0x40642688471b3a 0x51a097c18304f1 0x17b41fb8455188a) (w 0x172c198814f0bd6 0x1acc0b0812f0202 0x57e0c788148203 0x3c49987fb022e)) (q (w 0xf1c071811798de 0x214c0c1817b040a 0x3e4005801f0202 0x172c0a789de81f3) (w 0x31bc043800e8203 0x5ec10283c701c6 0x3e419c88530306 0x7a2043c00b003e))) (q (q (w 0xe9c1fb89851632 0x172c198814f00d2 0x20541e5809a80d3 0x13d4034889910ca) (w 0x21c034c2ed02c2 0x7c00588ab0082 0x3ac0344041911e 0x104447801f0016)) (q (w 0x21a020c0871156 0x402020c04102d2 0x271444c40698662 0x1fea04dc54110ca) (w 0x1a404d84f5006a 0x21c2a0800b003e 0xd6044888f0082 0x7c01a80f51155)))) (q (q (q (w 0x38c09781168083 0x60c0bd8205078e 0x10400f800b10a6 0x2c27881688017) (w 0x21d40018883006a 0xeb4332877e8017 0x1d141de40358482 0x2ca437e40418782)) (q (w 0x1e24020838f0732 0x219458782c5107a 0x2ce4086830880d3 0x223a043c30d1242) (w 0x205a034c00b00d2 0x2cb45f987591172 0x13d43fd823b0436 0xd4043409b8016))) (q (q (w 0x220c04d8068806b 0x13445540198032 0x19a200cc88f0032 0x8ec3fd804d89da) (w 0x220c00c800b09e2 0x22e402040198006 0x1944e7871d0676 0x5540ad81230252)) (q (w 0x52449389208083 0x13a034c18302fa 0x7bc17e81850716 0x21e06e82e6809f) (w 0x1f204dc1dd07ed 0xd6440a407d8e06 0xb14455878905ba 0x5f40c1807b107a))))) (q (q (q (q (w 0x13d443240dd961e 0xe2c1de80dd01d7 0x524034811b0526 0x214c447868702fa) (w 0x223a034c00b0032 0x944112409d813a 0x2a6451a806b067e 0xbba035c7fb0fca)) (q (w 0x1b7c1668a5b0502 0x9441c5821f03ca 0x60c1e1833f0782 0x314206ec4c90096) (w 0x24cc3bf82470516 0x65432089c681f3 0xefc03541018336 0x15cc3628af91156))) (q (q (w 0x20c01b410d911e 0x53452d8281032e 0x4043ac833301f2 0x37414882930532) (w 0x12c0c18b2d00d6 0x2c44784c90ff6 0x43400c819b0d4e 0x13243fd804b013a)) (q (w 0xde0058019111e 0x1ae44781671155 0x1ac01b81650e21 0x214c44788a100d2) (w 0x22ac6ce8864806f 0x1a63fd820d09ea 0x16b423182d90905 0x20542a18a0d06b2)))) (q (q (q (w 0xef4587829300d2 0x8741c583c1185e 0x1fec44c817d0292 0x214c01b82c7004a) (w 0x2c44784c90032 0x32420a8ba4806f 0x5040db821f0442 0xfb41f884e30cf2)) (q (w 0x13c16582c50242 0x1f940d581790d8a 0x7bc447868700de 0x3ac0cd86a70156) (w 0x223c03d8864809f 0x13d4450804f1156 0x10fc5878788809f 0xf3c2d68463096e))) (q (q (w 0x13c40a8543141a 0xffc13d404f911e 0xa5c09d8219026a 0x245c3c182b105ee) (w 0xa4c14c82c50f1a 0x2c8c58788b5107a 0x17cc44784c910ca 0x640058037009e)) (q (w 0xde01b816909ea 0xdac57587931b4d 0x2dcc0dc8b9d0252 0x2764070807102b2) (w 0x1a62768864809f 0x228403e88ab009e 0x132027c4f10ff6 0x13c43fd804f02ca))))))) (q (q (q (q (q (q (w 0xc040218174809b 0xf2c595815917ca 0x226465f806900e2 0x13407a80251156) (w 0x13c43fd800b0b46 0xda005c019006e 0x2c429816909e2 0x1f9c069400b8112)) (q (w 0x2e00588748033 0x22e201bc1490571 0x1762021c5d91be6 0x1360ad815500ca) (w 0x87c00781e50599 0x3fc0e481970182 0xf0c1aa89710282 0x13e06d85cf0306))) (q (q (w 0x245c5ee838d16ed 0x1ac217816c80d7 0x1cfc026804f076e 0x12c2e788910e62) (w 0xe641a2838f0992 0x1ae14c8bbe809f 0x56c0aa806510a9 0x68c2c180a480df)) (q (w 0x3fc42a81a7018a 0x1e8418e801280f7 0x5040db8cc700f6 0x4e0c1806f01b6) (w 0x10e33580df0085 0x1ac1c5804f009a 0x13e1498018809b 0x13a037c38f01a5)))) (q (q (q (w 0x13e5918b9d00d6 0x327c4da89710bb1 0x2a03dc29f185e 0x270c15a407d89d6) (w 0x1d8a041c3ed082e 0x5a4429406d80da 0x422052c07d013b 0x4540ff8a5b16c2)) (q (w 0x2ae25284b30302 0x2c060c4eb0ff5 0x22641f28a5a818b 0x112c1f68b8109c6) (w 0x7fc05584450212 0x12cc2d585ad0a36 0x1f3a055c815094a 0x48c033871d07ae))) (q (q (w 0xcec0aa815b0252 0x1d34329811c80cf 0x17c41387c50f86 0x37c5cd83c5083a) (w 0x20c13a806701b6 0x2c36e883d0156 0x15ac17680150d0e 0x22844328015102a)) (q (w 0x29400586b3028a 0x35401c405f818a 0x29c3338c048073 0x205401c818302f6) (w 0x22ac1a2883d073e 0x17c38788a110ca 0xbb4343800b0d22 0xaa46f44039814a))))) (q (q (q (q (w 0x19a02fc67b0b8e 0x2262055c15b05d2 0xc9c26985cd00be 0x122400a817f0156) (w 0x1a9c0a288a110ca 0x129434384b30d66 0x16a42ce859f0016 0x6ba00ac5730b56)) (q (w 0x20540bd80a709b2 0x22844558ae70102 0x341c2d58cf7002a 0x2c34380390ae6) (w 0x5644780c5014a 0x5201cc4e70015 0x1ba00ac00b09ce 0x1524134405f8fce))) (q (q (w 0xf22040c36d15ce 0x56c1118b950106 0x129434384b302b2 0x5ec05e40ab8016) (w 0x5205eca5b0306 0x21a2064c00b09ca 0x32206ec8470122 0x102c49640338066)) (q (w 0x1a1c52d84e30dbe 0x33c21d40eb840a 0x12445e386451736 0x102c1de800f06aa) (w 0x3ac271838b1266 0x1294343869114b6 0x32405f86a709ce 0x30ca067c00b0aae)))) (q (q (q (w 0x7040c884910576 0x10ec24f87e50a62 0xf8401780291482 0x2408a8b9b078a) (w 0x1a9c05f8557102a 0x2194455813d019e 0x12943438691111e 0x314064820509ce)) (q (w 0x62004c00b0066 0x9c45ce801981aa 0x139c4328315183e 0xa644786b30016) (w 0x56414880590459 0x48452d81cd0782 0x138c1c58933060a 0x2432a8407054e))) (q (q (w 0x129434380c50052 0xcc00580c9040a 0x2022004c00b09ca 0x46405e40298102) (w 0x38c1e38283001e 0x294017c20502f6 0x2600580c90012 0xef41c783990031)) (q (w 0x176403681588033 0x19c06a80ed01be 0xd9c51483bd04e2 0x44c0b78a5a8067) (w 0x5ec0c181e3035e 0xcdc5cd405981c6 0x204c06d8c830106 0x22ac43287fb13b2)))))) (q (q (q (q (q (w 0x2c27584a50d0e 0x17a01cc0390012 0xc5406a8c1f0526 0xe400488650d66) (w 0xe6447800b09ce 0x12cc431804d0779 0x10a02fc4eb0fde 0xf0c1de80410532)) (q (w 0x27bc40f80aa8087 0x214c004807113b2 0x1b64328039018a 0x48413b893306e9) (w 0x204c0ac80db0106 0x228413385c513b2 0x12c03882c71156 0x129434384c90ff6))) (q (q (w 0x240c1800b09d6 0x139c01c806d10ca 0x13ac3f6406d8016 0x24036800b009e) (w 0x29639d877c809f 0x20c000813101fe 0x204c51c80ab0186 0x12cc343808113b2)) (q (w 0x173c038800b094a 0x13c00484c90096 0x372027c06d0072 0x1b403e87ef0d66) (w 0xe64015404f809e 0x1e2459483c30782 0xd145ce883d0866 0x1b400480838fce)))) (q (q (q (w 0x1cb439c80128157 0xf041498b290eb2 0x1ec02f804d06aa 0x1ac04084b3173a) (w 0x13ac3f782c710c6 0x29c04389330992 0x12c0c180811012 0x13ac00487ef0992)) (q (w 0x139c02780ab0016 0x223c01c800b00da 0x4e1b680e68013 0x2600584e50011) (w 0x2c27581690fd9 0xe43e388528073 0x295c37486e68073 0x314433b82bf031a))) (q (q (w 0x159c0ae84d709b2 0x2fc2cf859d0876 0x16640058015040a 0x2e6a026c4110012) (w 0x134455404f89a6 0x115416140398072 0xe540aa80db1736 0x10ec2b386a70256)) (q (w 0x2c004859f0b3a 0x2c27588530ff6 0x2c01c80591156 0x35406940398d0e) (w 0xd9c1de8399071e 0x167c2ce843b087a 0x166444780090072 0xbc04e40398012))))) (q (q (q (q (w 0xe42758599002a 0x308a00ac00b0012 0x1a9c193835508aa 0x3a445581b9102a) (w 0x20c00589d90cd6 0x2c252807d0ff6 0x242cf859d0876 0x159c027402f802a)) (q (w 0x276404180db1156 0xbc27587fb0096 0x167421d800b0992 0x223c00a80090b3e) (w 0x139c43280090b32 0x23445640098016 0x21ea017c009002b 0x2b14405403980ee))) (q (q (w 0xd432286c4809b 0xc3410283290922 0xe141c182410d4e 0xc840ae84d90706) (w 0x14cc2d188a9016e 0x15044558853115a 0xd5c533842c806b 0x2284027ca3306c6)) (q (w 0x14fc29a88a9000e 0x1fa01ac2ed006a 0xd442988a90f16 0xd645484e910ea) (w 0x1b14104864504a9 0x23b405b80a30e02 0xe202cc681000e 0xeac2998059009a)))) (q (q (q (w 0x22a427480351152 0xe62a08874806b 0x1a52026c8a909d2 0x134455405985d6) (w 0x14d40274035806a 0xe64037404d8a7e 0x219c1b38773183e 0x15144dc887709ce)) (q (w 0x1b12027c0350a82 0x1a9c05b87010da6 0x22a400388a080bf 0x1de4dc88a880db) (w 0xb5a03dc0f100fd 0x17c1aa8899037e 0x14cc45588ad0146 0x150c40a804d00f6))) (q (q (w 0x22a4027803500ee 0x13b4447403580da 0xd601a8a42809b 0x22a2027c0730ff5) (w 0xe44554035806a 0x223c01a89d48073 0x17e45688a909de 0x2812027c2ed009d)) (q (w 0x13c429832100b2 0xd438088750d02 0x15c02f88a909d2 0x21d201ac8a909d2) (w 0x22a4274803501e2 0x22a452188650ff6 0x1fec2158874806b 0x22a401a886509d2)))))))) (q (q (q (q (q (q (q (w 0x22a427988a909ee 0xd42027c883006b 0xd402788a114e2 0x15e44788a9000e) (w 0x13fc02fc32d10e9 0x223c02780571152 0x1c1b888a0809f 0xd444188651152)) (q (w 0x1fec28488a8806b 0x22a4282804f006a 0x252c1c14035809e 0x15e2d2805c809f) (w 0xd202ec015111d 0x1ec41ae406d805e 0x220c18a80d50062 0xd4455805d0012))) (q (q (w 0x174004888301a2 0xa944524031806a 0x9c06f827e80e7 0x19ac4ec87e71bee) (w 0xc444180d11156 0x9e01a805d0012 0x2c018c8351105 0x1de01a805d0012)) (q (w 0x1ddc1d4895d0261 0x2a41a9878d0042 0x1dc44183f30fce 0x2c25980090dba) (w 0x223c01a802700ba 0x1142fe40218ff6 0x7f418740278bf6 0xd8c1ab800c808b)))) (q (q (q (w 0xaac4a98c150806 0x19a006c3310b96 0x214c10286b904da 0x1a2c2e58331001a) (w 0x3601a8009115a 0x2264272822710e9 0x3601088a1001a 0x3c402ec4e510e9)) (q (w 0x36010800d00ef 0x84006807713b1 0xdbc01988aa801b 0x26ec01a800d1106) (w 0x19a006c00d1106 0x22b403b895f04e6 0x3401088830012 0x1fec0068371006a))) (q (q (w 0x212c0048858801b 0x22cc00488868043 0x21f400488948067 0x1de13987a280cf) (w 0x1ee1558bc9083d 0x215a03ec65b1125 0xd3c3c4409d8646 0x28e2a38b071746)) (q (w 0x2a61b1824b187d 0x27f402bc057116d 0x2ae01a800307e6 0xfcc057805702a5) (w 0x29cc05580350006 0x1514226841a80af 0x139c43d40af891a 0x227c004887e816f))))) (q (q (q (q (w 0x21940268882817b 0x22b2026c00d011a 0x31644180bf8012 0x22aa026c035009a) (w 0x13601a804d01a2 0x2fcc064c39b0e65 0xd5c03d40cf8436 0xe5c61b80a9077a)) (q (w 0x21ec078801680f7 0x24046886b09ce 0x1ea00bc035001a 0xb7c01a407b9092) (w 0x34600581248153 0xd400b808d0152 0x21ec0788040802f 0xd4004886b09ce))) (q (q (w 0x10416f80d08083 0x3400b808d006a 0xfc09b8aa0802f 0xa844af404181e2) (w 0xfea031c15b00c6 0x9e0138c750c9a 0xb243aa876100c5 0x2dbc3b885fe80c7)) (q (w 0x198c157871d007e 0x1c6c39f806301ee 0x18e19d82c90eba 0x1d343ae8785004d) (w 0xab442f40278eaa 0x2a8202ec06300ba 0x2d7401f8157007a 0x13241648e0d004e)))) (q (q (q (w 0x166c2ed403d8b8e 0xf5c167877b16d6 0xf40768a330b8e 0x13400b807b00ba) (w 0x3834013403d801a 0x18c2e38041004f 0xf4078821b01ae 0x13400684c900ee)) (q (w 0x171c1648026807b 0x217427c886c804f 0xfe64c80350916 0x1dc0318041004d) (w 0xfc00180f101ae 0x13400b8035007a 0xa7442f4027801a 0xfe272885a807b))) (q (q (w 0x33a01ec03d09da 0x217201ec03d01e2 0x326444140418456 0x3400b8027007a) (w 0x21ac2768894804f 0x13e4020403d8012 0xd401e80d10916 0x12cc00588ac8083)) (q (w 0x3400b80270082 0x13b41bc4017806a 0x234006889310d2 0x50c0194027802e) (w 0xd40268017004e 0x10427c88928083 0x22cc005800d10d2 0x5e01a8017004e)))))) (q (q (q (q (q (w 0x244354027849e 0x24406404190ba 0x2405b404d9036 0x340208a031106) (w 0x9e0138035002e 0x9a02ec00b10f5 0x9e00b800d00a6 0x18e2bd81f90b55)) (q (w 0x1de20c86371701 0xd9c5ce80d501f5 0x5c4e980df01da 0x2a629e801680f7) (w 0x34054803d1105 0x3603d8027006a 0x3400b83670085 0x220c278800d8ff6))) (q (q (w 0x140304017911e 0xc43a8035002e 0xeba013c035002e 0xaa416082d1010a) (w 0xef4148838b061e 0xd9c18f82050786 0x22b445588530d0a 0x144558c2d001a)) (q (w 0x5c001802700ba 0xd2013c8a1006a 0x17cc013808d018a 0x9c40378864807b) (w 0xd9c51480d5077a 0x9c2bf8d071156 0xd401e80050be6 0xf4280800c807b)))) (q (q (q (w 0x22243e98be6807b 0x17cc013800b10f6 0x9c0468035007a 0x17cc013802f0be6) (w 0x64431402f806a 0x661b3802f004e 0x341c06680630fb1 0x171c0e1857f173a)) (q (w 0x4c405280fc804f 0x15c06180010076 0xfcc53980af0156 0x66201dc00d02a2) (w 0x341c0668a2900c6 0xec2bf8bf9173a 0x2041b384b3004e 0x13f400640198032))) (q (q (w 0x1f5a00cc019111e 0x640398869079a 0xd4002802f001a 0x66441800d0a02) (w 0xbc00c801f08c9 0xaf443a401f806a 0xee552801e804f 0x216a01ec08d003d)) (q (w 0xbc039801f0316 0xd400c803b057a 0x22ac01e848b0a0e 0x220c00680350076) (w 0x23401a80bf0033 0x5e00c84c9002e 0x36418881fd0765 0x1a3c16084ad078e))))) (q (q (q (q (w 0x7e046888e8033 0xd4004806d1129 0x220c00684f1003e 0xee280886a805f) (w 0xf601a8835005d 0xd9c03c82f30019 0x5c017888f007a 0xc43a800d09fa)) (q (w 0x74a006c035005e 0x13ac01840178292 0xd628188a8805f 0x80c5f0402f805e) (w 0x36c0f183bd02aa 0x5ec03a81f506aa 0x10e01787fa807b 0x5ec07181e303e9))) (q (q (w 0x186386834080af 0x15a036c0d70085 0x15e0368853001a 0x7f41de8be102a9) (w 0x7d41aa81d101b6 0x1b404e817b00ea 0x34455804300ae 0x14046804080af)) (q (w 0x139c259803f10be 0xe441de403f9156 0xe6c051825706b2 0x168c004869100c2) (w 0x22ac00280c5001a 0x223a01fc057007e 0xc6018803f09ca 0xfe01884e91151)))) (q (q (q (w 0xe92018c0311151 0x7d405981d1050e 0x53c341818300ea 0x15e00682eb067a) (w 0x18642f8d93108d 0x22841f989b310a5 0x13fc02b8061111e 0x220c0218007005e)) (q (w 0x22ac01884fb007e 0xfc441804300a2 0x15c42c40518062 0x3419e82eb126a) (w 0x1ed401784311376 0x220c455804300a2 0x162017c031007e 0x228201fc00d067a))) (q (q (w 0xbe0188007005e 0x23a4018c0c11105 0x1466a189588087 0x10e0218dc50189) (w 0x15e3fd88a90fae 0x16605d81070225 0x2c202bc0d700ad 0x162030cadf072a)) (q (w 0x342144059801a 0x53c142885280db 0x2132037c7fb001a 0x5a039c021011a) (w 0x1fec006868f0222 0x1394441800900e6 0x214a00bc0571106 0xd3404f407380ae))))))) (q (q (q (q (q (q (w 0xc941de803b0722 0x2afc1aa806b00c6 0x252c12f817d032a 0xbc0c18285040e) (w 0xee03787fb001a 0x238c1dc853700a1 0x329c19a857d0ba6 0x3412f83550d32)) (q (w 0x2afc05c8ad680a3 0x65402888ad0d12 0xbc142820702fa 0x104428a800d0306) (w 0x1cc264888f0076 0x5e0dd801700ae 0x8bc11987a90091 0xee006820302f6))) (q (q (w 0x220a01ec00d0079 0x682024c86509ce 0x1e844ed8af50bf2 0x3fc000801d0036) (w 0x1d6406187350e9e 0x1ac1cd8b1102b2 0x6006807113b2 0xf40c0802f0966)) (q (w 0x20c033401b8092 0xf4024801b005e 0x7600b805700e6 0x1b7c09481e500d9) (w 0x7427288891266 0x27640ac81210186 0x21c0c084b30036 0x12403880a70306)))) (q (q (q (w 0x5c02b8073007a 0x4026401b801a 0x12cc00d80490026 0x5c039803d005e) (w 0x14c017400180ae 0x223a009c0170002 0x4c432801b89f2 0x274c5ce805a8027)) (q (w 0x4a00ec95b0526 0x1cc01e80011376 0x2ea2000c8a9002e 0x13a4000401383de) (w 0x15fc46340179106 0x5c17088651506 0x1fec2358000805f 0x400388a1005e))) (q (q (w 0x421887b4805f 0x1c4508017005e 0x2017c8530002 0xec007403d89fe) (w 0x6240a7807500b2 0x3400089d70306 0x5c0e2800105d6 0xbc0008503007a)) (q (w 0x5e00588a88003 0x22a4000800b0029 0x9e0008026802b 0x1fec43a84f7012d) (w 0x443a402f8002 0xbe0178014807b 0xe427b8be71105 0x543fd802f0d66))))) (q (q (q (q (w 0x13dc441402f8002 0xd5404d81468073 0x22d406d81768093 0x8a028c00d0972) (w 0x8e0008875057a 0x51c0ef840102e1 0x53c19e84b901b6 0x34313800110ea)) (q (w 0x8c35985410026 0x443a80071142 0xe5c02483bc8047 0xcf4175803f140e) (w 0x220c3408001029e 0x2284009800d057a 0x443a8023000e 0x53c19e80508027))) (q (q (w 0x4c00088750a82 0x3400a802f10a6 0x4c01188650b22 0x21d400a802f10a6) (w 0x3408540138002 0x8e0068112802b 0x51a017c00d0265 0x34053403f801a)) (q (w 0x14600681028093 0x46202bc00d020d 0x340c14059801a 0x18e006819a80b7) (w 0x6b2037c00d0351 0x340d94073801a 0x1ee00681bc80f3 0x72a040c00d0ccd)))) (q (q (q (w 0x340e84085801a 0x23600681d8810f 0x12a04dc00d03b5 0x34351404b801a) (w 0x1560068054813b 0x81a04fc00d03e5 0x3410540a3801a 0x29e00684ca814b)) (q (w 0x5ca054c00d0489 0x3413240ab801a 0x2c600681ae815f 0x92059c00d03c5) (w 0x341424025801a 0x2e6006817c816f 0x44205dc00d13ad 0x3414040c1801a))) (q (q (w 0x336006833c8187 0x5ba067c00d029d 0x340bd40d1801a 0x356006810481a7) (w 0x64a06cc00d0631 0x3403a40dd801a 0x37e00681f480eb 0xe02073c00d04bd)) (q (w 0x3404940e9801a 0x3ae00681ea8127 0xda071c00d01c5 0x5ac447400d801a) (w 0xf415e80131106 0x2d1c6fc81a4806f 0x47c67683730056 0x22f4607864f1a1e)))))) (q (q (q (q (q (w 0x22a40628699072e 0x17cc2e784c909ee 0x142445480031106 0x4c4478037007a) (w 0x4c447402b8ff6 0xd6c1b5831a8027 0xde05088bd181e 0x1fec00380951151)) (q (w 0xf401580131142 0x2a9415e401381ae 0x4c429402b90ea 0x17602e88768027) (w 0x256442800b1111 0x1fea050c08b119d 0xf415e888306fe 0x16c455808703fa))) (q (q (w 0x7c2076c01300ea 0xd5402d81550242 0x34c06f80db00ea 0x3b4009868f0026) (w 0x3b601e82bd1106 0x33c05180dd001d 0x28e3fd801301a6 0x28a06ec01301c6)) (q (w 0x22445482eb0076 0x1d4067803d01ba 0x1e40af403b8026 0xef41c5830d03fa) (w 0x1d41aa81550242 0x4c06980df01b6 0xee076803d0076 0x16c0468a5b0161)))) (q (q (q (w 0x31203ac0130d1e 0x22645484c9003e 0x162c2fc81fb13b5 0x8fc5c880a70c9a) (w 0xbfc38e80c90e8e 0x2dcc2e7839d0252 0x2764070807102b2 0x1fec034803d0076)) (q (w 0x4c01288a109e2 0x1a645480bf0112 0x36c4ec407f80fe 0x2ec279807510ca) (w 0xec03f80690026 0x402f888e8077 0x220a02fc03b1106 0x172013c03b004e))) (q (q (w 0xec4418001154a 0xec4418027033e 0x9e02f87290003 0x223c2828a7109a1) (w 0x220c013812d065a 0x2284000803d0076 0x8a000c013004a 0x2c2009c05901a2)) (q (w 0x4c52d800f00ae 0x1a3c02d80d301c6 0xd2c06a8246804b 0x3c028809f007e) (w 0xbfc064402781d2 0xf65c8803b873a 0x8543c383fb1541 0x3bc2ee8b2b0e3e))))) (q (q (q (q (w 0x19441e886190b8e 0x162c3e1878d047e 0x2c4c596803b0b26 0xee1cd8b7312be) (w 0xfa013ca85004d 0x2bc007805901a2 0x15e10180b280a3 0x9a02cc0011131)) (q (w 0x1fea006c00d01b2 0xdbc45440278096 0x21c028405f9156 0x14606981fd0406) (w 0x2272034c08103c1 0x1d6000889b04fa 0x5641c3807107f9 0x1c66fb812719aa))) (q (q (w 0x220c3fd84f1003d 0xdc03b891680ff 0x22f459d846f0b16 0x2c441ce895f181e) (w 0xde02c86991bfa 0x333201dc03b0079 0x52c1e380a5040a 0x24c02a800f095a)) (q (w 0x16c34780d301c6 0x35c03f403d8002 0x214c64d803c80ab 0x156455888300aa) (w 0x154272803b10e9 0x16403f8883003e 0x640074037806e 0x38c347800c8033)))) (q (q (q (w 0x1b4032815a801b 0x24fc3c38071139e 0xee6fb875f0eb2 0x15600080690045) (w 0x22a400184fd10e9 0xdc0568037003e 0xdc015801f09f6 0x371427e888a803f)) (q (w 0x405e889f0016 0x1fdc000889b003e 0x2403a80910002 0x444d884f113e) (w 0x24400402b803e 0x7c6f340378fe6 0x7c06288a880cb 0x13ac400406980be))) (q (q (w 0x1fca036c01f1112 0x1b603680090a02 0xd1a01bc01f006d 0x1b402e8541197e) (w 0x1b600f802b00d2 0x135417f878f0131 0x2f0c1ca8b23068a 0x1a42e3806d0082)) (q (w 0xae00f802b0042 0x19c27e84f10129 0x22a400f80370056 0xac04880688057) (w 0xef2010c01f0042 0x2ea4045802b86d6 0x15041ca84b9011e 0x8601088a88083))))))))) (q (q (q (q (q (q (w 0x371444785070ff5 0x3714447406d8042 0x17403687ef09fa 0x148400f80210006) (w 0x182036c8530042 0x1a403688530006 0x1c4a010c8a90042 0xe54047802b0142)) (q (w 0x20402788888057 0x16c01280c10026 0x252027c01f01a6 0xdc027800b001a) (w 0x284a006c01f01a6 0x3e059800f0136 0x3044a583490161 0x34c02d80130ff6))) (q (q (w 0xc02e404f803e 0x7c010800d009e 0x1a24499830e801b 0xcc444809300a2) (w 0xce00f80d300b6 0x16c18980570161 0x7c459868901a6 0xf0c22382b2809f)) (q (w 0xd545ba85dd077a 0x36c011802f036e 0x14027812102aa 0x1d42e387cb0066) (w 0x16c0698025001a 0xeb402240258042 0xbe34480d300b6 0x3a019c01f1159)))) (q (q (q (w 0x3274042400f8d12 0x80c189830f0242 0x1a24017809d001e 0x4c01286b30066) (w 0x34c02d85f30b9a 0x96000800d0042 0x21c1de81fd1539 0x34c02d803d06aa)) (q (w 0x296c00c403d8d1e 0x6607180c301a6 0xfc3ac8355021d 0x6400880d1139e) (w 0x1340618b13173a 0x1f2c01e88b3031e 0xc44480e301de 0x174005889f0b8e))) (q (q (w 0x84069800d004a 0x1ba001c001003e 0x11c49980d5033a 0x3c1018313061e) (w 0x34c02d8013013a 0x22a2006c02f0d12 0x7c06240038006 0x2c6e2801a801f)) (q (w 0x46019800f10a6 0x2c3eb8dc5001d 0x2f0c29c40138066 0xac42c785891bfa) (w 0x1f5426788d50cc6 0x14455813f072a 0x1fbc000800b0fee 0x44019800f0026))))) (q (q (q (q (w 0x22a442980d710a6 0x229c006800a801f 0x46000801f0b9a 0x8c0ce80470165) (w 0x2c49980d5002a 0x8143958c6f0066 0x34c02d80030022 0xe454801f001e)) (q (w 0xe4001400b946e 0x3c196888e801f 0x1fec00185090016 0x220c53889408017) (w 0x1c42988a109d2 0x3e001800b09fe 0x185412186c51595 0x21d2008c0630892))) (q (q (w 0x1a04008400f801e 0x4600080030e02 0x22ac00889dd1029 0x2c019800f012e) (w 0x1c02088a08027 0x2c001800f0026 0x4ac0aa401390a6 0x22544268011018e)) (q (w 0xc04b88ab09de 0x4c007800b02a2 0x32944454011803e 0x5600f8001113e) (w 0x1c453802b1111 0x13cc0058011001e 0x21f200cc01f0006 0x64652888d0056)))) (q (q (q (w 0x33400384f3065e 0x440018013001e 0xac42e40198016 0x6442f886309de) (w 0x4c005800f000e 0xc09c80110006 0x10c4441400f8026 0x1c450888f09de)) (q (w 0x2c009800f10a6 0x13fc435400b8006 0x3e00f800310f6 0x3c006c00d10e9) (w 0x2c00180070b9a 0xcb4441400f8002 0x3c43284f30023 0x2a4075400f8006))) (q (q (w 0xc066807900e6 0xca009c00b005e 0xc00385cd001a 0x2712006c0010016) (w 0x2ac259801301ca 0xc01980590016 0xa007c00f001a 0x66432800f147e)) (q (w 0x20543fd854f1431 0x22ac009805908d6 0xc00580330156 0xe00c800d001e) (w 0x219a005c69111e1 0x220a004c00909ce 0x2643a80091b8a 0xca006c0370ff9)))))) (q (q (q (q (q (w 0x1fb2004c88f0012 0x2600580091206 0x2e405881491105 0x3600686890182) (w 0x14043ef81ab0169 0xa2007c09d0512 0xa4414f800f0a02 0xb407383550786)) (q (w 0x16c06080b900aa 0x144558003016e 0x2c40b1800d111e 0x3040408933061e) (w 0x16c019868910ea 0x1fec45480090172 0x163fd88fd0016 0x2600180010095))) (q (q (w 0x140048dc510a5 0x1f2c0324009911e 0x2c10b83d48017 0x14c02f400b8006) (w 0xc00286910096 0x1df4005400d8002 0x1f2c3aa875f0f82 0xec14987688017)) (q (w 0x1ac4db8b9d0016 0xbb40c08003000a 0x19c004888b00fa 0x2e000801f001a) (w 0x37dc005801d101d 0x34033807d00d6 0x2e001801f000a 0x3645480ab1155)))) (q (q (q (w 0x12402a8a550161 0x3e001868900b6 0x2ec00785d11029 0x54402584c91152) (w 0x24005800d000a 0x223c00080030066 0x1643a886509f2 0xd4447804310e9)) (q (w 0x12a004c8750ff6 0x223c002800901e6 0x17a004c0010006 0xb5445080070106) (w 0x30405c80811266 0x16c44c87fb0062 0xc45688530d12 0x12a005c001003e))) (q (q (w 0x21d4004800b1376 0x40018005111e 0x31427e80ca8013 0x1443a84fb1152) (w 0x1600f80030012 0x2601980170966 0x1324013400b89ee 0x2c44780010006)) (q (w 0x44005c00909de 0x220a002c88f000a 0x1ca4004400d8016 0x1414538400f800a) (w 0x24005800f1282 0x1c450800d000a 0xfcc1b0400b8012 0x16c34180bb14e6))))) (q (q (w 0x3e00f885910d6 0x4600285050011 0x2442780bb0029 0x4e00080050b46) (w 0x3c382807b10a5 0x1c00882130026 0x2c00680050012 0x218a000c0010006)) (w 0x14243fc85051376 0x24003800d0002 0x3000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1797,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z179,Z4126,Z179,Z179⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z3028 121)⟩,⟨Z486,Z1369,(R u108 Z2264 108),Z3291⟩,⟨Z671,Z1544,Z2390,Z3644⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4022,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨(R Z298 u69 69),(R (R Z4150 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1205 u56 56),(R Z2062 u120 120),(R u57 Z3118 57)⟩,⟨Z512,Z1429,(R u37 Z2290 37),Z3328⟩,⟨(R u15 Z743 15),Z1566,(R Z2430 u79 79),Z3743⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2797⟩,⟨Z406,(R u121 Z1277 121),Z2152,(R (R Z3183 u58 58) u190 190)⟩,⟨Z532,(R Z1470 u157 157),Z2341,Z3489⟩,⟨Z899,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u108 Z2480 108),Z3820⟩⟩,⟨⟨⟨Z151,Z4106,Z151,Z151⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨Z463,Z1331,Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u108 Z598 108),Z1510,Z2369,Z3546⟩,⟨(R Z932 u81 81),Z1756,Z2573,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,Z1810,Z2632⟩,⟨⟨Z184,Z4132,Z184,Z184⟩,(R u85 Z1167 85),Z2016,(R u121 Z3038 121)⟩,⟨Z496,Z1381,(R u108 Z2268 108),(R (R Z3312 u96 96) u120 120)⟩,⟨Z689,(R Z1550 u96 96),(R u15 Z2395 15),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z1854,Z2688⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R (R Z4162 u56 56) u120 120),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1235,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u15 Z517 15),Z1436,(R u101 Z2313 101),Z3359⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u15 Z1573 15),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u37 Z1912 37),(R (R Z2803 u117 117) u120 120)⟩,⟨(R u1 Z420 1),Z1293,Z2170,Z3192⟩,⟨Z548,(R u85 Z1484 85),Z2345,Z3496⟩,⟨(R Z908 u17 17),Z1724,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3825⟩⟩,⟨⟨⟨Z157,Z4112,Z157,Z157⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨Z471,(R Z1339 u122 122),(R u108 Z2252 108),Z3245⟩,⟨(R u108 Z610 108),(R u32 Z1514 32),Z2373,Z3598⟩,⟨Z942,(R Z1761 u97 97),(R Z2588 u122 122),Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,(R Z985 u81 81),Z1818,Z2641⟩,⟨⟨Z191,Z4138,Z191,Z191⟩,Z1182,Z2029,Z3052⟩,⟨Z501,Z1390,(R u108 Z2272 108),Z3317⟩,⟨Z700,(R u32 Z1557 32),(R u15 Z2401 15),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u37 Z1879 37),(R Z2696 u120 120)⟩,⟨⟨Z388,Z4166,Z388,Z388⟩,(R u57 Z1248 57),(R Z2112 u97 97),(R Z3155 u117 117)⟩,⟨Z521,(R Z1446 u96 96),Z2325,Z3412⟩,⟨Z821,(R (R Z1602 u79 79) u96 96),(R u108 Z2466 108),Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3204⟩,⟨Z565,(R u85 Z1493 85),Z2353,Z3505⟩,⟨Z923,Z1729,Z2547,Z3868⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨Z475,Z1353,(R u108 Z2256 108),Z3252⟩,⟨(R u15 Z621 15),Z1518,Z2379,Z3613⟩,⟨Z946,Z1771,(R Z2593 u122 122),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,Z995,Z1831,Z2645⟩,⟨⟨Z285,(R (R Z4144 u56 56) u120 120),Z285,Z285⟩,(R u32 Z1193 32),Z2050,(R u57 Z3106 57)⟩,⟨Z505,Z1422,Z2276,Z3322⟩,⟨Z721,(R u32 (R u15 Z1561 15) 32),Z2414,Z3691⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2771⟩,⟨Z402,(R u121 Z1265 121),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3178⟩,⟨Z528,(R u21 Z1455 21),Z2333,Z3418⟩,⟨Z894,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u108 Z2473 108),Z3811⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z2851⟩,⟨Z455,Z1316,(R u108 Z2203 108),(R Z3209 u122 122)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u32 Z1503 32),Z2365,Z3521⟩,⟨Z927,(R Z1737 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨Z479,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2260 108),Z3260⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,(R u15 Z2386 15),Z3637⟩,⟨(R Z959 u17 17),Z1785,Z2613,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z1799,Z2626⟩,⟨⟨Z180,(R (R Z4129 u56 56) u120 120),Z180,Z180⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u121 Z3029 121)⟩,⟨Z488,Z1372,(R u108 Z2265 108),Z3293⟩,⟨Z677,Z1545,(R u15 Z2391 15),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 Z1846 108),Z2682⟩,⟨⟨(R u15 Z308 15),Z4151,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1220,(R Z2063 u120 120),(R u57 Z3124 57)⟩,⟨(R u15 Z513 15),Z1430,(R (R Z2299 u41 41) u173 173),Z3351⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u15 Z1570 15),Z2435,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2798⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R u108 Z2156 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z541,(R u85 Z1475 85),Z2342,Z3491⟩,⟨Z901,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2485,Z3821⟩⟩,⟨⟨⟨Z152,Z4107,Z152,Z152⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨Z466,(R Z1336 u122 122),Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u108 Z600 108),(R u32 Z1511 32),Z2370,Z3547⟩,⟨(R Z934 u81 81),Z1757,Z2580,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1811,Z2633⟩,⟨⟨Z186,Z4133,Z186,Z186⟩,(R u85 Z1168 85),Z2020,(R u121 Z3039 121)⟩,⟨Z497,Z1384,(R u108 Z2269 108),(R (R Z3314 u96 96) u120 120)⟩,⟨Z690,Z1553,(R u15 Z2398 15),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R u108 Z1859 108),Z2689⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z4163 u56 56) u120 120),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R u15 Z518 15),Z1440,(R u101 Z2316 101),Z3385⟩,⟨Z814,Z1592,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z2806⟩,⟨(R (R Z429 u41 41) u137 137),Z1294,Z2188,Z3193⟩,⟨Z554,(R u85 Z1487 85),Z2346,Z3498⟩,⟨Z920,Z1726,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1128,(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨Z472,(R Z1340 u122 122),(R u108 Z2253 108),Z3246⟩,⟨(R u108 Z611 108),(R u32 Z1515 32),Z2374,Z3599⟩,⟨Z943,(R Z1763 u97 97),(R Z2589 u122 122),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,Z1819,Z2642⟩,⟨⟨Z192,Z4139,Z192,Z192⟩,(R u32 Z1187 32),(R Z2034 u56 56),(R u108 Z3097 108)⟩,⟨Z502,Z1391,(R u108 Z2273 108),Z3318⟩,⟨Z717,(R u32 Z1558 32),(R u15 Z2402 15),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2699 u120 120)⟩,⟨⟨Z391,Z4167,Z391,Z391⟩,(R u57 Z1251 57),Z2117,Z3158⟩,⟨Z522,Z1447,Z2329,Z3413⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1603 u79 79) u96 96),(R u108 Z2467 108),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4061 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u65 Z443 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z567,Z1496,Z2354,Z3506⟩,⟨Z924,Z1732,Z2548,Z3871⟩⟩,⟨⟨⟨Z162,Z4117,Z162,Z162⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨Z476,Z1355,(R u108 Z2257 108),Z3257⟩,⟨(R u15 Z622 15),Z1519,Z2382,Z3632⟩,⟨Z954,Z1773,Z2594,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2646⟩,⟨⟨Z287,Z4145,Z287,Z287⟩,Z1194,Z2052,(R u57 Z3111 57)⟩,⟨Z506,Z1423,(R u37 Z2278 37),Z3323⟩,⟨Z722,(R u32 Z1562 32),Z2416,Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2776 u53 53) u56 56)⟩,⟨Z403,(R u121 Z1268 121),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z529 15),(R u21 Z1456 21),Z2335,Z3420⟩,⟨Z896,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u108 Z2474 108),Z3813⟩⟩,⟨⟨⟨Z146,Z4103,Z146,Z146⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120)⟩,⟨Z459,Z1325,(R u108 Z2204 108),(R Z3210 u122 122)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u32 Z1504 32),Z2366,Z3522⟩,⟨Z928,Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z480,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2261 108),Z3261⟩,⟨(R (R Z666 u69 69) u79 79),Z1533,Z2387,Z3639⟩,⟨(R Z962 u17 17),(R Z1787 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3936 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3944,(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,Z1801,Z2627⟩,⟨⟨Z181,Z4130,Z181,Z181⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z3036 121)⟩,⟨Z491,Z1373,(R u108 Z2266 108),Z3296⟩,⟨Z678,Z1546,(R u15 Z2392 15),Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1848,Z2683⟩,⟨⟨(R Z323 u5 5),Z4152,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1230 u96 96) u120 120),(R u121 Z2093 121),(R Z3129 u53 53)⟩,⟨Z515,Z1434,(R u101 Z2307 101),Z3352⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1571,Z2437,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2799⟩,⟨(R u1 Z411 1),(R Z1282 u81 81),(R u108 Z2158 108),Z3186⟩,⟨Z542,(R u85 Z1481 85),Z2343,Z3493⟩,⟨Z903,Z1712,Z2488,Z3823⟩⟩,⟨⟨⟨Z155,(R (R Z4110 u56 56) u120 120),Z155,Z155⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z469,(R Z1337 u122 122),(R u108 Z2250 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u108 Z604 108),(R u32 Z1512 32),Z2371,Z3557⟩,⟨Z936,Z1758,Z2583,(R (R Z3914 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R Z1813 u97 97),Z2636⟩,⟨⟨Z187,Z4134,Z187,Z187⟩,(R u85 Z1170 85),Z2022,(R u121 Z3040 121)⟩,⟨Z498,Z1388,(R u108 Z2270 108),(R (R Z3315 u96 96) u120 120)⟩,⟨Z691,(R u32 Z1554 32),Z2399,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4030 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,Z1867,Z2693⟩,⟨⟨Z363,(R (R Z4164 u56 56) u120 120),Z363,Z363⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u15 Z519 15),(R Z1441 u96 96),(R u101 Z2320 101),Z3388⟩,⟨Z816,Z1597,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u37 Z1914 37),Z2823⟩,⟨(R u65 Z434 65),Z1296,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3199⟩,⟨Z558,(R u85 Z1488 85),Z2347,Z3500⟩,⟨Z921,Z1727,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3866⟩⟩,⟨⟨⟨Z159,Z4114,Z159,Z159⟩,Z1129,(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨Z473,Z1341,(R u108 Z2254 108),Z3247⟩,⟨Z612,(R u32 Z1516 32),Z2375,Z3602⟩,⟨Z944,Z1765,(R Z2591 u122 122),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3957 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,Z1822,Z2643⟩,⟨⟨Z193,Z4140,Z193,Z193⟩,Z1188,(R Z2035 u56 56),(R Z3100 u122 122)⟩,⟨Z503,Z1392,(R u108 Z2274 108),Z3319⟩,⟨Z718,(R u32 (R u15 Z1559 15) 32),Z2411,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u101 Z1889 101),Z2753⟩,⟨Z400,(R u57 Z1254 57),Z2135,Z3166⟩,⟨(R u15 Z524 15),(R u21 Z1449 21),Z2330,Z3415⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1604 u79 79) u96 96),(R u108 Z2468 108),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2849⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2198 108),(R Z3206 u122 122)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1500,Z2358,Z3517⟩,⟨Z925,(R Z1734 u33 33),Z2551,Z3872⟩⟩,⟨⟨⟨Z163,(R (R Z4120 u56 56) u120 120),Z163,Z163⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨Z477,Z1358,(R u108 Z2258 108),Z3258⟩,⟨(R Z643 u5 5),Z1520,Z2383,Z3633⟩,⟨Z956,Z1774,Z2606,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1010 u28 28) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨Z288,Z4146,Z288,Z288⟩,(R u32 Z1196 32),Z2055,(R u57 Z3112 57)⟩,⟨Z507,Z1424,(R u37 Z2284 37),Z3325⟩,⟨Z723,(R u32 (R u15 Z1563 15) 32),Z2420,Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1905,(R (R Z2777 u53 53) u56 56)⟩,⟨Z404,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z530 15),(R u21 Z1458 21),Z2336,Z3449⟩,⟨Z897,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2476,Z3816⟩⟩,⟨⟨⟨Z149,Z4104,Z149,Z149⟩,(R u85 Z1106 85),Z1957,(R (R Z2856 u117 117) u120 120)⟩,⟨Z460,Z1326,(R u108 Z2205 108),Z3211⟩,⟨Z592,Z1506,Z2367,Z3524⟩,⟨Z929,Z1754,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨Z177,Z4124,Z177,Z177⟩,(R Z1154 u151 151),(R u101 Z1996 101),(R u121 Z3026 121)⟩,⟨Z481,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 Z2262 108),Z3262⟩,⟨(R (R Z668 u69 69) u79 79),Z1536,Z2388,Z3641⟩,⟨Z967,(R Z1788 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3945,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z972,Z1808,Z2630⟩,⟨⟨Z183,Z4131,Z183,Z183⟩,(R u85 Z1166 85),Z2011,(R u121 Z3037 121)⟩,⟨Z495,Z1375,(R u108 Z2267 108),Z3302⟩,⟨Z681,(R Z1547 u96 96),Z2394,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u108 Z1853 108),Z2687⟩,⟨⟨Z333,Z4153,Z333,Z333⟩,(R (R Z1232 u96 96) u120 120),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨Z516,Z1435,(R u101 Z2310 101),Z3353⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u15 Z1572 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),(R (R Z2802 u117 117) u120 120)⟩,⟨(R u1 Z414 1),Z1288,(R Z2168 u122 122),Z3188⟩,⟨Z546,(R u85 Z1482 85),Z2344,Z3495⟩,⟨(R Z906 u17 17),Z1723,(R u57 Z2490 57),Z3824⟩⟩,⟨⟨⟨Z156,Z4111,Z156,Z156⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R u121 Z2935 121)⟩,⟨Z470,(R Z1338 u122 122),(R u108 Z2251 108),Z3241⟩,⟨(R u108 Z609 108),(R u32 Z1513 32),Z2372,Z3560⟩,⟨Z941,(R Z1760 u97 97),Z2586,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3952,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z983 u81 81),(R Z1814 u97 97),Z2639⟩,⟨⟨Z189,(R (R Z4137 u56 56) u120 120),Z189,Z189⟩,(R u85 Z1171 85),Z2026,(R u121 Z3041 121)⟩,⟨Z499,Z1389,(R u108 Z2271 108),(R (R Z3316 u96 96) u120 120)⟩,⟨(R (R Z692 u16 16) u142 142),(R u32 (R u15 Z1556 15) 32),(R u15 Z2400 15),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u37 Z1873 37),(R Z2694 u120 120)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4165,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z520,(R Z1445 u96 96),(R u101 Z2322 101),Z3390⟩,⟨Z818,(R (R Z1600 u79 79) u96 96),(R u108 Z2462 108),Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z2824⟩,⟨(R u65 Z437 65),Z1305,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3200⟩,⟨(R Z560 u79 79),(R u85 Z1490 85),Z2348,Z3501⟩,⟨Z922,Z1728,Z2541,Z3867⟩⟩,⟨⟨⟨Z160,Z4115,Z160,Z160⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨Z474,Z1352,(R u108 Z2255 108),Z3251⟩,⟨(R u15 Z619 15),Z1517,Z2376,Z3603⟩,⟨Z945,Z1770,(R Z2592 u122 122),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,Z1825,Z2644⟩,⟨⟨Z284,Z4141,Z284,Z284⟩,(R u32 Z1190 32),Z2044,Z3105⟩,⟨Z504,Z1393,(R u108 Z2275 108),Z3321⟩,⟨Z719,(R u32 Z1560 32),Z2413,Z3690⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,Z1041,(R u101 Z1891 101),Z2770⟩,⟨Z401,(R Z1256 u17 17),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3168⟩,⟨(R u15 Z525 15),(R u21 Z1452 21),Z2332,Z3417⟩,⟨Z883,(R u32 Z1608 32),(R u108 Z2472 108),Z3810⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R Z1102 u150 150),(R u101 Z1938 101),Z2850⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2201 108),(R Z3207 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1501 32),Z2361,Z3519⟩,⟨Z926,(R Z1735 u33 33),Z2560,Z3895⟩⟩,⟨⟨⟨Z164,Z4121,Z164,Z164⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨Z478,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 Z2259 108),Z3259⟩,⟨Z650,Z1525,Z2385,Z3635⟩,⟨(R Z957 u17 17),Z1782,Z2610,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z293,Z4147,Z293,Z293⟩,(R u32 Z1199 32),(R Z2058 u120 120),(R u57 Z3117 57)⟩,⟨Z509,Z1428,(R u37 Z2285 37),Z3327⟩,⟨(R u15 Z736 15),(R u15 Z1565 15),Z2425,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4046 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1906 37),Z2796⟩,⟨Z405,(R u121 Z1274 121),(R u108 Z2144 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z531 15),(R u21 Z1462 21),Z2340,Z3488⟩,⟨Z898,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u108 Z2479 108),Z3817⟩⟩,⟨⟨⟨Z150,Z4105,Z150,Z150⟩,(R u85 Z1107 85),Z1958,(R u57 Z2923 57)⟩,⟨Z462,Z1328,Z2211,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z596,Z1507,Z2368,Z3525⟩,⟨(R Z930 u81 81),Z1755,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨Z178,Z4125,Z178,Z178⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u121 Z3027 121)⟩,⟨Z484,Z1368,(R u108 Z2263 108),Z3263⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,(R u15 Z2389 15),Z3642⟩,⟨Z968,(R Z1791 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
